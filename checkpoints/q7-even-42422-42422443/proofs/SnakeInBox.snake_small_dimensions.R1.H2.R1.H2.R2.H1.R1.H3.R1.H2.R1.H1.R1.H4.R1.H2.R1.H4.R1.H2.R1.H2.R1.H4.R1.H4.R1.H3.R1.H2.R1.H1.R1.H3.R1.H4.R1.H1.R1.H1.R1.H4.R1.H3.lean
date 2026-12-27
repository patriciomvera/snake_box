import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s30834 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 1015836) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206032956583854226) (lf 891789698409218060) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 8707809033486695284744) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677795335) (lf 107214598045750) (lf 1677795335) (lf 1677795335)) (node (lf 15839084684) (lf 1080959575597203502) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029675210) (lf 134153237332004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 7453250299084138692628) (lf 2023615) (lf 2023615))) (node (node (lf 18143082815497) (lf 8855220860888101011472) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669479) (lf 14362001466) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990819) (lf 1062950674377728056) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 990899676335603748) (lf 3195173) (lf 3195173))) (node (node (lf 10330428900450345582600) (lf 116553870163992) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 5839052807) (lf 8855446078252865290324) (lf 5839052807) (lf 5839052807)) (node (lf 131957302051044) (lf 6567707497755597504520) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359055) (lf 909835981346619440) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597575) (lf 107214061027352) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 9150368779262130241576) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916693) (lf 860280997248581652) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 828739301008506892) (lf 2039929) (lf 2039929))) (node (node (lf 2885787659) (lf 136352529055808) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 9150512897748741242926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839366271999406669852) (lf 1098983323579875366) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018081) (lf 7305739396888977145876) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570224147) (lf 117657408552976) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023593) (lf 16643981376) (lf 66524816023593) (lf 66524816023593)) (node (lf 134156258156740) (lf 1098986074036666436) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457327) (lf 1099008059235991588) (lf 3457327) (lf 3457327))) (node (node (lf 10478164982626875817996) (lf 16107044888) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663051) (lf 666607515869544456) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 909801896485879816) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 9002920932959310135346) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 107214597963804) (lf 4630814725) (lf 4630814725)) (node (lf 3825541159) (lf 954855485616947240) (lf 3825541159) (lf 3825541159)) (node (lf 12617996332616565440534) (lf 945837291984273428) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255266907) (lf 7748434228663000907788) (lf 8255266907) (lf 8255266907))) (node (node (lf 15944059559947) (lf 963886881576763476) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 1080963973643714614) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 108858027065392) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 8707809040083765051412) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 116553869918232) (lf 46731190542357) (lf 46731190542357)) (node (lf 516155) (lf 1117024657037197376) (lf 516155) (lf 516155)) (node (lf 991333) (lf 990902981514461258) (lf 991333) (lf 991333)) (node (lf 3506487) (lf 9002812842170206535722) (lf 3506487) (lf 3506487))) (node (node (lf 1564827) (lf 783718697226534940) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 1004410478170505224) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 9002776794681489833992) (lf 8255332435) (lf 8255332435)) (node (lf 3162467) (lf 9002902928456405270596) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764917767) (lf 963877533915988008) (lf 4764917767) (lf 4764917767)) (node (lf 101166412513416) (lf 9150539916047970631720) (lf 101166412513416) (lf 101166412513416)) (node (lf 16644751572) (lf 107764957872164) (lf 16644751572) (lf 16644751572)) (node (lf 1007735) (lf 8707809035685718540300) (lf 1007735) (lf 1007735))) (node (node (lf 3154239499) (lf 9663905808) (lf 3154239499) (lf 3154239499)) (node (lf 1515669) (lf 8265096208204882935862) (lf 1515669) (lf 1515669)) (node (lf 942183) (lf 1004410480989077554) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 107756703318052) (lf 3424537) (lf 3424537))) (node (node (lf 5838921751) (lf 95661404307480) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 131955757547606) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 5460866824533992112136) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 990889780730806320) (lf 3195205) (lf 3195205))) (node (node (lf 6509830161) (lf 954863182198259740) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 1098983321566609416) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 7748461248061741924360) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3178869) (lf 9003074068540780544074) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 56628540137479) (lf 1080981565829988380) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327672045651) (lf 945832893937762316) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986798647) (lf 9003074032256896827400) (lf 7986798647) (lf 7986798647))) (node (node (lf 2751668233) (lf 1080971125167358006) (lf 2751668233) (lf 2751668233)) (node (lf 26941189316623) (lf 963865983540789294) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956382669815962) (lf 860288695038050342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 801722100888240148) (lf 2105473) (lf 2105473))) (node (node (lf 10035244966473436872712) (lf 100065222246416) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653869361651925158) (lf 1015866) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 958565) (lf 1004411581708681284) (lf 958565) (lf 958565)) (node (lf 3326245) (lf 990900775847247908) (lf 3326245) (lf 3326245))) (node (node (lf 6107144219) (lf 524312) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 9150666042126304673878) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 7453151213295266594824) (lf 7584211023) (lf 7584211023)) (node (lf 3539279) (lf 1098987168514752560) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597587) (lf 1335320) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 7896026211044618059816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117112149942421) (lf 1004400583371014164) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131065) (lf 990868890009763852) (lf 8121131065) (lf 8121131065))) (node (node (lf 5033517067) (lf 14228676692) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688745) (lf 954858786836348974) (lf 62125695688745) (lf 62125695688745)) (node (lf 123160135155924) (lf 860288695306485802) (lf 123160135155924) (lf 123160135155924)) (node (lf 3187075) (lf 7748515297854340235284) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 9664692240) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 1117005965339246656) (lf 16711622839) (lf 16711622839)) (node (lf 843847) (lf 1004413780866187334) (lf 843847) (lf 843847)) (node (lf 3211569) (lf 990883183661023270) (lf 3211569) (lf 3211569))) (node (node (lf 221199) (lf 1080977167783411736) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 74771018842120) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946225) (lf 1098953083654012936) (lf 62129856946225) (lf 62129856946225)) (node (lf 3244381) (lf 9003074055346641010738) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10000375941) (lf 117660831105052) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 1116985074618204200) (lf 31338833158153) (lf 31338833158153)) (node (lf 16577650899) (lf 1004423673115541524) (lf 16577650899) (lf 16577650899)) (node (lf 138004951548122) (lf 8117396131735627300876) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 1206973497100812292) (lf 1080981571400237142) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11289920815357025861650) (lf 963870381587300406) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1585320401457348640) (lf 115455096930352) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326221) (lf 9003074038853966594068) (lf 3326221) (lf 3326221))) (node (node (lf 10182981046450943836164) (lf 783718697226534936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 119860592590926) (lf 1564847) (lf 1564847)) (node (lf 991273) (lf 1062960569982378058) (lf 991273) (lf 991273)) (node (lf 3440955) (lf 7453376411968333201450) (lf 3440955) (lf 3440955))) (node (node (lf 1564815) (lf 954855485616750620) (lf 1564815) (lf 1564815)) (node (lf 16040714439) (lf 909832137216704520) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 891787497708060680) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 9003002007648207601732) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134560903) (lf 1116985074618228776) (lf 10134560903) (lf 10134560903)) (node (lf 58827831894059) (lf 8855446054063609479208) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133398278219) (lf 108858027065380) (lf 51133398278219) (lf 51133398278219)) (node (lf 974943) (lf 9003074034455920082956) (lf 974943) (lf 974943))) (node (node (lf 9731956871) (lf 756683906530738192) (lf 9731956871) (lf 9731956871)) (node (lf 134152768077972) (lf 8265105215404137693238) (lf 134152768077972) (lf 134152768077972)) (node (lf 1925349) (lf 1004423675128807474) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 120952453464100) (lf 3375389) (lf 3375389))) (node (node (lf 14429642887) (lf 1008901980485435416) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 630578717843881992) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 891813885987192880) (lf 3342661) (lf 3342661))) (node (node (lf 303139) (lf 136347495383068) (lf 303139) (lf 303139)) (node (lf 102158438020456222141603906) (lf 105012755988492) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250566740) (lf 8117450172732132589576) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3252619) (lf 9003074078436385194076) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 878294295977984016) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 136347764326428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158293) (lf 1004423672578670604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 7305577262904345001996) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174032212100) (lf 117660831105082) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943850287122169870) (lf 95665833639982) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725718605909) (lf 891817740720455718) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 909808493555744788) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805715085) (lf 9664200720) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 1117024657037197370) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 945863686705791044) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 990902974870536228) (lf 3309863) (lf 3309863))) (node (node (lf 14698111115) (lf 123151745286168) (lf 14698111115) (lf 14698111115)) (node (lf 1035941177349128326) (lf 1117024657305698416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 9002677715489687502856) (lf 16175194347) (lf 16175194347)) (node (lf 3293523) (lf 1062964968028782640) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1409359877) (lf 116553870237720) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 819747499480105000) (lf 26940786663461) (lf 26940786663461)) (node (lf 16443416773) (lf 1004410478975811604) (lf 16443416773) (lf 16443416773)) (node (lf 16712130745) (lf 7453250294686092181516) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624254603) (lf 16107462768) (lf 13624254603) (lf 13624254603)) (node (lf 35737416572945) (lf 9150593962542034059310) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832845012) (lf 945849386612178986) (lf 14832845012) (lf 14832845012)) (node (lf 3285391) (lf 8117459186528457113620) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 1080943083728535568) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 116556554731584) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 990900782491205702) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 8117513239619590307878) (lf 3195187) (lf 3195187))) (node (node (lf 86441664369572614215221262) (lf 116556554731544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 860280996443275272) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242032) (lf 8707610875103090622472) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3318163) (lf 9002893914660080746552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 92369915953192) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 117659019165736) (lf 3825606697) (lf 3825606697)) (node (lf 118211661586583) (lf 91265840758820) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 9002893890470824935436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731940491) (lf 123158389555296) (lf 9731940491) (lf 9731940491)) (node (lf 133602945163411) (lf 100063880151094) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843421) (lf 122610311200816) (lf 1843421) (lf 1843421)) (node (lf 3490065) (lf 990883183660941348) (lf 3490065) (lf 3490065))) (node (node (lf 116558232961156) (lf 11274616856) (lf 116558232961156) (lf 116558232961156)) (node (lf 11806492703664705568800) (lf 13825441870) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 1004423677276291154) (lf 8255283307) (lf 8255283307)) (node (lf 3375425) (lf 8117477213021594533930) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 95661806960668) (lf 2214830105) (lf 2214830105)) (node (lf 15101190289) (lf 1004418174752014344) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 1062924286098276360) (lf 16577880243) (lf 16577880243)) (node (lf 3244397) (lf 8117513257211776352326) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 95662008434734) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 1080956277868068904) (lf 11745452171) (lf 11745452171)) (node (lf 121510733439179) (lf 115461539381284) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 909808493555646484) (lf 2105583) (lf 2105583))) (node (node (lf 13892706443) (lf 8855193839290336739344) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 9150666024534118629430) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 1098976173398679602) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 1062947375842476068) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301653) (lf 100059853537304) (lf 31337759301653) (lf 31337759301653)) (node (lf 125358554259650) (lf 15033401440) (lf 125358554259650) (lf 125358554259650)) (node (lf 13429788193594314408036) (lf 7453115184498247565320) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 1062950674377408560) (lf 3342663) (lf 3342663))) (node (node (lf 1368227) (lf 136347495432220) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222074355730) (lf 105012756086796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641205973) (lf 8117459179931387346952) (lf 136905641205973) (lf 136905641205973)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 1080971122617221136) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 95668786282536) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135043605) (lf 105013292859412) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 8707529812508821061644) (lf 16577781975) (lf 16577781975))) (node (node (lf 92368641532036) (lf 1597504) (lf 92368641532036) (lf 92368641532036)) (node (lf 131403384971431) (lf 123156980039726) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555767837) (lf 945847187588923430) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969249) (lf 1098959680723877908) (lf 8657969249) (lf 8657969249))) (node (node (lf 1543675923) (lf 1116971880478670864) (lf 1543675923) (lf 1543675923)) (node (lf 31339772715033) (lf 14362001472) (lf 31339772715033) (lf 31339772715033)) (node (lf 6778560549) (lf 990899676537126980) (lf 6778560549) (lf 6778560549)) (node (lf 3260715) (lf 1062964968028782628) (lf 3260715) (lf 3260715))) (node (node (lf 51129237020685) (lf 13825064984) (lf 51129237020685) (lf 51129237020685)) (node (lf 4765294601) (lf 107764958093380) (lf 4765294601) (lf 4765294601)) (node (lf 16040943823) (lf 801715503818375176) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 1099008059235991600) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 136352529055768) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 1080956277062320168) (lf 31339370061863) (lf 31339370061863)) (node (lf 121510330671253) (lf 909832138022010900) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284664) (lf 945832893065068556) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624369291) (lf 1597564) (lf 13624369291) (lf 13624369291)) (node (lf 11215908654132681310224) (lf 1116988373421981742) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 778331) (lf 105015708942384) (lf 778331) (lf 778331)) (node (lf 3408135) (lf 8117477200926966628372) (lf 3408135) (lf 3408135))) (node (node (lf 7748434236364146507923) (lf 100059182235672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 117656066375744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108016365720617126) (lf 1062958370959122502) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359031) (lf 828755793683021866) (lf 3359031) (lf 3359031))) (node (node (lf 1564833) (lf 1117015860944044056) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 860288693024784392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 7453250292487068925960) (lf 1990771) (lf 1990771)) (node (lf 3473761) (lf 8707854095871248138296) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764803079) (lf 11275624488) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513416) (lf 136350717116456) (lf 101166412513416) (lf 101166412513416)) (node (lf 16711950551) (lf 12818186276) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227553884) (lf 9002902897670079692812) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1140973579) (lf 9663873040) (lf 1140973579) (lf 1140973579)) (node (lf 16443187379) (lf 131953610063926) (lf 16443187379) (lf 16443187379)) (node (lf 843877) (lf 134148203995184) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 990885382684229668) (lf 3293461) (lf 3293461))) (node (node (lf 3691192343) (lf 1008898681950502936) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 136353669906516) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1062970471157170268) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 8707854088174666743850) (lf 3506497) (lf 3506497))) (node (node (lf 2214797329) (lf 1080959575597105180) (lf 2214797329) (lf 2214797329)) (node (lf 15034073232) (lf 1004423672310235144) (lf 15034073232) (lf 15034073232)) (node (lf 9224480056519836713138) (lf 8707664918298619166728) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3285391) (lf 8117513259410799607882) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 1008913530592428078) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400973) (lf 8264961095818015064110) (lf 1400973) (lf 1400973)) (node (lf 138003407855819) (lf 122610311200804) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 1098959680723779604) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 783705504295010320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 123151745286202) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 891817741928415288) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 990893079265738788) (lf 3473695) (lf 3473695))) (node (node (lf 10330320810210796666888) (lf 1080963973643681816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1026937276495052932) (lf 8265105228598277226574) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639378441399517284) (lf 9002641686692668473352) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244363) (lf 945863679390810160) (lf 3244363) (lf 3244363))) (node (node (lf 1315106069458231330) (lf 14630469660) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120410819158163) (lf 828739303625916428) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004498644) (lf 8117477194329896861704) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 30239724199943) (lf 1080977167783411740) (lf 30239724199943) (lf 30239724199943)) (node (lf 8929206034056095482002) (lf 909832137485139980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896983) (lf 9002956938666584981512) (lf 7986896983) (lf 7986896983))) (node (node (lf 22541666230281) (lf 13087719478) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 1116988373153038382) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 860280998456541222) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 8117333085738890510356) (lf 1958111) (lf 1958111))) (node (node (lf 26939175837705) (lf 9150368766067990708240) (lf 26939175837705) (lf 26939175837705)) (node (lf 100617327796375) (lf 15033172026) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 1098983324787834936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 1062957271447273508) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 131948912001048) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 1008922873085821012) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999)) (node (lf 3440975) (lf 945864778902454320) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1204363) (lf 107214597963800) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 783718702461075496) (lf 127005875298439) (lf 127005875298439)) (node (lf 121510330785989) (lf 105013292957716) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147509) (lf 882782497342259212) (lf 8121147509) (lf 8121147509))) (node (node (lf 5033271307) (lf 13826023502) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 8265096203806836424750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492372788973043740) (lf 105014769352746) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17248952545) (lf 8117396136133673811988) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570256915) (lf 123154966773776) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023577) (lf 1015872) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 1099000917779185732) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 7453250308979743342630) (lf 3506479) (lf 3506479))) (node (node (lf 270359) (lf 16643981336) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 860268901815189512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 945830694041714696) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 9002956961756329164850) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 13086703644) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 963862685005905960) (lf 2751782921) (lf 2751782921)) (node (lf 12618104422856248672278) (lf 1004418175557320724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 9002812825677532119052) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944059559941) (lf 1008922871206674499) (lf 15944059559941) (lf 15944059559941)) (node (lf 63225878470707) (lf 1116992771199549494) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827031) (lf 111063492804656) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 9002956945263654748180) (lf 3244301) (lf 3244301))) (node (node (lf 10182728842672787832836) (lf 123151744991256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516151) (lf 131949717749824) (lf 516151) (lf 516151)) (node (lf 991345) (lf 990902975072010314) (lf 991345) (lf 991345)) (node (lf 3522871) (lf 7453313361573549899818) (lf 3522871) (lf 3522871))) (node (node (lf 1826971) (lf 819747494782369820) (lf 1826971) (lf 1826971)) (node (lf 13893198023) (lf 891817738707189768) (lf 13893198023) (lf 13893198023)) (node (lf 8255332403) (lf 801715503818473480) (lf 8255332403) (lf 8255332403)) (node (lf 3228003) (lf 8117513256112264724548) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4765048839) (lf 1008898686447255592) (lf 4765048839) (lf 4765048839)) (node (lf 12349415560) (lf 954855488301465640) (lf 12349415560) (lf 12349415560)) (node (lf 16644833494) (lf 107758515421220) (lf 16644833494) (lf 16644833494)) (node (lf 1007727) (lf 9002956940865608237068) (lf 1007727) (lf 1007727))) (node (node (lf 3154239495) (lf 1080943082922541072) (lf 3154239495) (lf 3154239495)) (node (lf 2007225) (lf 8855392018564662329398) (lf 2007225) (lf 2007225)) (node (lf 942187) (lf 891817741525762098) (lf 942187) (lf 942187)) (node (lf 3473689) (lf 108856349163556) (lf 3473689) (lf 3473689))) (node (node (lf 12282159251) (lf 95661806960664) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 136353804124246) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 630578717038575624) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 1062947375842476080) (lf 3227973) (lf 3227973))) (node (node (lf 6510092321) (lf 1080963973643681820) (lf 6510092321) (lf 6510092321)) (node (lf 50033618231379) (lf 1098953083654496264) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 8117396129536604045320) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3277173) (lf 8707854110164899299410) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1080987063388209180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132995624981) (lf 990868890009985036) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 666609713080860684) (lf 7986667575) (lf 7986667575))) (node (node (lf 79790579942186610048679940) (lf 1116999922186387510) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026184060967) (lf 1008901980485582894) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810525) (lf 882810541465698342) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 828743699055116308) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956877) (lf 8855256889685120040976) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 1008919572671742010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 827461) (lf 909834889686761540) (lf 827461) (lf 827461)) (node (lf 3162407) (lf 1062958370958917668) (lf 3162407) (lf 3162407))) (node (node (lf 3959644171) (lf 113254932676632) (lf 3959644171) (lf 3959644171)) (node (lf 118211393151111) (lf 9150666047623862812768) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 7748299118475156291592) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 990902974870536240) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7158066364012550996100) (lf 548888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 8264961092519480180776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832804037) (lf 860288693830090772) (lf 14832804037) (lf 14832804037)) (node (lf 8658034745) (lf 1062926485121433612) (lf 8658034745) (lf 8658034745))) (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622097) (lf 8855401021365870575662) (lf 35737416622097) (lf 35737416622097)) (node (lf 123160135155924) (lf 882810541734133802) (lf 123160135155924) (lf 123160135155924)) (node (lf 3219847) (lf 8117450179329202356244) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 8855391997673941401616) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 113258019799104) (lf 136901614297257) (lf 136901614297257)) (node (lf 843815) (lf 945864786217418822) (lf 843815) (lf 843815)) (node (lf 3244337) (lf 9002812839971183280166) (lf 3244337) (lf 3244337))) (node (node (lf 188431) (lf 1008922871206674456) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 105012487553032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8657969261) (lf 747672308155727880) (lf 8657969261) (lf 8657969261)) (node (lf 3277149) (lf 7305793459875714990136) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221601413) (lf 136352529055772) (lf 13221601413) (lf 13221601413)) (node (lf 3825541157) (lf 92367298756648) (lf 3825541157) (lf 3825541157)) (node (lf 14430134423) (lf 1062930883168428052) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084845) (lf 9002839847275296391180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1206980094371930122) (lf 117660831416406) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12282388627) (lf 1008906378532094006) (lf 12282388627) (lf 12282388627)) (node (lf 12987084341976450695200) (lf 120952453586992) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375377) (lf 91262686642212) (lf 3375377) (lf 3375377))) (node (node (lf 10182981046451145187332) (lf 819747494782369816) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953509409) (lf 123159127523406) (lf 35737953509409) (lf 35737953509409)) (node (lf 13282196226605658701864) (lf 1098989372571549770) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3506491) (lf 7748524317148222898218) (lf 3506491) (lf 3506491))) (node (node (lf 1826959) (lf 1008898681950502940) (lf 1826959) (lf 1826959)) (node (lf 13893165199) (lf 909801897895477256) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 909801896485978120) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 9003074065242245660740) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208302727) (lf 92369916493864) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 9150593959243499175976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 104575551798932480008470554) (lf 111063492804644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138689183988937637950) (lf 81367081975828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745239183) (lf 92368640737296) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 1062954527366152242) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 129749620228132) (lf 3391773) (lf 3391773))) (node (node (lf 14429905047) (lf 1080959575597105176) (lf 14429905047) (lf 14429905047)) (node (lf 5704818693) (lf 14630748250) (lf 5704818693) (lf 5704818693)) (node (lf 1941613) (lf 6789032397843495747592) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 909828284765110320) (lf 3162439) (lf 3162439))) (node (node (lf 319523) (lf 524316) (lf 319523) (lf 319523)) (node (lf 102157552558725185994768402) (lf 76972189581324) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 8707745983091911983112) (lf 136905641320661) (lf 136905641320661)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 878297594512916496) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 6715398561528040243240) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045637) (lf 1062954524816015372) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 7453151215494289850380) (lf 16712130743) (lf 16712130743))) (node (node (lf 756683911430455428) (lf 524323) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 113261375242286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398294557) (lf 909832139229970470) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 945837291111579668) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805715081) (lf 954842291477413904) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558569) (lf 136347764326458) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 945863680263340100) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 1062960569982205988) (lf 3162411) (lf 3162411))) (node (node (lf 119857170497674) (lf 131948912050200) (lf 119857170497674) (lf 119857170497674)) (node (lf 1035945575395639430) (lf 105012756471820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 747672307484622856) (lf 16175194343) (lf 16175194343)) (node (lf 3342675) (lf 1098993765584617520) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483101701) (lf 119859854393368) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 92363272175656) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295802005) (lf 891817739512496148) (lf 14295802005) (lf 14295802005)) (node (lf 17249018101) (lf 828739301008605196) (lf 17249018101) (lf 17249018101))) (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 1008901982364893230) (lf 62126769446953) (lf 62126769446953)) (node (lf 15034196180) (lf 1062954526829281322) (lf 15034196180) (lf 15034196180)) (node (lf 3293443) (lf 8707754996888236507156) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 1116971880747565072) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 1008923970718318656) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 8707854085975643488294) (lf 3227955) (lf 3227955))) (node (node (lf 1319067) (lf 1008923970718318616) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 105012487651336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 765686706665242632) (lf 16175194349) (lf 16175194349)) (node (lf 3375457) (lf 7748524324844804292664) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006706695) (lf 107213658472488) (lf 1006706695) (lf 1006706695)) (node (lf 3288670217) (lf 119858042454056) (lf 3288670217) (lf 3288670217)) (node (lf 9076798001593970114710) (lf 105014769303588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 7453376395475658784780) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9731940485) (lf 79166716444688) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177395601554) (lf 116560447045686) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 17248821469) (lf 129755190755376) (lf 17248821469) (lf 17248821469)) (node (lf 3178773) (lf 1062940778772611108) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 927833887449874456) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705503264) (lf 117661971955796) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315742795) (lf 1062964973599031378) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 8707773023381373927466) (lf 3408193) (lf 3408193))) (node (node (lf 2214830097) (lf 11677319196) (lf 2214830097) (lf 2214830097)) (node (lf 16174932113) (lf 990866690986729480) (lf 16174932113) (lf 16174932113)) (node (lf 16846315731) (lf 1098953083654111240) (lf 16846315731) (lf 16846315731)) (node (lf 3260781) (lf 8707809067571555745862) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11208417415) (lf 107214061174830) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 819750793988456494) (lf 15772016811) (lf 15772016811)) (node (lf 121510733439131) (lf 115455096930340) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105567) (lf 945837291111481364) (lf 2105567) (lf 2105567))) (node (node (lf 11745222791) (lf 9150341744470226436112) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 1080963974449463350) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 1099000916571226162) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 1098976173398310948) (lf 3359007) (lf 3359007))) (node (node (lf 18143619751945) (lf 12214255640) (lf 18143619751945) (lf 18143619751945)) (node (lf 116561454579844) (lf 136355548954736) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429788193594314408036) (lf 7748263089678137262088) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424585) (lf 1098979471933243440) (lf 3424585) (lf 3424585))) (node (node (lf 1400995) (lf 13825064988) (lf 1400995) (lf 1400995)) (node (lf 120410953392339) (lf 76972189679628) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114405) (lf 8707754990291166740488) (lf 16712114405) (lf 16712114405)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 13086457880) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 7822203205952626606120) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832804051) (lf 81370236092436) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 9002677717688710758412) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 113262784528448) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 131953073193006) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057693) (lf 990896932522786854) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969217) (lf 7748434233061047418900) (lf 8657969217) (lf 8657969217))) (node (node (lf 1812111379) (lf 79173159223312) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136297) (lf 14630469696) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443613413) (lf 1004423676336767044) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 1098993765584617508) (lf 3309867) (lf 3309867))) (node (node (lf 10477894764999764770828) (lf 14227767320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 581641) (lf 122610311200831) (lf 581641) (lf 581641)) (node (lf 16040943791) (lf 828737101985251336) (lf 16040943791) (lf 16040943791)) (node (lf 3473751) (lf 9002839868166017318962) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630618117) (lf 92369915805724) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 92367298707496) (lf 26940786663433) (lf 26940786663433)) (node (lf 134704470204565) (lf 909808494965243924) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 990868890009862156) (lf 2056315) (lf 2056315))) (node (node (lf 13624500363) (lf 1008919579315667022) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333678120) (lf 100059853570102) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 778327) (lf 107764957872176) (lf 778327) (lf 778327)) (node (lf 3457287) (lf 8707773011286746021908) (lf 3457287) (lf 3457287))) (node (node (lf 1220629) (lf 3892543512) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 1080987063388209216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8121098343) (lf 1098987173548294214) (lf 8121098343) (lf 8121098343)) (node (lf 3408183) (lf 882798990016774186) (lf 3408183) (lf 3408183))) (node (node (lf 1826977) (lf 1117024657037197336) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 828737104602660872) (lf 1695823) (lf 1695823)) (node (lf 8255348851) (lf 7748398197666958622728) (lf 8255348851) (lf 8255348851)) (node (lf 3490145) (lf 9003002001051137835064) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617368583) (lf 11274838056) (lf 2617368583) (lf 2617368583)) (node (lf 12349415590) (lf 11275305000) (lf 12349415590) (lf 12349415590)) (node (lf 16711950549) (lf 6375735332) (lf 16711950549) (lf 16711950549)) (node (lf 14020102025498824900700) (lf 8117477196528920117260) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1140973575) (lf 1080943082922508304) (lf 1140973575) (lf 1140973575)) (node (lf 1466517) (lf 136351656640566) (lf 1466517) (lf 1466517)) (node (lf 876645) (lf 860288695843356722) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 1062942977795899428) (lf 3326229) (lf 3326229))) (node (node (lf 5838675991) (lf 1080956277062172696) (lf 5838675991) (lf 5838675991)) (node (lf 581699) (lf 14228095060) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 1062970465587028060) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 9003074050948594499626) (lf 3522881) (lf 3522881))) (node (node (lf 4362346521) (lf 1116988373152940060) (lf 4362346521) (lf 4362346521)) (node (lf 16107815056) (lf 1062954524547579912) (lf 16107815056) (lf 16107815056)) (node (lf 2007157) (lf 9002812823478508863496) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 9002956974950468698186) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 1080971124630487086) (lf 1122313) (lf 1122313)) (node (lf 1941675) (lf 8855256906177794457646) (lf 1941675) (lf 1941675)) (node (lf 120410684874907) (lf 129749620351012) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 8117315071340380995604) (lf 2056383) (lf 2056383))) (node (node (lf 1187857) (lf 95667175669776) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 131948912050234) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 891813887665029176) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1062950674377408548) (lf 3490079) (lf 3490079))) (node (node (lf 10330428900450345598996) (lf 1116992771199516696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 9150666037728258162766) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 666607514057605128) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260747) (lf 990899676335603760) (lf 3260747) (lf 3260747))) (node (node (lf 10773348921001831055364) (lf 15033171996) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929206034056162730178) (lf 882810539720867852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 8707773004689676255240) (lf 2023543) (lf 2023543)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 1008922871206674460) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 909804096918732812) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 8707854069482969071624) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677860873) (lf 954870335600754742) (lf 1677860873) (lf 1677860873)) (node (lf 26941189349415) (lf 11677466670) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675162) (lf 105014500917286) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 8707628896098669903892) (lf 1958079) (lf 1958079))) (node (node (lf 10035172900632860393480) (lf 783705508321542160) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 16107044922) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 891820491177246788) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1098986069003108388) (lf 3260709) (lf 3260709))) (node (node (lf 1946378259) (lf 136347495383064) (lf 1946378259) (lf 1946378259)) (node (lf 56630687883271) (lf 1080980467123880020) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584211051) (lf 7231790284410349322248) (lf 7584211051) (lf 7584211051)) (node (lf 3457359) (lf 990900775847247920) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335435) (lf 13086752792) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 819747495453573160) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510330785941) (lf 81370236190740) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147449) (lf 909804095509135372) (lf 8121147449) (lf 8121147449))) (node (node (lf 2885804043) (lf 14227767331) (lf 2885804043) (lf 2885804043)) (node (lf 35737416622121) (lf 8855392014166615818286) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441811996) (lf 93464864096298) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303889133792) (lf 9002839851673342902292) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 5570453523) (lf 131951059927056) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 1008919572671742016) (lf 66524279021593) (lf 66524279021593)) (node (lf 909415) (lf 909835989198389318) (lf 909415) (lf 909415)) (node (lf 3522863) (lf 828753594659766310) (lf 3522863) (lf 3522863))) (node (node (lf 270351) (lf 1015832) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 666607518017028104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 990866690986508296) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 8707854092572713254962) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 1597468) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 1008898681950699560) (lf 26940786647049) (lf 26940786647049)) (node (lf 12618104422856248573974) (lf 990896931314827284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 7231952416195958210572) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887580933094851559428) (lf 1080980471888609364) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289668611578869858322) (lf 12214337590) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827023) (lf 111057050353712) (lf 1827023) (lf 1827023)) (node (lf 3260685) (lf 8707854076080038838292) (lf 3260685) (lf 3260685))) (node (node (lf 10182981046451145187346) (lf 131948911755288) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 516143) (lf 136347764326464) (lf 516143) (lf 516143)) (node (lf 8121098281) (lf 1004423676739420234) (lf 8121098281) (lf 8121098281)) (node (lf 3359035) (lf 7305793452179133595690) (lf 3359035) (lf 3359035))) (node (node (lf 1237135) (lf 92363272028188) (lf 1237135) (lf 1237135)) (node (lf 16040714443) (lf 891787499385962504) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 828737101985349640) (lf 7718199347) (lf 7718199347)) (node (lf 3260771) (lf 9002956971651933814852) (lf 3260771) (lf 3260771)))) (node (node (node (lf 79187223900077411688054791) (lf 1008913530189774888) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1400875) (lf 8265105207707556298792) (lf 1400875) (lf 1400875)) (node (lf 16644833492) (lf 122608700391460) (lf 16644833492) (lf 16644833492)) (node (lf 1007711) (lf 8707854071681992327180) (lf 1007711) (lf 1007711))) (node (node (lf 5301985295) (lf 6420223621556246741008) (lf 5301985295) (lf 5301985295)) (node (lf 16443187349) (lf 9150539923744552026166) (lf 16443187349) (lf 16443187349)) (node (lf 106994141370981130044981282) (lf 909832140035276850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 111055640854564) (lf 3490073) (lf 3490073))) (node (node (lf 14429642899) (lf 11677319192) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 14362312790) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 6124949611188743929864) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 1098976173398310960) (lf 3260741) (lf 3260741))) (node (node (lf 15100813457) (lf 1116992771199516700) (lf 15100813457) (lf 15100813457)) (node (lf 63228026216531) (lf 860268902083624972) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316500) (lf 9002839845076273135624) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3309941) (lf 9003002015344788996178) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 548875) (lf 13086515228) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553314) (lf 1117015860944044060) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327135158341) (lf 990896930777956364) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 666609713886167052) (lf 16712130803) (lf 16712130803))) (node (node (lf 92918464454791) (lf 107214598537270) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841409253391) (lf 1080959575597252654) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725987057755) (lf 882796792805621798) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 882786895388868628) (lf 8658067569) (lf 8658067569))) (node (node (lf 9731956873) (lf 9664151568) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 1008922871206674490) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 827429) (lf 909834883244310596) (lf 827429) (lf 827429)) (node (lf 3211559) (lf 1098987168514752548) (lf 3211559) (lf 3211559))) (node (node (lf 6107389979) (lf 116553870213144) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442498) (lf 1080987064193646688) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927727) (lf 8117233999950018412552) (lf 7449927727) (lf 7449927727)) (node (lf 3227987) (lf 1098989367538040880) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1089541) (lf 1597464) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 8855256902879259574312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482325) (lf 882810540257738772) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 1098955282677268492) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403029131) (lf 14631329882) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446959) (lf 9150548926545760272430) (lf 62126769446959) (lf 62126769446959)) (node (lf 123160135155924) (lf 891817740988891178) (lf 123160135155924) (lf 123160135155924)) (node (lf 3227907) (lf 9002893894868871446548) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 8855401004873196158992) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 1080980466318344256) (lf 16711622825) (lf 16711622825)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663)) (node (lf 3309873) (lf 7305793449980110340134) (lf 3309873) (lf 3309873))) (node (node (lf 778263) (lf 1080980466318344216) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 74773166325768) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194609) (lf 6789149491433807593480) (lf 7584194609) (lf 7584194609)) (node (lf 3293533) (lf 7748515317645549535288) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13221666949) (lf 878297596123529256) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 113260972589096) (lf 2751766537) (lf 2751766537)) (node (lf 16577650887) (lf 1098983322371915796) (lf 16577650887) (lf 16577650887)) (node (lf 68727732084829) (lf 7305793435686459179020) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1206980094170578948) (lf 1117012567442522202) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308953267) (lf 1080963973643763766) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450695200) (lf 120959097602096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440913) (lf 828753594659684388) (lf 3440913) (lf 3440913))) (node (node (lf 14295408787) (lf 92362869375000) (lf 14295408787) (lf 14295408787)) (node (lf 70922862534705) (lf 131955220676686) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925227) (lf 1099000918181838922) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 8707755008982864412714) (lf 3522875) (lf 3522875))) (node (node (lf 8191210140627507527822) (lf 1080956277062172700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 945860934235734024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 945830694041813000) (lf 16443662515) (lf 16443662515)) (node (lf 3260777) (lf 7748542346939895201862) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13355786375) (lf 107213659013160) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 1008898683830009896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961242) (lf 111057050353700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 882786895388770324) (lf 2105595) (lf 2105595))) (node (node (lf 13892722831) (lf 7822176171160722800656) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 8855446061760190873654) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 1098976173398417458) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 134148203610148) (lf 3440925) (lf 3440925))) (node (node (lf 963870385950048390) (lf 1116988373152940056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940565910645915652) (lf 131956428636256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 7231754255613330292744) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 945857082320945200) (lf 3260743) (lf 3260743))) (node (node (lf 352291) (lf 123151745286172) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 860278797688422412) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114419) (lf 9002893888271801679880) (lf 16712114419) (lf 16712114419)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 107212047908880) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 783718698031890472) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995510293) (lf 1062926485121916940) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 7748299120674179547148) (lf 16577880279) (lf 16577880279))) (node (node (lf 92368171745412) (lf 1335360) (lf 92368171745412) (lf 92368171745412)) (node (lf 91277957943849737030778894) (lf 116559910174766) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725718605853) (lf 1004413778718703654) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 990873288056373268) (lf 8658034785) (lf 8658034785))) (node (node (lf 720655664502898824) (lf 963849490866372624) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 13825065024) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 1004418178778546244) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 1098989367538040868) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 136347495432216) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 12818571300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 765686706262540296) (lf 16175194319) (lf 16175194319)) (node (lf 3359063) (lf 1062970465587003440) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 123158389325848) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 11274764328) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443416725) (lf 891794096455729172) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 882782497342357516) (lf 16712114361) (lf 16712114361))) (node (node (lf 13624270987) (lf 16643981379) (lf 13624270987) (lf 13624270987)) (node (lf 62125695639569) (lf 9150666020136072118318) (lf 62125695639569) (lf 62125695639569)) (node (lf 1826911) (lf 1098983323848310826) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 9002902902068126203924) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 92361661317144) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 1080981565829988416) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16577781927) (lf 1004423676470984774) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 9003001991155533185062) (lf 3309875) (lf 3309875))) (node (node (lf 1319063) (lf 1080981565829988376) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 74773166424072) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 7231889363602151653384) (lf 17248952557) (lf 17248952557)) (node (lf 3408225) (lf 8117459206319666413624) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1543577607) (lf 92369916002344) (lf 1543577607) (lf 1543577607)) (node (lf 3825541129) (lf 123156577386536) (lf 3825541129) (lf 3825541129)) (node (lf 15101255893) (lf 93464864047140) (lf 15101255893) (lf 15101255893)) (node (lf 14020102025499227619436) (lf 8117459182130410602508) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 79174300680324) (lf 783705503086870544) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515699) (lf 117659958689846) (lf 1515699) (lf 1515699)) (node (lf 2105569) (lf 129749620613168) (lf 2105569) (lf 2105569)) (node (lf 3227925) (lf 93461709930532) (lf 3227925) (lf 3227925))) (node (node (lf 1677910035) (lf 954855485616750616) (lf 1677910035) (lf 1677910035)) (node (lf 96718788228421268019740704) (lf 123159530176596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 1062964968028889170) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 9002920928561263624234) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 954858784151683100) (lf 4362346525) (lf 4362346525)) (node (lf 16175079569) (lf 990896930509520904) (lf 16175079569) (lf 16175079569)) (node (lf 16846315699) (lf 7748434226463977652232) (lf 16846315699) (lf 16846315699)) (node (lf 3309933) (lf 9003002008747719229510) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 15771984011) (lf 100067235512366) (lf 15771984011) (lf 15771984011)) (node (lf 138003542139083) (lf 120959097602084) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 990873288056274964) (lf 2105535) (lf 2105535))) (node (node (lf 13892706439) (lf 756683910557270032) (lf 13892706439) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 524346) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892547) (lf 882810542673657912) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 882806686598234148) (lf 3408159) (lf 3408159))) (node (node (lf 31337759285257) (lf 954863182198259736) (lf 31337759285257) (lf 31337759285257)) (node (lf 125357547602052) (lf 16107143280) (lf 125357547602052) (lf 125357547602052)) (node (lf 1639371844329750628) (lf 8117197971152999383048) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457353) (lf 891820483057057840) (lf 3457353) (lf 3457353))) (node (node (lf 1466531) (lf 14227767324) (lf 1466531) (lf 1466531)) (node (lf 133605092925651) (lf 860285394758287372) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114389) (lf 9002902895471056437256) (lf 16712114389) (lf 16712114389)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 92369915805720) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 8264925063722461151272) (lf 127004935774343) (lf 127004935774343)) (node (lf 14295916741) (lf 122605478903828) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 747674506507878412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1006739467) (lf 116553870237760) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260774) (lf 136351119769646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718556701) (lf 1004423674323501094) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 9002812830075578630164) (lf 8657838145) (lf 8657838145))) (node (node (lf 3422724115) (lf 113259361976336) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 15033172032) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676933) (lf 1062957277017636932) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 1062970465587003428) (lf 3326251) (lf 3326251))) (node (node (lf 85837127537679366701088780) (lf 14362001432) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565257) (lf 860264503768612872) (lf 565257) (lf 565257)) (node (lf 16040911055) (lf 882780298319003656) (lf 16040911055) (lf 16040911055)) (node (lf 3490135) (lf 9002893911361545863218) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 107213658325020) (lf 2483200005) (lf 2483200005)) (node (lf 3288670247) (lf 11274813480) (lf 3288670247) (lf 3288670247)) (node (lf 9003002017000365523092) (lf 1004413777510744084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615707) (lf 1062926485121531916) (lf 8389615707) (lf 8389615707))) (node (node (lf 7453250302387237781643) (lf 1080977173353726030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 12214288438) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 778319) (lf 107758515421232) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 9002920916466635718676) (lf 3211529) (lf 3211529))) (node (node (lf 15944596496403) (lf 4295196696) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 1117015860944044096) (lf 1564735) (lf 1564735)) (node (lf 925799) (lf 945866978798223434) (lf 925799) (lf 925799)) (node (lf 3424567) (lf 909820588183650346) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 131949717749784) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339946054) (lf 882810539452432392) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679251) (lf 8117333079141820743688) (lf 7852679251) (lf 7852679251)) (node (lf 3514795) (lf 8117459212916736180292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 13087604776) (lf 4764852231) (lf 4764852231)) (node (lf 11342758024) (lf 8265096200508301541416) (lf 11342758024) (lf 11342758024)) (node (lf 136354475983060) (lf 105015306240036) (lf 136354475983060) (lf 136354475983060)) (node (lf 1056887) (lf 9002920912068589207564) (lf 1056887) (lf 1056887))) (node (node (lf 3154255887) (lf 756683904920027152) (lf 3154255887) (lf 3154255887)) (node (lf 2007219) (lf 12214829110) (lf 2007219) (lf 2007219)) (node (lf 942181) (lf 882810542271004722) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 97859890708516) (lf 3375385) (lf 3375385))) (node (node (lf 3691175943) (lf 1116985074618007576) (lf 3691175943) (lf 3691175943)) (node (lf 614467) (lf 119861129461846) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 1099000919389798492) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 882803388063301680) (lf 3547567) (lf 3547567))) (node (node (lf 6509830169) (lf 100059853537308) (lf 6509830169) (lf 6509830169)) (node (lf 131956429406352) (lf 1062924286098661384) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727597867093) (lf 7231952413996934955016) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506545) (lf 8707854105766852788298) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13745036271623) (lf 107214061666350) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906201741) (lf 11677417518) (lf 15906201741) (lf 15906201741)) (node (lf 138003407855771) (lf 129755190755364) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 8707610881700160389140) (lf 2023663) (lf 2023663))) (node (node (lf 26939175854093) (lf 7822203192758487072784) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957911) (lf 136347495432250) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 945860937456959544) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 891820483057057828) (lf 3522847) (lf 3522847))) (node (node (lf 10330428896601853558792) (lf 4295442456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 5839118407) (lf 8265105231896812109908) (lf 5839118407) (lf 5839118407)) (node (lf 16175177963) (lf 6272559592575707807752) (lf 16175177963) (lf 16175177963)) (node (lf 3293515) (lf 1062957271447273520) (lf 3293515) (lf 3293515))) (node (node (lf 1315106069256880132) (lf 16107044892) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8043744303020015894674) (lf 882782499154460684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 9002920909869565952008) (lf 8121147495) (lf 8121147495)) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 56628003266567) (lf 1080980466318344220) (lf 56628003266567) (lf 56628003266567)) (node (lf 51132995625029) (lf 945860934504169484) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 9003001974662858768392) (lf 7986798679) (lf 7986798679))) (node (node (lf 2751602697) (lf 1008913531129298998) (lf 2751602697) (lf 2751602697)) (node (lf 26941189349391) (lf 954858784151830574) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956933029609626) (lf 860285396503117862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 9002776801278559600660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10035244966473436872716) (lf 819734301314039824) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 7010591510958326464662) (lf 16643981370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 893029) (lf 891820484734795844) (lf 893029) (lf 893029)) (node (lf 3309861) (lf 945864778902454308) (lf 3309861) (lf 3309861))) (node (node (lf 3959660571) (lf 8321974296) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768159698950) (lf 8855446079352376918102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 7305577260705321746440) (lf 7584211047) (lf 7584211047)) (node (lf 3490127) (lf 1062958370958917680) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597579) (lf 286744) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 100066832859176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134704470319301) (lf 860285395295158292) (lf 134704470319301) (lf 134704470319301)) (node (lf 8658034805) (lf 945832893064970252) (lf 8658034805) (lf 8658034805))) (node (node (lf 5033287691) (lf 14228414548) (lf 5033287691) (lf 5033287691)) (node (lf 26941189333009) (lf 9150539919346505515054) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709890978005) (lf 860285396771553322) (lf 123709890978005) (lf 123709890978005)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (node (lf 12416639145) (lf 1080977167783411776) (lf 12416639145) (lf 12416639145)) (node (lf 974951) (lf 909835982755938374) (lf 974951) (lf 974951)) (node (lf 3178801) (lf 882796790993518630) (lf 3178801) (lf 3178801))) (node (node (lf 221207) (lf 1008919572671741976) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 1004384089891045384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211053) (lf 1062924286098178056) (lf 7584211053) (lf 7584211053)) (node (lf 3178845) (lf 9003001997752602951730) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221568645) (lf 113262784528412) (lf 13221568645) (lf 13221568645)) (node (lf 3288670245) (lf 1080956277062369320) (lf 3288670245) (lf 3288670245)) (node (lf 14430134471) (lf 990873288258060308) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 7748461250260765179916) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887580933094851559428) (lf 1008923977362178134) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920813158002606098) (lf 954863182198341686) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843297) (lf 115461539381296) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 9003001981259928535060) (lf 3293453) (lf 3293453))) (node (node (lf 10182981044251920580612) (lf 136347495137304) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564855) (lf 116562057658446) (lf 1564855) (lf 1564855)) (node (lf 925737) (lf 1062960575552520266) (lf 925737) (lf 925737)) (node (lf 3391803) (lf 7453367404769078444074) (lf 3391803) (lf 3391803))) (node (node (lf 1564823) (lf 11274616860) (lf 1564823) (lf 1564823)) (node (lf 13893197967) (lf 1004411577682149384) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 882780298319101960) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 8707854102468317904964) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597689991) (lf 1080971124227833896) (lf 9597689991) (lf 9597689991)) (node (lf 32438747488267) (lf 8855401018067335692328) (lf 32438747488267) (lf 32438747488267)) (node (lf 1794139) (lf 108864469516324) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 9003001976861882023948) (lf 974959) (lf 974959))) (node (node (lf 9731956875) (lf 756683906128085008) (lf 9731956875) (lf 9731956875)) (node (lf 2007189) (lf 954863184882860086) (lf 2007189) (lf 2007189)) (node (lf 1892581) (lf 945860937054306354) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 115454224236580) (lf 3522841) (lf 3522841))) (node (node (lf 12282159239) (lf 954858784151683096) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 123159932829786) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 6272523563778688778248) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 882806686598234160) (lf 3293509) (lf 3293509))) (node (node (lf 15033704592) (lf 475164) (lf 15033704592) (lf 15033704592)) (node (lf 63228026183699) (lf 666609717040283660) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936101522781798484) (lf 7748515291257270468616) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3342709) (lf 9003074072938827055186) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047581200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1117024657037197340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 990868890211549196) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 92918464454789) (lf 1597498) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 1116988373153087534) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332555816989) (lf 1004410480183771174) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 891794094777827348) (lf 8658067553) (lf 8658067553))) (node (node (lf 9731940489) (lf 1080943082922786832) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1080987063388209210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 1004413780731969604) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 945866977925742628) (lf 3227943) (lf 3227943))) (node (node (lf 14698111123) (lf 117653516058648) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 1117015861212676192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 8707529810309797806088) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 990907372917112880) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 113262784528408) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 14832803989) (lf 882786897200971796) (lf 14832803989) (lf 14832803989)) (node (lf 16712130805) (lf 7305676342096147333132) (lf 16712130805) (lf 16712130805))) (node (node (lf 11476770955) (lf 15033983072) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 8855446057362144362542) (lf 62125695688721) (lf 62125695688721)) (node (lf 15034196186) (lf 909832139498405930) (lf 15034196186) (lf 15034196186)) (node (lf 3260675) (lf 7453376399873705295892) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 9150666003643397701648) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475176) (lf 1117009263874179136) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 9002920926362240368678) (lf 3162419) (lf 3162419))) (node (node (lf 516111) (lf 1117009263874179096) (lf 516111) (lf 516111)) (node (lf 120410416439435) (lf 860278797419986952) (lf 120410416439435) (lf 120410416439435)) (node (lf 8657969201) (lf 8117315064743311228936) (lf 8657969201) (lf 8657969201)) (node (lf 3342685) (lf 8117450199120411656248) (lf 3342685) (lf 3342685)))) (node (node (node (lf 882786900221427845) (lf 878301994170105896) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339370061833) (lf 116559507521576) (lf 31339370061833) (lf 31339370061833)) (node (lf 14430036119) (lf 105014500835364) (lf 14430036119) (lf 14430036119)) (node (lf 70926889558125) (lf 8117450174931155845132) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1206980094371930116) (lf 1080987068958376032) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16308920467) (lf 1116992771199598646) (lf 16308920467) (lf 16308920467)) (node (lf 1585337444088922144) (lf 120952655151152) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3457297) (lf 909818389160312868) (lf 3457297) (lf 3457297))) (node (node (lf 14295408773) (lf 92363272028184) (lf 14295408773) (lf 14295408773)) (node (lf 11806208975238511067168) (lf 136353267253326) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449976939) (lf 990907373118521426) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 7748542331546732412970) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 92367298560028) (lf 1318945) (lf 1318945)) (node (lf 16175079631) (lf 945830694914506760) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 990866690986606600) (lf 16577880275) (lf 16577880275)) (node (lf 3178861) (lf 8707773038774536716358) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208351879) (lf 107214061125678) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 9150666016837537234984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357895706) (lf 122609103093796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 891794094777729044) (lf 2105591) (lf 2105591))) (node (node (lf 11745222795) (lf 8264898028930557345808) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 9150593966940080570422) (lf 65424767508531) (lf 65424767508531)) (node (lf 1876131) (lf 1098983324385181746) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 990889780730806308) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 100059450884120) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 136354475212896) (lf 125908377182341) (lf 125908377182341)) (node (lf 68727060930661) (lf 7305541231908302716936) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293511) (lf 990893079265738800) (lf 3293511) (lf 3293511))) (node (node (lf 417827) (lf 131948912050204) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 860280996711710732) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662549) (lf 7453376393276635529224) (lf 16443662549) (lf 16443662549)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 783718698434543656) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045589) (lf 1098983321835044876) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 8117234002149041668108) (lf 16577880247) (lf 16577880247))) (node (node (lf 92368641532038) (lf 548928) (lf 92368641532038) (lf 92368641532038)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057749) (lf 945860936248999974) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034753) (lf 1062930883168043028) (lf 8658034753) (lf 8658034753))) (node (node (lf 1204243) (lf 1080943082922835984) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 14227767360) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 990899682979577924) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 990907372917112868) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 8322023448) (lf 18143888187405) (lf 18143888187405)) (node (lf 581701) (lf 105014501302310) (lf 581701) (lf 581701)) (node (lf 16175194287) (lf 74770012209160) (lf 16175194287) (lf 16175194287)) (node (lf 3408215) (lf 1098999263142838320) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 131954482479128) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 1008898681950650408) (lf 2751782949) (lf 2751782949)) (node (lf 134705007206597) (lf 1004411578487455764) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018041) (lf 891789696731316236) (lf 17249018041) (lf 17249018041))) (node (node (lf 11476885643) (lf 16644595832) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446929) (lf 1080959576402952238) (lf 62126769446929) (lf 62126769446929)) (node (lf 794719) (lf 105015306240048) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 7748542319452104507412) (lf 3326211) (lf 3326211))) (node (node (lf 14161436819) (lf 95660598853656) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751532957909034) (lf 1117010363385823296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15503777959) (lf 1062958376529264710) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 9003074048749571244070) (lf 3326259) (lf 3326259))) (node (node (lf 1319055) (lf 1080987063388209176) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 860285394489851912) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541484) (lf 7305676339897124077576) (lf 140753663541484) (lf 140753663541484)) (node (lf 3440993) (lf 8117513249515194957880) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617319431) (lf 11274616867) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 131952670539816) (lf 101716168335497) (lf 101716168335497)) (node (lf 16711868629) (lf 4228251684) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025499227619420) (lf 8707754992490189996044) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1171471) (lf 79169132363792) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 123157516910646) (lf 12416606357) (lf 12416606357)) (node (lf 1843361) (lf 134153237332016) (lf 1843361) (lf 1843361)) (node (lf 3277077) (lf 909820588183601188) (lf 3277077) (lf 3277077))) (node (node (lf 1677910023) (lf 981877083783626776) (lf 1677910023) (lf 1677910023)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 8117513241818613563434) (lf 3473729) (lf 3473729))) (node (node (lf 6509830173) (lf 1008901980485435420) (lf 6509830173) (lf 6509830173)) (node (lf 16107962574) (lf 990866691188293640) (lf 16107962574) (lf 16107962574)) (node (lf 16309182643) (lf 8117369107938839773192) (lf 16309182643) (lf 16309182643)) (node (lf 3342701) (lf 9003074066341757288518) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (node (lf 1053937981793255562) (lf 7822239238048180518958) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510733373595) (lf 120952655151140) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 1062930883167944724) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 6715398548333900709904) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 116553870213178) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 882806688410271800) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 891813885987192868) (lf 3440927) (lf 3440927))) (node (node (lf 84626873552489231146975240) (lf 1008906378532012056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1026937276495052932) (lf 16644014200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639378441600868458) (lf 8707493781512778776584) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162443) (lf 909834881834975280) (lf 3162443) (lf 3162443))) (node (node (lf 1315073083908046852) (lf 14362001436) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 118211795902611) (lf 860288693293219852) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443547861) (lf 7748542312855034740744) (lf 16443547861) (lf 16443547861)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 107213658325016) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 8855220874082240544808) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443416787) (lf 860278798225293332) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 76969035464716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812045835) (lf 131954482479168) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664260750) (lf 11677958190) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12839492374438441861204) (lf 1062954526560845862) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249018097) (lf 7231952420594004721684) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570207763) (lf 116557896908816) (lf 5570207763) (lf 5570207763)) (node (lf 35737953443865) (lf 16107044928) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547845) (lf 1062957271447494724) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 1098999263142838308) (lf 3359023) (lf 3359023))) (node (node (lf 10478164982626875818004) (lf 15033171992) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 180324605132808) (lf 630578720997998600) (lf 180324605132808) (lf 180324605132808)) (node (lf 16040911023) (lf 891787497707962376) (lf 16040911023) (lf 16040911023)) (node (lf 3539287) (lf 9002902918560800620594) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630683653) (lf 107214061027356) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 927833887450071080) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761367) (lf 945860935041040404) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 1098955282677366796) (lf 8389615675) (lf 8389615675))) (node (node (lf 1155085) (lf 113262784905294) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333628944) (lf 954863182198292534) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1843423) (lf 108864469516336) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 8117513229723985657876) (lf 3293449) (lf 3293449))) (node (node (lf 15944596496389) (lf 229400) (lf 15944596496389) (lf 15944596496389)) (node (lf 532543) (lf 123153624596544) (lf 532543) (lf 532543)) (node (lf 991335) (lf 1004418179181199434) (lf 991335) (lf 991335)) (node (lf 3473719) (lf 7453286339975785627690) (lf 3473719) (lf 3473719))) (node (node (lf 1269903) (lf 136347764326424) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 882780300131205128) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 8707628889501600137224) (lf 7852679219) (lf 7852679219)) (node (lf 3539297) (lf 8707755023276515573828) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617434119) (lf 927848736896958504) (lf 2617434119) (lf 2617434119)) (node (lf 101166412513416) (lf 8855392010868080934952) (lf 101166412513416) (lf 101166412513416)) (node (lf 15034138836) (lf 105015708942372) (lf 15034138836) (lf 15034138836)) (node (lf 1056879) (lf 8117513225325939146764) (lf 1056879) (lf 1056879))) (node (node (lf 5301739535) (lf 79169132396560) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 8855364996966898057270) (lf 16443138197) (lf 16443138197)) (node (lf 876647) (lf 882803389875388466) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 101158828245028) (lf 3408153) (lf 3408153))) (node (node (lf 5838659591) (lf 92367298560024) (lf 5838659591) (lf 5838659591)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 1099008064269221996) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 945853783786012720) (lf 3178821) (lf 3178821))) (node (node (lf 4362346513) (lf 12214255644) (lf 4362346513) (lf 4362346513)) (node (lf 16107962512) (lf 1098953083654234120) (lf 16107962512) (lf 16107962512)) (node (lf 112434676557187077582389332) (lf 7305739390291907379208) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3539313) (lf 9003002010946742485066) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1140924423) (lf 107214597996598) (lf 1140924423) (lf 1140924423)) (node (lf 1941645) (lf 954858784151781422) (lf 1941645) (lf 1941645)) (node (lf 138003407790235) (lf 129749620613156) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023647) (lf 9002758786880050085908) (lf 2023647) (lf 2023647))) (node (node (lf 26939175854089) (lf 7895990169053459496976) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107859607) (lf 14227767354) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990851) (lf 1062954527768805432) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 945863679390810148) (lf 3178789) (lf 3178789))) (node (node (lf 10330428900450345598984) (lf 475160) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6912925767) (lf 8265123246295321624660) (lf 6912925767) (lf 6912925767)) (node (lf 16175177957) (lf 666607514862911496) (lf 16175177957) (lf 16175177957)) (node (lf 3342667) (lf 1098986069003108400) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 16643981340) (lf 1368103) (lf 1368103)) (node (lf 8929188018558074372242) (lf 891817738975625228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 8117513223126915891208) (lf 8121147479) (lf 8121147479)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p30834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc3c5466b901219aa3e3c8070cd51f16405866a8f87200c33544e58f8a13923e0c7c309c91bf63e084e48df71f2427246f98f8e13920d8c6fb03611bde37c81b08de71bf40d846bb8dee06c235cc6f30361019635c80648d6f1aec032400f8d6e003a359c6b3001d1abe357800e8d5b1ab400746a78d4e003a19ac34106690ce61a0833886770d0419d446d897211b2221c4bb0885110625d8440888b12ec22243bd897a0ef21e0c4bd07810e961ae83a487530d741d443a386ba0e8a1f7c35f07dd42f625b84ca899312dc264437986c20de2853c1e3214d0dde1b08376a12307c48484fef86c23fba266c1e10999413634e904ca0b30d9482c47618bae1d82828c36520a140861ac9020a177144c0fe50b980da40da824c341209141561b2905486eb0d841ba40998692026285bc04b200140260269008853b0d2414e42a386920a8a1e6c4c507991206260848086e70d841b9437186c20dc21dcc36507710ece1b283b287630d941d84309868e0c22186c34706190c3e1a3830e87f70d9c1fd422b83e208aa113c1f1044d08b60f8822c88070d9c20143fd86ce0ff2112c1f104490e4e1b1839288a7130c2294307868e0c1a185c34706150b4e0fa82d284ef07cc13b439186c60e421c6c36307190e3e1b1838e876b0d941da43b786ca0eda200c367080112262608488890b130424244838982120a243c4c1090d0e561b18394a11f0d9c847502b868e40aa3bec04d0ef942d60bd90b38f6e1b863f686e0853f08941158531053d1bd637a81b0a1631d043cec7bd0f391cf63f6873ca15f165c2db50ad8ece1f92855c6d90fc942a629a863886f314741bc439580ee14dc1ca40ef81e603bc01550a7896e1a7426550a58d3a12640a0909920ae42821ffc36707fd428e1a480eb013142860ea909f830e067a7e1c4111f85427607381cca10f075c3df819f0de31d743784f0183c6425277fd0871dfe39b42058f00899f12dc2674377808e0dda84dc5930b22140a3f5c7b70fda1faa84cc4b703ae12642654fc99f9242644a7831712954266191831d14493f26192831b064225c24bdcec71f92103c7f243ff8bae0ffa4aec97b12b9425e7bf8e99081e3e4a1ffc13707fd425625b869d0996413c1a950938aaa0284272826d0f921c763a7871c92f725ec18f8315145d25ee5248319159d25764bd895d06262652848c06b0455423e26084c307f5423629a85310d0d0b1e0f782c6a1170abc547508986ce04b41ff5087a10e39cc2038e74a10f10542078f1691370d9c1ff46bf8f621afa417c85f105e0c7c44d5085905a0c7c44c5083808a0252840c0dd05250a861a482a0a0ff0a7483ec59f0b36140a137c1ed014209ba5b4cb6916ea12345b6507b8d1a195a83cc03b20ef14441b647678f621d9a83ac11f007a104480e9015028d1b663d886d8a0e70c942f2504786b20664810904720e31da436dc74f0db541be83784170816380a837cdff0822381a836c4f109e61922835c4e909d619227fbc5371fed41a62c58345055e037414850678d220d42266c4b70d321332832c50f006640c2831c5130aaa07b405081fd04da418638986fea0bf02a4136505d84e209cc1db472f8fe61cba47cc2a9056623e282dd05b0a2e144c7e5505b9e06143c7824761826e100a17bc34305ed1af635e8760a09b0cfc82642d180563fec168830aa0b302c41d9471f900a1c7a82bc7b50dd71fec375422983e208a282ac0b107693fde0f88ff6804b15941da83b1004a191428150538352041a828c0b1076d413e3ac87bb8f7a1eea826c1e306a9412e024900b00554126321818d06710dd60268374a08f106408e8148a08b0c7c18c8ac4a08702dc27b84f104ed410638086bd8fea1af281fc7d10e0540f63ca88050db940ee3288578a073091c0fd503789da139c1c850358ca2105c2f341fd83d200e40fe50338aa615d2818c1e903f940be2aa8574a05b1d8c3e8c7e90fa11ac635887e30bcd40ae30e816b06151dde3bb87f30ebd40a62d283daa04f1ddc3f986fea04b009c0098374a047043c04850218a2a00fc20c836ca03f104408f8148a03b145c0fe501b83ae06c426586f3100a1eca80cc35f0b7a047c1f750178292405638286d78fb21b5a809c7770fe61b02808c199019d1fbe37287bd0fdd40360db81b5054219f418640998b2e0a8204bc0990022025a2bdc365201915de2bd84db0aed403e2a98578a01b15a405d83b4a01704a409381cc8f970d2414f4731898a16841e64005800a0004398476f8f621dba3b5c7f30eed1aa6354876a8efb0d843be47138fe61c4a3c7c6b10f1d1aae35587caa0130d8421983728e63154c1d3470d8e1a1fd439850078d6a1c6a802c5790eee1fcc3e7477d8a3e10ec1bb429b86920a6a35ac6b50ef91c5638687f50e29400e1b083768e171fcc385500186c20dd2399c7330e2f1fa438b4fff8f721b3e3ed86ce9ffb05940b4802a9ff7059c0b1802a9ff3037415581089fef01dc11541af835e06a431f833b0cb23fd63a288050fed0d4e19f8352913f0234047802a90e707c401084f5045907ee0f481fa902b3fcc44f8815055e21ca7f9cff310f60aac40c4ff3855a0adc4094ff180de01cc0e64903855a0adc4814fef80960de27f6cfed1fde00bc0198e0a9fdf3fb46bd80391ac13fb60188037007a358a7f5c1e306a1) (ReplayFast.packedGroup 6 0x126c0d051cd82b617fc22151cb8e121bea8e4d1c904a6093476f51c99b8a091c6cd51c7893645043a690bc8e87133c8df87430f7d47167fd802b05960c2a8e1c41f08a5412e05781f3209547062a18b8ca36f0c748db501b8c7e406a8dfc31d02b2180417c51bd868218fc2c487c2a37705ac22951b983ba05fa8dbc159234d04c609a8131039946d61f98462a367011c04a51b1934a126c49f51af879a0f5a8d6ca5b146a45044e351ab82b2056c56a51a98026006c04a51a78d2a44b60ee912ca34b02148ac518382c2460a8d1c33b20ff1d1c3a9506983be41a434d871f0ea20d52829c1d30da21bbc82947e98b42433c07b82a10fd2085410b839307991bb6079821f0541066e25b815b20fe133a07fc1870682074c07f819b01fa040c35d86e102ed03fe37686e90dc21ae407f8176a343015c10851878b42461a8cfc27b219e0f6a8cec08502fd466e0d3833aa2f745ec0cf519996de126c4ff5197808a02428cac163060d464e3c287b8a32306a419c518f892e0774860d0bd2182195a861c68f2185463607782a0a3170d9c1b28482a313160c898518781ee0a828c2c1ab0211460e30582f6a1b343640cd5135a26a1e0a8c0c18f039945fe03d8108a2fb434c084516f8cde19c48b7517b8dde1d2a8bcc6e10d7545de02b852b20e945d63788656a2e709c43e5517186821d1435c833902a60b04185516d84260a7414d867d22d945be10982a122db071418650cf81ee433a8b5c6c90ed145a6359871aa2b701ec8ad5167a18242f28b2c04706e5455e370875506a942660eb814122ae42628b1c7990f6d06760a0819ca2c30d4c0d0915f8dde1d628aec4d11b9d456e0ff8260a2b305640bf5157a16606028aac6c90fad454e30a8686877f163c1df45d18ba21a1a8a8c6ab0e01453e35a86f8a29b01b4048514b8dfe40c28a4c1870341451e3488352a28b074c8879046a2871a3c85e5141830e18fc19d513f83c61a74267513d8d220d4c89dc65922731f643a9513784260c340e28098a26b1e642225133810a0422898c0d7035243aa897c1e1010a44b626790b302fd44ae0258372a25301ec893c1ff04b91b3637086cca24b061c0d086eb0f6a1322891c35121ae05fa890cffb0619447e07283c0a23b07fc17c511b8afe140a88cc0d301a200aa88bc489090e0fcc259511586fa444e305911182c21112887c63f030e0d0424d868f03ae12dc3d987b50e8a1bac3ec833b0672067c0d086590cae403405085550b7e04742ba87cf0e261cbc37e826d058e18242c687c2a12b0adc84a510d8e5e1bf416386090b0e1f0a885c0df22130e6c1e0510780920352882c4bd01ca1ae2400c58b055a43a43ef85b08de31bc44005103831a190c19d510184ee0a0287fc265050143f60358228a0a7414c0d050fb8a3a0dc287cc15b02fd43de0438108a1eb14dc1c950f38312125431e846ea1e3144c85d90efa07e15e2266c1d709991f763ee85b0a1db05040cf50eb867609943e550e983aa439286fd0df21cf1d643dd84cea1cb1a6c1a950e38da21d62870c0eb0f95437e34e8352899b133482b81a0a1bb03ac86850d58d3a435286dc58906fa0f023efc75b0fbd436637586de8fbb1f7426750d78dca1d6286ac31f0eb90f8e0c4863d07c611b23eec7bb0fb9434e3c086caa1a3165c3e550cf8b421f2a866c58f0525432e13280bf219315ac14050c79b8e374c20c8d7ea18b1e3c3b250c3a17a1964860c7d90f6942fe3ac87bb214d424e38e86faa1031f0c3d9507f8d721eca83bc06700d2073283ac6b30df1419e0d887c4a0bf037c084505d9dc2145477650478d1e40ee24d90bca073103474650358e961a3c24d87bb217940762cb829ca0370cec3a6c74d0f7d4046132833aa01b195c28786589ff307b484942d1868e0b427f5c4b720350a7e0f8829e92bb0d2483f44cb8d2a132a47cc0372021202e28790349013143c81d4807868a4202402cfc912b9200e15a88f88ff70cfc83347f983d241d23fac35920ed1fce01f90468fdb155c82f47e986ca41723f1c1b920191f6e01e901c8f7b145c818402586ca00923d8c50d20710b160f782c483ef07a40fb4355867e0d52148c345052109ae0f6826a84db07b413643ab86ba0eaa3d2c1df1ff10be61a182f8842307ac108420d83d60832107c1eb041d082e0f5820a85270d1414943a786ba0e9a17ac34305e90cde1a08336852b0d1414a41f983d207e2164c1ef05911d7619f8fea86a30cfc1a8434f867e0d3a1b6c35906d90fb61af83ec870f0d6c1c343e986be0fa21f8c35f07e10fae1af83ea88d712e4235446f897211ba1dfc4bd077d1bce3ae86f28eb71d743ad474d8eba1d323a1c75d0e851c963ae87248dcf1d7437341b18f7a06c2377c7bd0ddd1e1e3de87868e9f1ef43d246d18f7a1b42372c7bd0dc9003e3a7800e8e131d3c38446c98e9e1b2239bc74f0e6d1ace3d886b28f5b1ec43d646c78f621b1a3c8c7b10f211ade3ed86b68f0b1f6c3c247758fb61dd2390c7db0e411e663f687988ee71fb43b947d98ff61fe23d1c7fb0f451d1e3fd87468f8720143e146b9900a1ae23d0c8050f411e5640287948f0320143c04745900a1d1239cc8050e711f263ec87e28f571f643d547a98fd21ea23bcc7e90ef11cae3f4872a8d871fa436147298fea1ca237ec7f30df91a9e3f986a68f17)) (q (ReplayFast.packedGroup 6 0x48b69168adaa47300548015231922223ec1568924a40f13c41da4bc980f60ddc807834706920dd485b900106e200440098015005a107421591fb044a08b411784f109e609dc1db82d3240e2f241cd8d311a5648a423489f8a45b0c5418e8b20a4532ffc61981991a61485e27982d2a427047c2de83eca41b12f407281b0a3fb04749065029877603ec8144ce58f221c1a5e4cc391a4a32bc5e48c6b19ca0d6c0f680a100b204748fe91e4a40f2f945ff8bf518062e745f48bef06b607bc08e8059015248160fb91fd8d661c1a8fdc67b038210742158484a01f0d1c1a48c9b8a6e01dc1164c8b807a05d49064c1f8aba414221bc513206240fc8074377886e322c1bb9009183d313e0488bed8036035221bc43719360ddc60f8c4f08262fb2627cc4f23e3010428c8ca186da1da464bc709206110e6026843906e532468af819e9907111c22f4bed85ce32825d7c0a3247d10de1bb8c1f085e134480484371915175e1e1857a886f0ddc60f839d175e0e5c648846500da420c196825a86ef10dc2028377194210642088c8b192e175c275837322ca00545d7920711352bde23890508baf10dc1bb91fd19410dde21b84050bae313c01e8af71906326c20a8c8b0a3e0ddc8f887070db2050c0cc90b717d9320e641843709ce147c645840f192e0e745d783971922324e2238c8980da0e4a641d2310dfe1dac21b840506923224645840f192e172c1cb8c91088e0fec44d846708e2008c00e8c93072613c413b8c83193f02a42ab83a89913484c21b4c8781460332642c51f06e12bde57b8635068e0cbc6428baf190e10dc202839d23f5321e28f839d19153216627822f23ca1c0c3e88635086e10149028c8b190a14342078c970b9617e428d9217193d2bde21b8405191205d45d792051916105464d82dd190e05d45d78af706460c5421b8141080a175c1a392310dfe1cbc91685c5192e27942f9837719160e5c6489201888e2e5e268845e886f175c627803d15ee0d1c91886ff0e0e1c1439786d90f9205240a384372452328491c82e3172e322418a832315ca17cc90052398bae48c437f872f0e0a1f24627803d0e0e1b640a48147086e48a4650922d95ee0b8c16e8c89190e0c54163522995ee075491685e70bca1a44191835119121d5416a873d190e46fc1635201a4722ebc21b8c4f007a480464d92310e0e1d9c2168377245148e6627803d0bae48e49184437989e480464d85050a32145c6458437194148c6627803d2062141428c8c8b23ea47c2900cc4f03d248c465087db246232849168c4f0bae00f438387050db21f240a4880b240148c62eb8c4f007a48c45d791f124731c1c36c814702ea48e28f8cbaf189e47c48f2523985c63222918cc4f007a47fc645851924621c1c8185231989e146401e92238ece0db2900d231193d2bde627850d247200f481887070ece490c65082e324462bdc1b6920095ef48e49218ca105c6488c57b8c9b080a10549028c8aa4872bdc64d8c4f0a1a48e401e90310e0a1f2438386d90bae48b44058417193e48c40a44af7a48a492457b912b19152bde9258ca1249249142458c4f0a1a48e401e90310e0e1b642eb924308322bdc0a3524ba48a313c342867505c63224125827f193e16dc642825b0b5a291a924d2450856322c1ce8baf072e010c648924780da408a922c9eb248a322c5f692390332326c2159218a48b313c2869239007a40c43838767190a091c8108ca105c6096c51e5243989e3214123850d247200f481887070db2175c0a489c50832096c1718ca0a42f485c90d5239983e0b8491c52418e821b940bd523f8e0e1b1c066523d8e0a48ee3e485e0a4730b9c6278c89049619d43408ca10c7218a412d8a48a447313c5d7824d1912097c9114437886e0dc2918c199246148de24e8b22a46b13442554b9785ba321c2e2841f192d2bde05f81d1172e0cf41a3834915ee2a1c563818702b2068413c86e919063214919c2870d7148c613f8beca45b16fc9168c868baf047c08e8c97190e04de1a381370bae0b4a917c55d0b0148b61a385b90b7a0b4c09b8c96a457134423250ff817e43fa914c36d1915485e2aa92171905489e36180c8a44b2d0418e8acca44705d44a752218b7e047483982c70e6a1cbc36c87e1028e0c8c2f25073862e0c5490f431b8b7e047418d82c70e6a1cbc36c87e120e6051a18dc3190636487e0a390ab0bc94876283921b8b5a15d290cc4d10965485e1a4854d0aa609dc05d8c92a42b155413746c38d861c0a909c40506e142c685891d0a42314741bb520f83320522905c7010d561c0c3e8850d0b5a482a906c147202a07da905c5752413137c2a55207888e0e6c64852058a3e0dda901c03d028e40540fd5089888e4222900cc8b23ff147c2188376a3fb101420c91fb86e2322a8fcd0310bca47de3e48704a3eb011c80051f38b7e17928f8c245190947be1a3834923db01ac11251eb868218fc3e151e98e721d4214ec1f303e20a722eac69f0b6d17462ea85d0a3cf18fc32c5173805603bc8b951e5807a07da8f1c51f216d47863e582a104e6085c28143bf81ca0efa8efc66f0cfa16da8eec5ff02b61112820d04103f5430634790c0a1c7438c1aa51db830e18fc19c51d98c360c3a8ebc69d23a547560e987b30f721ae436781950209474e0f084cea3a3182c0b082f8a39f) (ReplayFast.packedGroup 6 0xb041a3831d06462aec5638187087a122c0d086e90e8a0ce48ed85bb0bcd33f63b39020986708c465d4be180ae05d40454bcd869249a25d8c40d19f9024e09b8377046e3f24020809305be49c42dc82d703ee1c143e48bb118660e745e68be122a210342f24bb1980e305c5d88bf698670ddc0ff825b1739307e036926e976310345d1c6290bc92e76087809681273f240498be5173a0e745d14b9d80860e5c9238c3281273f240208377046e07dc38387672042024a2e6c043248d024e1bb81ff068e024c60b85cd073a0b4c5ce8015003a0b6412d8094812701041bb823703ee1c0c3e887070ece04dc1a48093176202bc94c82770a9a307c6a5c40f06d9307e6a9921b198d2ec61a38cb50b9a0e741698bb1002a008c08780d4812701041bb823703ee04dc60f92771aae005400e82d901260e745e6409386ee07fc087825b0125307e1bb852b068e047c207839d183e0b4c00a802301aa0b740878be0983f16e42e6835906ee07ac37f878b0dfa0fbc2aa855708ce357c60f8d4a9f930ddc11b81f917f61bfc38187010e261c2c39586ab1f922ef494f8d1d24da0ddc29582370a964a5c16e8d20a53f010c94c8cab253e32ec1bb852b046e0a1410782bd00a24a8607d8090a53f4a6465583770a5608dc0f585a519760a1410787ed021e018c6858d0507860f6a7e4c6ff0e162fec1bb852b046e015c1078fc91a3a4a6494eccab25370a1465d52998692157c9344fc986ee08dc295807b0e021aac7e4926d0a953f261bb81ff068e4a5c69082d904be3f2467a52978c520b5467a52958aaa2022949c46907514a460fc928fa07e15d2946d22703f54a2e9458035005e2fea945cbbd00762e72944cbef24a6300a943c06b232d4a163639258a5070abc2ba5281855e0adc4b1527b8b96226a93cc651086d49de1a3813705a617346ab5261823a047c62e813718e1497e31085e4a4b702840518cab24a6342a811c04103f6403e91187069a771c1c0fd4bb7883e226a1bbcbb706ee34de2868d2b8a163182656c45308c52f0e021902286ef0ddc5db925b195a403c33a83470d020d2469d86211a5618e428d8d371786341493c839b09e22ef4035822c978734dc807804103f60e5c38086ab178601ec9304bc3a01e0d1c1a4925f1786152c03585a524f608b269bc22f049609348f78bb89a570ddc8078d2b24c20ddc6958bb7201e34dc6825261872e0e745e14d3b86ee2edc92d8cad1a7649dc1ce9260a4c71e143cd5261995a496c020926303f61c04355900f068e0d2492f926100d634ac11684e709e24a042d28580a503152c314839719f149868079260a4c708bc1269262a4ef2edc1bb927703f20ddc8078bb71a0a14a438086ab2502152c314839b19ea34ac5de528186ee403c5db8d05068e0d242d2839b177a01ac93fc22d24fb139c93dc4f10b0149d693a87e6a4f3403c682852903f2160438085a524bb1aac2a54d3b86ee2edc92d8cad201e0d1c1a48d3b1a0a3484294839b0a362ef48f7806b1a5608bc1168cf509e213cc2fc81f90b02101421a841f0e0e1c042d28c2d1a221b64355854b007a047c92e81469a77403c1a3834900820e5c1ce8d3b1786146c8f7806b045e08b40fd84f30e0e1d9c2fc840506d949de117824d23de2ef293ac70903f149ce28d85f909f21602938c34702560b4a937c10f232d49ae15b82af150d499621f8460a4bb0c741918ac4a42f157482a51fd8eca16fc3e485e4a2a32f843148bb89a57095c8f74cada3fa403c6568d0518c234746958d3787362ef2695d00f1a0a14a48f78257045e32ec67a85ad0c5234960fc8ce3a2a2152a656d1fd201e338c2df839718ce0e748078d3724ba4994692855524a632b2671d1fd201e0e5c6338ce31a6e010409b92171a5608bc20681fb0e0e1d9c3fa5217868e0d241128227003a485a8fed1fd24d549b62d68cbaa4d749ac69082dd19b949ae807839719c60b7469d5269815e09da933c12d02a1496605080c8a4af13441ef51fd868e0d2492c925b24be495c6908bbd1a3a47bc12b806b045e32ec67a822d0b5a139c27981f90dfe1c0439786ab0a9618842fc8405083e10d46888c2d0b8a049401e91fd063a0b1a92bd00f24ae0e5c69b5257a01e4974692925324ae15541cb8caca4af49942dc85c524ad349680783971a49495e92b822f24c5495e80792610082497c8078347069201ac11684e703f61c04355925724cd32fe1cb8cbea4cf152c1cb86211a7634ac20f85f8a4cb01041ac925f03de1bec3849263045e07da931d00f23de49861cb8bc2a4bf403c1a383490a4614a4116806b178549762a98041201e40c438187d10aea495e1cb9256a4b7403c630839718cd4966807839b073a341292bc5ad197d4956278822ca4a70d24928c569017609da927c7690e1207da926c79d0f8934c667283ec979300cc0fb4bb786ee403c5e485050a3e14741a4834709ce089c117822d00d613a400d827709d600741698bb700220dcc1cd8c671a7634dc21591fb006634c41db8651086e34925edd1f710152ede5f08bdb17862eac5d88bb70aaa0d6c29481e90b7e1bf437f81f8a497155437e4bd5802240025e4c37717920d1c1a48375216e40041b88011005a011c202841d085608945d18b9d17562f345ea822f03ee047c0cc9016a493155c1d35245856e0abc54252439346))) (q (q (ReplayFast.packedGroup 6 0x27547168d79049a2bdc72185c503f61bfc3c583ed087e0e4c1cd8e5895ef047c716824d19160b547254a7f87a20e424eac50514fe3c84704824d15ee27547d44af7849a047c01685c503f61bfc383878b0db20fb40a4843f0332117c2688fe894ff047c0168a7f1b5242ec37f87070f161b640a481991c0e2bdc6ed8aff979a119c2584af79b520b546f2824b13a901fe05186a700fe032253fc50509ce00b40088a7f023e0d7c452839b1e1a0e441e183bb1e2a028c2a983a70efe1b6c0078081028d29fe08f802d06be07a412681fb19161c1c36386d90dfe051c0a4817314fe1a9c0508aff162e2d6c8a0869120fe0d4253fc00700fa03224eaca4f10e30b54131470f83d21e4c386c7090fb50fee3c9833d8db6051a199c5bd023e07a43ed82f38dfe1c143c587c907da179421f862108c10bc630e91ba858b13a427383c307220a2600d83b484d7028c2a99005074d099e01c80331ad9083610782bd0e561c3a105d0c506d9068611881fa80bf02940d0805f0a3201042028ca08343017c20280a501260ddc66e8bfb185a082c17682f105e633d4106827f1a3a0b1401e809319ba04745fd8279195640c438386d90292051c0e887030e561c143e486ff0e5e15545cc837703d60cf41a485bf0592179c40583310666193c63381a119760a2443886e90462443415d420d8a2e0b12105c377186600f408e837704d6082a02fc0a501260ddc02f8cdd17f630b413c803d023a32ac133820d2536082a161c5170b7e07ec146c2c70e5e1bfa106cc3306ed082e10586ff03f6137426c82c70e1a0832105c70b0e5e082a133c0a504ce2fec0498cdd06ee0bb467a828d05860b161718d2085870ddc13c8cab03d6104420b8d111a2e09fc3ed8d1d19761bfc2aa82310e261c2c3f6826d1a16001c57b8471041e13e41fd852d088e3412146c37717f609ae13c929c84cf2fec135809319ba0ddc5fd826705da33d413c8cab023a07ac1a48a7f150e0b8c1618d2104fe1f6c68e89d515521bfc0ea86510e5e319a135c27919564a6c1bb426784f232ac1bb834706924a6c53b405f814a024c1bb80410a3209ac5fa8be5023a017c5f7826717ee0bb411981fb0dfe1c2c39782c709c216e42e28211180e01440318bff0692111c1c9889b09e2008c13b426784ce10641718c1684cf14640208377201e45440fd405f823a2e4c28c804106b20b1402f8bf705c6317460b405f86ee07ac19e834706920bb41198abf14ee2b1c0fd8331050a0a3413387070d662784573805f03aa451c601c6b90ea10b1608e85190082103c20a8419180e303460b85cb058a0b8c5fb42c586ee0bb411981fb0dfe1c2c397876b058e0b1427184e1041a0844133805100c62ffc223838f07f60eec23384710756300a135c37703fe1a1433a834904f247c41358c27194e106467782e304fe336c6758cb7046616dc638426ba3e209ac61047f1a1de07ea135c377046e14ac64087f1188a09ac6158c3905c6313261cc51900820d641bb81eb0b7e10340fd8c3f0dfe1bf42a6855715ee30e2135c3770a5608dc28c804105da07ec37f870b0e5e084400482c70b7e09aa3f8c3770a5608dc28c8041082631341718c2b05da07ec37f870b0fe20832640c11d082a1064135c377046e146402081fb0dfe1cbc38587130e120d6413549c383aa4582135c3770a5607ac342867504fe16dc4e18c8105c6357c66b8555050a1bec13582c30419320634286750b6e0ddc0ff834919fe32e4638c25b050a16b450f49c386ee07fc1a3831105da096c162820d144a270c5168331050a075434d9160984309e41bb81ff0d0a19d41a38c21083232d4171827f195232cc65185b704b60bb411985ad1459319e16382c905da0cc40d0915f0ff5317628c804106ee07ac80787da979b04945e64c538a3201048184bcd8b8a0fba102d20d0f89080e1bb81eb0692081410186fb0d4e15345cac09b04ed15e62aa85788fe30a14611473780823282145c75b0fe10a261bb833d05120a2c833471d8d2e0d52052c09318c22f3462f8c5d18ce0b841718c19190216fc28a803f06b22fa45ca837704fe09e463e8c5318b215541428c71101602943b4836c814b04741bb833d0db61c7439b805b0292051c13582c7030e07440ac80a498e300fc91187e4814b1ae437481a080b707ac052805b001d319e17082e3183210646404bcd97d231741bb82ed062207fc1a3834904f209046298c5904b60a14509494b88d20fba2ddc1751295082e10684e1058d024e049820b05ba3202105c09317d2082c13c8c528417024c09b8c710b7a34ac5f48c61081a082c9388c19068e0b4c08b801d179a179401f82d518be319c36b8149028e07442dd4c678eca40825e6c40d0b7a0d641bb81eb0fc21f24389878b07da0fbc21f8467179a4144635921b0fd92f361bb81eb0a9a13c427283930a5a319a105c20b04fe31f2167c6a70da5082e1059261059d082e10582cf85b63062105c4f9179a314c16784ff026e31c40fa837703fe0d2416a8c5f18b208e41428cfd0416010c5d5825902ea252267ecbcd18a6155404d826d19fa1c6a105c377179a314c1428239007e10342de802b00a2035467e80fb0e221cb410590730571486e1428c589a6f1c2c1074d2b9a56024e69b8092a2a308c45f84fc98086313a6a9c015004603522ddc5db026e) (ReplayFast.packedGroup 6 0x2e945d08d8f1afa1c4c37e87c920c609bc2f385e50b1a18fc34585fd0f8e1d1c19c4331808e01341988607024a047c6c04607880a145c008802d008e16f42ae856920621c143e485e50bce1a2c38187d103d215341af86ff0dfa1e2c27883ef07da12e421f863d07261ab44048607085636f2303c60703d2028483186a7068a16340af80e3040e0e1435b866a8d5b36fc6f980a1070a1a9a198c011005a013402384050ad215742a685bd175a35ec5d48da71b2a366408f850f03da028439983310e2e09b435687d10def202436ac42b1b491ab608f85bd06be1e3436a87c10d5a0fb480f815f01c6081c1c281970ded1c5e278854d06be1c6c38b87910d661f041f6843f070a1cd2399c2c90e66485239ac3931b3d1706023802d009a364408f8da900b610142e08e0915ee22922e0c04713aa37f46d481e9009a364408f8bdf17c6016c202802d00260d7c2ae83b708ce2fbc389878b07de0fac271827b1b820284137826d0d4e038c0af87350e0e1b640a48197032a06c43a585c097df016c023804d1b22047c01686d3080a2bdc0a449d5808e01346c8805b080a00b44ea8bc98146047c0cc846902921b4c3b5878b07522bfe27183ee8b8317042e2833895ef06644eac42b1c0d1b5e0a486d70d891bde35b86f6914b405c85d47e5882216f408f819908d2407c1f7873f8f161b4a39dc3931b0d016e02d83708e6b1434818456d8aba0ed203fc569076d016e0258047009a00b4009801107c2147c28e836f00b601fc2b6921920dd15b60088013005a01fc2b684110816486473346b5865a11922b6c011002600b403f840b082215b490c8f1e8bc313441eb456d8022004c016807f049a14140fd87070d8e15b22bac5a507bd03862a9807d01c211722b6c411081615b41cd82c524323f522b6d2191fbe3e5c081845d81460322179c4650c461a7c343407f86be01fc6c78d7b1b2235840f485bd0812363485d86ff0e0a1c0c380876b0f921f44355856d05e6169426883d7077601f422e8d8885e71414179456d848e35fa22ec505058a361c29486fd0ada150c2f042f38aee15d42ee920880ff13a4282807f05e6117427486b508123ae426884b31d711ad61da839b08120f0c90c8eb08c471194308845e85e7028c1798e7706661c1c3638e970a7b040c0644333849a2f22179c2f31cf2102490c8e7485e7154c051824d03f61bfc38387030ed61b1c3e8807d01920386814857480ff139c70c8e0b1c360bcc20486ff1c2e01fc1cd8e1080ff0e441c9843f00fe0f0c709407f87761e2c3b585bd0aa648d423383ab00160fc202dc4e90a0a139c016801300220d7c02d80e100fe38647058e1b03d216f417986ff0ed61e2c1998e130aa61bf42948e1107220e4c1dd843f07da002c1d34333876e119c1f4839b087e0e4c70842f3849a07da03fc4e909ce01fc7648e7705e60e6c75942f3849a16f41c88393077610fc0fb83330dfe3aec3c582f3076d14ee12685bd024a34c45e44333814609340fb86ff0ed60e942338469246a3b1203fc4e90a0a139c1af807f1cf216f41cd8e6f07220e4c16283bb087e39c42a9807d114a1dec35a878f0df20fa429f846708d22d6473a8459095101fe199807f08bb3af41da83c307cf0e6c75a407f849a07ec38187d10e0e1b1c37f876b03d20d7c051855300fe14ec1f383a8866709340fd87030fa21bfc0f4835f0b7a0ccc29d839b08b914ee2a986fd0a7a15d222ec5bd049a07ec38386c70dfe1e2c7578393087e0fb400580c902063a42199c5bd049a07ec38287c90e0e1eb437f878b076e119c1f4843f07260e6c19984c709a23ac41c0c651093d0cce92f845c85e7119c1f440e18a0a363c6bd8d911ac216f485d86ff0e0a1e2c3e485e70bca19443148d8d1b060b5457f8d8080b713a428284e7005a004c008811f13aa16f402d83331b4e358c070878b0fc2369c2de880b24323692070c35f07da0fbc21f846707260edc6cf8da10a52028c2a988a5070241d202dc5bd023e13a428284e715ee2fbc17985bd023e13a428284e700b61b643c8901f03320e6c610407d8146154c1d3405b8fca16f42f2862100b61b4c3c58bfe80b71f942de85e50c4618a4310805b0bce192c405811f06be407c0a38197032a05bc5fa878f00fa4864777407d8e6a07bc16382c90a920d0c345871100fa14ac02b820f09ca1abc14180e10aaa09dc7f58ed9035f13445aa407d8e5a1c6c17c873b0e7e1ce43a387210ea20cec1a885550142139413686af0a4a14ec071807d057e0a4a02dc5bd023e0d7c63f8c7b1de2309c16382c918561f942f385e50d1618fc310862317fe1e4c36d901f028e065c0ca819902de19643fe87ff0e7a06c40d7805b0c520be2615c5bd023e1e441f6843f07260e6c7854c278b7a1cd439787910fc217943108bfe98430fb41f7843f08ce0e4c91a8f0897df139c2828bef0b7a047c61087e10fca1e2c36c83ed028e10fc0ba839307360b5477b4c218a0a2fbc2de85e50c4218a45ff87930db6407c0cc82d524563be25ffc5bd023e2fd693283ec97df16f408f82f3849a0bcc0fd4b9985f608aa5c9c52b23412bde57b8253049a387a57bc5bd023e0e6c57b83ed07de10fc233839308be0edc2688e5308d2395257bc7930f161c243f081f70bce179471586510c4248ac71449d5823e1414273802d0022)) (q (ReplayFast.packedGroup 6 0x327623883b6992f01b48414c958c020bda647d0bd23260f02640c089063246e263dc075071d31c6297839098df01c40e64c6784320c32632c11d15fd3176295820e989b41040454c4586ee08d41188bb29887131407681cc987f076c0bd4c3d83aa077c0ed88d298731ea43c64c378b12037c3ac86d10f0e442c0844c338b32140a618c0df0b120f0223bc0b908ee0eda615c4c1230130a60c181bf21d530860ea914893730c5c18a89b897c700f45f14bd58b7e0b1a4a5c11f12952f460cc8aff807a405c0fd433188d22bfc1984bc983d21f6c83087ec97831dbc3834ba98a3e3fba5d3d0b108811ec680a87b0969310442f248a5808e30a23f5d1f703f51ec601e81468e6b17d422f46ad8bca1ab42a5473383da141c92545df883e196a2e1c6510bbd0836142820c837706ec2e181bb0e6a12a605f828085af00e43d841bb85ae12a40dd467f8ed601f2213c52b00ae090c107439583c61a7485f835483770e540dd8426872b0e5416b4607898613145ea838e872b30dc3f28ba717920e7461842d785ae312461e83951862109c61b87e5073a2e9a213c39718610e5626184c1098a1fac6218469072a30dc5ae837d16910e5626184c50ded0b5e16b843317510b5e45284270c0e2f041ac850b00760b5c33f8d3f1a9a101c2de836d0ebe0e5437e81e918dd0e5626184c50a5614a464a83951a5119fe2858733073a19fa399c03b080e0cc43bb836c8cff181c33f42d7914a109c5e0860705ae0e7433fcbd10fca0e5c69742d7884e0b5c6a688a51782138c39942d7914a109c5e0803b0a16101c1b6875f0f1619cc25f84c30cfe2fbc6108cf308c60b5c31c4c2189c6109c4528bc10e67101c01d850b0e660db25e0cd0f1a46181c68a8409014619cc33f8c210c7230cc684839b178230ac64781eb00c60b5c6708c2d00723192619c6071a2a028c26184c5072a0e3c647805100da07ac5e0802f185a0b5c6704c2d86ba2fbc09286ae98570114614c257184f01ac04a48a5914a30763038d50914b109c5d48d5d183a10cc68d8509080a2292610c4bf0986118a60ec03b0866346a1bcc04d06f12ffe64e83951a69109e5d48435189230f42028bff0f163074286803903fa1c1c3b3836d1862109c16e8c4317de30a25ffc6ff183a07f628681fc97eb092c0fb4bef88d22f325f1c5bd0e2e407a5efc10f07b106ee3418673097e13141ec81bb07ad2f4e1d884e923e91abe3c786ae979312fc261842b08bd2ede2028ba9897e130c22f4ba18c72118a57bc4bf098212ba254c4bf098210bc25449d58b7e179a452c36d0b7a1cce3b287c9097e130c39946078842181a3ffc0570d4d1ff62a9846907451fae20e84c109860ff484784eb24711f9626184c50b811f3628e90b68f2314743b0c42b06e11d3e27c8402867b0cf43b4473b96622e141568aa88e6b130426280bb0ad20ee2399d25f08c5195689c86548e37188423145fd898613042fe4717a156179a0e5c21b0a0506ee2db81cb037614748fa870da16e045237bc38f071a1b5600884e720011ade142820e8d5b1f243e6460789861304303465b8b96423a303c12d07f917f61b387608b871304262855d07611706036838e8b1b1a3c32d446f8eaa1b843cc817f070b0e6c222437f8b8618fc164419783e2096a0afc07721e9048e25b84970bba132c3f5862c81c704c45db406580b6170403280e3008e01346bd811f0b7a1014016801302be36841db846707de1e4c36d812282bf011c0268d7b080a00b40af4123a03e066436a40e380ca170402d80e30246065c28b85bd080a011c01680132176229437f87070e0606643b5878b0d8e1f441f78467076e10ac0708df8832f00b407185c10a2e016c202812303d216f4023835f0fb61fe437f87070e0a1e2c36c87c907de0fb480f85e70bca12e40ad8197032a0664345863d0bfe19643fe87ff0f321d3c222846f01461acc02e81b108562f4a137c063041d048e07185c10a2e01942de805b080a011c026802d002640c437f878b07de119c1db8d8908d2048a103cc970f25038e2e0805b080a16f428b802d009a011c08f90310e0a1f242f280e30c52360a071c04d008e047c09282d51b0101962e0805b008e0134016854d00ca038c08f8d7b1b121ef437f876b0662048e2158d8c81c7016c2e080650b7a1014023804d005a00440718d7b1b1207a428b80a3229613c42a6835f0f161bf435383ed087e0e1439d40e38b82016c02380e3040e09bc386826f0a2e011c07182070a9a16f4202835f0f261bec1f68529002213c421f839300ca1014023802d1bde2f24091426f808e01942a685bd1b4209bc3c687790daa0cc6051929284df101402383ef08d21b52103c1e903da369c2af8d9481c701942028047005a038c0f4820681c7143c2a685bd06be09bc07186fc84df00b40328405008e1bfc3ed82079b42057e5e486d481c700b403284f10b7a1014023801106be1e2c1f6843f0726038c35383851bde1f94091c42b1be1038e051837f1bdd01962a685bd080a011c026802d00220d7c2ae856906620b040918d7b1b4e365408f850f03da028438b826f04da038c03286fc81c7011c3e786f680cb0d7c3c586a707de0fb40af80e3040e0e14824874700c9048e19882c1005a013402384050ad215742a685bd06be07a428b86072062047c09186ff0e0a) (ReplayFast.packedGroup 6 0x4bae1568a82a5d30ab44b252b1936e4ac44c848818cfa03b41e48115036a114c440836718654ac6156896885a3319c1685291a5224ac2972c323116d4a4606880d307aa118c948825d04c607c497481f108c60bfc178836725c94ba64398ffd25c94a462c9859525214b9e4c881d113d94ac697183d50cfa118c9738115036a4ac497185930b2a4a44972c46508c619f44408a1125ca114a973c46508c6164c2ca867d038a01c44408a1108a60d9c972c41d0a42426a971c1f305014b862d1853104b9276e4ed82ad141d4b7e2a18b3aa5bb13a42d152db8d222e3a962c74506690a2e300828aa57f13d49624b898d0a19e43418671257d2bc65c58dbd168105865bd8b8902c22bc296ccb27166a058456652d797162cf41568ab0a5ab02b405581cc80e301c41c852d38a92291a95fd08d0459470e2ff92be9423470c2314a0d94222794506815925314b4619186e6a583050424e868f25810e161918384a59f0c8c8e652cd9fea479a965c48f03123faa926d1eb0f652bae24a8b1a95bf01a40b64ac18d162b7c5608aeb097a0d0492652ab897a47aa440d2ab08a5209618e832315991e0e412831d110111061be815b223e1e0c37087730f3205e41cf840f088139be2978e6ea3270df42679193223d4b2600f83908c5b07c412c428b83aa1fec145862ca49b47a42ff863f24994b1e27984f90b450e160ad85ff03b61a5c3fd90610eaa1e641c250b183a242c41a851cd8282076c24e87fb21631d543ac86e10dde42c2677c759030e33ba81ed03d2399059e185830902ce08a2855d0ab0d754b1627d85a29a1f18fc68752c383e207d418452c183a242f43db87b50dc21bac858d0b102f54afe8f5863f0fee195a95ec39105e14aee2688ea298671674619462d8d16177431650b38932050426490b302f14ae6342868320160542959c32704264aca95bc04902a14ad6109832b04c14ace1668308a5630d9c1b18452a55b19c433e832d25590dfe1bf85e6a55f0b3418552ad8bda18e2955c3f508c94aa60f981f11a992a1e5438a90a54f18fc952c5dd0cad4a8e07c81cca26b06f42294c8182b2320285ac1dd02b242d2378c0e502c3058489a419f8de2067a543ca8f0bba2a1a94fc15b20c14a760ff825a866f18fc19b5167a2ce479a94dc3231abd44d61be860b226949b6231926d08c94a66347912ca52f05648375293823e2bfa948ce6f1a56097293bc41d08a549c633e8e6f045a01cc229526d87e60bc2934c06b0121048e0ee81230bba19846874dfd865a37f2932c63f22e149862ca83d8a4bf0c44131524b8d2a133a923c023003a03e285ad0b5099148e60b5830ea46b122420d84b28b1b459c2c65087a10e42f2911c15902b628a290dc21304b5485616982e8a26b44d41e0520d86460c54578479b82b647a43c2d03d02fd1b9e24d875c834b05641be860b088a1e6c3cf87850dce436c0d2817ea417084c904c32704b547a60ad91e8992b056464a51f79682264c59d91e18d2a47828f4c37d0bfe11128f0c1dd0e85473e34c84cea1b3074486c817aa3770df45d34efd873a0e6c77e416982d208b28dac04106d94696805816ca34317dc290518fa2f205ea8c0c69120c145ce34e912ca2c304cc0e651518d3244b28a5c64b0f85451e8da84649bdf36dc3f68dee8a5b14b41c351399c122f246c751238d2a1fbe0bf87ef0c5938be0b5830c9acf359c1cd8e2ea21b01040fd4d379a6e1bfa885c01d0121395e6bb839b1cad3ffe34a81e1099e3ffc082426f8a5a09ba87ac1d50ff5403e8078114a1d700e40d19258a17f00e400081a38d8607ea0c0d027075105f60c081a302f942c60d3819ea1571cf464a5095883247c2847c39101e60a6a83cd04700ee16846385075887e118a839c46508c6106c229506f8d2e4182834c3251325418e4da837d135141860ed9122a09f10ac1b95049808e0242823c0770451364e11e8d929d5f01cc7574e598d2e076c72c504193261d744db502d82b605645755029a326133a6facdf5072e37b280bc075089e0e4a807c1e507ad401616e85209fdf01ac034830e9fab1a547dfc1dd099d3c560ac912c9ddf40b43fa47158e2a083a758c5a107b53abe17f822a9ce310ac8954e6f879201dc1c84d3f802634fa72cd1bf23d20d42708c41d05e137f6338867d0be618e26f2c0311b39357e0ed8d5e9b830df42224dbd83c6357a6c1c1c5022935f61cd839d1f7d1d76853904f0eb9357e34e90e70eb9033e0988402819710b42324001819e00040654d4d81d60a6a6a5c2990b4534fe00d80909a6306cc0df81149a5f0f1482a4d2b80da0e42694c5bf023a0b22066c14900160332691c11d17a930b60f78c2c8bbf144c94840e38bbe038a690c29d22e5345e83e91e0833707740cd42d189fe0b425d1c50917452e9e0b08ba68b87143c2e14be1807e352a11fc23f17c1048e34581229a2b091c9054c8b84aa322a688c1d7239d343e347918e9a1307648d248018d36200267fc03903f533f601e81fa9297102c4a54cf380760db2677c345241933ae15b90688927078484a43e389260f8a265c4b70995319e0b38c669727090c5c942678082099a670c4212111336e0ea9146996b075c8234cb386b241e23f6c1ed0fd91f6e0f487da8ebb1a743ae47378a32105439b4be388222f8a653c25123913286050855504d9)))) (q (q (q (ReplayFast.packedGroup 6 0x24ae0b08a8291fb24ac15688fc950727b47e492ec925b0784925491b80f6098a481c9031235194e3ec8652922b24b415b891494e70d2c0154a0d84b6010c9344931964224be1558a9c925b24b4566490b96860abc548452d80c614b2483c043012123de48388f7121524b61578a728d271a5c3498916922b0aac53d48f7855a23da482ca9b05562c7a481c905055a24c247fc915120623fa48cc2ad1221245648a82af05562cd248aca89056e2aaa481c915055a24b246dc8db12062d041558ab49207240c84548db923224ba46ac8db2502235c15688d491b7264c46d82ab12d52466481891893db00445f641ada5da0a0400d8ac082c306b41ea816091430c74562464d8146489a0b0c161022606b432688a11b06406a326c64d062205840469198927324f418b893892df25f418b896e93531e0c18b88229143043c2d982808c9b19344cf8161035a19344d1810f0b6626d434a84cf0f661d1414082651b7a222e4be893d2282265a326c1ad0b6605840468b89111605840d6864d00f6165408788a10226160c140901b02a6469c4f689378d162cfa450c10f00f6044c140901b02a641ba326c161011a2e240d6864d11170c4412d488191420c54445464d8226043c2ca807b0502283480d815303a205fc36e86e10c9a1d546de87fb171d06b60d689a1035a150c44047c389de1602145c28b040b15642c041ad840a15640d683d105161602326cacf151e2bf45948343030e44120d6ca8313520584102808d00f6193412d8b8920c615ac0d6832313de2d0c59d8aad14222bea0d6c67d249a2cec5c689370ff641bc3a88b0f0356069c0d692648c9b2a0c0b089a900f6160c188832720c62ac40ac8af902b218041a184b703ba46e489186dd0dc21f0c3db90bd0c9a41bc5a14a8393522dca508c49b22cd26a62a189a893b7146c2c049a982c2023410292d713b626d403d89a9142246ec16092d7239e1ecc3a28b21055a2ae48ed8a8294230c441938c4322a2056456749a98d3215640a991cf225a1edc18886e104b605e482083030276160428d82e886971a14341812f22c108168fb834b07a208141888ba6840b28448fb834b07a207940b0807b0b060a045d383272036054c5bd8205132625144b58983135224dc6778a78840b41bc5468afb13de2d0c5938acd068a07440c3868b04092dee44089db17222c445bd8b41156a07440c387fb068212f40728c02a0371a143418ac112f242725d3c2810ac6406a508c34b03ca47dc0b0807b0d0a1a0c14082650ac62b044bc80e7039a054c1e8901b062228442a189db03a205fc36e86e10e8a1d545538b4522822bf2553c69b06a125e605b8ac0869747dc0b082811582039c05b8aa7238e2e9c4bc86850d06160c08981cd02d60d2c8318b3b151a2ab457d8b43166a12dc26783450c7e17fc8404ba782c247dc8e38aa705022b0405b80e7244a2e9a926cb75163e1b9c4fe5225a0c601ec3428683022607340a9912d15f341bc59d49eda34e41bc4f68a8b167e2be45658b2503a20d140c382058c7e180425e8204a38f150c5534d8382d6118a553d1f7050209940b0807b25ae276c4da8d83154e2d045888b91069a471a80dc5a30a62096a553c16125ae01ec8fb828104ca360c18889b513b62b0405b80e7004e4b8c0b092d70d32220403d86850d06044c1eb84cf039a1edc0a986e1216605e4553813b04b6410418182e90bee17bc6194d83a5ae26d44ed88811b061a646219151168a2bf40d3901b099d47de0878160a37719f418591999712096a578c1f50266227a53cc69706a11d0e8cc8b7682c305842ac85b30e860f44970474382c216cc131825d03fe0c441938a790e86150c8dd4a79a5ae4b7c53c8af08e8726d46c18ab120c647dc3a189450dce26f217ac15905e948361568a9ca3774b5c6de8b2095632b3457989e30dce2bb253cc2ad1b7a25a45588e5914f1360e6c18b40a0c71a5434b8b3a81d303a403c4979a0c622044bc83171325418e9069224a08301cc5c44d83a5ae276c3738b9098870ab43738ab8936b078c4da4af195e22e9c63381dd1885319e59d8e5915d9310e6de86950e862b325d3d2b1236241024dac1d703ba24f21a5c34b13692cde63391c4936b0d3419192b1136a26f44c184b7099e17fc9264ac18ac609da556cb3b03ba264a550c52f071925b60da8d82910325b44dd428b89ce4b720b0c88103ca4a4434286830b060f4495f8c4307c24b8412e826309fa158c0ff8311050202fc0858131223201cc10c81cd03060a2c22a81610a862b6c56082ad155a46ec5504ac1966e46ec5944161974e418c560816116f6039455a4ac19cb22b045795063964e2a3407292d8974f26d48318ba712f10a2e145854313b625b4553814121b2056456d4aa7965e0ab4553428b96e60a2c93889ef1cb2278a938cad902b2396486c814116590a2e4c989ad137a25e4145894498874a4444083d109a24b8412e826309e213a42b18327050249c485b82e305c210f423049db93b627c24b6c995055a25b2508d2e9131124de0ea81db128a0ab449b4881a5de28442ce888101a21194231868502224bc422583f707e6064c62152f185e249c412e52ef9422118c1c592ed84ba098c1938b8894234a441eb488188ca118c948867d25c60a042b192e101da0f244408115036a2844229841d0a41) (ReplayFast.packedGroup 6 0xa8288dc57d223501fe05d807ea60b0f4c0758099260701dc9824ff18c2218e27a2cff1045936d67a2839b1b693bf677e9302a60b14dc1c853039b3a0e5c6cf53019ac601946d151f98a2e47e28bdc18722f6450297fc0f30455173e2e985cf0d0d185630a86870ba6114a97ec51d20013fd621190fa8b931a2c31f91411fea195a2e3c5c90b8e1a1a97dc257012d43de15881df21ed433607290cca5f3183c3068502a5ef0d540d587550dc2287a97ac1df062a455c68452bf8d9e1d5c1a9519d865a098a871c1df21c5404e22e901300f9438e8718108a25f1a748974a1f83b24672489c3af079923c62288075072523964728a1f11e20aac52348fd922623f2765d2bf049609047654a17871a2a84474c5330d0d239647482b7055a2392474ca17055e23a2979c15f0542168455052f1853a00ac077806b05414bbe0ef8352986f077c34d8c3706a5041e8718106828700f40fd901502854b2627b92c880e313cc03851c7a38e3dec7cb84191d294bb620a8f78a57f4afc76f4491892217744bd52e99ef60e746e752e7997e32ea970cf7b1f1e103c74a52df809a0dca593c56507611c8e33c866d0b6d052e0f18b26828b1e1c39140038296000c0a2423583d208d402b9204a5bb091496b521d8aa648724e0c9c1139a0ab44e252d98a3a1602873c29921cd2abe34c868f168528765578a1c9a973e141cb8f7a944328841568a48847f00c411f45638ac6352a677c56b19dd24de34a893691bf076446f52af8c2e4aba959c6172565325618e8c94a23f163c88f52d78a2633fa717c61d1c5d411e29b90469a5f158469752cd9ece0e5c7b450798a6241e2962d01b149d0f261e48c70a57f08dc79252b9863e0c844d752b185660ab450c51bba3764ae49588b20a5730c841928988a5630c7c4d15291802a007404a5281808e413a93bc0b70266064a938c017003e0252935c06d18e149a61cb8ee2a24b011495c50d78a3a47d21a7c17f21ae0d3a873c06b2249425e0de84848ec71ea43b14b29a1ce2ca484b51c7a38e3a642098e8ca38f105c20a8f7e954b2c5c15282b31549424e0ea85b0a0c703ac08a4daf9b5e09348e34dab8a62089a564c15b15912abe83182a505662aba6c9c55721261fb2516cd931b55287650e8a449293256c4a782ad1291284e5128a13055a28b22d8c5b116f5352e2988d4aa4cb254451e8315144d42c60a090b0a33337441268eea9b6346646d382371b61466612691988b4714bc1e485a2a49b16c48724d6b9ad60e74722524b9ece0e746e24d6f811205fa3f9c3971add1f7e3f98da48b631f7c2d85249815249226d7cdaf046e36923f9cda91b3a358c6bd87f31b31489670f8e6b03323ba28fbc41323e1359611b8d649c3b090c70e51c784863b426c9c253048e364a50dca1b14820ab452f51bb92a229641918a3ca333090c76947198f921c628b3cdcb179235fa894c5171f3136b61258daca24b14c41144dad846e36b2891c42124cd417682e85170a323dfa882c5bd0b7e37526d5d1051b56365a882c24d04863b2a876c24b1b2d439e84b841108323de26d5c24d046e36aa86fc7c9213b16f42f3508b8aae472a840c2a912c5418e59d82a91515287653482ad1439413652b82a515354106229845ea07740ec6e483971b8d40ee1cd839d1ee940e619782d52471406e2a4854716e530b60548c2c94e707d453946c38d8607da755c03d1b09360e28981fa99df144482d49b99ece3da41cc8dc49287250c4dc4c438646267a601c1d722492ade0c389c293cb119493b8462927324e44f249b9936a4b9a1fec13107f924e61918938907326e455b832312ed1e0e3c1883897db3afc2068eaa97c71ecc0c392c4974f145c0cc8be2971f14348754b7b8d360d5259fc317064625ca4d4c6291c7d1e0e4d483230f052cd608e82c28b631a6c2d84b29a0723a4a593d0e7209904ae09581508fbb1a643ee419d83a2067257cc1e315df1a7486f4aeba4ce17620e5c327258605ac71792af03952b3613880d10501250e4da81db03aa250a1fbc46507ee118a561c63f030e067a32cc63d03121254236419f833e19624f2c9e5062a251a55cccb50e9a450255bc9b915dd22064c28315158520e64408838926324c44934a838ac20f141d849798d0a1a0c2b1827712f202cc0e6490b95060adc4854a8993120aac4b24a8181220972495c4a7090d06b654b84551529058659182ab153d03fe07f892b02c216442d981ad050234fc13b4919885e1192349c4eb040903fe0b088d50d262a240b088db1256491454180ff163d238e24e90ec902b1a2c81d40ff864e076440a867d06460aac4ec8a81259e2a943fd87510e8a476c55b82c1027640ac18588ff02a612ec07f469382c22354544890302c2237c46d8693064e246448b88e31202243c19187fb20fe061c31f83410b0619f48ed914105820a1c815830b11fe054c25d85ff20cd24660b08918956f19f419392c323b64504160826506120ba4140821b0bee17bc2ac850295132a249228904956b4b348a04a8982c2235446d88f7122a245c0b0854311b524560ac831d151123de48a88f6926f1a5c49b4ab180860352556caeb16452aae1558a98951f098c17f825c9233246447d4a899cb244a48374913a4d6244c59648df83b6074446f4a8392160aac55b491385562a9247ec8fd1225)) (q (ReplayFast.packedGroup 6 0x40a48378e2f02b228aa834c967208e094481485c107a2118a814c32f0c3a40e2685ca4d143240a488f4a21944229ba647ca7519022592554c49b03ae430a4b3c9670de92a8e2b3827684a309446854a7780da46ca4b3c3d307aa170422b904700f60dec4b38a3d14322934527895114b62954072858f03b61a4424b8c8e92cf0dec4b38a85162e26245918b1d162a077424b868f01ca163c6474967854a259c54f8a9912ca125c18f875c92cf0a944b38aa915460c7c94c8d0b02b20ca453b504d88f210f2812c59524d515662ac855b0d0d3fe60ac831d23713c0e51e82ab1431357696a92a2970b169415a82b711d52e0683e85030abe1f2a503ca07165a2e043738b849aa315642af90e09a8b17cc2904d3585660ac449242b592220ad451e47858c16056c3c291109a3b1f442bb4d1b8a1a142c2838f0298f3461c2bd4905920a2492546c2850aaa3174003826c920313e463c480390062a3448042b5856a2c7a688c2b1054a23ea546c2a7054a245a480c90105622a32164c5bf059133d61b181f10a6e33d47fb4d0b848e08f47664d058b2e03fa67ad2af0a0533a60ad878523b9337607582a080b7016c1b94cd18a864b4a65dc61d247131e6139895c87fb04c4238841b07fa30c422584f918f132ae0e68113012d31e623b81cc98c3159423a83b698930f0c9814b2788ea2c9a162c2c5078640040088013240e0e42618c4710801307610982a098230c5415685b097ff004c021910097f70c548ac4bdf8efa0eca5ecc41319e5082639781eb0b7e047437e86a704122f52261c4c322a52f4e2e882d28c1313ac2c046058e8a126c31f8187228247ac8f3900d1a2218143048ff8977b16f408f921e8de70d0c0ac86f297570ddc5d5823b18b1270e3488189092a270a320c1df056e037c8be8c3088db43a40c391a28673198419c446b88da11ac32083a6905b226444a802a905320b4414802a976f40ac2304b9b82fa076c8ab42c7824a0b1a585c50d03f129ee09282c2937715741db47c3a34a073237ac6f5147a2a141548b1e8deb4ac482646f189fa4b8a341c32120d119ce4dd831f168113f627e87c28cb7139c1c94607a08e38ba2fec3490d46165c34344d9868e058c8b084b58c260c2a165c2cb060d12a684d85b6876712a40498cdd197613641d984b51a3a0ddc3428675068e0d242db85ad14f60bb467a82e100bd12a626c84b5095113666308cbb04f22fec26c834924a2342c25a8d1d0aa616b426244d999760ddc1188c60898b144c94792d6896b32ec1bb827b19560ecc25a8bbd00ae08ec13f8bfb2516136c63044b584fe2fec92d8cbb04f60ecc6558c6105ae1bfc389826d0a9a1fb46858377007212d40318d050e061cac11e84d9058a131226ccd3f07860ed2262c0fb057a169491744b599560ddc1d9823109b10ece1bb828519550e0e2c786f0837727d45ad849b16a9017602e8c7880c307b405086a680bb12fc26283d700ba018468d804b0ce50186030839d17b1018602e84bf098a2f7a02ed34b07662f6426084c50c0e346c02e8bd31a8901761d98bd90c0e346c02e851723fe357202ecc1107662f643038d1b0fca34d40dd8bb723fe35749a4803903f61c143e487070db21bfc3c580a306b607a45cd84bf096a131434186b3240605242f391f900c6018402e81d1032a1ae437a81b10f661d1c3a08815237e0b0c67491db0bfa35441f683831615181e60880390a3207ec383876719e610143038d5d0cb6354420781ba8c0f10642068c1d18910ece3038d45269a130426283b1076613a481246078c0e357428b8c1117fe09146684bff81460d745ff803903d207ec37f86a70d0606ea303c607073634d2303c607269b0e7468d46078a3e181a5ffc4c3098a015c02c8bfe8fd7145c3f5909c8d07047c08e8682a697091c66853498b7e16f4341cce90bfa3542339c6830ce64bf42db458d8d1e16329a3c11f08224d162de83ee9d374d1474e840d1d354d1620c840f1f454d0e28e922e8e2b012c06a44db814213669a184db09b21c54136534383f634dc37f84df0e2609b269bcd3703f54d0682380f726054cfe24d81d721811e8e04281788f2f28f43488a5a8be31e8c3cb45eb8be217ac281533583224cd298bc043262d4cf616e902aa67711542fc533993fa150c4ff5337880a11928bac49d22ea238a99ac18f005544ee89d8350a667457c1a85331837e12225aec4b909762d72322c6450c8e140a906d20d16e54cbe2238c34a65b02e41db532b897212dc5b35329888e2d92993c04b01620352992c33318ed067e0a0819e99cb339498d531d98124c746008b9f09e6324a1d5c4bd097202a42ab83aaa6170e8c9858380a64710745e75321803a0542670cce11aa94c7e38490baa62712f425c9312a63b30245f38ce118010e0625c84b707014c6e25c84bb0b7a0fa239fc73f203d30e625c84bb0b7a102498d8c3907d14c6e25c84b70ca2102424f531988221c3c9875317816200aa862c4b9097610342de87f5218a0fa21d1c4bd0972154c1d15315849633f2989c0a307494c460cc84a0a61f12e425d811f07d54c361d2930b8ed61e9a1bcc43306f10b1e2e282c68753154c1d441a18a320682984c7090665458e8e791630889124e24d84929b2707b46c950ab8236046408e90aaa60f0d1c30986868bf717ec33e82f903fe) (ReplayFast.packedGroup 6 0x20dc40c865d1066233c41fc82d069a36f2419c36306ce0bc4464834d031600a41b0801908b60f4446288bd0df20df44198faa8cbb23240ad81db069a01ec0bf86dd0f2a20fc46783d1117a370432e9060907f0d348b94819905e008400c8819012220bc41b836306ce0bc4464815b105a0d3441f912f119d20fe41b834d031600a41b0801908b6231437c80851bba20ce207840702a24aea417c0210032098c048818b06c60d9c178861306ca17d41ea845e8fff0e5c6ef46f9869a0d841b183671f663eb41cc8de089ff16f40208832869b46941a6908489f7155437c434d86220d3413143658d3e18e21a6c34d0622062c41683150042006404a825b09fe13ec1b2920b11121a7c379d0dd04f642ba1b2c1db0316008427a836306ce08b4178861311a20d9431c86710d3e1ffc46488bd10f61bcc46744fb89fe00640108095069a20b418a84fb24160f5444444fb83160d3435083110032008404a825b004e13ec27a8277045a184c31c882f07aa0d3227fc3110032008404a834d105a0c5427f883f2416220a41fc18b0d42169400c8021012a096c01384fb09ea09dc11686130c7220be08789db0501204e0c3917489ff169400c8021012a0d3441681db062a009c27d84ff110e22ec905827710f2043c864924c89ff20b40ed84ff24162bbc156886f10fa1a6c57782ad0b5a284441f44ff862a1a6c0ed887f09fe223442085ad14210d960c5836306ce176c2fa845f087e0bc41b28887111a343c44246419fe2117a27fc31503b62bbc44344ed8b1613b21a6c82d069a210c010801901220d841b1881320750d364218021003202440c584ff09f60d8c4268899067e0c540ed831f105e213c429926b102212f406f837d02b602145e3864110ce1a7c2cb93071b920d3441e864910da061c0d8819b0e96219461484d12315210e01080190122497a419c40d23f1205e048826289db07fc14944918c260c320c5c18b111d0d961b1836711220bc443f418b908a13fc276818b0bf222dc014836100320d9c1b284b1117222b4454815109210d961b2863f11710d96419836506ce205c33b84d10901205e1a088b703160d8c1b28367192a462c244848b0cf2205c3ff88b91152228c34585dd097a172432b82650fb2438443b858f11561f1c1788842902f061c0c588b7005200840138019117222a440b868b0bba074c8ba8828915722dc0c588b9115222ac34585dd0976470a64ac36306ce06f4229818b08c123360ac831d22f23422425c697064642c2421c601110520ce0c58464903737a41cb8df0901b34142db47ff86c60d9490f47e18fc242723c1c3971d191c4613282c1066d1bce2c7919286af0c84373420f83fe43320c5c8b90316083c457428f864643d2107c455005200840138019116e20a445583851059062e8d288b9031620b497286e6831700a40108027003220a445b818b0dc21edc7ea418b9172206c1b1836703160bc4419418b8f060774347836106ce083c21e848b217a1edc0c58ff91105083e09d820e83171cf40ee818b041f05ec0ac88408317077434784b7080a0d841b3813b006210f424590bd0f661efc107811b02921b4c1ab8843101a21040c587ff237d083e0188405108643a442091eb192a1bcc8df828f0a4a04740298243041e052436c87109067131c231481b9172176c2168899109621141b283670dce126c40d83230c7618f4240883290970d941b3884b0936206c31d863d09022332935c36306ce2184178884ea1d30d8c1b385ff0c0243a2329c6530f69206e99f90c103ba206a92dc2b30729234634e869111a121e643c82ad119d48e61eb83df243f03b41e651cb86fa447a45dc5890b1622ec42688789923324497751a58052008401380191051070e0e1868697df010428c820b17dd443628c910ca347184c184517d8eee01f286fd0df0fa5458625d84b907e145660f485130aa6472c81850238a32408a26dc03909b5455e0198513251e07ea42fc86106fa217a842d08510b93b2e1288ecaa2a7117c3118452905b00a40108027003220b2888c0bf229138761268e1c918f0d8c1b3815902b6221c17888c6a1d321041788848a0ff399c70381031f2d21362d0836306ca03dc1e64813909a0ac41528812909b2044155884c91830d8c1b3815902b62302398c0f70e61230644282f1118141a627384f30951059e30983092152059a510ca2114a930a631f8c28a0534d043e5500592460ac458e4cf5893a27ea4b3c3250642265a3f2c7e512ce025c1e9930292cf259c3f290a3012d32ae8a0907f21e91f964b383490fca01b41b18097012a46a4948927101d6011c9798c71260614dc83c8ff7219e0f44532816b19ea0ca413d82e30d4a14843438645032632aa67ac967012e03ac979806d18e23fdc0b59303219e0254023902b04e633d413d9004970b2e1452b4c71a30e31c41504f038d0e11e46684d118a362e02685c3290969259e4b3809699d30f0c2b642a79a222a14153891099a3173c2004a139e0623aa4b3ca1320d2259c51e81e30d3a0dec685496787a6259a510c9c70dce296a4b3ca1312ce41a4510894925363342532c5330c3a3222509c967208e01ec1bd906914ca17048148e2f100a33a41ea89491442284c94b8543148d33a64028a6b148a256494b8a2a94cb0f445358a4512b20c8c0ed8ce914ca))) (q (q (ReplayFast.packedGroup 6 0x194486f8872964b047c0cc803706621b4c0a447c181462e12272c50f0aa60d7423485bd0f8213943bc878f16491e7e18a832315b5058e0b181388c8f445418b879f0eb629e21d6c3ad0c8e4cc41e64d0f8a3246d2039c07300de0732682c0370332407a668d0792052411a5f6cbed19a23b0c2098ea899a3101c2048eac97db2fb47634ca7816e073264ac63f267d2266193889880eb144c0fc405d80ba01d2462c05d11890d9e02e83668df3017437c4c6f80ba35722acc05d0ab1319e02e8f0298bb017466847c380ba1f0a5e9c05d17a50ff602e83fc89b3017426c461580ba1852622c05d25a9173e02e85ce8b8f01742e34a1780ba285a61bc05d1e8930ce02e930685e7017417945d180ba1742442c05d110904c602e81309853017483b4c1d80ba42325f7c05d20151a1e02e8686839b01740e64bd98622095465390ec978f1a2c9524bbd83aa4ccc85040cf80ba173c0674bab80ba01d41c84b9b823606540a4460389c60e9a221d16b20410f961f2860308852e5681f903283fb489c0fe4b85a1762bde01c9226897f0cac231405d897e2bdc02e43318ed61e2c19842c785da0b1a5c0c24522ad1d3e3a783b8966f13c487e4b33807247e2592c3a900164d124eac51713a92bc601987ea95df142c01f836c867b408401f833c955f0c5456b44c19636123459144bf897e1304545c9f916e22d9c24a89fa93f32a2c500848d13f12a2e247849b16d52a06307860d0cfa228c2ea4a7386e60dc400890368523037c2c782ab0521284623a904c93930b8c99e49b98be617b4281486f84b6025a42cc1751779007e437801f10b125760ac834e920318d412d407580ea31ba474c0f50055193608180330c9a4b72472c517049649d45d148e3823e0fba468c6450325233e24e8b7091972c945458acb07062cca464c67d0ce218e2463c1e92409231629788e891831c2c62e86a705062e5200cc019170122fe00c8d10917b006483448bb8032463245cc019120117ae00c85ea916f006498b464580321912254c019095122be00c9334915b006497848ab80324be2454c0192241228e00c911a913f006453941cb8032072a44cc019166d224600c8af0911f0064619488d80323482444c0191a2d221e00c91c4910b00648254883803241f243fc019223121f600c909a90f700644ae487980323fea43bc0191ff921d600c889e8057006401545038032140a17bc7550ea21cf43a282f690e719442bb480985320a02362c8f90ca21b1436487c90fae179c271880890df07c4516822f24e121b601e88678b7e47e2146c11d0b7e0a32432c1f503e20ca48d1434f83b60d3a0e1c1c1038520f60eb883c90c30adc61b485f8d224bba42ec40717dd068602081a090a7037c87b4501849a36b2168c50105a120ce1fa8832909f31145d5484d8b2e3072424c13305a5211e28a8bd8908b143498a4843886232122fec4bf0bf90b2e0b182ca90831a7455740ef80320a0c40c80ee904b209463344418b1e110241fc1d7210d20f63478a10906f0744859483583a2238a168c61705a120ce27992bc905f1a44953482d864641ba071c5cb01c520560e8881490530c746844823862a396200fc01f03e2005c5404235806608d2410c68f099d207e70e8d651ac5206643a8339a55207c48c381f3203a0f6a17bc33905ed205e34b90e29023074481a91da8f2b0df43c087950782199c6e04803888e057a37cc62f0c661a1a27ac0b1220d0d9e2d985b50b8d0d8e20a840f1f6d0d863078538869b43ec2db42b5a20a376c2e28e028317200c472402994ba272452086e714c5009e0b5861d20e5008615a8d351709006600c8027004200a4414883f115e0d340c5845b11510d36014818b08b600640a886f907a2116441684f510220acc1a6836106c60d9c40b8849108e20f41be832d1d423ecc2078faa902f20b41a691cd02821be41e8818b08b220b427a881105660d341b188bf119621b41be832d1d4120460148021004e006441484f5069a20b40ed8b7b0eaa1b840c5881108b6116434d8817173605fc0ad88c10282212240bc34d06c20d8c03d80891372062c196885c902313d4416883f069a062c1b08363106a076c4638b7b0eaa1b840bf808907360e74432832d1f551be641684f50316008400c86f9056e0acc408832d102d1be6010801901220d841b1903a8cbb0e6c7d544f589ea062c19688190cba096c43986f9101f1a7c85746f989ea062c32e8819065a096c43982630df21e1613d90dc8df3008400c80908cbb20b432e86f9119e0f744268ff310411be632e8785031613d4196839d069a008400c84d108b602446f188c5080e1be232ec81911120d340c584f5065a1e141ce8263105a20dc0ac91730cba11644674785869a0d8c1b0818b09ea0cb47d58529045e188477a850d1a4913d60108019012a20643c2802109ea08ac5164785901e2064433884f105e20441a6818b103e05640ec882310ca11641e7886110be1e12411c34d104520be1ea881f02b20d344328823a53221b2410c34d0295203e4078021103213d4115836106c620bc851883310ba02244108201104520ce1ce839b1e5920be41b808910cd20660c583291031203e417880f103d20be04480851021052e34e814a901f021c4074819903200640108095069a472442e4819905a0d8c1b382f1105e) (ReplayFast.packedGroup 6 0x451c21e4acf9b7a13243db87b50dc21f64647817f02b22b3c5688abb0d2a479a647c99712fa1a3c8f34c81865a1a72564c0b704ed25ee4bd90771f862fb224cc4c7093121565628a8516320e0c58a469d865e1a7493881f1062228b440ec81d1abe21524b1d235095d1a7634e869f098e0c44857896323622b244e18a9f257a2c8a4b1c69d0d3e42bc4da896295d304c462e469d8f0a1a7224cc49903752b2626389c301122b2224cc497093228020f1c9b503c5258e18881e389921edc37084c71386078c5628c8113111a762be857f115616cc34e83d30d3e09fc88c86870c7615ac1888dbd12c626d42638ae9236202244e14ae9898e2ba48618089132d2b26347849b1e2a277a34ed1a9021e1a7c34e85b7215e2a462c891008d3b1a7422b831100f636f41ca46538d1e194a34ec78507a601ec1888dbd0d39194e32990bc8d3b0c4434e496386221a7422b83948d3b2a444b1868f25323c545644395964626244f58b170d1e42620f1c69d03c642f41ca87b7054a1b8464752d38582476a766c113021a0732261c4c30d0d04e643b81388a03140476f8d9b04763b3295ec2a502954aee77e824720754ac60398228a30305648c052a983aa0d52953c15b02fe1e5436e52a58d22176c32a8352a547118c30e89e4a53f00e40fe4fab808a4a440a845938b22164c7d54c1d86ee30728eccc7b208e47641c6428d851a40c28acc35d22b148b63438c670b9e2844916471b887e1c6a94bc8af09052c962058b2495d32ba4522528b837a02f443c5283a28e120a0c8c1910c9141f683e81cca4bf22bc9964b398c261564814431994960c645684b2b9bc6093477c4a9196562b4459c8383152147266d78ae9a186292a4aec95d12ee497c574498b99c607da308c38d142e18444c54a2b92b2291418a8a2a9ff72fbc0a84c2998523fea55bcb1715f22d52100c201219929ae4e38499149d28de5228a6b146e272c34b8ab697b32f648e445f98b8e17e2935cdcf07363e12705c03f1c15186630c85388f2f054c3cb8a3d20c2254292fc15b069d490e52d8a3d14b22544528868b253d28860ad882c9387288451e4957926a257c4a789c312ad31360198c4ca1bf309c86f524189ce13cc2fc43b9817222bc1dc48598062216291fc325063e27c286fd1a910f2437a916c5650c911cd61948865244d059e194873502cd489e34f88bd23be16dc31c85911371481628f9000a3cb006c11251c594aa2be451e4ff380ba3fcc0e64a179ffa3fc450b46d5844e1b5411251c3873a37428dac3b3073a2eca8d2ce35072e38da8c9cee3072e3b824d9cf031cd5269e4bb89a712d20e0c4d947838f063a3a5a5cad716be2a641c18b4aa31b268c5b7929916ed462e01f8e6a97a3143408e8bd0a253144c8945179a4861e7c59f89888f3f1e7c91651758c2e0c2a8b9c159248246fa8b5c55b0c91455e836914708a50cf620c833c95c7171c571486b90a221ac431883d107533be28a851919de3c82897c0b10799448614c8258931f0b541708138829b0534015498b8ab226e24b8c32d06c9258e4b8898f12c60e0c4c550a9a15218e4309822c9cb324648398e5905d141f600d907ca237173c44d51198372072408a511593f22a62882c073044943f61fb90f7a1da31140c944b1885612c2876c111021607320a1c50d028543a630b8686a0530ca44dc86389c9b006c81447f39c9a0e743f950df861a0b5418750c989e6226a859c28310320d2434382a10c2e14d411550b18b2e0a0c40c83490d3e22ac34350a1938e2ae451a4a31862a28c2726ce4d073635b284ed0cf07b141de5f6841912f540a600890288987130c30c85028c8319042324aeb85ce2baa311c623087a1124231506989ae118a7e2c92711b224444118908967b2b2c8348b3c9f77176409883f502d92cb626b84d108aa41da571c5cf087922862e7813111351e7e3cf88a08c3f173c30f49ad965a26b418a8ae29f633eec20a84171f613eee7d784191f753a9e2098ea29b0f23141c84d859b0a0e741cb8d869b0b36141cd8ea68c37102c7e246178c36185c281509b915e121a846c5650d0d421e4dc82e8a10b0fdc09c4ef7904a2e2a42ec85d1dee2fb242ecfe71f963f847d4885d1fd13bde20c84171f8d3bd677a83971ded41f6011816ca0f32fbc1745077839a11843e1816d026210f2837c6310c6e1a1a834c31d132137ce71784629bd70e3c695844f208607326dbc6750d0a16da38bc717029135f66be8deb072e37ca6dacdb5072e0e746db4cad87ee32b2826c69f1372412e4558638a06f23242ea50358c2618e2182c1ff06ee174418285590a0540a600e88aca01711343434ffd8cee19b431c4c7180da4c0c6384ffb82da07327fcc25721f93fce227838e9f6f011c8a64fb3864e326a7d5c9b911913d1660e822c9e5b14342838e2a8f631ec48f24f039dca3ba47738b251c3d03360cc80cd0e0d3aa64578484819b00dc36c86c701993a862a992829cb305941694e1da47e07da6f8cfb70332391a3eac51719f91eb63d687d49bc3144c28b8ec89bbf19443f543eb8ed61e2c1d4800b07d5068e01c81a31b5937062b491009b5b00e422e4d658aa613126aec35b06be3e0a0c0c553030134d615982a915211b5e92c80610d81000601b86d70001349623f85650771348623e81c29a2f19142434d118a1e)) (q (ReplayFast.packedGroup 6 0xca41e940258266078c012860712da342a012c2d103c604cc303802524e2043434f834716720ca43c2902b02cd0b460f187350265089e591849b13d504ce113827921ba181c01281e302220d1c231816b1976411c09982d087a70c2c961887885a349b487b422785a215f40f1822712da181c2bf8307062200941e981f1145a20721e9c2d10afa078c113896d0c0e15fc2da85b307a60d1c30b830f0d0e4c0c1a3862d88c649b430a8648860f45d40f8830685a3089c1e981e312da181c8ef830f2606009495192bb1131089e30381e30f2e15f401292710afe185c7f785b5068e16cc1e982d108c6089c0b58cbb0c5a228a3cbc1e30c0e0b442318281068e40ac0b58cbb1ff2410c76642d183c60094982929121ba09c403d834723760b440a988628c0f1e5c303873503c51e5e1e982d5004a1e5c5ec8899a376270a3cbc02503c60d1c94891a90f2e0c0c98188639d9a49b40c9479783c6009430382d523be01ec1868ecb23761e5a419c57b05011fee5308a4106462552303c57f03c607d42be861705aa181c16e83648f0b088404c462da08e1fea303c27b21ba0b542bf81e303ea15f430b8025059a21f4316864908c6181c936462d83c60d1c2da868687ef28b44e1402583c60c9c01242d1a31a24dc168899f105a2c72168cdbd1195089e231883308c904ce23183f705e10096099827f026615fc2be81e3068e089c04781970c2e482410d88a305a2039c95783d30b6a16cc343802504f64a2a113c57f0afa18b44b685b30c2e16d48ba830d04360c12099c227021e04ca1dfd2c3115104ce11381e301a603443168879068e09848ef90ed04320c2c099887e844f4b8c9138263011e023497181e305020f4c11343a18b7a2392113c46308ca38bc30e816b139220cc10d930311322794290822684eb12242118d16844f09d428141e383c6089c1df81e3044e098c3c291df1b6e078c11381970742044c086886321ba09c498288be90c71e14086811303c6023403d87231b6e089c1d08862919744b44c4486384b60a047a2822d04ca1a2482181cd02a645e4308912d17111e163c28862917f323c231486383c6089c4318262917b418441692da90c7043408985b50afe078c8fa808d00f615f411381970742096c0ff8c9b045a0ddc27985351e8a118c6478191039a054c43180cb1179218e0f182270742218c45ed179117920e641c8b3c917b22f45c48dbd23624a6459148bd9f5e222e1cb8fb490c7396423143a183c6089c34f819715020d941d0834901d6428c8578367042e22fa1d0c1e3044e0e841dfc10f04c50e8611381e3032e489c0f1822704c6218c0f18227032e2a041b2857d07a61a7c2c985f50bda096c089810d08be07fc98183770d0e323c0c8856b0bb609ec05e894307420efc2c6cb1d155e267a264c31515c10efe24c858d09921ecc3c08a9f077e2d42431c1e3044e065c5408365108615ac2ed83d3045e169407d85930bea096c0ff930306ee0bcc31d8943259a3bd428681f90e061cac15f86551b7a2dc240ec81d10c521ae13a828090a304cc0e6483b913e0ba2379d0a114b518464cf897f134a2ae449f431388ba4554819423993120c4c4b9423386ee08cc11c8c5883c71bcc0f18610841b015c295820c8c23089c30846f383c620143798ff72122139c8fa89c3044e3bd412392cc8de7078c37947fb88c6130c33b91568c232f6430846f3844e3b2c308c8051385078e113869f03c616dc8578dab0c22043c05f869f23be18e491385f5159e3b2c24c8851180620ea308d2e3244d078e13f81e286330c644cb41e38de6089c5ec91190b6615fc2be856b0d3e250c0f181f11156412c34385db0bea18ec2438a6b0ca6257c51d89cf14c6429452541e3844e16cc4a186f317b244641e9857f0afa15ac34f90a30ff64b243088a17118a176c2fa863b0966121c53581e30b1a4724518895e8de716cc37947fb86c23b2c435904c8de7089c34f857d0afe49c482686f323da0d8476587e52389121e51589ca844f0f5445e87fb044e0cb4087888a844f121c3fd88bd021e2b3c13c90dd065e1a7c11348bd84fe1fee1ea87fb065a1fec2438b888ff70cbc34f84870de625a43fd92e3044f22f41138a2d14a91fee197869f0de625a41e99119090e16cc837863b0ad60c441708943148a115c46589a712ba29545168ff70daa1fcc81d8d8503321fea4aec9d712ba02245364a45a1f6272c5168ff72575272e536895914ba29148e689ca92d30cbc243896908ae0f4c5a549698d3e46a4548863512d12a4654885b692d30b8418890d7163a12cc4b48b7113f647345aa495d83b6257455989d78d2244ea4b4c95912d226ac15291c68ff7275c15289ca8cab1a4432a87fa97132b5c4cf8b1d122a2dba559cab3054a29b2567c1f1145a218a4fccac100362e2234ec4c709164a0c4fc448799021a74243827f021e131c445c46301a603441e991df1b6e097408881f1260621dc229914721f9121e64084870d3a0c446de825d03fe262459091e11589121e640869d098e01ec12b808d2146118c56792e307a61c8c8ef8db70502043408982650af637ac64780b7039a054c1888dbd098e26d44b1848713f213243db87b30dc21d148dc888a991f023c43a88770262114a567d0d70ad6131c640846500f60c4417082e3136a2b3c24589f915a3) (ReplayFast.packedGroup 6 0x254848806b210613cc90a85f500f606940b68459053d069645d828d0d06025c034809504660a043f2807b0c1e11641e88a1b034a3bd41238442812b08cc3418d4500d249c404b828d11760d1c30984ad008a044c140895b037a217437a406987fa011c613828d0d060254034849123fe2324726809701f646a41198ecb13960a0488082650ad20c6453643fd87fa11cc099431994562be418c89c50c672ae4519460fa52246a404b91ef00d63fdc84890e71d9a420c279860f0326485431985f51a424102239c097022608cc3418d45050203ec8d49271051a0d1c30984ad008a256c0de885d17fe49445608aa309e21be480b8473132e3df471a8ee10f823dda4adc491255e239459b8bfe91cb09cc47243fd851a0ff249bc6130c0d217649b81c510ba468c15082dd11912176181885d05d124de0e6829709211a0e8dd807b11761a0c49b8a452036226249bc8bb2036295a341c28d0466025c8d480fb0d0629dc02391b3184e01448dd8f711c663da479285070a523b7c5368ecb007234dc53582831b811a0e8dd83fd812e043408980fb19723d9c9668c971d163b7c53691f10e6e2d2c1fe8f6e8ce719cc4ad8a6f148d19ce341867290bb09cc11089b8895b46a461383be851b22ec188828d065212b442e88a500f645942028aa490bb0b8414684ad06520c4445d807b126e217437a8a1b0b420f5c22c8a3f0a8e110e2218a5b239a271a42ec097021a044c94891a9126e101411988bb051a12b416a863506520c4403d86f514360d2466e906f212213cc14f8a3f08b20f442688c291136349477f85ad10b90a7e4e189cf05660a7a49bc23311760a34256828106520c4403d8a5d126e439c552caa50de924de45d89370959297645d828d095a08cc1408329062201ec0098a5d21ce2b04552d187034b286c1eb845908b62d4c5698b57034a2d1a52ec8bb012e043431a87e50dea0d2466e906f212241b452e8b17149e298e1598b5694bb116c50891ae947f2c7c5ba91cd13f9286e4d089890566254250bcaa5143524de8d49291126d284e01d8e0a91a300e401e8e0e895b08cc16a828d0c420c4445d82e305c212b446889cb88b64592468c9c30a8e273a256c0971a362344973847304721e6c8f88ace88e710148e38b2909a2117c23984ac91a34a440368095005a1e6c2028b291926111c864479b847247c41b68eed23fa3b72239c44b08e63b321caca5d13dd0a368d488bb051a0b54188823300f60cbc88084f11ff232ec4e5428d85c20b541718311046622ec03d809723524a441978a3f0022011c290828d050209cc1ca83d109aa284c4688a1710122c8458a898913d632ec0e8879b1631234607583390692337485982ff044223447664a3fa52246a419c88ad0cfa437a146c2eb012e03ac94891a911760ce41198521050209cc30b90df005a0a341ca83d109a231c48e38997a3e249a21cac3390c2e3fbc075834908c61a9465d816b0442439c76688d121650a7e1ca8b1c851b41747bf8ee11eba0a3474642338466025c45d829f0a362aca14fc8bb132e025c119829f04f62d42317c62f1495288e24d8940926f22b437a462f855a288a221ca43148e253c51f81a514490a7e4cb83290466025c45d8a628467025c07d829f04f608cc221851b132e22ec31786330ab21602221c443008a309c14f809500da025c13d8fab0866101407d8ecb126e257681192688887435c14f827b05d2265c04b80fb0886101459491c707fe11642594443888638d479d80a112b90a7e1718b8924222e2414f809701f60b8413d8937088648648e34b9b8a1a42fa5c4c405132e025c07d862105aa0b8413d844321ae08e2221d1f11c3e3bb476a8e6b0076110c92c429f932e0ca404b827b053d2bae4648cdd0de904ae0958aea96a3232487086f496973d9c745840f1ed92cf65b682b3163908ce5f88cb918b2328c1198b8e94e32a545ab8b1715a621244cd49379c6a3b8479d8937171d28e62798402939b27345388a69107a28e259cce35006e3a32567c03b1c3d2ace37a8aaf9aa21602531c27b053e298a537c32314dd2a4618182e894db38cc76f8f6b03fb00e405181fc94d738cc76f8f391d962e3a376c6ed1119298e6a686f494c3151c2a18a4894bb270415289d8948b285c520c543164128ee1688a3188aa2c6250bc2b314b225444e3924314b611549678a4e942727f45a68b7313422c7c5ba81d50f364b3c4e8cb6108aa2d5a154c9c1055227424e7c9fd163e2db43738b749397406c92149a7a0da21b24cbc8bb12d3406c45f495d9c6a3a34770803703f924de79382371dc10a7e8f7806b23da03ac14f48e58442140a465cf6d1c663dac7b78b251d1522fe52b854314b1182627c86089177009404b48b98ba20f4a454c7ed200e327a42cc41110b1006619c80189093076c4244889806e2e6a2bcc5130af10a7614e88ba910f13a445c41cb8c3a072a43ec339111121ee19c887a875b16641d6487988e2108c27483b7004613ac200486d83fe3072431c1d3192121262c58c10903b0d0c8554797804a403a379c35d1b25181e961888687ab0ac40a543d38afe009400f88a310fa14e2168cb211646177458b42a7854e284a11ccf7f1eba3b844368e8c83c7212417441678de62952012c3d5004904ce9329045047100960f181330c26181c01280d301a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266c58b891515a522de17180bd121601b493e839107a202f4036927d072213f4034832d116e113c223808f08ca0b8421e806d078612bc45791170cf63b3247bcee920463dea3f7c8fd11b6235447b89030d1618040ac85dd11be1fba485c0bd00da0244022927d07be324c1c984d108aa1164939823316b2150c5ab48b7a4fa322234ec5bf0d3920061d984430fbb0e5c914469da47a07e21c6c32d00d1099e00f8d53116d02f61338c31207602f434e83d108b249f41c6469d84ce40ec13d8071017a33d48238a2d23890e2e5678e34817b09fc133903b186202f41e881e5223234c493e8baa817b09fc1338c3104f640ec0388d310ad602f4974894308c6111c1eb83c30d3a120c3ee880113f502f66988463088e113c48c85e109fa013c07683c3071602f44c7802a84cf099c618832d04f609fc43d86f49093324458e444393be27ac49f89fd1092274a133c27b04fe30c407d84430fe63bf46da826705c20b8c6c28b7b0fb64a143834443986209ec2b5807112160cbc82382d5145a367404a83d114b6287422189cc921709ec4854c9b80e2326a60ec463228e30726f4ce6b23e23a326eec4bd2379242e038890a986337a48cf8c311bba40ea6f4cc312076467c0c58c312076467c12e81ff064e236c47b88d51046377e2a18b1e9863467c2b583111bbe411c6184ddfa33e242a6ceccbb23b130c6516818b1b3a30c2485cc9704b9240e485890280e3433c03840f3a5e603cc07b838e9bbb0cb40c5407180e24c0c273908e846b047411a4c7998f249426e0cded020639426dbc215005535ee6bd8e949b5713441194d9d94ae162c50c4d9384a6091c6ce4d7b9b1a040c70b4d6b987a29e2499cb91168a0adc4994d5f856e2c5a6a8c1e520c535167bc8f7f08123dea692d18719ba0f6a68dd0cf00fe1cc2688d2e108164bb2685c035007e35ea67ac25d0656326a653cee1049a371a0b4c1ff06ee13cc0b48614992f3ecc8234c9195320ab45b64c8f9f7a0e6c6f4487ba19e03ac3cb47df848e094c3ef4071a19e4c0c43d807105352da60ff8376900344544008b68888720f422140ef81de1f2a640cee9049a373a037d047044a36ac03783cc937f22bc0674947937e126c4a345b18fba052c2d88b6c91d303c447445a38ab2168c34343f587ea176263dc88f07b51f7658f8a850fba2c72633c3890c312ce623b8b38988702f443b4c31938e28f48498a56984f14ac69b4c1da26a120a4d3c54313f908a64d382289823271c24e8a5a97db00449904b9d8cee19f434084c29713157499645658aca41525bdcdf5073a0e6c7e04b2f804a007c9134a43893233d45b848b9a226290a280ceef0aed0d860598ca6859b009400f83610d461404166857d04c215fc45c904b11560f3c2d98133068e285c2e383d291730b342bf82610afa14041b086a3004a007c1e785b3100a0d1c30b8309142e22e2535c31d15750a261c6838f09e20a22166c26105991ffe22c838e859b009400f922723be0d8428086a3004a007c4028b2f06120b34535450186c200943ff82610cba35ac1e78a170a02492c5138a3d14b623ac4a8810323011ffe5bd802504c209f480e87fe96f709841b086a3215e00943ffc2a72495197632e839d0ffd2cbe4028e2f08c12b965728315165d2b1e18e8323158d2d462248c6693e3040c6f44361804a007c4f8869f16a215fc2be904b004a007c2c989b90bea0d825a8c9f116971a7c0128b41a4c216da1b0c36108be0f6259cc3c70399117e1c4845e966f2c8c56e831513492bae01282a695d348ec3e949f184b227c46f98804959f0e746b44ab3815644ba552c02511d523be47788dd11ea20f447349f1804a098492583d9230e0a9a4eecfb11d3e3a9c75249399272277449e831d13e1197632e8ddc9547295452d89c7107a28d253bc1c5251502d605a81cc94df2c746218b6e91a707840eb88d294db266488f896494d746842544a63988a0352530c513251e40c23fdc7fb257226341928b2e8ddb165c37643bf80ee0efa52ec0110725291e2048d10948b35a40328dcc942f4c0c50b4a3f804a0f62515d10f1969217642e81cc9437185c1864a179c5e0e3463d8533061928562d080f70545064e00d819300e517a68158ff68bc72fbc95b44dd8bd213742f1414f83b62dea0a6c14f0299272e0448dc48fbb162c3ee49c1885a12ca349cbd30d260b4a4cbc5dd0ca925ee1fe903092d700f46ef495b812a050450b4069973a01a211cc239095a47c48c54489915e12224a4c347025e4652152c94912b625ac152899290a300ac097c12f10a1256e15990808d8b1b144a743958d0219d431c4319872a0c624acc22106c123460c7848291773a342038e9289f3327427c8c3090bb3484574479b8ac20eda362cdbd12b115862b0908c8cc7198c8e34683882e1b12331c4711651186e59c803f00763832307c3470c261562256d05d0f3511ce8c39100888728cc1568a1487fb010446843958a9229845a0431994c2291a154c66322790a7e1e192071a550a361a390e884a349441404095872a0aa415989c080d30a3445d8683012e01a404a804723fe309c575423392f63bfc5f68737082e186a0d2ca63162d025603480970d060a3411988bb00f602541408265034a0944099816708b20f4450d84431549069604a813311760a34341929100d2) (ReplayFast.packedGroup 6 0xcb4193831105aa1354268825d07a24c0c088810b045e09e41b78051003a01cc10e819308ce060c692903b24d6235489590b7080a10742748aa109ca374c6cb8dc91ba2372c0f78dcc89cb0eb40fc86ff0f1611745e690191ec911761cd8f82875b0e6c77141ef83d213920c1c46709aa13441e8822f004a03fc1d6818308aa44ac1458d7d1dfa2dec6c2823303f21cec37f86510f1640646f64183830602fc2308405087a42dc28284e9154207bc0fc86ff0ed61e2c22e82b509f62f344718d8089f737dc64f8dba88bb07e437f878b0ed603ec626845d004a16b41cd8443205a436427d9019179a3e7a27dcfcd193e3d2a22ec39b09f507be22e853b1b4a36646d18d9f1b4236a40f784e58a52139229dc53b0b5a0e6c7838a471e1914ee1cd8f08875b348422483ac88bb369c78e8e771e263b6c78c8ef1006230b21d6c61f1a410dbe0f8887f045a3d14098906d0aca2342076c0e7004a0f5c0768279219d03b612e8c97004a039c1eb832d064e044411783110d6a101416a836f003a01440f880d301a2118c43b843f077607fc01280fb04f2064c2339147075a114c33e866f01da141429d926b08ba1d0c5ce81f90c2a31342a188248a7711740fc853b0c2b1c143e486ff0f160ad41f48ded1c02362c4058e028a7707e4381872b0dfe1e2c01280fb0736313427d85ad057e36f477b44fb9a063f4c80c8eb288bb11741ad839b0a520e1c6cc8da71b2a0ad43b781ef09f511760128f091e163c343a18b9d0ca247021b7c1f101a60344231887710fe08b429a8cac85a719e413ac27921c1039e073825d05aa1854624825d02be10fc10a821707220eec140906303ca0a0c1968fed12da34c40f8822f01f61ad48428447080a0b4c027836f085609d45458d7b0a7611746da8e3b20263e2a6dac5ad0579117639687290d8e1c040fc8f1108ba38a229dcf1d1fd23f8c702853b1f491856073906303ca0cb401286a5050203ac16a896d1a62097414c832d03e21ad423190850c2a0b4c43e836f009d263e2e7898e81cf097464b83271a620a0492889f9243e36d40f28115186e039c27891009be713448e34ded9fa20e6c6ff4deb8a2643bc96b48c5918a0e4a6c9c2b313d5329e6c98ca69bc73dec2d68fc688ff0f1405cc0b908fe070a1d4c0a3075136de4fe82ad13a536d601283d699df33bc82d43fb87f640626d9c49b13c1340e704839b1fad223e9568dfd111d2ec65d88d0296573ebc1b18ea2954302e41da423b84762caa23fc47f076d1af603f8280811700d41b686bd01151d3e929828088f702f414042a382be0a8c50a8aa0826b04d405c847b0e9d36766f1839b1f6935ee28685090a0e3c82692d1290a0e3baa67ac87f12d91a0e2878682967336cc6cb91671ba503b60768b390799169e2d3914a819f033c92384029923142c2868ee098cf084c8c34c43a19a201c48e4c3d9f1a3e5c2348f929863104c2038f928bf335d41268e288a37146c2fc4905920a48c2481c903045924f661e893c95572c7455589229833102c7d64905a48a2412409c1d110252de625b84bb097a2de25d5c86d0459240e30989028c0f26244d082b711b104160ec81048447088c3034b9d9b7a089a5c4c1ff06ee16d42d98b2d17a52b2683f8d7b083226ea059c277159202cc83e45398d0e14e43224b2d84360c12567cf8f081a3e5a556c8ab06c908ee12a824b1b49083611d820c8b0f21942c34a8d847a2a32133c9ed04cd29c6012820492b3167c4ac4937865224da504c59d18cd221e19c888694070c9c03448b1803e009445849f1838a3eea302c68f0c0927660368dea918307ac46046ad8a121ab213ac64504e908362d6820c8b0f184c81444e588121392182c1f5060916162c285870df9234e46984ce939b06f40e28c42937f385c73384111cbd26ee4f88e4e921700e470e490394ee0c2a469c1dd11a502d65c480b5137523fe1098e2e91b7220c3e5466f8cde2e7245bcc110375157e3148f9685a709c46db4235955a27aa09cc92916460adc5ba4019916e0e341948139017a147400c86370c62400400a93430b0218242af855905a60ddc6518bb31986308c62c8cb706ba02a411a4019916e0ca4196801f017a14740c5858124fa182444392ff003101be7fb873100dd22de45b896891ab35fc1cd8e8e916f235445b80bc91ab467c19380bd0a3a4004008927e916f435c12e488d9f1e3a542088f9690030adc4f547ef842a22322d8c88d045904e61bc80bd817a01a4171813889fb25e41e64477802a442a145c50d0a161424782413985c209ec13f8139017a0e3412b83110b0615ac23b80ff051613f41e889430b6113f611783df09a2471c99c8de911b623da23bcd4d1d61110e4ec89e314120e0c5014139817a1fbc046825719ba023c27e82e1064e0e3411788b70ad6043c089810d05aa2004202813908ee0ecc02f90230886188e63a8199183111de21e813108ee188c1eb86a5245a0f3223bc45509aa26fc5964139821a023c27e85e109a2106c1e68463095e15741d78477027221d2400c56b08ca118490c84d5100229c4119885d8896112442e47ef85c20c9c05e838d04ae08bc45b83111f9201ec2b583df1a4a13443f78405087a11541f088d51a964ce46f488db8332387c8118e3491ab235446d88ff11be40f487c47ef8fde471c53848fd96b2)) (q (ReplayFast.packedGroup 6 0x96c0344127824e43b230cc039175e33fa2dcc039006635a22b6c22f00d22f622a0c2b709590f5e51f83d68a7f0be40ff91868a7716fc08e871687ab0c7c1ea435585660c7c1aa4523a4c6472a261c15b1add12b60ec80850d2e0c8c97b90e288fb037c82f87950d95114e86b80bc87f30d1c40243f787fa284a1faca75062a25921ecc10f05010f4e04d80c8878f1064811430f862a0ad217dc2ed05850ad67b390231dbd031601c86c301890a2e0129260843b101c68740ef882a408a032c4d1147e178200ec01d00ca1f3410e8065017e1f3400e805f06ee07fc12e8d3f220d019600e837703fe0d1c2b580ef21ae14741b8825d145a019455140ef81de00741bb81ff06220a2c153c06907ed0a2e07783d9017a00741bb81ff0cf61a0400f832d0d6a118c50482d505c60fd445140ef803a03bc10ec069236a058e1a482a681df02f41e7801d07660ddc0ff8347065a097417082e309a203bc65f83490fba033a077c5c1088e11546d588fc803b03bc00e90d7003e02f41ec85b50b6615f42bf838d25f6118c23282e11412130c4518645095e2b8a077c27f05c6007486b80bd079e4bec1c685b30b6a280c188801f05c20b5413d80ef0b9e228c0b48461080a058a0b4c4470c31058e80e809700f621540f780f90556037430d8817095903e648488d9122a249a077c09709a236ac21e88fc819f274c47082ab13d50076171827f0039019622d832e803b019417080190afe15f42d985b5003e00740b18327065a013c06783d908ca118c33784c304f6326c867816901de2b4432440ef88c612bc83984751399033e170806502c6013c1968327003216d42d9801d003e09ec067821721a203bc45181bf038a263a067c3cf2606134426b804f045e07fc2bf857d0b6616d400f80cf08c2130c0b486491146119c10e88af01f211e46d5903b05162dec6c287f31dfa25ec37f87070f161d9c80c8fc5020633cc6f340f98516013c00f89cd039a03e404d82b516f6361420c8417191d033e981828b009e08bc00f840508aa2b8c21e80cf11460fe410e802b01360ad66c287f31dfa25ec3838767056a066448542b58fe633cc6474163803216d42be801d02c60ca431882b507b201bc1e3847f0652079c882827b21a10ad61708163003a0ad403284d108b60b5481d87df149e23ac6088ac882c7007c00c801d056a16d42d9857d0afe0cbc14682ff02c618b215ac27b19a1058e00e82e1003216d42d98065065e0bec1e79303003e013c13d8163054e40ea114cd1b23ca0eda00ec2e100ca006412e8311003e08a415a8631145a270c2d985b5079e116c22c8a4f1b56173c88d83d3003a1ffa15ac57f0afa097419786170b6a16cc14682b52072118215ac57d0b6616d421e8ae307a61924223914720d20f3c2be843d15c611541e98649071e11f402e4229862213441fb406585c200642bf876121f6107420292fd005a004c2be8311061e08a41178327065a0b5413d86e3193608bc87d841d080a4bf4009857f0ec215f400f84530ada1b1429d80651ace0ad41418217114616e42918d711ac635845e48d788a470a0c04289a30736150429f86f31ca50ad60f68011005a08b429186ed056a35c46b1850d03ee0d7484546ed810a2a22032c10300ca37546c58bd11b451b160ff8fc488a7326c0ff8761003e0f3c231866f08a6054c7e2853b173a1d0c36289771596021445e453b8a76040c0328dfe8dc7326c0ff86e3079e15b44d981f70e0e1b6493588d51f8a1bb40428dcb1b9a2c946b446ed8f62000c08f81991c711b8e00f84630cde114c0a9926b173a1d0c7e28ad70d8b180417c87410e721b943a88d091ad62642114c30f05c200642bf876121f6107420292fd002600442da801f05aa09ec66886c505d60ca417f92a3079e15b411482830442228c2dc86e30dda29644a888eb005a02142a0853f0dee01946ea8e031b162cd46d146f79ace1bcc6b846ed84a6091c98046e3967226cc12686d58dda2542114c22908ce0a9c46a86d51f120e6c6e946d59e061f6c37f872f0f16348c80c8f5e8d8b0cbc36a845b21390c3e00c857f0ec243ec20e83690afa16cc2da85a50ad6007c12e8a2d05aa1b141948617061e054c52c89510dc61bb604288ea8dc720b451e46c5880a0c4400f832f0c4218c422d8457128623bc3629223010a05fc15a86e30eea0e7c1bd85290a721ab45458e0682c71bb411090d1114606fc0b1465b9c3e09346b446339172289230fc9c50c66292a0b1c5cf02c518567748f951f161f0471d453b9aea0e6c72a44fb804a22fa272c0250de91176073802512d10eb67bf839d1ba50dbe8e18f7c86031a1c1808f4486b7483459040e785c2039a169cb1716ae0ab454a41ef953a29d448a89648327196c8004183855a2a7a073c0e704fe009405e827b10f61474698825d030629c464b9343036e0f343cb4183864e49f461b40ed94e6115437b40e781ce0444085825d03e208bc07683d12606060c141821510fe045c098812f04f20b4c870867d1a5e176444185050a4244ac20284d103262ce446a926b075a1174272803115fe12543f58c3c832703ec0c982b503de36d439387290e261c046f781f906b614a43998d9483270e6c0c982bd0e521c040fc853b1e1507be6d38dfb227236fa0c9c5ad1a063c2c7e78eb317923d320c1c0ed01ce) (ReplayFast.packedGroup 6 0x40940b48ead0f9a3b242ea8625058a0f5c75e83bb243a1f3c3eb876b0e1200140fb4169804a1adc1c1876f06d239e42d285551d9216d474c82d720461c0420286ab02d2095c0af93031fe20f3c2324169880a40941c18e790a1a169473f852b0a9618842328461079e0e440b48daa8aab39e426285550aa63a1c2eb8ebc8edf1f9474c4383870639e235bc9071c350fae1cb8eac87cf00741314383848e3a62121c39723ea3ab2108ce791cfe090c02b852b006614340fb8d370dfe1c2c3b5821107ce1adc70d839d1d5a012c16283730f9a3af42028ec9209e10747638ec30ffa11a41c183ea8d6f39fc1f38033048607dc38187d10e0e1b1c37f876b0a1a1adc764873b0ec70e74756473b858a038475e46b7806639fc12181f70dfe1c2c02b852b1d321adc399c27b1d0d1ca61e19216880315742388c9d1506008c2008c5d09d616d491742f38b2a0bca390c1c90d0a0f32335c4471cbd1896351880c891b22ac23143058c7a123486142fba0560c1471742c795ce0c545984151a16e40ea052c15f2075024e05f9009014a02fc804809307661894024866b221a1bfc397902306ee1014933815105c22ec408b82fb00020b1c6ab42fb80820ddc20682fb19cd1afe00582c28cd708bc034884e8c57186c16646258c5618941728bb9073a2f7a312c3470c4a04ca315c0690c4b0b9494e83768aa3495413b443b9d9a2da430d43f1886645920a4c03f029241c41b643d3920e01ac30d43a1883648aa185c0e704c50af601c925883eb07d492980bb10a108fe11f831f064a2bf211fc985064225f20cfc63f03a2061c24e819e846316f45a441f9a30e2c5203bced7195e08c479181f9047e36e4019830b07363d2415e853700ee200c7aa80e7173208ac7a78f3f05d629ea11fc1f904621c9c79141f987423a047a188450e0a1f2411f8f4703f210142188f55174616f420e8f4e83f307e47aa823f190a3d1a0fcc3a11d023d0c1188f2303f20f4c6dc41f98c5214341cd885903f23d221e9c23f22ca3d1a1d0cf43047e3d1c1e98db922ca101421d84291eaa0e847a743d384623c8c03d8263073633447a4423f847e0e5c7a4430b848a3cf211fc2311e4608fc718804103e203ec657839d1b7201a479e8c9b04ae023c16b8a6514ee0c2c3838ecd0d8e0f4c448423f821e0e746dc4231846208fc7a383f105c23a0484a82e31ea90fc611881ff0c3508c66dc82bd1eaa36e40ff839d04623d1a15ec39d10863d1a11fd0d707b108c67918f3d0462145c2ed8caf1b7200cc11f81fb01ce1bfc380870b0d560af47188517006607ec38386d920123a04140851d0ec20dc47a8841d1a0a3d3a15ecf3d0f9a3d4c2958b930b5a152c1758621065d08fe07d8f4304de1c1c35f8f23047e3a041ce90091e8d09be28b8033049207ea136c031049a1faa0fcc8031e9d00067b285511e563bcc11880011f52144c0fc86ff034233f47ce90091d3907e60fc8fa1057a3bcc0008fa90a26154479582310e261c2c3c5826f1f3e0b142eb83c31f3a3d040208555194209b472180070016416469b84670512138421f83f1088e3e8a15ecef300023ea428985511e5608c415e8e4325ae1c1c38186c70fa218947d08ea11b5918962a88f2b050a31e47a042bd8aa23cac14282791e8107e60008fa9057a3bcc0008fa90a261544795823103f1114e2898b950341000677985511e5618947ce81a10dfe1c2c0008231073a376c229827d04b63d043f2828504de3e7a312c7cd00033bcc72185511e5608c431280011f3a1464875862a8003189428e90090ec243ec74e8fa7080a10740cc8fa3023e0002312cef30aa23cac0818ddb21ae3e741189023080a03ec3128e9b17da465a315c27b1e81189677985511e56040c6ed90d71f3a08c481184050bd23a7420a92191f4d17a602291228aa315447b285e90b5a09ec7d445519eca17a42d68fa90aa218ac72181031bb6435c7ce8ef305ae1bfc38982af1e821fb4312462b9eca17a42d6827f1f5117a67798f65048e19ac7ce910d072e3e7c29b87070ece154407d85e9250e1cca2f4c66b1f3a0e5c7cf80770a6e18ac7d4855101f60e4c00e82630bd119ae3158fa90aa23d9486b8ddb02061ca2315c62b0cd63e7c1cd8ddb008e01ac95085508cd718ac1628fa10cd61dbc6ed466b8c5601dc2a880fb209118ae7798f65048e14347ce910d0e061f448198625872e3e846248f9e8aa33d943b18fa90e76376c03581ff1de633c4676806904ae3e6c2a88bc31c8515462d682470a1a00e416b90eb0dee131438387030c5618942a785510d8e1cac33580c91b6a1c8404e82948ec71cec6ed876321ae3e723b1c73b1bb63d94779806b048e443438383970d8e1d9c7cf853718921ccc93787628e773bcc19987070d8e0e7439d8f9d1f421dbc7d487cd1b5a390a3b7cef31eca0ccc15ec7030fa2487200cc26300320a0c64b4019857a169400c47639c863bcc6d68fa08e770e741cd8f9d058a3e7a399ce9d15de3a6c1cb8c931f3d000e80a800288a7114c00e47298f9a390a229c02508a51c9e12b80688e2f066430c46f7a5ae131438084df24b91bce2aa85531e9d1bb6076930305991b8e1b8837309ce2972362c99b16ae2d6448f8541162d1b0e6ef8b2085470a8c39846b58e6228542d0900b02bd19ee3b1836c8c5b35146188ace8c37))) (q (q (ReplayFast.packedGroup 6 0x6866a08c750f8230320b1c137224e0dda09bc06302c60d2427280628127018c02f8349012604dc0c580692256446209bc05f06ee07fc8b2825c8127017c34286750699018e1bb8c59046e04dc66b805f23fe024c310806319720ddc0ff834704ba0cba049c3770a56316428680931846018c65c813719ae0b6465b803d03ee1c04355854b0dfe1c2c08e805f0a3e07fc0e481b923fe478c31a8bb304ba1c345f88057084e21a452488f300c233aa09bcc590126308c01e805f06ee145c295823703ee1c143e481a1198e04dc65b85bf0406179420b8ccd1fea334c8ac84f91985080e0498c230406105c666862103420e8466342038c42024c611837718b208dc01e81f70dfe1cbc0d08cc7026e32dc6918d290b7e047402f841d0e1214ac28b8063197207ac1a3834924060cbc48a889d150e1bec1018269194506861bb8c59046e024c611803d03ee1c1c36c86ff0f16017c2de84110fd6238c80f8467092a12c46664093a012017a031c063196e0b740318cb70126308c09b8cc719ae142431482310fce1c244228c5881270c441bb81ff05be096c049406380be018c3be837705da090418881ff068e335c1ca862904b628ba031c37705da0b04188806303420ba2031cc2306ee09041888062834347fc02f406383fe0d1c13085bb1765017e1bb806303fe186c02f91b480c7017c1d9837718b208dc81182e105c61f7c973405f80be189c3af83f90692018c928826507660ddc07d827b08f616b40d08be908a64a220d0c5ad069249441bb823d0766142c1ac803b062631ac0d0929f0bbe1bfc003800b0a9a230223dcc1318fa07f46a3406380c60c44313406380c611ec654406386ee08f40ff828508f6096c2d58bf718be1f9426d806319f111ee23d875f8d0a19d401285928c4f0ddc0ff861b0b570ddc0ff834904c20b3488c818a80bf02fc02f43f986922412049c39507f1017e049805e8a9f13444e0453d888e49ea104c69b2551021e043808911b102a61ae80a922ed052620c803f06b216fc08e853d19660cf40a4864f0c961d7c3b281d1032a1cbc3e48d231a5247cc0ac91410c021d243a587470e7a06c43e382f9013a153c10445778a1216ac3138ae90aed0fee08f83fa901b00dc018803f1ad9202e158890c8a7b143c2f390ad196500be017853c8fe7094c6c647ed85fe4412291c52323d10a4e2c5829289230ca424847df880a2ca46f98c8289f321e421190030026005427c42078a26081a270c38709c2202a093c127256d04a690180091899049e09481271aa51c3e38793468fbb009455741818a2606021aac1db06a90a8e07b82a2892f024c44241dd892e07721fbc36907ed0a6614c89f88faf03c44894225845613cc0f884e711b608923d8c1c713e1181625b86048eeb2d4488d469d8a2e1a7218ec31d22e51dbe0f988e48ec72834131473b830e1a341a28feb050e2ae2399c9b9045a24dc068886a8c1f49f44ed860f04591ade24d866f996a20f455c87b50ad6099437591110501164e00e85b68a331754288c32d0b2507760ee9142891b07440e981d511ad11b64df846d000a102c731446d8812105c70a43eb9686126c4f743dd8cde12321c1c1f324a24a5a167d0cf04ca11b215fc45713c90af6075887c8237046c167888882d305a434d869116e905a658f868d16450266437826080330f0c0324005800a364404c8762800b0afc73c80991d5a0e0c7648511000a3b1c00c82bd030205a475e42bd845e025a0b4c0051cf202647569023072e08cc75a84470786170200cc3831d9239e404c8ead0082144407d8069045e3a640fd9023217e16b400c400587063b2400284d102d23af41ef806500d20f0c11782bd1d6905a61c18ec91cf2026475680410a2200140b4807d07760f7407d83eb06250e0e04c8ead000a3a6473c80410a320e0c0fd86ff0ed602f41ce83971b223ad43f2825b18924c0c75e83bb24921cca070c3c31a55026604c8d9101c20afe70d8243821e3f22070c0991b2239e401c80bf0a1a001486b8ec904864b5c37f87070e061dac36387d101c21cec75e8eb5057a0f6c1e280991b2247d42748047050202ec23b88ad04ed0af62948e7925ae1c0c3e8872b0e0e1b1c37f86a90072001407d82bd01923a6474380070b5a345415f857b0aee26841c283bb070d0fae2d68e9881c302646c88e7921ae3b2412192d70e061f4438386c70dfe1dac01c850d01c1090e04c8d91042308bc034418181464b5c0c085530c3212546f541698a1a1dfc3b587090f9e07dc2a3903281333a6404c8e1b07363ad43e68ec90b5a08446248ebd0aa62e0473c4099805e040c0b48ebd014603243638707066639e200cc703093a3472002ce7901323ab400c8ebd000a05a46c84019800a364474c82450032378401981fb0e061f4476485a5206505a61cd82c51d690266002839d1b21006674c8019000a094c6c840198032386c0028d910f9a1d8a00cc0050032097404c4019803202660028d911d32040c5524019800a364474c80251cf20e6c1998eb50e061cac0818018800b0014035806d1d6a0fac033802521ae026412184e902d227b470d455582c224a20b4c01b017e4402002c0051d6a0fac02380250121001673c850d1d3200140b48e1b1d5a00e416b86ff0e0e1c0c3b586c70fa2435c39d8ec8800b3a643f283831cf2) (ReplayFast.packedGroup 6 0x1b843ad8bd921aa0c442618b1882c309d400741558042055422d805f00d2003c6a881e501d6271c4a88a4f0bc644ac0a08d8508b203ca0aac02112a2271c0e88a5b14aa126c0b08155149e32d40a087b50dd6427c51a4161801e4384132816682ab003c19c859f0b3617ac4648311138500860aa8a5b0042003c51e88eb03be203c2be857f216218ec19c856b138e2aa452a845b149e30444eb8311209a11640798959026505560108069001e1a7c091c5970b262f62067c45514a1003e09180cf001e060c5ba41239646033e0078155019e21240918b1f03de2622067c00f02e20d6c0678dde82ab003c09189890ad605c41ad868b13d605544248af5033e003c169890507a22c544c48a8502e20a2c1ad4155835627aa091c00f02e20d6c067884902460ab44d08323139d048e4b292d113a5033e0078db7001e05c41ad80cf055a259496783850359033e4d092cf070a2742007c025019e0094134829515561a540b0891123a61edc3708989010a12dc0ec8a8501ba0d140078b1902b647540bc400f82c20aac0078b1b162a0094134829515561a540b8891123a61ecc3a28989010a46dc56285a511620afc0b5926d0aaa089c1c48327255e228c0e4400f804a0584488829515562a1406e8269131202147ff80c301821a548e987b30f420d1444b8893024610140c492cb091e066c0aa8157001e1dfc3c9846b0aaa0fb430190f285570094134829515561a540b081711222474c3d987a10f02262404291b7158a2a14291911f16320dec178926d0aaa0f8432c8b1a852b00940b08a851312048c13483cf162a0a2e2918a308383076446641618246009413482bf02e203fc0b0828b15561a8c1e7859304c601ec22a8a2103820aac54b428b804a09a40b0855506461b9c067426982e224c2091c1231312048c012816192ca0aac46c41238246009413481711642058434582d1162e2bd4067863f102509a60b08171055609a454a92cf13a5048e0b88025124e247c48883230516248c0918928851700944888171124e247c1e7891d11f603942c78323052a0a2c0a088e0852b009449389110d2e0c8c0ed835085171d543ac86e10f0e44240be41ef964627ac0e88227239e1d340e4c9eb15ea300c0ced0ff228105c60b882bf03de24144f58b1f065a0724131825b011e0a2c3508b23109206742b581ab907a2bd20cec22713122c8c0ff807b13d603ec0ce84571632056c39d8af4833b27ac0e891cf0f6a1bac3d9871f044e162c44b8b1706e612cc41b8de30356069c0aa815706d60a5436b819c85170afc0f7890502e20cb4131808f011a01ec12d898913d6074444a90a902d22c8c30785db0bea1ccc58b886d0436050424e863b158a05640bc86df0fb2195a0f7c05f057e05c444a832d004a1a7c54081ef0a2224442db825b0ab205842ed89b90df217d42b5821b0c762c5c06781d3093a194c58e83cf08b221520b8c1c905560ab40b8828793fa0094470417183920aac15681711342009446c417180be0724155828b03aa0afc15688b1065a05c4918869f150207bc28885b704b615642ed89b90df215ac10d863b12120c5432a417183920a2c0ea82bf055a00940b890f50eaa1d643a8873d0e8a0b6456c8159160a0d140c39141050a0a1c17c866903610b66196861305b22c120b8c1c9055a0afc012828b03aa0cb418a8ad90c2605c4424845b16ae050424e8b05213e1ba416cc745030e45048ed863f050e0b048b8902b09762d820b8c2ad03aa0d1425b849b214e1ecc3da87450dd60b640b88b05030e48cc8a042d98936075484f8b048517072415682ab051324a40128b7483930afc542828b120a2a6c34d8965065a274c1448a99227e36f43d987b50e8a1bac54f81db09360b6409f8141152a29f42fa81c9192a476c28792208513274c4b281db05162a6c54f845b152a050424e82d90dd21d143c087a105120f8c1e88a9314fa16241be914111520ef216cd09f14f90afe57586f485172064145851100be2064540831106ca1a7c2ea85c711460fd410d92088517009447d81df1b7a2aac1e789651526021406f92a70513116454b4269925e249a0e1c05f1a5e0f0c13083d70aca3fcc22684d5038509861e1828881c7017c22380e28483494427e423d845e01a451642378cfe1bfa101c457243107be54089708393479c56187f702761d1496982e8838f0adc66d41c1924223ec291891c8373017c0258a62834306845638975062e26320d0cae5135d058e14583de826f211438287c90c52105c32884dc81531c143e4823080c7155c054405f80c604dc02f837703fe058c86b801d04b1058e09b837703fe058c12e4193891a237c49e416380c63f2402f80631f6e1a1433a874f0e42024e2db83da80c7017c0b1809300c647d2049c1c102c6071c21d832d026d018e09b8163011a017c02380930372064c27491fb21ae043c0e380fb0d0227941e883b108f6017c049816323f613a409b808d008e06e40c98681038e27941e883b1083a10cc218842b021e03ec11784050342018c60b8be517d225ac603406382c6043c02f8093085610cc8fd90d701f60d1c0e384e9026e023402381b903261a044f283d10762068411a80250692018c88081ef01360ab45c28623088506e602f809302c6043c21590d723f6071c07d868108aa0afc54582c51ab2)) (q (ReplayFast.packedGroup 6 0x2c545628341030e12f406f81c0839f07248bc8157020a1a8c007802103261a5c53c87530fb2245455e8add215e15ac8f34157820a0f3c0c981c916422c1c4ff892713462d3c19f8187010a12f406f8155254e2d8c0ab8adb02b206c43ac90f516ed055e010800f0c3a07520aac021001e0c4490d879e820b07242d281550b4a055c010800f039e267c48a810515ad073e2d281cf2536209c415897f145626920abc193004208bc0078283131227ac449889715ea244458e82bb0682061c60184b70d2a42f4396883f0182040c07e80c3027a1acc0ab91d483ab0c9c89b41cf927e27ac191875c833b1ed437587b30e8a06748a440f9a2f2064c010874302c229e407c87550eb21b843dd91d7133e20a456b41c98042003c0d6c32d0357017c19c8a81101e1a7c2cb86390b8e228c10b825a833f017c837418d83aa26220bec021001e0cac10986130fc644dc0bb80ce80e3017c06c800f019e03ac010833900e209941398171002a2fbc097813105d209e408a816900f6096c10b90870d86076c1a887550eb21d4437087bb0e8a3efc0c683d103360dcc03288fd02fa0d8c60c8fae833717bc2fb82bc82e309c419c887520c64484069817080e3017c01080cf001e036407580fb045e0ce4870829b00e208540cf819b17de21fc08a828121ae449443a840501363bd4811929f1c89067e00780cf21c2166c01089db07b2098a0cdc05f0ce20ba41a5869310fe0a020bdc05f01d60a6c10a90e10b36167c19c8dfd13721f741408acd01a621fc44f907881b3017c00780cf01d6008419c80d903ca05dc8bc817b21c20a6c2cf859b042a26e46fe845b0fba0a0456680d30bc620ea0bdc05f01b2003c01080cf03ca05dc075833904e209cc0bd887517de04bc12d800f22f2008419c8183842e421a0bdc00f04f2418a0bbc0eb067245b4109894904e2337443a912081b3003c01080d9020b319c1eb40d981b2033c007879f0b1a041418a8abd13be4294569817721c209940cd41778bea2322082c58d163e1a647df87b30f6a1bac3ec800f158a225c4f5858d05062bd408290e10b06181459b410584ca067a06cc0cf001e041406c8d4c820b267c49f80cf0042003c109917901b243842cd8dfd23621604404897f017e300a06cc2650c21033e010800f24160694067890d030e2494488869b0c0e06ac0c98909062a0d443aa82f70dc20b0406c817b0c0e04ec0a082e90bea060a06cc91101f20082067c607019e2c7c0828123062a0362082c0212416003a067c021001e482c0d282b715ea061c303812301b204143cf86ef027220d40c1845b019d048e56282b715b104160d281870682181c3a580d9001e0c5458f812302d204e431f914123b6099417790cf0f8a162458a40d9834a036458f8ad9020a1d6487a8b74820b1b94082413f922a2dca082cd090c0d036630382b7158a0214303815906860adc44b81a5004208bc0828d9b177604fc3a081ad01b104fe010825903fe181c0ac82b723a246fc58c8b2122a2116458e40d983b21b940d8817701b2036c09f813d118d041630381590686225c0d281d9004208bc00781c902ee04fc09e8af5030e04141328271156207740f787490e961cf40e781b083df450459141dd81fa036406d88c71c41073e00784bd0cd214fc58a4105830e076400790cf162a12f406f86b90d961fdc08280bf03320a042b5816923ce04e20e4c60702b20d0c0d281d9001e1b7437087390e8a07240ac8343001e2bd40c381230d76035c89882a10cc24472091c00f097a19940918b148393168458a84bd01be1aec0d6c18715e906ae010800f02b2056c48488ff124106964fe880111c1067e57a89eb163a2ae4591419b957a277c56b8ab915b90556493815516dd063658189fb22822dc20c4c62507ad060e5ab8d5f123d05c63f7829c8247404486740cf963a2c8c57a89eb02c2061c55c883d21961332010c0cf004218844b440cf8246033c0108025030605c459188971126009480285a5145627aa0c1c025200a0ac4494835711c1048e06780210c422262067c3cf00d2009400780cf0d46048a0b8c80b15e9033e51a8a4d02e2294c0678025001e1a8c2cb8339215e15fc2be8617051a19143c28221038a164c18640cf804a23ac0078a3d03be1a8c0108621100a289c857856b14b618fc4cb8647019e293a0b8c02511d6293406f84bd147a0cfc010818d02e2289c0e0895082e306343218467004a23ac52680df097a003c51e81df0d46165c0108621067242bc2bf857d0c2e0a343248593255e45c40a9895123761b7450f4167a17a1ed43ec86eb0f661d1457a863f030e20f455c91db2292403483d883519421c648f94161844e2c720aac9ff160e2ddc45a88b3228900860108a5902aa249c1588b2082ab008452c802516e60acc590402180420094034815502e205840c1816702762cf44a184990312066c58b8b2303ba1ed4375909f15e9066e0c482b3063e2dd49608b5682cf00940b381899b2627f20b3c4b302ce1fcc0dd8499119d060e012818282e3017c0108155047a01a400780eb004a07941e8845b1aa24c0c2f1912b02e2060e4d082b3131105c60128d8502ce151c4fe4167804a05040d241618042003c22b816702c216841eb4167804201a40aa800f01d6009408a8797039e05a459e90cf099e09943db87bf0c22) (ReplayFast.packedGroup 6 0x250c9058081024605c40bd83151b660b1a0bdca23136105c658b869b217a3c043d987b50dd61f640b88831136225d44a089810c0a16a48f341718f6a1f6418a82c713c22afc18091e6824713244d540819286482c07d8aa70eaa1d643a886e10dde1d140dd875d118626ac5028b83161a2b8484f914118420364018813d01021b5a075d20b11fa03ac0f2832d02f609cc0b88123025e059c0c18cdc860315ac0ce42f98a261fc2179c88d05e63a4c204800485ef3c5c0cc8e7285eb37141cd8f6885e7223420584171f250bc6314800480bf017c3f642ef80be1002175c05f05e50b6602f8ffa85a7017c18542d180be0d8215fc05f0d69039e02f80e6857b017c46242bb80be178a158c05f06010aae02f845c853b017c958429b80be146a14ac05f0a7102d602f80b48167017c059428f80be2172146c05f0ee90a2e02f85a284ef017c88d427580be1e6a097c05f025d09c602f856084d3017c766425980be30a2113c05f1fe5088e02f90ec8443017c6c3407380be01ca0f7c05f13b1017602f805c83bb017c1b341d580be1be20e7c05f18dd073602f85588393017c62e41c180be1f0a0d2c05f17a5066e02f8c448313017c2e3417d80be30aa0bbc05f0ba104c602f813082cf017c5f7415d80be1a1a0abc05f0399055602f88a0828f126c0eb8cb520ae452209fc89b0273017c96385ce8257408c735412780be0d8413b40f983b244ca06cc1db17f5034e44190e0819f14d411140c19a6a18ba041c989010628f2038c05f024d00862868c26801f01c4007817d13be2b1456e80c1004243d2060c0c1004a0c4406c402180e2003c0be8759157a1bbc3dd8071001e05f456e8ac513be033c0c3883515a644fc22d8ad6801f033c03880c1004a05a400780d301f20d0409581d1030e00845628add15b646ac56a863f051e12ec2ff87590ea206c48f587452311008606780c1004a01c406980f9025607440b48021001e319c1098cdd0b0604e43a287470ea204fc590835106221f8c0bb413f868204fc5918b15163218fc25e85ff0f8d04fe1918a788273030400780210426337433e8d4d04ca03e40128071019e034c0958187066a0b041938308825705a4010800f13fa27ac50089df13fe27dc0ed8c67064629e425d85ff13e646f43a840f981a6033c0608021001e03e41098d4d19ba2bd45838b01144201ec193912081f301c455e40d380e2034c010800f03122af2069c12b019e034c03880c1004a05a4010800f01f227ac0ed835113be1d441098cbb0e8a1c446a6410584ca0cda07cc12b019e034c03880c101f20412095c0710042003c0c48adc820b01c4010800f03122b1207cc1870042003c87a87590ea21eec3778745106a45041328d4d04262b6c569881508aa2b5a069c021001e0c4447f879e819f01c4060802502d20084007893f134226244b989a5067e319c109817d133235344d184bd0b1209944bf863f22821d143a387510f8e43d42ff831111fe2672038c0c100e224fc0c689a51056262401289a102d20084007828312fe034c4d1832d01b22a9c3ac87510ea61bbc3a280cf0fb2450433382650c0a04140f2899e81a700944d082eb0c022cfc0678751154d033e3a2800f2282099486790e11332160c955407185d6030406980cf13d6074459180c1004a2c7c0b48021001e0a0c310832d00e2079458e816102cd034e00780d304e600840608315004a05a40ed83510eaa1cf437080f902b20ce4196812319ba07fc10b82f513720b04174813b187d048e01285a10ac6096a069c00f0042030407c90e11a9a034c6fe87dd1011034e18a80c1004a05a40ed83510eaa1cf40078d4d03fe0bd41608021042a43842cd859f0cf203ac0ac85fb01f20ce406980d1065a37f484382bd029a04aa082c32d02f503e618a81db018200940b4800f06a21d443a280f9230e353466e82650b06041430081230272279c95589f2827300948a085431609048e012854316e904164ff8b7722822c1a07cc31501820564012816903b60d443aa873d0ea61f643ac86ef0ea207fc41182f913fe2ddc333805f116a0bac007802500420a0c58381870c0a20d45b78b5903ca066c038825701cd033e01286c2818303e40608169027206940678021001e0cb430381231212249c488828f10461d440ff91870209048e0608021019e181c19680f90246051c09f8b1e828f0084067832d056e2902082c909121a249c492891d0c02377207cc0c1019e0c9c01040c18042003c90580c10d46003c2cb859300be00840e480c101f2003c19c862504b6098c2be8215042e11dc281919717120d9c17440f98afe1892060c1c901f2064c0e48021001e04141e781570182084c426901d01ae09940a3815502ba27ac57a8911162a2c8c04292a7147617220aec00f0042084c80e826514f21d443a2815d11c2279c50080850c7e466c416415d94f21d443a2800f0042084c80e8265109a06fc63c884b02ba2c241c28b0103130c9c47f415d830e440c19d914116d618ec4958b5a828f003c0108213203a099449f898912fe269434b8ab50ad60622060c157020a0f3c0c981c922f2070449f88d91312209c415897312fe266419f869714f2061c25e80df177a1d643a981b1103a1bbc3ec815d1842030406186a70da625fc4d2882f028d07060ab8105079e073c4f58af51222)))) (q (q (q (ReplayFast.packedGroup 6 0x44601d8c0f021e2f5a045c009003200ec12a808b17fa347c68c8c2f009204440e191231a25070e18086510a1e4c6c3c587e082230064004808b00762ff4617810b0222101415d408b80760c0404581c3082610341858c0f1a9e012489141c3806a0c041ab81af0222042c0948d4303860e6469941298a2a0912045c2551896095401d8c150092022c8918d5481170c0412a8d5b082600d428a820b2635002607d801904aa0c0425c813b06b200c41b5817502521454185839907f60d9c66a824f067a0024045412986b20dac0ba80fb0602095468f850f0032346420b8cbd049e04a4631436b86b201ec012801904aa0c041ce8d1f1a3233dc20b80e7197a12ec25b85ad04a629a452f845514cd0d9e180851506da1d943d581af0702353c1b0cd4300ba34ca1acc13b00320c0409a830b007e0d5c18bc10f062d0d5e18085150076095460a8c0f048b19ec1c0413580762ff40878bbe8033006409a8245185e0c0425c92190836344c9a3879306931c241a3c7db18c50d162ba8572803304d400c8245885e01c200cc13504860d2400c8245174a0e6461a4245868a134418084b9083209141a38399179e0d363878bac868f006418084b9068e1c3c6344349826a090c268830109720d241a68bcb18760e6420c8d2706ae34f43878c6c86af12ec25b841b088e2df21a6c345097612dc0d790c516be10645d28c4107324cba1a4c24304aa0e745ee434789a209541808c351a5a34e420c8245035e349a1a2c035007e2e9218bc00f176904d601d8bfd026a2f9c01d8255182a00fc1808419035e301425c84d1048a3024177c70f17d5091625c84b7083611c45bf41af87461ddc3fa41358076095460a8beb035e30242688245180a0e8c3bf8709026909162128471095506be020803b04aa3054180840d06d504d601d830105c22fe42f4826f173d0146202912a80770c0409a8051007643141ac824500a20c0409a850f04fa12dc1778317068a30ec21281ae862f00ec287836d0eca1eac1c087690e1209f46a190bb062d0bbe1808135048a014401d850f06da1da438487db0eca1eac1c082ef062f0d1463b42ef8076143c1b687650f560e0413e84b706ce350a028c051066e0d84122813506020c5c1a382ef1836311c1a6838085df0c0409a824506c20cdc0288317068e0bbc1a4841d06ad0d261228135060212ec32883810f5e1eac38487d30fb64a5462a837500fd0bbe6368d4318760e0417787da868f10a496f4317891613e4211837122ca0dcc2758bcb002a226c1cd84470691014619b8361048a04d418080511a7a4c6c3c9878d0e121ea41c08d43087230ec3ed8c6c80a30cdc1b08245026a0c0425d84b7058a0d1c1bb8317070a0f5c1d78b5f062e014498d87930f1a1c243d48381085610cc63b87db188d01466968335193207c425e84bb0a520e6c1c38bcf00a2011c45288af209221dc21d438588aa0e1218bd16500b60c5c5e7438584aa091409a80bf060220cc1e784bb16ca2d4c5b08651094e151c6a78c7719ca4b5a1bbcb5d00fe4cac1c28cb106ee4a543d68380870b115402d437789a2353a1a3c7710eda1c243c787ab26360e041a38d4f0fb610e4620437596b60fcc5b2436b840e4c6a1b0c245060204d41b0833686cf106c0d74361897a01f43bd87ab070212dc1b3836118ed0d9e268842b16a90d8625e835b80fa4c7c3bf4359801e332219ac4bd097614b2122c245066a101490c4357897a31dc85d86ff0ed601f46a182c522ca34cc1cd8bd6869734f41628317873634b2122c4050602104c2048417048a344c8048c40848b04d418086510a1e12f4122834b201230d41628316869712ec9948d06848b0d2c6178c630ca200e465e85e9177e4b745e08244869b0bbc85d4245897a12ec02c8245070e137c17c434ba01245941cd8ba4862f09ac61d413584aa0c0409a8d1f062e10141a58d5b082e4024625434b84aa1d84827928100b613ac00a8bdd1aaa226c223839b1a710c5e12a81351a3e12ec25b834b1a720b146a483171ab613442158b7d00b6111c6aa43178146095418084bd09720c5c1d28c4b0ef60134219878f20064c6c2758ce08697095409a8d1f06020d5c6ad9009189600dc0cc834b1aaa10748b2834c86af4a041a6c39b17b90c5e05184bd09724c3418b434b8e7e4c6a09ac3010a2a09541cb8d3906963554223805d1a9209f42028413172e356a02ec44707860e3c5bc813509ae01721a5c255072e34e41808515081a09f498d8d490f1e00643b288471ab50d2669384f91a650d1e6368c7709f231ca1a2c4b9096e11c42688b66866f003c65e4335801e333a18bc4b9096e4c42189c41d181109f6989877719e50956007825484c3111c130425584fa095418042ef8e121eba12acbf318b6145c01c8255199e1e4465e8c530dfe1c1c3b5876726260db46628405081a0bbc6644255a3ee32f428e90fb06ea101461280cd0fb5092e125825517590c2e2098419188d09f613e8301001e32943e68c5b197a01043de86ff0ed60eac6628729072e3302184c3d7164e134c1104301801e33620bcc08501f21b340bc42c78142028c03b424182ee0ba20c1c62919c62fd2083c1df020d05ee398824082e31a8c2db40818102048e01280eb8a8e2d5a040ca4f152a482c012881901d602044d68a0681032c5c54a881901d6) (ReplayFast.packedGroup 6 0xcac0a789df06631d5439e9183062d04164ff89c713fa238449f808513d6076c34d800f25ea277c500810513a61e94367875721c9041619589eb001e084c8d182c113ce217c430875113e61d140828a14862f11644fb4313a1a6472a185c27b21c10c2608188f8845708ac11e4225844a08f2163c80901fd032607d82c701910c0600d83be82a309fc0a88025003e14620a8c15105df09fc597415184fe1a7c012815108b62d020a8c27f225618d403482ef001e14840a8421f843e24da177c69f05de0f2413f85b685df00944f6406780ce0f32176c02501310b968118f7c84eb0574322827485bf0b5400042bf8e0a138c358428d80663aaa137c03d04dd09de19886c1190d072614682770392345c2248d2085773a5c7c8803105250a7e7158e191cd23fb41378e608527122c1798e971f3209bc775427d9e263aec137c7d50e0e1b6437f878b0fd64d1c24a901e84cf41d41f642619ece3b7c7b983c71d1504ae0958e8c84ab1194202824f801e0ad2125c71f0e8a46441494245857e0f6a0f3c4d703cd052612d826300d62eaa004c0090291087600485a68417002483341cf8012463a0e1c00923d506c600481b0835f002435c413580121f12094ce97082a3e52071c0e323163b82071c041007a3a32058c25b250e098a039cd1111764b8202fc4c11639017680082cc80b3107c93d404380be01cc0e7403b95660f5a00ccfdf1fb2484c75c40098162010c00480190252478c6834035883e14f200cc12900b2038c03d8009097600d400c8c6319ee3464126803b1a26107c223853d10060ffc12f8c8d232a337c1768a28807700d40718c63049a143402c8cf7024a002401a8c2f086a038c63183330dfe1e2c01d805c824b05d408f840b240501660718009025218d401a8c6300320b9468c8c2f024a344c02c93090f250496092800882530e74071c00905c6038a092c41f088e1182071c0b10086038c5dd85cd19f5038e07180b1001204945e28bad049600645eb910d0e0e1d9c687821d080a10545e78ba50b964222092c0430223043c1e940e38162010c00480e323fe173468340e3808600248f18bbe8117144c818405d8012017416f877d19bd01760218009175230ba021c12909a20174021808b097212dc08880b101c606640e140e3824a022c61a80e3073a2e92088c08b026a0444071c12909aa038c00483c300da0f242e090b90ffe062499d413597ae31dc1998125188e0174071808b0dfe1e2c1cc930f1a6609846a7405d811606bc092808b188e101c620805d016230d202ec05d01c704d40928043011612e425b80e31a8630ec0cc8415038712843d5876515dd038e071808b0086142c13e40e38252135c09a8125011600240e18c47080e31041ce8ba5072e038c61a41c3826a022c0d7c415081e353c09484d7026a022c004839d17ae0e5c69980e3888e17041e580e2826b1344094c12913820022094c4b713f60494021800f199e0664612412585ce0022058c39701170024421833680b3102c9874051878601b4184403b8b8a04948b040359086002200cc54f001312e4180803b001200d400c8be700a245945f58b9f06661bfc3c5839b18020dcc1b8801109ce0e4c9a384471811014601d803500120c4c01d803500322f9c18084b905dd010e0078bf2806b0024028800904aa0c04738912b083a00d402180591aaa353c985834a80b30c0498d87930e12022c02c9324811709541998c7e80b30c040049319261631b41cd82c518d1010e01a80091ce2006412a83011896311c985839b18760b1461a4035801239c400c8255060200d45d28c4b188e043c9859327187500d6004912b0486002418084b9069a4c8a00cd009001300ec12a830100320024021803500b22ff468f8d19082e30bc631808b0dfe4192045c76b09ea0e8c6864059806a010c00c82550602104c2068d5b1a9e31dc83286ff0ed60e641d18360806b010c00c830100b2145401a808b016204d41b681290ed21c241374135803201640218035016209541808d5b20ca04d437f41298602095409482e11a01022e00c8059008600d4180808b038604d61cc878b026a4c6c12a8301035e04a40078cd4835f09546ad8d4f035e09846a141c380320164021803506021bfc3ed80b0826b09541808d33025234e2058c255060231dc0948c7e811709541808c470252312a02cc009003200ec12a830117fa347c68c930b1a1a016437f84f5068e30ba02cc03b17fa0c0412a8d1f003234649858d0d001213d4617805906921f9a02cc3010f164c6c68986a904aa347c00c8d19261634340218c2f00b209846834059897a12ec02c84e08087002400c803b04aa0c040218bfd1a3e34645df808b2616099c686408b80862efc00c8d190602105c2048c2f0bd2344a021c0190602010c209840d06162f5c2f48d4e8087022c004801904aa010c6ad8bd70162311c63b8041035e13d46a140b184aa00646ad803f035e350c058829f02230e5c6994043811609541808111007e04a45ee800900860c0401f812904aa0e5c8a68d388223022c00481350082044209ac255060204a41cb8c4b17ba307c69c411184aa0c0463f8c1b175a0e048cb92870f4e01b462886a9066a31a2045c301003200ec607841306ae01045f5400980320024045813502220c5c01d8255182a0c0461c83972639)) (q (ReplayFast.packedGroup 6 0x64421806100ee0d2c011815f1b620d2400782ba80ef016c219840500c2008c00c8843087e01dc09380cd1aee093414f40cd90860064030805b080a10cc21f8077024e3fb422a8121058a04dc0668469014616f41f4878d0ef20e941dd83d6826f3f84126827c8243363c0908e08824f38ac73b8f210243047c2de83ed0f261b6c682407780b610fc219840500c2006442191f5008e01b403484ef019a01dc71580a71ced03367348005014f06640824077845e09bc2de8e19007201dc37f878b07da0fa408b8469005609f405d828080ef0b5c74b4061804600644218e651e3a3fa47f1805b0b7a10142198ec5023e018421f83ed0f261c2419987d504223812030c11f06be3c7401c81e902be0d2c7998daf1c0a015c3ea86ff0f16018435393471eb2028c233807f1fb9008e223841d0dc5006600c91f500d245947db834b089e044c421856b07e24a0427484e700da0e4422b85cd0502049c8c38c670e4e45e4011401990860064895805b14e60eec1b884e706e600441c9844700ee14140538e27058a3c3c90c8f170ca209aa053c843003244ac02d8a7307760dc4273837300220e4c223807725be0b1490c80a706b637dc75b8fd90666105c06640a78cd611b409b40779e36398c7018333058a1bfc33f8fda8033210c0538019001e3bb200cc0770856029c77480ed0796369400c90b709ce405c4218157036606e413c80fb05a63b64668820d1da101de1628019216e139c80b841d014e075c282840510860dec07683cb0776055c09081b31b423b940dc827901f60b4c03b8cd1041a3b3a0ebc00f1dcd029e00c90b709ce405c215841d10860b1407683cb02ae06cc0dc827901f60b4c66880a703ae099c6ff8f8f1eae083479842678de608f4328800f05f200cc6e641d7801e3e4a053c019216e139c4218433202e03b41e5815704f206cc0dc82d319a208f41dd82c50a0a029c0eb800519fa1bfc389870b0ed61ff47c68f55151a3cba0ebc0a7003242dc2738843080a10cc80b80ed0796055c13c81b303720b4c668823d07760b14282837b0ca204d40908af11b11029e4218405086610ac00c90b709ce405c07683cb02ae09e40d981b905a6334407d8505014e04d46c68e951d06083473d4157a02e031a09ac03d023e16f40d981b907a21f6c8fc86ff0c421e2c13340a7858a00147038fdf023e154c64580a7068d031e11181e702ad029e08f81e906661bfc06385c505bd014e02980a7118d031e3c5835f0dfa0fb4295843f02be3cd200cc0c708663fb4215841d080a210c16280ed0776006409a81d7000a047c0cc8277001e3e320ebc00f080a0dec287865102423b945d38e90826b15ac1bd8f2d026a38940908e2c826b003c71f856b1e5a0dec090834d06a9048632885bd0aa611a43fe877b0ed61f243c787ab0f9e170c1f783e9093e128c2b885ff0242075c8b1401986be3fb42b5837b00323cb46ba8e171cce302c2fc8e291cb60ccc136811f0b7a07a42a986ff0e12193c32592030df61e2c0b785250a4e0fb4222879d026900661af856b003235ec73a8da51e3e3c4408f85bd0aa6028c03e877b0f1e0fb421f815f1da207ac8bb40198032381c7ef807d204e0cca00cd0bb0b7a0dec37f87070ed61e2c36c807d003237e475c826d0ff2238c80f8b3321e617c48ee40c7885610cc20e8843018e397c75f8fe51e2e1f6c16280ed0dfe3f641dd867e818f210c202841d086604dc06382c51e1e37dc75b80cd0665031e4218405083a10cc21581370146154c2b58d7b1fda0d5c78d82f70ca203b41dd83a70efe1dec3b586c90f561f3c06384a501f6131c1a240ed81da0f5a1abc00f030209346e641379c4e398c70a8d730ca204dc1998e470e0a1f244ea82d51c810d361a6826e86ab0b14709434d903e093498183c31ae10d2e8fa84e719110d267008d8f1c1209bc7024335866e0cd219dceed23e23dfa0d8c18703621d2c19d433f86860cfc1a08aba846314344c54207840e47fc1a34207a502176c011d0d70222459420e834923ea14142028047068e0cf430d856d00d6024407d8023040e3ee41378efa840f15b41a58ef91c923dbc01e811f05ae081c38287c904610d2e13786831c410d260078f6c84632bfc6f885bd04621c6c1f64023808e186c0358091022601a48b2841d23ea13bc27484e70222435c1e8834900460ed400788ca8693186c0358091004a21d41408563050216c454882d0868f003c7b9433d801e3a2a114c22900dd0cde4b7832314d50cd64408afc866312d4099431792ce257c1918a4a82ff056c0ec808508f904160bf802511c204144f5893f001e12b20bfc9a7020b04140078af913d505160078af8820b27fc4fd8105001e0094470893f03b2021422c89f702b611f41e789f2820b27fc4fd89fd020a27ac34d893f06aa1d54370831f03b6130c18b410593fe27ec49f89fd13d6003c4e38105028a0cac4ef8459066227da0a2c31702fe0b044fe89eb127e003c19889df234607fc10989d307a227cc866814523950cc60ad81db062a182c237814e82ff24fc4fe89eb02fe0c544ef845913ee116c4fa920b13a60cd40ed83d113e6246c220417f93fa24fc4f581db001e053c3aa87590dc21e1c19889df08b227dc0ad817f00f64ad41e889d3239627ca198c93f13d6003c198814e866b24fc4f5800f0622) (ReplayFast.packedGroup 6 0x1a411780c503c62cdc562894316322624242868f00be0d0c0ac860b10422c6c3db87b3060a18f43b9879921820e7c1f28529043a1ab2066c02122ca107494080c91086402400c801b009a081c034858d018b47d42778ffd008e2324309836507be03a491c40219086032400d9009019a0064310800f0242101420e842b05d20b0409b8b71133e250c58e869106a61d440108d9d0b1a0314309825f06ca2c0c0ff821316da18fc1258a988043006400d804d0042395c32880051c9605d46bc40218032013409d8651004216f48fc8efb1b4e05d473b413b800a0d1c0cc831f02ea36a47018d7b252504de0078af905d20b044a18b2310421ecc3a2810523b62bd2090c0c9001e2adc2598a430476098c8e240c988b60dcc00a837109d6210c35086390c26402490a404da1ae14741b8900110860134007841d00362914012806121ae013401283e6809b210c28e83710ec20de400c801b21ae003c02682d312d2116c1eb80c917b24712064c311020a003c1e889c311aa49ac0cc865a809b147400d800f20020dc420e90d71086291400883df07b61354030826304ba09ec86792d9040a156c158404b81ba1a6c97787510e3e13b412f4049941e0c8c4a2402da046365a00bc2e1008a098c0228bd9009203241408265001e0114026802d002e004c008813b029a0b6c173924b009604845db8804824325b4198404b832604dc0a981210ff623b44aa8621010a012a0a9c95f11ea0c5c0428d971b861a746e94137926a271446e8085062a35a46cb8dc31ba61afc4854121824212744738a33129a0c54348808510c6365c6e18dd3030a0b0a09aca17100903260268045001e049c008801700260534064802d00920134022800f17b2098c64881fb0e0e1d9c1c5813525d2304467940c98092003c0268e35008a371c009802d17b2098c81d8ce90192018209ac4d1172e080c48c40c9992209ec06486c71a76049e770839d1b2d048624e917a823f1a8481a4115878a09d206ac33b1bd20354076ceeb23e23df206ac0d523e21f6c7bb82371c69035670f8ee51dc245f465940d1816201a2066c02d07ee033482783f7019a3fb48b283f7019a3fb48ff80d508b6232406880ec82170434089861b025e49dc21d830304b103b61fb80cd1fda00641eb921f00ce4122068c45b07ee03347f680d123fe03547fe88c9083a00b48fa84ef00d203a42ea83de81d3023475486bc81ab0e347f640d19fda0fdc86b80cd87fa388c01b8e6c818f003c6e240c594aa267c18f8b1c815f059c24b8875022902b604b904900d6096a054c5130ded029e05487d480cf01b4033408798ce2a1203cc00f04c101de59583631831018e0208d0a807f00fc01e8de480c3021c36a404b9b2e374c4338dc280872f6c3ea403b95ee4b5a00dc01b021e006c0258c4e8037006c0308bd904c6015c01d8061225642dc0219327009603540568e71083a120c057801b04c6015c00c906b09aa09140c591bb05e9018673880430036012c90280192256107403080630cee3ff49938c1c80c74c9c24040618032012c902801b00861f3485b84e920a20f7c81b91df02c60f5c1e681c513c9010e00c801b00c2098c5ec80431ce229545ce8d9c8087018400d8263216e13bc275912b083a39c4804804b240a006406883d7008600945ec80631ffa121475481bd031e03a490a821f0dea4712031d26d1009010e85b84e920a2487c464804280c3006c5ec804b240a0b4c02b84fa80870b4c8dd401b80c2012c902801b216e0f5c27380770036042c0de8019009642dc2778063115e01e4274920501ce010c3188637065211fc037407781ce0c441118eaf054d018e02592050036039c188801900c242dc02183d709d20ca411482a680c3015c021c01b009648141554023801e320200dc0230086006438a801b151e0cac951401b815602bc00d825d216e139c11690d107bd015e22d912a8087008c0258d5301aa27b405680ab225611540638a8f02d9008e895802308b6115485b84e7083a1f34738804b00324c9c06a80ad0156010c11e8eaf018d010e06a80ad0156007c4f69297008609e402b82a307b5015e0218311017e031c0a988eb0316255c9358085069e08d2021c72323be0f3c2fe84d7008608f401dcaa5001e29644a884ad1479008e3e6804b003203541ef8b410ce200ea010cfd30736380200cc06100ae42dc27390170a0a1f34804801910860b142e680ed0796055c0d981b904f20b4c66880770b7a008473b8da71e263b6c769811f006207b403140219086006402b87cd2012008c2e690b709ce405c738912b080a018407683cb02ae09e40d981b905a6334403b8db1069204d40198e971d0a008473e40779b6238247908f991eb63cdc019802080c3008c00c80570f9a003c7c8405780ae134402b805b885612ca02bc05b0a3a43ec800801100ae16d493e839308aa115c352405780b6147480080111086402400b805701da16541e7802500c20e4c23185330b260d92030c057004a0e242ca88a302ee00741744057a4fa16041c9844d0399008602b82850041002e57f800b0189016e80480230032018402d8e61014e3b0202dc06100460064421805b080a10cc03b815f069636c47f6829f019a39dc6d38f211da616f40f5805702420b147894121823e0d7c05186af1295033602d8433080a))) (q (q (ReplayFast.packedGroup 6 0x9ec069852110fa4942059c10d03e601a4047808d0056044c0be816502620e0c242866d037501f61eb81f301a601a4046808f021a044c0c2807d037a22bc05b817b095e02bc00c8233087a03aa03ec3d703e601a401280b3247202f401280b3247209a41eb81f300d205ac4478069011a0f5c01280b324721674398822d03ae07cc04781850cf212241dd827b01a6043c07f8d5d15163e147ca8f291f163e5c71d8f8f0a52141c0f5855300fa16f48a741d7804a02cc91c867912c502f64478462816709a41eb80690226405c22784f10a6e02f405984bf0c3506160f980d300d20234047810d022600940988875016e0b440c2844b04b2118c25f88c91ffa48e484d81d683c736ac07541d791e2114451c41d385d20c0c90a41d198e207ba0c2c41b030906ee069810d0cee19e41508727174100ee7be8ee1007638d2069c2e301a606ec92091ff05ba01a4046846508c20f441c8902b001e45e496640df80e603aa069c069011a023c08780df0be617b413d80d3032e009493e922f05ba240c12d40df821e0a040078069011e043c08681130bea03ec06f82d924a203ac08280c90282383474881fd1cd5073e8d2928d232506ee216806905c6186c0dd82dd2056057c173840523fe08bc087812b801e041447b91a5033204aa0ddc2e300d217d420291ff045e45e412741b9803a098a03bc077067900fe01f8e6c836b40fc81841b3803a0a020c7cdf301d5053603383d6817b085c8c3401d817a0072091c4630032384205ec025009a02f2083c069207503ae091814d0d8a03ac19680c900422c5c0a6812301d608bc007818f020e0c3c569418f962e053448f812316ae04140758a95031e2d6a0a6c081029a0f445a380e5029a003c1e88b47162e03240ed812316ae43943ac85430f0e2d6486d81b48247009448f8b170192003c2568b590d3e076407588a702460c4418a8ad316b6144439a8613186615ac1b2863b2549048e012891f162e032400784ad16b206e4007814b16a903ae527812301d600945aa891f01920f5458b41238366293c06481bb0246247a0ddc00f0a8e2d5c0dcc3cf168e05fc0dac45916a506ce962800f16b2009448f80c9095a2c5a0d5c159039d063e15780dd03a6336c025c75900961b448bf40ef8c1a1762070cf2101c2006c2868e6901c2011c034822f209e3fa4804800522ca06640dc40e1842206cc7e5818f01c2465c00280ef1fd239a4677910d0e0e1d9c0d58cf317c210149008fe681c306cc7348fcb031e03ec034810d0226023c7cc82d70e0e1b1c1cb8fd7036a03841e184f109ee0ee411341b59cd236b47f041b39786063e0c7806d1fae006c1cb8fca831f0844734818f000a06cc7e581b50332063c00291650a1a06e6202841d25263f9a0dad2811fd106ce03681ab872e3f5a0c7c06d1fae0e5c1f88fca831b435c169418ba30a469a0c2c26908962e5a0bbc22f044905b68cc8253048e369a0b1c2e105c610f20abc40904dd034e19c80d2817309c405c415580220c02020c0410519054e0e8818c823706d43d8409f813e046a0a6c00f156d0516147815482770074068405d8afa15fc55640138aba004c1db805d059a00641e78595004a007c1ee85b505290176012886e802700940098d3f00b904de073832e82430aa492640e98d1e474a06fc5ed0be621f2066ccdb22be20d2064c00f0192267c4c491b11e01032608280c90242003c46c83db1312037c4cd89a5093a04ec066806122b9033600789a5093a03244d08cdb0ea61f6409b80e9178e25944d1832d019904de09b89a48277003c4d28cdb0eb21b4403d87a512ca03a409bc63f12fd04861e8898901be266c4d280c91342003c082849d19b61d4c2a387d912a2150c4d186a10242134412e930324d504860f2808f021a02348b282d91be6176c83d863b044201946a5410798ce0f6a074c0c91342003c167897e81bf03244d0845b0a86268a066c7510e3e1d64368858b100e456c3d240c9814a267c0a28988814b009446c898903be003c05289a3019225448dd871d0eb21b4442980cc81930324066c3cf133103264c480a513461a5c351802511b2077c00783bb01be033402680a706221c743a8871f020e02fc4c48025215e0a0413280c8819b009446c8989014a268c34b80cd06f6077c007903b00f64afc82f40cd804a236406f83bb131202944d1869703be003c066807b20be438c36591790f02482c53640cd801e40ec981825c814b00941e78999014a2624066832d11b2037c007895100c2214c87186cb0cbe1e041e0837d08b22672066c3cf014a003c0108459019a170496640cd8dda1972052c0a5079e0c4422c899d004226240d5899906fa003c4b28a6d019a1e2403d8725041e0b32066c02511b20f3c3d28313133102961888459004200940078097014a0b32064c8d912ca0a444cc40c5801e310a053d009014e210c00c8021015a003c13180c500c20bd43148dd2814f008401280a704c625a2053c56d01f6013400788431a4a006c971804722ca4a041038069021a044c20e808d020a489405389a905e206642af40a785d204bc015809b019238e471f80a71c19032601c8b851f220a4c7ca40c584c62f6452c405f948606ea010c0c91086402400c801b0c42013400783691ffa008403d91f522ca4a042758405083a115c0668af9040e) (ReplayFast.packedGroup 6 0x4c0c00c862a80530124034805702be15fc2be81cb0051015e0248069003a096a024c1b9003a0124823804d059901262ca801d01e6461c1c48ff70b6a15fc17d4029803a096c13d8c9a802b16d445181dd0481004600e857d0afe0c1c5968a1a801700544a1807f00ae0044005802900e20124040407f80e200a4005805700fe02244af4081811e0204589929b130d023e4a68089a5362962040c08113d236f424d83351e02482c9754081a53624ec6de849b066e3c0490582ad12c101c657a8b23002a250c02b80498d6e0412008c00b00ae009452b8011010200544a1802500e2012404486b7004a260c94d8b10811300944de929b172101c6038875d2536023a008c057004a00544a18b4313de0fac3378afa8017015c04480290016004492d8545011f00543a140118a8a2c82005c057011200a404a80151286004400580af247e0c945a2808f047d02be2a28994812b0acc190831f128e3c02047ccb50f6a1f64375849b107a051c31f81871022427c83d856f017e20d4406831a811300a4012822f00ae19cc6de831880e300946de899280af00a403880a10102015c00a822f002229bc12a40578016015a03fc00b00ae01fa040c00b233901c600a800b004a2cec0388263004a26dc1968327171624545764071802a009459d8943004a00545058b8d136e295c18f90f50ea21d143aa86e100e202242618b8701b22bb4194902b25a62c3a038c015004a295c2a48b8a80af0b8c073402980160044046800b233a015c01480710266219430982cb0922055467a40718022002c007924a805301c41bd800b233a009402b823d14ae00544a18311065200a40608095143a0a94346849b099e1b9c3db8a250f3242d4319845712b500a600a823d128600940408841099e052c3db8a4b129e27143cc92c10c66115c0144081802a2952038c057047a002c8ce8015067233746a6888701e619c429782651372115c2c38ff1090e22dc188875d0c3d015e005919d002207c402b8e6f02be14dc8238cd11fee113c185827306524abc03889b90a41015e007800b2076004602b80150016210c0088465024604da008c0570016210c0738011062200544e1401180ae0ca4005884301ce0204011904f0ec20044273822a8103015c1948311002a017c22b800f019205848d58089069d015e010800b002a098c2b68898802b002c040801500ae0f440058025011e032409991bb142e116401084d108b603ac0578089063e041491b881a815f05a40078a3d149a286452881db01ca056c3ca875106a502862a1854714b1023e00a805707a2002c012800f0192023c4e58a3c811f003c0ed808f14ae2a6c5a6808901ca4a9c5b080a10e3e1d4438e845916e5028600790cd040207fc7178ad8811f003c0a787590f0e151c5268a192396294422c89688103098c00ac0810d42015c1e8802509a2116422d8635011e40241b98015027e003c17980ea811f020431a845b05c2003c0c7408185c6020202bc05703ca002c831408180160aaa038c76f19b9015e007800b0166015c188808f07a20094981823d14ae0284040893512a601c410440a187a2023c981823d147902061e8808f004a4c0c11e8a5700ae0c440a78a4d00e31d643c383d1011e0dec981823d004a295c88f854314b2116c02b912b00e2020431a87de80af003c0508057011e0f44005924b015e02ce00d903a815f285c09940a18036023c1e8800b001e40ec09a924a811f002c12e83d100fe002c0739303011d026e0078072811f478c005808d801e40ea03fc00b04c500ee08b80348073149c105402b814245a4650400b801e043401580d3001601a419688c90f963ff40cb808d011e043c089828104b6063485486a10c42009493e860907ae08b426c89370072200c89192390fae074c05a403980720ebc2444039895e2a2c7cb8ee91ef613fc7c7400b81a600ec0078069021e00ac140818d20ba009493e8727011a08bc07d80af00fe0f4453f80650072464c8d28d4b0f060664005403980fe01a4117800f01a6043c0158281031a009493e808d14fe044c086905d0de203ec0b388750136464c8d28039039d01fe01286a500d200ac01d872702260434087808f011a034c0078281031a009493e807f22da18243788463205605ac30e812f04d2073443a88af03222a2c257828b1a9502be0698069011e04340898025080a0b646f986a50c8101fe117822d0506433c1eb807f01020b646f9407f880a01f68bc82b4807700ac08781b30c3500ae069802b00d20234089810d03e601fc03e80af201209ec1e884d1021e003c316809b03a208bc07d895d007501fe089810d00d2023c01583d103a215ec26a84d103e6034c0468025026221d4168844b15be01fc20192b3027101fe13d81f3213619dc33c85670ba6051420e85210a06086c14a407d805613440f98069011a023c1e8857b01a60434089929700fe115403e812f24ee042c12c82fd04d101f6069802b00d2023c03e807f86e6078a03ec02b09a20f442bd8069011e07cc046929708b6115403e8311064e01fc8d580c880ff01ec03f800f01920d3c590407f8056134408783d10af609ec03d80fb001e032430a882d046901f606982e8805707cc0698069011a023c086811300fa07d405d807f0ad2497c015817d0262059423180b3209e11d40778069021a)) (q (ReplayFast.packedGroup 6 0x105c03140278192009c58f80210a8e28f2013c059004e003c0268b1902fe01b2010c04d1632009c02c800f00420f3c58a817f0191008658f8a4100b22c8c0268b19004e003c064817f162a0f3c58f8169010a2b143058021150a03742c580f90d96070c57a4021810a009c02c800f009a2c64064817f162a021c010815f0e621a842d086770172085407b800f0fd211e423a845b09ae03ac0e082f3190a01ca010c059001e013458c80c902fe2c54043815f0e62168401387e9001e116c0cf81d5015a03ac0108662810f0164007804d163203240bf81f8810b0164007804d163203240bf8b15010e0164013800f009a2c64064815b01ba027c22d80eb02820412026c02708b202cc0828153009a05ac30e802700b2003c06480850d861a8c1e780ab162a02bc54240b588b603aa059c02708b228f42a48b20815f163c82f86cb0e3e02bc0ff8327061901b61e78b14809b0134075810500b201b454280dd158a003c06481590282027a036c02700ae2c7c5208459004d015e35180aa809b1154013c051009a016458e8b21125a1ee436781e1001e0324013808500ae03e43cf80d701ba2a144268050804f032402c8b1d03c2003c0368027164246ec02b402780da28f402c8b1d03c2003c59180e90f721b3c08480dd150a009c2a38b1e811305040b78089035d02c60708e088157004485740a580221c8a029c03300a5027e0ec81788013143c004409b868206c2048c64f0aed022601b809e81070924092406d81060162031c51321760afc878404b80da0222020c01100a100fe0318041007d002e00782430016097413c80b3064e326a011c9e313de25144118a0e8017003c0058023091602fc268805d02a229640258a368017029403482790122026c0058126813708f4055817705fe026c0cd40a580360b8403482e3014a093486340a580d209348f88dc6804701a400d82d505c60b8405880228097007418889b50eba132c52589c5033a28ca011c00f238e08e4025800f238e0cec071831112d216940118aa5147a270c25680a48047329c01186510a0102c617082e305aa006c310800f238e08e2005c00b0e2902be00580c4815b002c058409b8016079a04cc00b0325025e0059048812b002c23b4093801624ca030c00b00c1024600589ec811f002c69f40898016465a040c00b11d501fe005890e80fb002c47d40718016245a035c00b124d019e00583da80b3002c488404b803a03b2024c1b50af1011e00580d0803f0b8c024824300b2011c8ff80450016025c009861b016214c416384d1003e0f6c03e8599009617dc28140498486016402384d109aa47fc0058097045e16dc03583db001e019c8cb807d00e611540b189b320460194024406b80161354023806b1c9a465c0c4805909a247fc0228097045e01c48c380f718ce1c9c43e91a101360684127407180161354023809280d7090c023825080b3011c26884d5001611dc00f841f0b96016427884e9039212a463d40598016025c02c82e304b501660058477083e135c02c804709aa025c393806b00260244038814507b603dc5ff40718cf227247588148808f007430d800b07a604ec00891ff008a025c117927309a2101422a815f02550116005845908ee016422d84d100e2011c022807d801e037a03cc01102e101c60058097012201ac480406f80221752032c15f04b5017e2d6887280bb002c92b40579faa1ee4367818a80ab00448ef405180160f7a027c343035500a60918464804f00444074025a30e0f5a009c025012e013c0088025003e489c01280970052004400985cd1f6e01b402882ed232e4c0c1dd800f08ca032c20280d4802700a401280970022477c12d83d3015a01ac8cb802720e6004485786890026477c39180250502096c14b8265045e1194065852110fa046c1608079107224e419a8be311a5009e01280970022096c03583d3050234fc0148463004e1542027c025015a00a4117804f266e003c15a88f714de2be40b0404f805201360088b4a8097172c03985ef01d500a601280970d4600a400890af0e460522014c029004a004435190af1a7e2b042db4029804a012c48380288097009404b821904b500a60088280802f015408c86a6802b077c06e804b06a5004e8b790ae802300542ca802900260f340e283cf0b6a009400f801d0afe15f41ee8011002e23a40968cad22a610d48254011802a009400e85950052004c1e680f5009e0264398801f0b6a0714008822d09e60f3c2be857f07ba05740269073183a45aa026c015009a00740148025003e0f3c02e85f51382017a027c0150b2a09fc026801d0052004c1e681b701e206fc3988069059a0a74037804f019d004e02b801d04c600542bf804d0aba0f3c2da85950052009400f8d3f07ba0574630801300bf017c0078d4a802700742da8015079e0134012813b003e157402b8d3f076e16542bf83dd02ba01c43b18013022a086c63080650052003c3c191a51a9606642fa893880e328443204065809a00a400e800f2599015e014804d001e041a024c783234a352c7bb8c910e2e3b82001c199082e000c3ea4015809a005400780292075005600e806904b608bc2da85b321ae00a4012801f0b4a003c8c98c91259a04ec03280e30f06352c39b8f750a5208c40c186211efe0a6c00a8405043601f2014c01d0052) (q (ReplayFast.packedGroup 6 0x65407e811d0bba013490140059b1a017c0024003802a374c01280728003006c01282e30a1a00740008003045e001c0068021020601040d18fe0801b386475d81030345001e171801d0002000c00b8021020603240b9822f006607dc381872b0e0e1b1c193831103660994928833f00ba0a0c2d782b906a21d440b9810303d200bc5cd8007001a02740444021803a00041178e691cca011c20b841d01d5005e00e8001002a09741cd8c491d650006012800105c6008401d800f0a2608bc01981f70dfe1dac397801f03d238ec7cb8f6119963e2c2df8d29023a0d740d18d650c32028c1d4805322b202442c28101032a005c01c403b9d2a385c3268eb880430004171822f006607dc38187d10e0e1b1c010803b061216b41718327065a0124328921d1cb900ee0218f8d030238fa010c22f000a01140c0805f0041000600a825d03664944141822f006607dc381872b000200ec1cd8db50206312472a403b858a49aa000c22f006607dc38187d105c60cb4193801504ba07fc000809900760b8c1178043058a003c03b403b800a194434e854300750006117801f0002010c02f8e88809f105c90740398c8600e2026c7050f921bfc39785bf05922f540ac804f013605041bf4045802a3fb40028e1724f2384a00fc045002a0b5400f4045802a21c201ac027005300541314027802a007e5ec8022802b006400a82110046095c00e801f00b647d404784e9048611ca010ce911f1601347c6401f802a08440118257003a00a402d84d10776461c00f800b0502494400791c701a900560148045012a00548bc8034802b00a41088023008a025490d8021001e0844011806d004e032401a832300aa00540354045812a011402b4035842201ec02c902309a200d202bc2e911921a8408f81a4805b0c4402e402b801e004a011ca5b00fe008c0828081001e01bc01380c903b643943ac90530186216c42b87510e8a1b4403182830d36018407c802d0352218c09e802b2359008e011807d00ad01fe01380c903b6008c007806f00ae048403ecc110169018e03780c9001e020401080dd004e076c87287590da203e202bc02700de29540408a5b09260412010c06314320084064807d00fe015c2a08a9c80ff01fc54c810508b62a54064805700fa0adc0ef8a9f038e05040668755034e1b843d14063845e015c2a38a1880bb0a1c031828919560172023ce191cc2055c73240418a2e42fc0d18fdd03323aea00cc00f05c2011c1708bd904c600643be903b0046020c0144019810a0b845ec8263014e40ec01183ad00320104041c45901050216804812681070b8422d86a105ce2fb47fe82bc80cf3ba484a8f7a80a30094702404b9c0e06646bc40438ca200f402184e305f10126025806700a2245402440798a1e01e203fc4c7005100ee028803b063a0122039cd7f1b9e365c0268d6880e3374c6bf90211b8d008e050806e80230044011406f8022295a036c01102d1019e008809280c7004403f405d802201c202dc01100cd015e0088a9a80ab00445b94051802226f2025c011168501260088af2807700445c840298022014200cc0130032371c01980251ef6194401484371eed00a60098019004a3dec3288dc70066143c0248f3b0bae0e6c7ba40258022017200cc01100ba0064075841325d100662028433085e108400c91f10026143c6e38f7b1ef200cc32885bd0bce1f9c384808a803310842178433080a004c2878069045e408c7bd8f790ca216f493a85e6802700646e8801300963e1c1f883971ef900661ce8f7d2012004e012800380223a5c02e8f95003638f40cc80030026105c1718f988027004c0b68eeb0a1a000c00c8e96800700440128e97002637447b881751dd60924286839b1f0e006c02e8e3d1f2a020c00181991f223e6401d8142804b0dbc009c069045e3a5c775803d249e004c775850d00d208bc74b91ff014e4a0400d8f991f2a38f420b81990033319416a8f62802700447be8e97073a2bbc6e884050252103c1cb8f911f0e324c268845f0bc10046012800f0022004c0308dd10052372c2a980190b4a365c2dc8a60805300a41e180548053009404680a700aa1654037805500ae0f3c0098029065d015e02a83c3004a023202ac019002220ca016c0db0211009600980688033004c034800b05de003c00d924b2376004e009824304c6002c009c00f002600640168057045e00442d283d707160dbc09380631aca3ddc1ce8dca802700b402b801304ae009200cc019005a06b402b8055014a0f5c68d89e500b6451c84b402d802201b4007802d00e6374400c839b1f0d01ce0428073001e01b411785a5010e025c1cd8f811aca3b8a04bcdcb1aca365a043c01900590216016800f00da35a41cd80191c6d01ce0088250805b01b4007802d00e6018e1e1903a805b003c008806d06de0e2c11785a500c61014042839d005902161178f771aca049a031c063014a0bac1eb407787363e22036c00f0022018c03b828100de08bc2d2801305c20214232840500da0b8c2a684f10ad203541dd8d2b234a464c26282e4810b0a0404b806d0ad2053203cc1990ca214ea03bc59500e70f5c031c01100f21644031806d811e4402031c28104ba135c14c8a8f12f100d619e836913ba01dc20a80351115016602c800f1ecd0136328804c80b3031c8048206809b) (ReplayFast.packedGroup 4 0x460064007800505c60034002801d0026007c0008011004e0094018801b002e002c16a8003002900060068005003a004c00f80010036002c16a8037002a00940018016800300740098311003e008400085cd0011001600f82630222002c053802104b608bc00080652606111c1e18005000e2c94207802511ed008e007806100d20042004c02303660b54005826500120052000c0012325009e00081268047000462b402180023b8200fc0011cd5005e0008ee8802b000476e40118002365a006c0011dd9002e0008e1e800f0004772400580023b9a001c41700f100060018001003a009a001c035001e001400c800b05c6000a002c0010045000e009824d00050006014801d0056006400582e3045e0054000803f1b061c1c3b38005002a003c0384005873a0004171822f002a001c00283ad1b8216b45c7802c800b00041178015007e360c38187d1000a010c0128513003a00546f18067205e26ec0164007801e38d2002ce8d1c1e16b408181b304ca00b2000c019003608bc00a8001003a001458587070db2363c01e801f1bb204746bb82e30162013c0284005803608bc03a8001002a09740ff8327065a0c4417180030b5a06cc04c80110092099402e80250b5a1c0c3e88513045e007c00a8005009619446ba8dd70152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30834 : (runProg 6 (evenMask 217) (s30834,get4 s30834 0) p30834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h52 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30834 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),Z922,Z922⟩,⟨Z2134,Z6067,Z2134,Z2134⟩,⟨(R u63 Z3025 63),Z6872,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u36 Z150 36),(R Z4428 u96 96),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5451 u93 93),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2342,(R Z6230 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3259 127),Z7074,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z364,Z4810,Z364,Z364⟩,⟨Z1376,(R (R (R Z5674 u38 38) u93 93) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2538 113),Z6487,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z7253 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4995 u76 76) u93 93),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u36 Z1774 36),Z5847,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6735,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3680,(R Z7531 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4064 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z5220,Z961,Z961⟩,⟨(R u108 Z2166 108),Z6110,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,(R Z6905 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z200 1),(R Z4548 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),Z5486,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2370 u38 38),Z6290,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3296 127),Z7109,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4870 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1412,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1412,Z1412⟩,⟨(R (R Z2593 u82 82) u116 116),Z6566,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3540,(R Z7292 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1871,Z5957,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6756 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,Z7611,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4140 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u52 Z979 52),(R Z5261 u96 96),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R Z2211 u44 44),Z6147,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3138 63),Z6965,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z249,Z4652,Z249,Z249⟩,⟨Z1235,(R Z5595 u93 93),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6367 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z7161,Z3372,Z3372⟩⟩,⟨⟨Z472,(R (R Z4914 u76 76) u78 78),Z472,Z472⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5750 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 (R u36 Z2661 36) 52),Z6614,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,⟨Z3578,Z7422,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z749 79),(R Z5058 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),Z5992,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),Z6792,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3765,Z7740,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4232,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5296,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6194 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3237 63),Z7025,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5634,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2515 49),Z6412,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R (R Z7205 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4954 u76 76) u93 93),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5804 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6713,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z7497 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z767 15),(R Z5120 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z6026,Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z6823,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3842,Z7817,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,(R Z5180 u78 78),Z937,Z937⟩,⟨Z2142,Z6079,Z2142,Z2142⟩,⟨(R u63 Z3036 63),Z6883,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u36 Z161 36),Z4460,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1135,(R Z5458 u96 96),Z1135,Z1135⟩,⟨Z2347,Z6246,Z2347,Z2347⟩,⟨Z3264,(R Z7082 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4829 u38 38) u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1389,(R (R (R (R Z5679 u38 38) u93 93) u102 102) u126 126),Z1389,Z1389⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6536,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3496,(R Z7261 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,Z5860,Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6740,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3688,(R Z7538 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z5241,Z966,Z966⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨(R u52 Z3086 52),(R Z6913 u82 82),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4596 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1189,(R Z5493 u126 126),Z1189,Z1189⟩,⟨(R (R Z2395 u102 102) u126 126),Z6302,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3318,Z7131,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4875 u38 38) u102 102) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1424 90),(R Z5730 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6572,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3546,(R Z7316 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z732 15),(R Z5033 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R Z5961 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2863,(R Z6763 u82 82),Z2863,Z2863⟩,⟨Z3745,Z7632,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4168 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,(R Z5266 u96 96),Z984,Z984⟩,⟨(R u108 Z2218 108),Z6156,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3175 u93 93) u126 126),Z6978,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4684,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1260 u26 26),(R Z5602 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6379 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3380,Z7172,Z3380,Z3380⟩⟩,⟨⟨(R Z484 u26 26),(R Z4922 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5791 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6623,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3593,Z7453,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z754 79),(R Z5066 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2009 104),Z5998,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),(R Z6797 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,Z7765,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4247,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5307,Z1038,Z1038⟩,⟨Z2300,(R Z6199 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3242 63),Z7036,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4773 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5639,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2526 113),Z6436,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R (R Z7211 u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z556 79),(R Z4962 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,(R (R Z5808 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R Z6717 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R Z7503 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5136 u78 78) u93 93),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2104,(R Z6034 u82 82),Z2104,Z2104⟩,⟨(R Z2991 u26 26),Z6844,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3854,Z7851,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R Z5192 u78 78) u126 126),Z941,Z941⟩,⟨Z2146,Z6088,Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z6892,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4492 u93 93),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1153,(R (R Z5463 u96 96) u126 126),Z1153,Z1153⟩,⟨Z2354,Z6258,Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R Z7087 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1394,(R Z5705 u93 93),Z1394,Z1394⟩,⟨(R u49 Z2547 49),Z6546,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,(R Z7268 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5008 u76 76) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1814 u100 100),(R Z5872 u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),Z6747,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3704,(R Z7555 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4095 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z5246 u126 126),Z971,Z971⟩,⟨(R u108 Z2176 108),Z6132,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3107 108),Z6938,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4610 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1199,Z5504,Z1199,Z1199⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6327,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3324,Z7141,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z447 65),(R Z4902 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,(R (R Z5737 u96 96) u126 126),Z1464,Z1464⟩,⟨(R u113 Z2633 113),Z6586,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3555,Z7384,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5041 u76 76) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5970,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2883 u40 40),Z6777,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3756,Z7651,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R Z4206 u93 93),Z88,Z88⟩,⟨(R u52 Z988 52),(R (R Z5279 u38 38) u102 102),(R u52 Z988 52),(R u52 Z988 52)⟩,⟨Z2230,(R Z6171 u82 82),Z2230,Z2230⟩,⟨Z3194,Z7000,Z3194,Z3194⟩⟩,⟨⟨(R u86 Z276 86),(R Z4720 u126 126),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1277,(R (R Z5607 u96 96) u126 126),Z1277,Z1277⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6388 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3397,(R Z7184 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4928 u38 38) u76 76) u102 102),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1629 u30 30),(R (R (R Z5795 u38 38) u102 102) u126 126),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2705 49),Z6660,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3614,Z7464,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5091 u78 78) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2065 104),Z6008,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),(R Z6804 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3813,Z7783,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4327 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R Z5311 u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2326,(R Z6210 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R Z7045 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4781,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,Z5650,Z1355,Z1355⟩,⟨(R u113 Z2530 113),Z6447,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7225 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z568,(R (R Z4980 u76 76) u96 96),Z568,Z568⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5813 u38 38) u102 102) u126 126),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2774 u38 38),Z6723,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3651,(R Z7510 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5146 u78 78) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2109,(R Z6046 u88 88),Z2109,Z2109⟩,⟨Z3005,Z6852,Z3005,Z3005⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,(R (R Z5213 u38 38) u102 102),Z951,Z951⟩,⟨Z2156,(R Z6102 u82 82),Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z6899,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4520 u38 38) u96 96) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1168,(R (R Z5477 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2361,Z6271,Z2361,Z2361⟩,⟨(R u63 Z3272 63),(R Z7094 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4857 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1402,Z1402⟩,⟨(R u49 Z2551 49),Z6555,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3522,(R Z7281 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z689,(R (R (R Z5021 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨(R u36 Z1822 36),Z5915,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2846 127),(R Z6751 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,(R Z7566 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4116 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z975,(R Z5255 u93 93),Z975,Z975⟩,⟨Z2180,Z6138,Z2180,Z2180⟩,⟨(R Z3119 u116 116),(R Z6953 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4620 u38 38) u102 102) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1203 u22 22),(R Z5508 u126 126),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6354 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3342,Z7148,Z3342,Z3342⟩⟩,⟨⟨Z455,(R (R Z4908 u76 76) u78 78),Z455,Z455⟩,⟨(R Z1470 u30 30),(R (R Z5742 u96 96) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2645 u116 116),Z6595,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3572,(R Z7399 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z745 79),(R Z5052 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z5982,Z1923,Z1923⟩,⟨Z2912,Z6785,Z2912,Z2912⟩,⟨Z3761,Z7683,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4218 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5283 u38 38) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2274 108),(R (R Z6178 u82 82) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3201 u30 30),Z7008,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1318 90),(R (R Z5622 u38 38) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2509 49),(R Z6399 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7198 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z518 15),(R Z4933 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5800 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6694,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,Z7484,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z763 15),(R Z5099 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6016,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2961,Z6816,Z2961,Z2961⟩,⟨Z3823,Z7804,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z139,Z4356,Z139,Z139⟩,⟨(R u94 (R u86 Z1110 86) 94),Z5439,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2338,(R Z6220 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R Z7052 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z349,(R Z4802 u96 96),Z349,Z349⟩,⟨Z1366,(R (R Z5659 u93 93) u96 96),Z1366,Z1366⟩,⟨(R u113 Z2534 113),Z6458,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,(R Z7234 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z587 u44 44),(R Z4988 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1763 u102 102),Z5824,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6730,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3665,(R Z7525 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5160 u38 38) u78 78) u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2116,Z6055,Z2116,Z2116⟩,⟨(R Z3012 u126 126),Z6859,(R Z3012 u126 126),(R Z3012 u126 126)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R Z5169 u78 78),Z934,Z934⟩,⟨Z2135,Z6070,Z2135,Z2135⟩,⟨(R u63 Z3030 63),Z6873,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z158,(R (R Z4436 u38 38) u102 102),Z158,Z158⟩,⟨Z1129,(R Z5452 u93 93),Z1129,Z1129⟩,⟨Z2343,Z6234,Z2343,Z2343⟩,⟨(R u127 Z3260 127),Z7078,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z365,Z4811,Z365,Z365⟩,⟨Z1381,(R (R (R Z5676 u38 38) u93 93) u102 102),Z1381,Z1381⟩,⟨(R u113 Z2540 113),Z6490,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7255 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z618,(R (R Z4999 u76 76) u93 93),Z618,Z618⟩,⟨Z1783,(R Z5849 u126 126),Z1783,Z1783⟩,⟨Z2806,Z6736,Z2806,Z2806⟩,⟨Z3683,(R Z7533 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4072 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,(R Z5221 u126 126),Z963,Z963⟩,⟨Z2167,(R Z6114 u88 88),Z2167,Z2167⟩,⟨(R u52 Z3073 52),(R Z6907 u82 82),(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4592 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,Z5490,Z1181,Z1181⟩,⟨(R Z2373 u38 38),(R Z6294 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3298 127),Z7114,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4872 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1413,(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),Z1413,Z1413⟩,⟨Z2594,Z6568,Z2594,Z2594⟩,⟨Z3542,Z7299,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),Z5958,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R Z6758 u82 82),Z2855,Z2855⟩,⟨Z3735,Z7622,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4144 u78 78) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z980 52),(R Z5262 u96 96),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2212 u44 44),Z6148,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z6970,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z258,Z4659,Z258,Z258⟩,⟨Z1248,(R Z5596 u93 93),Z1248,Z1248⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6370 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,Z7162,Z3375,Z3375⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4917 u76 76) u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5751 u96 96) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u36 Z2664 36) 52),Z6615,(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨Z3579,Z7426,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z750 79),(R Z5060 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2004 104),Z5994,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2930 49),(R Z6793 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3769,Z7755,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4238,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5297 u126 126),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6195 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3238 63),Z7026,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4765 u78 78),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5635,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2518 49),Z6414,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3436,(R (R Z7206 u82 82) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4955 u76 76) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5805 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6714 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R Z7499 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z768 15),(R Z5124 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2084,Z6027,Z2084,Z2084⟩,⟨(R Z2988 u26 26),Z6825,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3847,Z7838,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R Z5187 u78 78),Z938,Z938⟩,⟨Z2143,Z6085,Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R Z6884 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z162,Z4464,Z162,Z162⟩,⟨Z1136,(R Z5460 u96 96),Z1136,Z1136⟩,⟨Z2348,Z6254,Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R Z7083 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4835,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1390,(R Z5683 u93 93),Z1390,Z1390⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6538,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3498,(R Z7263 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5004 u76 76) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1809,Z5869,Z1809,Z1809⟩,⟨(R u63 Z2815 63),Z6742,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R Z7542 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,Z5243,Z967,Z967⟩,⟨(R u108 Z2173 108),Z6122,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u52 Z3089 52),(R Z6915 u82 82),(R u52 Z3089 52),(R u52 Z3089 52)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4600 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,Z5496,Z1190,Z1190⟩,⟨(R (R Z2396 u78 78) u102 102),Z6310,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3320,Z7133,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),Z4886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1429,(R (R Z5731 u96 96) u126 126),Z1429,Z1429⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6578,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3547,Z7331,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z735 15),(R Z5038 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z5962 u82 82),Z1897,Z1897⟩,⟨(R u52 Z2870 52),(R Z6765 u88 88),(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3746,Z7643,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 Z985 52),(R (R Z5267 u96 96) u126 126),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R u108 Z2219 108),Z6163,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3182,Z6981,Z3182,Z3182⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4692 u126 126),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1264 90),(R Z5604 u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2477 u44 44),(R Z6385 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3392,(R (R Z7174 u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z485 u26 26),(R Z4924 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1623,(R (R Z5792 u38 38) u102 102),Z1623,Z1623⟩,⟨(R u52 Z2669 52),Z6626,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3595,Z7455,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z755 79),(R Z5069 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2010 104),Z5999,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2946 113),(R Z6798 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3794,Z7768,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4250 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),Z5308,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2317,(R Z6202 u82 82),Z2317,Z2317⟩,⟨(R u63 Z3247 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4775 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5640,Z1341,Z1341⟩,⟨(R u113 Z2527 113),Z6442,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R (R Z7213 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z557 79),(R Z4963 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1727 36),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2753,Z6719,Z2753,Z2753⟩,⟨Z3642,(R Z7504 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2105,(R Z6035 u82 82),Z2105,Z2105⟩,⟨Z2994,Z6846,Z2994,Z2994⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,Z5209,Z948,Z948⟩,⟨Z2153,Z6094,Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z6893,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4517 u38 38) u96 96) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1154,(R (R Z5473 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2355,Z6262,Z2355,Z2355⟩,⟨(R u63 Z3269 63),(R Z7089 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4852 u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1399,(R (R Z5707 u93 93) u126 126),Z1399,Z1399⟩,⟨(R u49 Z2548 49),Z6547,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R Z7270 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z5009 u76 76) u96 96),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1815 u100 100),Z5879,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6748 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3706,(R Z7556 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4104 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R (R Z5247 u93 93) u96 96),Z972,Z972⟩,⟨(R u108 Z2177 108),Z6134,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3109 108),(R Z6947 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4613 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R Z5505 u126 126),Z1200,Z1200⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6342,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z449 65),(R Z4903 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,(R Z5739 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,Z7393,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z742 79),(R Z5043 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R Z5974 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2888 104),(R Z6779 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3758,Z7654,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4208 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u52 Z989 52),(R (R Z5280 u38 38) u102 102),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2241,(R Z6174 u82 82),Z2241,Z2241⟩,⟨Z3198,Z7001,Z3198,Z3198⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4733 u76 76) u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1287 u93 93),(R (R Z5618 u38 38) u102 102),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u104 Z2494 104),(R Z6394 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3412,(R Z7186 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z512,(R Z4929 u76 76),Z512,Z512⟩,⟨(R Z1630 u30 30),(R (R Z5796 u38 38) u102 102),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2706 49),Z6666,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,Z7466,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2066 104),Z6013,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2955 113),(R Z6805 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3814,Z7785,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4328 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R Z5432 u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2328,(R Z6211 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3251 127),(R Z7047 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4782,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,(R Z5651 u126 126),Z1356,Z1356⟩,⟨(R u113 Z2531 113),Z6448,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7226 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z576,(R (R (R Z4982 u38 38) u76 76) u102 102),Z576,Z576⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5814 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2775 u22 22),Z6725,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3654,(R Z7511 u88 88),Z3654,Z3654⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2110,(R Z6047 u88 88),Z2110,Z2110⟩,⟨(R u90 Z3006 90),Z6854,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4052 u76 76) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,Z5215,Z952,Z952⟩,⟨(R u108 Z2163 108),(R Z6103 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),Z6900,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,(R Z4524 u96 96),Z194,Z194⟩,⟨(R Z1176 u88 88),(R (R Z5478 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2364,Z6278,Z2364,Z2364⟩,⟨(R u63 Z3273 63),Z7101,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4858 u96 96) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1403,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1403,Z1403⟩,⟨(R u113 Z2572 113),Z6556,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3524,(R Z7282 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5022 u38 38) u76 76) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5938,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u127 Z2847 127),(R Z6752 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3721,Z7577,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4122 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R (R Z5257 u93 93) u126 126),Z976,Z976⟩,⟨Z2182,Z6139,Z2182,Z2182⟩,⟨Z3124,(R Z6955 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z239 65),Z4636,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1204 u22 22),(R (R Z5587 u93 93) u96 96),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3345,Z7150,Z3345,Z3345⟩⟩,⟨⟨Z459,(R (R (R Z4909 u76 76) u78 78) u93 93),Z459,Z459⟩,⟨(R Z1471 u30 30),(R Z5747 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u52 Z2652 52),Z6598,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3574,(R Z7401 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z746 79),(R Z5054 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z5983,Z1977,Z1977⟩,⟨(R u49 Z2917 49),Z6787,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3762,Z7684,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4219 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z5284 u38 38) u102 102) u126 126),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2280 108),(R (R Z6179 u82 82) u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3203 u30 30),Z7012,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4748 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5623 u38 38) u102 102),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2510 49),Z6402,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R Z7200 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z519 15),(R Z4934 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z6695,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,Z7488,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z764 15),(R Z5100 u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6022,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2965,Z6817,Z2965,Z2965⟩,⟨Z3830,Z7807,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4360,Z141,Z141⟩,⟨(R u94 (R u86 Z1111 86) 94),Z5440,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2339,(R Z6225 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3256 127),Z7064,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z353,(R (R Z4804 u38 38) u102 102),Z353,Z353⟩,⟨Z1369,(R (R Z5660 u93 93) u96 96),Z1369,Z1369⟩,⟨(R u113 Z2535 113),Z6459,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R Z7236 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z588 u44 44),(R Z4989 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,Z5835,Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6731 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3666,(R Z7527 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5161 u38 38) u78 78) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2130,Z6062,Z2130,Z2130⟩,⟨Z3018,Z6861,Z3018,Z3018⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z5174 u78 78),Z935,Z935⟩,⟨Z2136,Z6071,Z2136,Z2136⟩,⟨(R u63 Z3031 63),Z6879,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u36 Z159 36),Z4444,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1130,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1130,Z1130⟩,⟨Z2344,(R Z6238 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3261 127),Z7080,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4812 u126 126),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1382,(R (R (R Z5677 u38 38) u93 93) u102 102),Z1382,Z1382⟩,⟨Z2541,Z6534,Z2541,Z2541⟩,⟨Z3493,(R Z7256 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5000 u76 76) u93 93),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1785,(R Z5851 u126 126),Z1785,Z1785⟩,⟨(R u63 Z2808 63),Z6738,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3684,(R Z7535 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4080 u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z964,(R Z5236 u96 96),Z964,Z964⟩,⟨Z2169,(R Z6115 u88 88),Z2169,Z2169⟩,⟨(R u52 Z3080 52),(R Z6909 u82 82),(R u52 Z3080 52),(R u52 Z3080 52)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4593 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1187,Z5491,Z1187,Z1187⟩,⟨(R Z2374 u38 38),(R Z6295 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7117,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4873 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,(R Z5728 u96 96),Z1414,Z1414⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6570,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3543,(R Z7308 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),Z5959,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,(R Z6760 u82 82),Z2859,Z2859⟩,⟨Z3739,Z7628,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4156 u38 38) u78 78) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R Z5264 u96 96),Z982,Z982⟩,⟨(R Z2214 u44 44),Z6154,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z6972,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4664,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1256 u26 26),(R (R (R Z5599 u38 38) u96 96) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6371 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3376,Z7168,Z3376,Z3376⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4918 u76 76) u78 78),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5752 u96 96) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2665 52),Z6616,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3589,Z7444,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5062 u78 78) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2006 104),Z5995,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),(R Z6794 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3771,Z7758,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z113,Z4240,Z113,Z113⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6196 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3239 63),Z7032,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1330 90),Z5636,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R (R Z7207 u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5806 u38 38) u102 102) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z6715,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7500 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z793 79),(R Z5125 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2095,Z6030,Z2095,Z2095⟩,⟨(R Z2989 u26 26),Z6828,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3848,Z7839,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3902 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z939,(R Z5188 u78 78),Z939,Z939⟩,⟨Z2144,Z6086,Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R Z6887 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z173,(R Z4468 u126 126),Z173,Z173⟩,⟨Z1141,(R Z5461 u96 96),Z1141,Z1141⟩,⟨Z2351,Z6255,Z2351,Z2351⟩,⟨(R u63 Z3266 63),(R Z7085 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4840 u38 38) u93 93) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1392,(R Z5689 u93 93),Z1392,Z1392⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6539,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3500,(R Z7264 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5005 u76 76) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),(R Z5870 u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2824 63),Z6744,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3701,(R Z7545 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4088 u38 38) u76 76) u102 102),Z35,Z35⟩,⟨Z969,Z5244,Z969,Z969⟩,⟨(R u108 Z2174 108),Z6130,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3094 u44 44),(R Z6916 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4604 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1191,Z5497,Z1191,Z1191⟩,⟨(R (R Z2397 u78 78) u126 126),Z6314,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨Z3321,Z7136,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z441 65),Z4891,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1435 90),(R Z5735 u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3550,Z7353,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z737 15),(R Z5039 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R Z5963 u82 82),Z1911,Z1911⟩,⟨(R u52 Z2872 52),Z6767,(R u52 Z2872 52),(R u52 Z2872 52)⟩,⟨Z3747,Z7646,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z986 52),(R (R Z5277 u38 38) u102 102),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u108 Z2223 108),Z6166,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3183,Z6992,Z3183,Z3183⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4704,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),(R Z5605 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2478 u40 40),(R Z6386 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3394,(R Z7176 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4925 u76 76) u93 93),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1624,(R (R Z5793 u38 38) u102 102),Z1624,Z1624⟩,⟨Z2700,Z6628,Z2700,Z2700⟩,⟨Z3596,Z7459,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z757 79),(R Z5070 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,Z6006,Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R Z6800 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3797,Z7770,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4252 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R Z5309 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2318,(R Z6203 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R Z7043 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4777,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z5647,Z1343,Z1343⟩,⟨(R u113 Z2528 113),Z6445,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,(R (R Z7214 u82 82) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z562 u76 76),(R Z4964 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1737 u38 38),(R (R Z5811 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2755,Z6721,Z2755,Z2755⟩,⟨Z3647,(R Z7506 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5144 u78 78) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,Z6038,Z2107,Z2107⟩,⟨(R u90 Z2995 90),Z6847,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,(R Z5210 u93 93),Z949,Z949⟩,⟨Z2154,Z6095,Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6895,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4518 u38 38) u96 96) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1155,(R (R Z5474 u38 38) u102 102),Z1155,Z1155⟩,⟨Z2358,Z6264,Z2358,Z2358⟩,⟨(R u63 Z3270 63),(R Z7091 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4853 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1400,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2549 49),Z6548,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,(R Z7271 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z676,(R (R Z5010 u76 76) u96 96),Z676,Z676⟩,⟨Z1817,(R Z5887 u82 82),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6749 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3716,(R Z7562 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R (R (R Z5249 u38 38) u93 93) u102 102),Z973,Z973⟩,⟨(R u108 Z2178 108),Z6135,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3113 108),(R Z6949 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4615 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z5506,Z1201,Z1201⟩,⟨Z2401,Z6346,Z2401,Z2401⟩,⟨Z3326,Z7144,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4904 u76 76) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1468 u30 30),(R Z5740 u96 96),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2635 113),Z6588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,Z7394,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z743 79),(R Z5044 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R Z5975 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2899 104),Z6783,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3759,Z7656,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4210 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z990 52),(R (R Z5281 u38 38) u102 102),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R u108 Z2269 108),(R Z6175 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3199 u30 30),Z7005,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4736 u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5619 u38 38) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6395 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3415,(R (R Z7188 u82 82) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z513 15),(R Z4930 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1631,(R (R Z5798 u38 38) u102 102),Z1631,Z1631⟩,⟨(R u49 Z2707 49),Z6667,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,Z7467,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z761 15),(R Z5095 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2076 104),Z6014,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2956 113),Z6812,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3816,Z7793,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4334 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1059 86),(R (R Z5434 u38 38) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2329,(R Z6218 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3252 127),(R Z7049 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4783 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1362,(R (R (R (R Z5654 u38 38) u93 93) u96 96) u102 102),Z1362,Z1362⟩,⟨(R u113 Z2532 113),Z6454,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R Z7228 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z579,(R Z4984 u76 76),Z579,Z579⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5815 u38 38) u102 102) u126 126),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6727,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3656,(R Z7522 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5158 u38 38) u78 78) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2112,Z6050,Z2112,Z2112⟩,⟨(R u90 Z3007 90),Z6855,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4054 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,Z5218,Z953,Z953⟩,⟨(R u108 Z2164 108),(R Z6104 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),(R Z6901 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4527 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1177 u88 88),(R (R Z5479 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2367,Z6280,Z2367,Z2367⟩,⟨(R u63 Z3274 63),Z7106,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4868 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2573 113),Z6562,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,(R Z7288 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z693,(R (R (R Z5023 u38 38) u76 76) u102 102),Z693,Z693⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5954,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u127 Z2849 127),(R Z6754 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3722,Z7596,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4124 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z977 52),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2187,Z6140,Z2187,Z2187⟩,⟨(R u63 Z3127 63),(R Z6957 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z244,Z4640,Z244,Z244⟩,⟨(R Z1205 u22 22),(R (R (R Z5589 u38 38) u93 93) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,Z7151,Z3352,Z3352⟩⟩,⟨⟨Z460,(R (R (R Z4910 u76 76) u78 78) u96 96),Z460,Z460⟩,⟨Z1553,(R Z5748 u96 96),Z1553,Z1553⟩,⟨(R u52 (R u36 Z2653 36) 52),Z6607,(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩,⟨Z3575,(R Z7403 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5055 u76 76) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1998 u40 40),Z5990,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2920 49),Z6789,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3763,Z7737,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4220 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5294,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6182 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3233 63),Z7015,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4751 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R (R Z5624 u38 38) u102 102) u126 126),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2511 49),Z6410,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R (R Z7202 u82 82) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z529 15),(R Z4935 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5802 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),Z6700,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z7491 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5116 u78 78) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6023,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2977,Z6819,Z2977,Z2977⟩,⟨Z3831,Z7813,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z146,(R Z4368 u126 126),Z146,Z146⟩,⟨(R u86 Z1112 86),(R (R (R Z5445 u38 38) u93 93) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2340,(R Z6226 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3257 127),Z7066,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z356,Z4806,Z356,Z356⟩,⟨Z1370,(R (R Z5661 u93 93) u96 96),Z1370,Z1370⟩,⟨(R u113 Z2536 113),Z6470,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z7248 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4991 u76 76) u93 93) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u36 Z1770 36),Z5839,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u86 Z2783 86),Z6733,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3668,(R Z7529 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5162 u38 38) u78 78) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2131,Z6063,Z2131,Z2131⟩,⟨(R u63 Z3023 63),Z6862,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R Z5175 u78 78),Z936,Z936⟩,⟨Z2141,Z6078,Z2141,Z2141⟩,⟨(R u63 Z3035 63),Z6880,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u36 Z160 36),Z4456,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1132,(R Z5457 u96 96),Z1132,Z1132⟩,⟨Z2345,Z6242,Z2345,Z2345⟩,⟨(R u127 Z3263 127),Z7081,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4827 u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1388,(R (R (R Z5678 u38 38) u93 93) u102 102),Z1388,Z1388⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6535,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3495,(R Z7259 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5001 u76 76) u93 93) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1791,Z5857,Z1791,Z1791⟩,⟨(R u63 Z2811 63),Z6739,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3686,(R Z7537 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z965,(R (R Z5238 u38 38) u102 102),Z965,Z965⟩,⟨Z2170,Z6118,Z2170,Z2170⟩,⟨(R u52 Z3082 52),(R Z6911 u82 82),(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4594 u38 38) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1188,Z5492,Z1188,Z1188⟩,⟨Z2375,Z6298,Z2375,Z2375⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4874 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1422 90),(R Z5729 u96 96),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6571,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3545,(R Z7310 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z731 15),(R Z5032 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z5960,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u52 Z2860 52),(R Z6762 u82 82),(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3742,Z7629,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u52 Z983 52),(R Z5265 u96 96),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u108 Z2217 108),Z6155,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),Z6976,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4680,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1259 u26 26),(R Z5601 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2454,(R Z6378 u88 88),Z2454,Z2454⟩,⟨Z3378,Z7169,Z3378,Z3378⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4919 u76 76) u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5789 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6622,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,⟨Z3591,Z7445,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5064 u38 38) u78 78) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2007 104),Z5996,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),(R Z6796 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,Z7764,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4244,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,Z5300,Z1037,Z1037⟩,⟨Z2295,(R Z6198 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z7033,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4772 u93 93),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5637 u126 126),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2525 113),Z6426,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3439,(R (R Z7209 u82 82) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z555 79),(R Z4959 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5807 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6716,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R Z7502 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2102,Z6031,Z2102,Z2102⟩,⟨(R Z2990 u26 26),Z6842,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3849,Z7842,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5190 u78 78),Z940,Z940⟩,⟨Z2145,Z6087,Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z6891,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z179,(R (R (R Z4480 u38 38) u93 93) u102 102),Z179,Z179⟩,⟨Z1148,(R Z5462 u96 96),Z1148,Z1148⟩,⟨Z2352,Z6256,Z2352,Z2352⟩,⟨(R u63 Z3267 63),(R Z7086 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4846 u93 93),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1393,(R Z5702 u93 93),Z1393,Z1393⟩,⟨(R u49 Z2546 49),Z6540,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3501,(R Z7266 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5006 u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),(R Z5871 u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6746,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,(R Z7553 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4092 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,Z5245,Z970,Z970⟩,⟨(R u108 Z2175 108),Z6131,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3100 108),Z6937,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4608 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1192,Z5503,Z1192,Z1192⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6318,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3323,Z7137,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z446 65),Z4901,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5736 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7376,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z738 15),(R Z5040 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1912,Z5966,Z1912,Z1912⟩,⟨(R u52 Z2877 52),Z6775,(R u52 Z2877 52),(R u52 Z2877 52)⟩,⟨Z3749,Z7648,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4204,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z987,(R (R Z5278 u38 38) u102 102),Z987,Z987⟩,⟨(R u108 Z2224 108),(R Z6170 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3188,Z6997,Z3188,Z3188⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4712,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1271 90),(R Z5606 u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6387 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3395,(R Z7180 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4926 u76 76) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1627 u30 30),(R (R Z5794 u38 38) u102 102),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2701 49),Z6659,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,Z7462,Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z5072 u78 78) u126 126),Z758,Z758⟩,⟨(R u104 Z2064 104),Z6007,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),(R Z6802 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3810,Z7774,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4324 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z5310,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2319,(R Z6204 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z7044 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4780,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1345,Z5648,Z1345,Z1345⟩,⟨(R u113 Z2529 113),Z6446,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R Z7223 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z567,(R (R Z4979 u76 76) u93 93),Z567,Z567⟩,⟨Z1758,(R (R Z5812 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2764,Z6722,Z2764,Z2764⟩,⟨Z3649,(R Z7508 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5145 u78 78) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,Z6042,Z2108,Z2108⟩,⟨(R u90 Z3001 90),Z6848,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,(R Z5211 u96 96),Z950,Z950⟩,⟨Z2155,Z6098,Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z6897,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4519 u38 38) u96 96) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1167,(R (R Z5475 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2360,Z6270,Z2360,Z2360⟩,⟨(R u63 Z3271 63),(R Z7093 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z406,(R Z4856 u96 96),Z406,Z406⟩,⟨Z1401,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2550 49),Z6554,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,(R Z7279 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z682,(R (R (R Z5011 u76 76) u96 96) u126 126),Z682,Z682⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5891,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u127 Z2841 127),(R (R Z6750 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3718,(R Z7563 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4112 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z974 52),(R Z5254 u93 93),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2179,Z6136,Z2179,Z2179⟩,⟨(R u108 Z3116 108),(R Z6950 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4616 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1202,(R Z5507 u126 126),Z1202,Z1202⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,Z7146,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4906 u76 76) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1469 u30 30),(R Z5741 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2636 113),Z6594,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,Z7397,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z744 79),(R Z5051 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5978,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6784,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3760,Z7674,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4217 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R (R Z5282 u38 38) u102 102),Z1004,Z1004⟩,⟨(R u108 Z2271 108),(R (R Z6177 u82 82) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3200 u30 30),Z7007,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z300,(R (R Z4740 u76 76) u96 96),Z300,Z300⟩,⟨(R u90 Z1317 90),(R (R Z5621 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6398 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3417,(R Z7194 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z517 15),(R Z4932 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1659,(R (R Z5799 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,Z7475,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z762 15),(R Z5098 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6015,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6814,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3817,Z7796,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4336 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1075 u93 93),Z5436,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2330,(R Z6219 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3253 127),(R Z7051 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4800,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R (R Z5656 u93 93) u96 96),Z1364,Z1364⟩,⟨(R u113 Z2533 113),Z6455,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R Z7229 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z586,(R Z4987 u76 76),Z586,Z586⟩,⟨(R Z1762 u100 100),(R (R (R Z5816 u38 38) u102 102) u126 126),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6729,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3661,(R Z7523 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5159 u38 38) u78 78) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2113,Z6054,Z2113,Z2113⟩,⟨(R u90 Z3011 90),Z6857,(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4056 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5219,Z960,Z960⟩,⟨(R u108 Z2165 108),Z6106,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3068,(R (R Z6903 u82 82) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z199 1),(R Z4544 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1179 u88 88),(R (R (R Z5480 u38 38) u102 102) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2369 u38 38),Z6286,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3295 127),Z7108,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4869 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1411,Z1411⟩,⟨(R u113 Z2575 113),Z6563,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,(R Z7289 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5955,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R Z6755 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3724,Z7604,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z978,(R Z5260 u96 96),Z978,Z978⟩,⟨Z2189,Z6146,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z6958 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z247,(R Z4648 u126 126),Z247,Z247⟩,⟨(R Z1208 u22 22),(R Z5591 u93 93),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6366 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩,⟨⟨Z470,(R (R (R (R Z4912 u38 38) u76 76) u78 78) u102 102),Z470,Z470⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5749 u96 96) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6608,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨Z3577,Z7415,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5056 u76 76) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),Z5991,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z6791,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3764,Z7739,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4224,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5295,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6186 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3234 63),Z7023,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4757 u78 78) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),Z5629,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2514 49),Z6411,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3433,(R (R Z7203 u82 82) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4936 u76 76) u126 126),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5803 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z6710,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z7495 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6025,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2986,Z6820,Z2986,Z2986⟩,⟨Z3832,Z7814,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4424 u93 93),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5447 u93 93),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2341,(R Z6227 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3258 127),Z7067,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z359,Z4807,Z359,Z359⟩,⟨Z1375,(R (R (R Z5673 u38 38) u93 93) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2537 113),Z6486,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z7251 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R (R Z4993 u38 38) u76 76) u93 93) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1773 36),Z5843,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u86 Z2792 86),(R Z6734 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3670,(R Z7530 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z917,(R (R (R Z5163 u38 38) u78 78) u102 102),Z917,Z917⟩,⟨Z2133,Z6066,Z2133,Z2133⟩,⟨(R u63 Z3024 63),Z6870,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30834 ok30834)
