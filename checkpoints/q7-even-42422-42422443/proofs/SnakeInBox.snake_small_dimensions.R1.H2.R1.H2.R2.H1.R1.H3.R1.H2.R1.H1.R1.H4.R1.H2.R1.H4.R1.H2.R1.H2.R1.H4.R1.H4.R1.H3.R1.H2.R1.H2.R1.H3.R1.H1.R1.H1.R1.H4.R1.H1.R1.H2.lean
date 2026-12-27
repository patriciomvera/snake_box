import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s19795 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791194952532022) (lf 57349) (lf 57349)) (node (lf 93696104730989123407855638) (lf 8855419053356566134862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 945837291111841812) (lf 1925315) (lf 1925315)) (lf 3162371)) (node (node (lf 1225023081257508872) (lf 83569326358544) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 1581247) (lf 1004410480049553444) (lf 1581247) (lf 1581247)) (node (lf 9224444023324234301610) (lf 120957688315946) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935)) (node (node (lf 1269787) (lf 5637472284) (lf 1269787) (lf 1269787)) (node (lf 1053962173398212802) (lf 1004413779524010034) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 8707773037675025088580) (lf 16846315699) (lf 16846315699)) (lf 3244397)) (node (node (lf 15302172834) (lf 117659958689846) (lf 15302172834) (lf 15302172834)) (node (lf 14430134423) (lf 90169080578056) (lf 14430134423) (lf 14430134423)) (lf 68727732084845) (lf 10939072540))) (node (node (node (lf 4630585349) (lf 107214866743354) (lf 4630585349) (lf 4630585349)) (node (lf 31339772715033) (lf 1135039055815114848) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443580645) (lf 108862657576996) (lf 16443580645) (lf 16443580645)) (lf 3277077)) (node (node (lf 1220629) (lf 12482723856) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151776) (lf 1004400584578973734) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16980517101) (lf 129754720993336) (lf 16980517101) (lf 16980517101)) (lf 3227975)) (node (node (lf 10478164998020239958042) (lf 6443139100) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 131405532684431) (lf 1044942872669577284) (lf 131405532684431) (lf 131405532684431)) (lf 2023543) (lf 3506553)) (node (node (lf 57727112241161) (lf 138551351017536) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224371956933029675210) (lf 107761266884616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104664527069) (lf 13087014940))) (node (node (node (lf 11208417415) (lf 1080977171206242382) (lf 11208417415) (lf 11208417415)) (node (lf 136351858475160) (lf 909832137216704520) (lf 136351858475160) (lf 136351858475160)) (node (lf 16040927463) (lf 93469628776486) (lf 16040927463) (lf 16040927463)) (lf 3473695)) (node (node (lf 5838675991) (lf 1116998268757737488) (lf 5838675991) (lf 5838675991)) (node (lf 11953940565910645915652) (lf 14966784056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943791) (lf 129755526299716) (lf 16040943791) (lf 16040943791)) (lf 3424597)) (node (node (lf 1269903) (lf 16107044904) (lf 1269903) (lf 1269903)) (node (lf 63228026216531) (lf 945866978798223434) (lf 63228026216531) (lf 63228026216531)) (lf 66528306077753) (lf 13086916643)) (node (node (lf 1548453) (lf 14630518874) (lf 1548453) (lf 1548453)) (node (lf 12839492374438441861204) (lf 9003001974662858768392) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105595) (lf 138551552344104))) (node (node (node (lf 5033517067) (lf 1080983770423492698) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150619963546) (lf 9932890132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712016103) (lf 8117414160427787976742) (lf 16712016103) (lf 16712016103)) (lf 3309867)) (node (node (lf 10330320810210796666888) (lf 100065759117336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15637995657) (lf 14094426194) (lf 15637995657) (lf 15637995657)) (node (lf 132507124990184) (lf 127557442535506) (lf 132507124990184) (lf 132507124990184)) (lf 3408225)) (node (node (lf 4362346513) (lf 131948912214056) (lf 4362346513) (lf 4362346513)) (node (lf 64327135158341) (lf 1044950569250971730) (lf 64327135158341) (lf 64327135158341)) (lf 16712016057) (lf 131952334995472)) (node (node (lf 1466419) (lf 7896134310629814681664) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 127553281785876) (lf 843877) (lf 843877)) (lf 8658067577) (lf 1597524)))) (node (node (node (node (lf 155655) (lf 981884785264377910) (lf 155655) (lf 155655)) (node (lf 101717107859607) (lf 1135024762163740756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 9003001981259928535060) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 3422724115) (lf 5637373968) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 1004413778584485924) (lf 1581121) (lf 1581121)) (node (lf 1639378441600868458) (lf 103366038880306) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3473729)) (node (node (lf 6107144219) (lf 13825064988) (lf 6107144219) (lf 6107144219)) (node (lf 15906611403) (lf 1004411580903374904) (lf 15906611403) (lf 15906611403)) (node (lf 68727597867093) (lf 8117513256112264724548) (lf 68727597867093) (lf 68727597867093)) (lf 3375473)) (node (node (lf 88859811120682653817520134) (lf 138550679928886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2039961) (lf 8560027915313891016712) (lf 2039961) (lf 2039961)) (lf 68727329235005) (lf 100066497314844))) (node (node (node (lf 1105927) (lf 927847087293972544) (lf 1105927) (lf 1105927)) (node (lf 66524816023593) (lf 860277697908342792) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901)) (lf 3424537)) (node (node (lf 83418980732527781374738436) (lf 14362001424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 581699) (lf 1004411579695415334) (lf 581699) (lf 581699)) (node (lf 1941733) (lf 111063291478076) (lf 1941733) (lf 1941733)) (lf 3195211)) (node (node (lf 270359) (lf 1080983764853276700) (lf 270359) (lf 270359)) (node (lf 1071978770998018190) (lf 1099000917779185732) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7986667575) (lf 3391869)) (node (node (lf 57728185999369) (lf 131955220676686) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956382669815962) (lf 129751499767816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513900345131196) (lf 1335336))) (node (node (node (lf 13745036271621) (lf 1135020368882270286) (lf 13745036271621) (lf 13745036271621)) (node (lf 33539064487979) (lf 122604673957896) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 101166210285606) (lf 16040911015) (lf 16040911015)) (lf 3195173)) (node (node (lf 12282175639) (lf 6443139088) (lf 12282175639) (lf 12282175639)) (node (lf 12027664488512300269574) (lf 13154902084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8855513644349823500462) (lf 129755660517446) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473751)) (node (node (lf 1826967) (lf 963870381587218472) (lf 1826967) (lf 1826967)) (node (lf 133605361377491) (lf 1062960569982378058) (lf 133605361377491) (lf 133605361377491)) (lf 13872528070710259417144) (lf 1335312)) (node (node (lf 129754989936804) (lf 16643981408) (lf 129754989936804) (lf 129754989936804)) (node (lf 794719) (lf 7748371182666264117268) (lf 794719) (lf 794719)) (lf 2105535) (lf 927848737299611694))) (node (node (node (lf 5301739535) (lf 131954482479200) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311931) (lf 1004411578487455764) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712081641) (lf 8707745999584586399782) (lf 16712081641) (lf 16712081641)) (lf 3162419)) (node (node (lf 10330428900450345582600) (lf 10201333784) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 127556637982856) (lf 14967079004) (lf 127556637982856) (lf 127556637982856)) (node (lf 1990771) (lf 129757136912476) (lf 1990771) (lf 1990771)) (lf 3514795)) (node (node (lf 12886220952) (lf 131948912312360) (lf 12886220952) (lf 12886220952)) (node (lf 51132995510293) (lf 1099000918718709842) (lf 51132995510293) (lf 51132995510293)) (lf 8255332443) (lf 10939990040)) (node (node (lf 133603213631667) (lf 1080969471202066496) (lf 133603213631667) (lf 133603213631667)) (node (lf 843811) (lf 7748434233061047418900) (lf 843811) (lf 843811)) (lf 8658034801) (lf 14631067738)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971125167358006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651925158) (lf 136347495694420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 6936723459416915230756) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 10403094675) (lf 327696) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705601568) (lf 990882084351082532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175177963) (lf 129754318340146) (lf 16175177963) (lf 16175177963)) (lf 3178821)) (node (node (lf 14698111123) (lf 16107044892) (lf 14698111123) (lf 14698111123)) (node (lf 1810629) (lf 1004423675531460664) (lf 1810629) (lf 1810629)) (node (lf 139104933028083) (lf 9003056050843736145988) (lf 139104933028083) (lf 139104933028083)) (lf 3539313)) (node (node (lf 1035923583015338118) (lf 131953878499386) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 104576584825608357357961290) (lf 6936723444023752441864) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 114852675792889672121417788) (lf 105564055535644))) (node (node (node (lf 4764803079) (lf 1080969474624847936) (lf 4764803079) (lf 4764803079)) (node (lf 11511308765289750265880) (lf 12818907144) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892455) (lf 8560136017098110894116) (lf 1892455) (lf 1892455)) (lf 3391773)) (node (node (lf 10182981046451145187332) (lf 16643981328) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1630403) (lf 1004423674323501094) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 129754989428796) (lf 7584210991) (lf 7584210991)) (lf 3490127)) (node (node (lf 188431) (lf 11677319208) (lf 188431) (lf 188431)) (node (lf 62127843434513) (lf 1004418178912763974) (lf 62127843434513) (lf 62127843434513)) (lf 16577880279) (lf 3539325)) (node (node (lf 12550791339) (lf 786516) (lf 12550791339) (lf 12550791339)) (node (lf 53332555816989) (lf 8560136001704948105224) (lf 53332555816989) (lf 53332555816989)) (lf 9445872510601273245884) (lf 105564055535656))) (node (node (node (lf 9740061028098481635332) (lf 13087014996) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103916399648923) (lf 1044909887320743944) (lf 103916399648923) (lf 103916399648923)) (node (lf 66527500754985) (lf 115459861659686) (lf 66527500754985) (lf 66527500754985)) (lf 3326245)) (node (node (lf 14429642887) (lf 117654187327504) (lf 14429642887) (lf 14429642887)) (node (lf 15503843527) (lf 14966898758) (lf 15503843527) (lf 15503843527)) (node (lf 62129856913489) (lf 129755928952906) (lf 62129856913489) (lf 62129856913489)) (lf 3391835)) (node (node (lf 1318945) (lf 1080969471201902632) (lf 1318945) (lf 1318945)) (node (lf 1089990970954113218) (lf 122609640030288) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16712130793) (lf 105564055535632)) (node (node (lf 11142328850567594852366) (lf 138555109113976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827035) (lf 7748380189865518874644) (lf 1827035) (lf 1827035)) (lf 2056383) (lf 12215148598))) (node (node (node (lf 11745222791) (lf 138551552344160) (lf 11745222791) (lf 11745222791)) (node (lf 139101174472891) (lf 1062930883168428052) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742795) (lf 9002956955159259398182) (lf 7315742795) (lf 7315742795)) (lf 3359031)) (node (node (lf 10805780629) (lf 819738700702728216) (lf 10805780629) (lf 10805780629)) (node (lf 12175328519692063694914) (lf 15839256684) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 134156257230956) (lf 7718199347) (lf 7718199347)) (lf 3309923)) (node (node (lf 417827) (lf 105564793733166) (lf 417827) (lf 417827)) (node (lf 12544200348022960848916) (lf 1098999263142838335) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16980599003) (lf 927848735823216664)) (node (node (lf 1089973376620322978) (lf 1135012667535917120) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925349) (lf 9002839851673342902292) (lf 1925349) (lf 1925349)) (lf 8657969217) (lf 786499)))) (node (node (node (node (lf 1597587) (lf 102265520816186) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 1135024762163822678) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 93469494558756) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 14161207443) (lf 131948911853584) (lf 14161207443) (lf 14161207443)) (node (lf 141300197695649) (lf 1062972118612672548) (lf 141300197695649) (lf 141300197695649)) (node (lf 1941739) (lf 111063023042616) (lf 1941739) (lf 1941739)) (lf 3293509)) (node (node (lf 33537319477269) (lf 113255335444508) (lf 33537319477269) (lf 33537319477269)) (node (lf 1695823) (lf 1004413780731969604) (lf 1695823) (lf 1695823)) (node (lf 138555110105330) (lf 8707908153360427843666) (lf 138555110105330) (lf 138555110105330)) (lf 3252619)) (node (node (lf 22542605918217) (lf 12885590080) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510733439179) (lf 93467615510536) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245789) (lf 117660831105052))) (node (node (node (lf 11208302727) (lf 963883583041880142) (lf 11208302727) (lf 11208302727)) (node (lf 136902151184537) (lf 1004410478170505224) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047274535) (lf 9002956954059747770404) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 1220754) (lf 1116992771199516688) (lf 1220754) (lf 1220754)) (node (lf 1459221260487139394) (lf 11409285162) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175194343) (lf 13153992772) (lf 16175194343) (lf 16175194343)) (lf 3244369)) (node (node (lf 1319063) (lf 12885426216) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 1062958370959122502) (lf 1728595) (lf 1728595)) (lf 2039929) (lf 3441023)) (node (node (lf 1400997) (lf 119861129461846) (lf 1400997) (lf 1400997)) (node (lf 68725987057749) (lf 9002893888271801679880) (lf 68725987057749) (lf 68725987057749)) (lf 1007727) (lf 10939531304))) (node (node (node (lf 10201669766) (lf 1080981571400237142) (lf 10201669766) (lf 10201669766)) (node (lf 138001260109979) (lf 1099000913752653832) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196222757368004648) (lf 134151559610406) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326247)) (node (node (lf 31337759301653) (lf 10200875032) (lf 31337759301653) (lf 31337759301653)) (node (lf 1630405) (lf 655423) (lf 1630405) (lf 1630405)) (node (lf 13577380161132323209296) (lf 15570108496) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539291)) (node (node (lf 6509830173) (lf 113256140750888) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 134153237332048) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712114409) (lf 117660831105040)) (node (node (lf 1071961176664260774) (lf 927841584434233398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12986944728738600452128) (lf 107762072190996) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1958111) (lf 12886237248))) (node (node (node (lf 44531361898505) (lf 1135043458626453624) (lf 44531361898505) (lf 44531361898505)) (node (lf 532543) (lf 11006631972) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 101166478721066) (lf 16040943819) (lf 16040943819)) (lf 3391803)) (node (node (lf 101715631349897) (lf 9150512885654113337368) (lf 101715631349897) (lf 101715631349897)) (node (lf 99740291233317385788735498) (lf 16375513183) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 9002956965054864048184) (lf 16443662515) (lf 16443662515)) (lf 3309929)) (node (node (lf 1466531) (lf 138550143057966) (lf 1466531) (lf 1466531)) (node (lf 12617996332616565440534) (lf 7231790284410349322248) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16846250203) (lf 89620398997528)) (node (node (lf 1499191) (lf 1080977167783460942) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 9002893894868871446548) (lf 1990887) (lf 1990887)) (lf 17249050817) (lf 16644595832))))) (node (node (node (node (node (lf 90117) (lf 927848737836482614) (lf 90117) (lf 90117)) (node (lf 93696104730989123407757334) (lf 1135020364117311566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 8117513229723985657876) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 1204243) (lf 1116976278524854288) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 891802892548751396) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 127554758180906) (lf 1941613) (lf 1941613)) (lf 3375425)) (node (node (lf 1946378259) (lf 138546786926620) (lf 1946378259) (lf 1946378259)) (node (lf 14832722117) (lf 122607492530226) (lf 14832722117) (lf 14832722117)) (node (lf 16309182643) (lf 9002920942854914785348) (lf 16309182643) (lf 16309182643)) (lf 3309933)) (node (node (lf 1368103) (lf 12214599734) (lf 1368103) (lf 1368103)) (node (lf 9076798001593970114710) (lf 6789140484234552836104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889558125) (lf 107214061027356))) (node (node (node (lf 2483200005) (lf 1080971125435793466) (lf 2483200005) (lf 2483200005)) (node (lf 66524279136297) (lf 1135043453861691488) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638241477) (lf 111061680865316) (lf 15638241477) (lf 15638241477)) (lf 3293461)) (node (node (lf 46730922074131) (lf 12885426192) (lf 46730922074131) (lf 46730922074131)) (node (lf 1153027620231119008) (lf 860288695038050342) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980517101) (lf 134152767569976) (lf 16980517101) (lf 16980517101)) (lf 3293511)) (node (node (lf 10478164998020038606868) (lf 131948912214044) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1071978770998051014) (lf 1062957271447494724) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147479) (lf 3539321)) (node (node (lf 31338833158153) (lf 13825114190) (lf 31338833158153) (lf 31338833158153)) (node (lf 8191345281055680184474) (lf 9127460872) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139104664527037) (lf 131954482479132))) (node (node (node (lf 13356032135) (lf 1080977173353726030) (lf 13356032135) (lf 13356032135)) (node (lf 1116998273120780440) (lf 909801897895477256) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577798375) (lf 6936741474914936373286) (lf 16577798375) (lf 16577798375)) (lf 3490079)) (node (node (lf 5838921751) (lf 1135012667535654928) (lf 5838921751) (lf 5838921751)) (node (lf 1876165) (lf 12819333180) (lf 1876165) (lf 1876165)) (node (lf 16040911055) (lf 134153572876356) (lf 16040911055) (lf 16040911055)) (lf 3359063)) (node (node (lf 1564827) (lf 16643981352) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222141603906) (lf 1004418179181199434) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 13872528070710259515496) (lf 13086457872)) (node (node (lf 15906349221) (lf 131956025983066) (lf 15906349221) (lf 15906349221)) (node (lf 16980353243) (lf 8707908112678497615880) (lf 16980353243) (lf 16980353243)) (lf 2105591) (lf 11678277678))) (node (node (node (lf 1171471) (lf 1135026963804553306) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 14966489108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803301) (lf 8560136018197622521894) (lf 136905372803301) (lf 136905372803301)) (lf 3326251)) (node (node (lf 10330428900450345598996) (lf 105563317338136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1908933) (lf 14966997074) (lf 1908933) (lf 1908933)) (node (lf 140753663541484) (lf 129756465823826) (lf 140753663541484) (lf 140753663541484)) (lf 3440993)) (node (node (lf 6509830161) (lf 136347495596072) (lf 6509830161) (lf 6509830161)) (node (lf 46734814781461) (lf 1062964968028889170) (lf 46734814781461) (lf 46734814781461)) (lf 9445854497302812360888) (lf 131954482479120)) (node (node (lf 11289668611578869858322) (lf 9150512907644345892928) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 876645) (lf 129752305074196) (lf 876645) (lf 876645)) (lf 8658067569) (lf 14362632278)))) (node (node (node (node (lf 286727) (lf 100066497658934) (lf 286727) (lf 286727)) (node (lf 135802102669479) (lf 119853210615892) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315726437) (lf 9003056024455457079316) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 5570207763) (lf 119852807454736) (lf 5570207763) (lf 5570207763)) (node (lf 11806208975238779568160) (lf 122606553006116) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1639378441399517284) (lf 11946033202) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506497)) (node (node (lf 6107127819) (lf 688156) (lf 6107127819) (lf 6107127819)) (node (lf 1810635) (lf 1004413779926663224) (lf 1810635) (lf 1810635)) (node (lf 13724918087124272316500) (lf 8560235113882099269700) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3457393)) (node (node (lf 100617059360903) (lf 105565599039546) (lf 100617059360903) (lf 100617059360903)) (node (lf 16644751512) (lf 8707601867903835865096) (lf 16644751512) (lf 16644751512)) (lf 68726792364093) (lf 107214597963804))) (node (node (node (lf 1006706695) (lf 927848738507571264) (lf 1006706695) (lf 1006706695)) (node (lf 66524816023577) (lf 738665112055087112) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845)) (lf 3473689)) (node (node (lf 10182981046451145187346) (lf 14630469648) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 614467) (lf 1004413778718703654) (lf 614467) (lf 614467)) (node (lf 2072813) (lf 12617121852) (lf 2072813) (lf 2072813)) (lf 3244363)) (node (node (lf 778273) (lf 1135026961187029020) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 909835982755938374) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130803) (lf 3416479)) (node (node (lf 10920940896786378440712) (lf 136353267253326) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1810525) (lf 134149546344456) (lf 1810525) (lf 1810525)) (lf 9445872513900345000124) (lf 1597480))) (node (node (node (lf 22541666230281) (lf 117660831105108) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439015923739) (lf 1004418174752014344) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 103365233573926) (lf 16577781927) (lf 16577781927)) (lf 3227941)) (node (node (lf 12282159251) (lf 131948912214032) (lf 12282159251) (lf 12282159251)) (node (lf 12027736546106338197510) (lf 13154115652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 13556645962) (lf 1974385) (lf 1974385)) (lf 3490135)) (node (node (lf 1564815) (lf 981884780365135912) (lf 1564815) (lf 1564815)) (node (lf 120410953375891) (lf 1062972121162809418) (lf 120410953375891) (lf 120410953375891)) (lf 13872528070710125199416) (lf 1597456)) (node (node (lf 1433647) (lf 16912449632) (lf 1433647) (lf 1433647)) (node (lf 778331) (lf 9002749779680795328532) (lf 778331) (lf 778331)) (lf 2056439) (lf 107214061338670))) (node (node (node (lf 5301723147) (lf 136350381572192) (lf 5301723147) (lf 5301723147)) (node (lf 68723570860061) (lf 909808494965243924) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117024664621465828) (lf 9002893904764476096550) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195187)) (node (node (lf 10268893333) (lf 131951596797976) (lf 10268893333) (lf 10268893333)) (node (lf 1663051) (lf 15570821224) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 134155183489116) (lf 7986913395) (lf 7986913395)) (lf 3539297)) (node (node (lf 303139) (lf 1117024657037197352) (lf 303139) (lf 303139)) (node (lf 64327672045589) (lf 1044956066809110620) (lf 64327672045589) (lf 64327672045589)) (lf 8255135803) (lf 13087473688)) (node (node (lf 133602945163411) (lf 963875879816708160) (lf 133602945163411) (lf 133602945163411)) (node (lf 942187) (lf 9002812830075578630164) (lf 942187) (lf 942187)) (lf 8658034785) (lf 14631329882)))) (node (node (node (node (lf 1204359) (lf 1135007172595253302) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 138546787385428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 8117315080136474017828) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 12013707411) (lf 113254932480016) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705568800) (lf 1004423674189283364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175177963) (lf 103366441533496) (lf 16175177963) (lf 16175177963)) (lf 3195205)) (node (node (lf 14698373275) (lf 16643981340) (lf 14698373275) (lf 14698373275)) (node (lf 1941701) (lf 1062972119954849848) (lf 1941701) (lf 1941701)) (node (lf 139104933028069) (lf 9003074065242245660740) (lf 139104933028069) (lf 139104933028069)) (lf 3178869)) (node (node (lf 1035927981061849222) (lf 136351925076026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 104575551798932480008470554) (lf 8117315064743311228936) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 114852565098911132447113276) (lf 113262784528412))) (node (node (node (lf 4765048839) (lf 1135012670153392192) (lf 4765048839) (lf 4765048839)) (node (lf 106115288719513) (lf 14966390792) (lf 106115288719513) (lf 106115288719513)) (node (lf 7449944167) (lf 7748515306650433257508) (lf 7449944167) (lf 7449944167)) (lf 3440925)) (node (node (lf 10201768082) (lf 16912449552) (lf 10201768082) (lf 10201768082)) (node (lf 1663171) (lf 1062972118746890278) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 134153036005436) (lf 7449731119) (lf 7449731119)) (lf 3539279)) (node (node (lf 778255) (lf 1116988373152940072) (lf 778255) (lf 778255)) (node (lf 62128917192721) (lf 990900776048754758) (lf 62128917192721) (lf 62128917192721)) (lf 16577880247) (lf 3359103)) (node (node (lf 15772016811) (lf 16107044948) (lf 15772016811) (lf 15772016811)) (node (lf 68725718605909) (lf 7748515291257270468616) (lf 68725718605909) (lf 68725718605909)) (lf 1056891) (lf 113262784528424))) (node (node (node (lf 9740061028098951421958) (lf 131954482479188) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 138001394393267) (lf 1062954524547579912) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642281) (lf 120957419880486) (lf 66528037642281) (lf 66528037642281)) (lf 3162407)) (node (node (lf 14429905047) (lf 1135024762163740688) (lf 14429905047) (lf 14429905047)) (node (lf 13893165191) (lf 13557555274) (lf 13893165191) (lf 13893165191)) (node (lf 62129722695761) (lf 134153975529546) (lf 62129722695761) (lf 62129722695761)) (lf 3440987)) (node (node (lf 2214830105) (lf 1116998268757737512) (lf 2214830105) (lf 2214830105)) (node (lf 981902380672499858) (lf 120959097602128) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712130745) (lf 113260637044752)) (node (node (lf 11142328850567594819598) (lf 7600923349557583544374) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1827031) (lf 9002758786880050085908) (lf 1827031) (lf 1827031)) (lf 2023663) (lf 13087719478))) (node (node (node (lf 13892706439) (lf 1117024662070427760) (lf 13892706439) (lf 13892706439)) (node (lf 16980091067) (lf 1099000914557960212) (lf 16980091067) (lf 16980091067)) (node (lf 7315742763) (lf 8560280133385698639910) (lf 7315742763) (lf 7315742763)) (lf 3424567)) (node (node (lf 101715094446217) (lf 819738701508034584) (lf 101715094446217) (lf 101715094446217)) (node (lf 12175256455500754599946) (lf 15838576735) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 9002956961756329164850) (lf 16577896691) (lf 16577896691)) (lf 3342691)) (node (node (lf 1351843) (lf 11677728814) (lf 1351843) (lf 1351843)) (node (lf 12544308438262509879316) (lf 1099000919389798492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980598971) (lf 963859940656201752)) (node (node (lf 1089971177395601554) (lf 963883575726997582) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990885) (lf 7748515297854340235284) (lf 1990885) (lf 1990885)) (lf 8657838145) (lf 1597536)))) (node (node (node (node (lf 106663500726406) (lf 107214866645050) (lf 106663500726406) (lf 106663500726406)) (node (lf 35737953558569) (lf 1135026961187078234) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564517) (lf 101166076067876) (lf 7852564517) (lf 7852564517)) (lf 3457297)) (node (node (lf 12013756563) (lf 136347495235600) (lf 12013756563) (lf 12013756563)) (node (lf 869299194305118368) (lf 1099000915631702052) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139104396091621) (lf 12348686392) (lf 139104396091621) (lf 139104396091621)) (lf 3342661)) (node (node (lf 51131384569877) (lf 981897974504865820) (lf 51131384569877) (lf 51131384569877)) (node (lf 44535523139655) (lf 122608700489796) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355885498596) (lf 9003056058540317540434) (lf 136355885498596) (lf 136355885498596)) (lf 3375481)) (node (node (lf 57727112241189) (lf 12885688384) (lf 57727112241189) (lf 57727112241189)) (node (lf 138003542139091) (lf 7231889363602151653384) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245757) (lf 119857706909724))) (node (node (node (lf 13355786375) (lf 981897981551394894) (lf 13355786375) (lf 13355786375)) (node (lf 105565532897432) (lf 891817738707189768) (lf 105565532897432) (lf 105565532897432)) (node (lf 7449927751) (lf 8560280132286187012132) (lf 7449927751) (lf 7449927751)) (lf 3359007)) (node (node (lf 1245333) (lf 105558753935376) (lf 1245333) (lf 1245333)) (node (lf 1459212463387459588) (lf 12819251250) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175194319) (lf 115461874925636) (lf 16175194319) (lf 16175194319)) (lf 3162451)) (node (node (lf 1319055) (lf 688168) (lf 1319055) (lf 1319055)) (node (lf 50033618231379) (lf 1062972120894373958) (lf 50033618231379) (lf 50033618231379)) (lf 66528440393785) (lf 3506559)) (node (node (lf 15906201765) (lf 14362083414) (lf 15906201765) (lf 15906201765)) (node (lf 53332555767837) (lf 8117513223126915891208) (lf 53332555767837) (lf 53332555767837)) (lf 974959) (lf 131952334995496))) (node (node (node (lf 2885804043) (lf 1135024766928781398) (lf 2885804043) (lf 2885804043)) (node (lf 7010609527555859234970) (lf 738671709124853780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196226605860028456) (lf 8560118003799113007142) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375401)) (node (node (lf 18143619751945) (lf 83568521183256) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277897) (lf 1564752) (lf 13356277897) (lf 13356277897)) (node (lf 132507192107241) (lf 15838576720) (lf 132507192107241) (lf 132507192107241)) (lf 3277149)) (node (node (lf 2214797329) (lf 1080977167783411752) (lf 2214797329) (lf 2214797329)) (node (lf 51132995625029) (lf 134155384815696) (lf 51132995625029) (lf 51132995625029)) (lf 136905641238713) (lf 119859854393360)) (node (node (lf 1071961176664260750) (lf 9150512902146787754038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12987084341976450695200) (lf 9932767252) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1958079) (lf 13087801408))) (node (node (node (lf 1224996691971784712) (lf 10200743952) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516155) (lf 14966620196) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 103365502009386) (lf 16040943787) (lf 16040943787)) (lf 3440955)) (node (node (lf 12416458905) (lf 83569326850072) (lf 12416458905) (lf 12416458905)) (node (lf 14698537163) (lf 882810542271004722) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 8560199080687033729084) (lf 16577880275) (lf 16577880275)) (lf 3342697)) (node (node (lf 10773348921001831055364) (lf 102266795671606) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12618104422856248672278) (lf 7748299118475156291592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846250171) (lf 107212585041944)) (node (node (lf 31339772796967) (lf 1117005965339295822) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 7748524305053594992660) (lf 1892547) (lf 1892547)) (lf 17249018097) (lf 16912769148))))) (node (node (node (node (node (lf 155653) (lf 107214598209590) (lf 155653) (lf 155653)) (node (lf 101717107957927) (lf 9298239990318203011150) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 8560235087493820203028) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 1543675923) (lf 229392) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 1004411579561197604) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 129753781469226) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408193)) (node (node (lf 1946378251) (lf 12482723868) (lf 1946378251) (lf 1946378251)) (node (lf 15906463941) (lf 1099000916571226162) (lf 15906463941) (lf 15906463941)) (node (lf 9224480056519836713138) (lf 945863679390908484) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3211631)) (node (node (lf 30239724216359) (lf 131953610063926) (lf 30239724216359) (lf 30239724216359)) (node (lf 2040023) (lf 6936714436824497684488) (lf 2040023) (lf 2040023)) (lf 68727329366109) (lf 1335324))) (node (node (node (lf 4630683653) (lf 1135009371618508858) (lf 4630683653) (lf 4630683653)) (node (lf 66524279136281) (lf 122606687084582) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241445) (lf 11006509092) (lf 15638241445) (lf 15638241445)) (lf 3326229)) (node (node (lf 46731190542357) (lf 13825064976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1597507) (lf 1004403883113906214) (lf 1597507) (lf 1597507)) (node (lf 1974509) (lf 107764756545596) (lf 1974509) (lf 1974509)) (lf 3342663)) (node (node (lf 10478164998020239958036) (lf 138546787287068) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 999912930287337614) (lf 1062972120760156228) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147447) (lf 3187075)) (node (node (lf 57728185999397) (lf 119860592590926) (lf 57728185999397) (lf 57728185999397)) (node (lf 9224371956933029675162) (lf 120955406614536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664395965) (lf 138549404860444))) (node (node (node (lf 1122313) (lf 1117005970372755534) (lf 1122313) (lf 1122313)) (node (lf 136352328261784) (lf 1004413776705437704) (lf 136352328261784) (lf 136352328261784)) (node (lf 15638257863) (lf 8707628905994274553894) (lf 15638257863) (lf 15638257863)) (lf 3522847)) (node (node (lf 10268893331) (lf 113255335444496) (lf 10268893331) (lf 10268893331)) (node (lf 1630279) (lf 12617244732) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 13288210502) (lf 16040911023) (lf 16040911023)) (lf 3408215)) (node (node (lf 1826971) (lf 16912449576) (lf 1826971) (lf 1826971)) (node (lf 102158438002440724053245970) (lf 1004423676739420234) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 13872528070710259515448) (lf 10939072528)) (node (node (lf 1941669) (lf 136354072559706) (lf 1941669) (lf 1941669)) (node (lf 16913244378) (lf 90169885884436) (lf 16913244378) (lf 16913244378)) (lf 2105583) (lf 13087653934))) (node (node (node (lf 1140973579) (lf 1135026965952036954) (lf 1140973579) (lf 1140973579)) (node (lf 1548349) (lf 1004410478975811604) (lf 1548349) (lf 1548349)) (node (lf 16175145189) (lf 8707709970787567370278) (lf 16175145189) (lf 16175145189)) (lf 3359023)) (node (node (lf 10330428896601853558792) (lf 10201235480) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613961) (lf 14765514844) (lf 1613961) (lf 1613961)) (node (lf 140753663541480) (lf 134154512400466) (lf 140753663541480) (lf 140753663541480)) (lf 3473761)) (node (node (lf 6510092321) (lf 138546787287080) (lf 6510092321) (lf 6510092321)) (node (lf 64327135158293) (lf 1062972121699680338) (lf 64327135158293) (lf 64327135158293)) (lf 8389615707) (lf 138549404860432)) (node (node (lf 11289920813158002606098) (lf 9298086860234290741312) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942183) (lf 134150351650836) (lf 942183) (lf 942183)) (lf 8658067553) (lf 14362894422)))) (node (node (node (node (lf 155659) (lf 107214598307894) (lf 155659) (lf 155659)) (node (lf 135801968418983) (lf 1135026961187029076) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 91270471270436) (lf 7852597349) (lf 7852597349)) (lf 3326211)) (node (node (lf 5570453523) (lf 6442680336) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705601592) (lf 945846088077295652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639378441600868452) (lf 120958225186866) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3522881)) (node (node (lf 6107389979) (lf 14362001436) (lf 6107389979) (lf 6107389979)) (node (lf 1941707) (lf 122607895183416) (lf 1941707) (lf 1941707)) (node (lf 13724936101522781798484) (lf 9002956971651933814852) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3482023)) (node (node (lf 819750800901554310) (lf 117660227125306) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51133398278219) (lf 91268592222216) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658419804) (lf 102265520603164))) (node (node (node (lf 1543577607) (lf 981890282822516800) (lf 1543577607) (lf 1543577607)) (node (lf 66524279021593) (lf 1004392885984198664) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547813) (lf 8560118002699601379364) (lf 16443547813) (lf 16443547813)) (lf 3490073)) (node (node (lf 10182981044251920580612) (lf 786448) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 680003) (lf 122606687223846) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 120958896275516) (lf 1957999) (lf 1957999)) (lf 3293515)) (node (node (lf 221207) (lf 138546787385372) (lf 221207) (lf 221207)) (node (lf 62128917192783) (lf 122608834707526) (lf 62128917192783) (lf 62128917192783)) (lf 16712130791) (lf 3441021)) (node (node (lf 1400875) (lf 14362001492) (lf 1400875) (lf 1400875)) (node (lf 53332555817045) (lf 8560117987306438590472) (lf 53332555817045) (lf 53332555817045)) (lf 9445872513899808129212) (lf 100066497314856))) (node (node (node (lf 9739988966106397196292) (lf 119859854393428) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94905178124558541550600218) (lf 990866691188293640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959)) (lf 3260709)) (node (node (lf 14429642899) (lf 136347495596048) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504384708614) (lf 14966882372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946281) (lf 120959835799626) (lf 62129856946281) (lf 62129856946281)) (lf 3539287)) (node (node (lf 1826959) (lf 1080963973643681832) (lf 1826959) (lf 1826959)) (node (lf 133605092909203) (lf 1099000918181838922) (lf 133605092909203) (lf 133605092909203)) (lf 136905775554793) (lf 107214597963792)) (node (node (lf 61026049810471) (lf 136355548954736) (lf 61026049810471) (lf 61026049810471)) (node (lf 778327) (lf 91269397528596) (lf 778327) (lf 778327)) (lf 2056431) (lf 963877534318641198))) (node (node (node (lf 5301723143) (lf 136352529055840) (lf 5301723143) (lf 5301723143)) (node (lf 68723839311901) (lf 1004418175557320724) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 8707773021182350671910) (lf 1925227) (lf 1925227)) (lf 3277107)) (node (node (lf 101715094462601) (lf 136349643374616) (lf 101715094462601) (lf 101715094462601)) (node (lf 58829979639883) (lf 15570108511) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 129757942218856) (lf 7852679251) (lf 7852679251)) (lf 3162467)) (node (node (lf 319523) (lf 100067235512366) (lf 319523) (lf 319523)) (node (lf 64327135043605) (lf 1062970465587028060) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027) (lf 819744752580083736)) (node (node (lf 133603213598867) (lf 1080969471202164800) (lf 133603213598867) (lf 133603213598867)) (node (lf 106994141370981130044981282) (lf 7231952420594004721684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034753) (lf 786467)))) (node (node (node (node (lf 1335431) (lf 864793393975787578) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651826838) (lf 1135039055815114836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 8560036937906308562980) (lf 7315693637) (lf 7315693637)) (lf 3260681)) (node (node (lf 14161191059) (lf 5637472272) (lf 14161191059) (lf 14161191059)) (node (lf 106115557171361) (lf 1044925280483532836) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980484331) (lf 107764488110136) (lf 16980484331) (lf 16980484331)) (lf 3227973)) (node (node (lf 119859250946194) (lf 16912449564) (lf 119859250946194) (lf 119859250946194)) (node (lf 1941725) (lf 891820484734795844) (lf 1941725) (lf 1941725)) (node (lf 1135043461982863588) (lf 1098993765584617552) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3277173)) (node (node (lf 8486322024707295297670) (lf 138550948364346) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 104576584825608357357961242) (lf 8560036922513145774088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792886373586534460) (lf 10939432988))) (node (node (node (lf 9597689991) (lf 113255335444515) (lf 9597689991) (lf 9597689991)) (node (lf 136902151184567) (lf 860288693024784392) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986815079) (lf 8707745998485074772004) (lf 7986815079) (lf 7986815079)) (lf 3473693)) (node (node (lf 10201768082) (lf 864791188308672528) (lf 10201768082) (lf 10201768082)) (node (lf 1728707) (lf 1099000915765919782) (lf 1728707) (lf 1728707)) (node (lf 110620845065368920025317422) (lf 108864805060676) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178833)) (node (node (lf 86441664369572614215221262) (lf 12214255656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1513271053890756686) (lf 1004423676470984774) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16577781943) (lf 3383707)) (node (node (lf 15772115115) (lf 16643981396) (lf 15772115115) (lf 15772115115)) (node (lf 51133398294557) (lf 8117450172732132589576) (lf 51133398294557) (lf 51133398294557)) (lf 1056887) (lf 119857706909736))) (node (node (node (lf 9740061028098951421956) (lf 138551552344148) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102816351084699) (lf 1062924286098661384) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860044900) (lf 127554489745446) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211559)) (node (node (lf 1253401) (lf 138546787385360) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 13556768842) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323242088) (lf 14093533264) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473755)) (node (node (lf 2214830097) (lf 113255335444520) (lf 2214830097) (lf 2214830097)) (node (lf 1089988771729391762) (lf 122610311200848) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303956283625) (lf 113262784528400)) (node (node (lf 96218744414351) (lf 864791189650931766) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827023) (lf 101165002326036) (lf 1827023) (lf 1827023)) (lf 2023647) (lf 12483584058))) (node (node (node (lf 13892968591) (lf 1135039058432458864) (lf 13892968591) (lf 13892968591)) (node (lf 16980123837) (lf 1004393987374891044) (lf 16980123837) (lf 16980123837)) (node (lf 8255266891) (lf 8707854085975643488294) (lf 8255266891) (lf 8255266891)) (lf 3506487)) (node (node (lf 10268876937) (lf 7600923333064909127704) (lf 10268876937) (lf 10268876937)) (node (lf 12175328513094792527882) (lf 15839518828) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 7748515317645549535288) (lf 16846332147) (lf 16846332147)) (lf 3178857)) (node (node (lf 1368227) (lf 131953073193006) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 1062977062656868447) (lf 1761367) (lf 1761367)) (lf 16846315739) (lf 963877532842246168)) (node (node (lf 1089973376418857106) (lf 981897974504915022) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876163) (lf 8117450179329202356244) (lf 1876163) (lf 1876163)) (lf 17249050873) (lf 16107462768)))) (node (node (node (node (lf 1409359877) (lf 963877535123947578) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558553) (lf 9298239996915272777818) (lf 35737953558553) (lf 35737953558553)) (node (lf 6778560549) (lf 103365099356196) (lf 6778560549) (lf 6778560549)) (lf 3490065)) (node (node (lf 14161240211) (lf 11677319184) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231151800) (lf 12819152934) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175177957) (lf 120958627840056) (lf 16175177957) (lf 16175177957)) (lf 3162439)) (node (node (lf 10478164982626875818004) (lf 113256140750876) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 100949364644900102929465358) (lf 1004418178778546244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 138554908754148) (lf 3424633)) (node (node (lf 31338833174537) (lf 131954281152576) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510733439131) (lf 101164197019656) (lf 121510733439131) (lf 121510733439131)) (lf 141304224719085) (lf 119859854393372))) (node (node (node (lf 11208351879) (lf 113260637192270) (lf 11208351879) (lf 11208351879)) (node (lf 136352328261814) (lf 891787499385962504) (lf 136352328261814) (lf 136352328261814)) (node (lf 7986798663) (lf 8707908128071660404772) (lf 7986798663) (lf 7986798663)) (lf 3408159)) (node (node (lf 1237015) (lf 963875879145439248) (lf 1237015) (lf 1237015)) (node (lf 1459221259480481796) (lf 14966734898) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 120959433146436) (lf 16175194287) (lf 16175194287)) (lf 3277139)) (node (node (lf 1826977) (lf 14630469672) (lf 1826977) (lf 1826977)) (node (lf 63227757764691) (lf 1099000917913403462) (lf 63227757764691) (lf 63227757764691)) (lf 66528440295481) (lf 3539327)) (node (node (lf 1548459) (lf 131955757547606) (lf 1548459) (lf 1548459)) (node (lf 68725987057693) (lf 9002956938666584981512) (lf 68725987057693) (lf 68725987057693)) (lf 909407) (lf 131954482479144))) (node (node (node (lf 2885902347) (lf 119857706958938) (lf 2885902347) (lf 2885902347)) (node (lf 9224227824150620029098) (lf 1004393986301149204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136905372803303) (lf 7231970444888118886438) (lf 136905372803303) (lf 136905372803303)) (lf 3457321)) (node (node (lf 31338296188949) (lf 1080947480969150488) (lf 31338296188949) (lf 31338296188949)) (node (lf 1908935) (lf 778320) (lf 1908935) (lf 1908935)) (node (lf 1153054011731837160) (lf 16375513168) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3318163)) (node (node (lf 4362346521) (lf 1117005965339246632) (lf 4362346521) (lf 4362346521)) (node (lf 64327672045651) (lf 990907373118521426) (lf 64327672045651) (lf 64327672045651)) (lf 16712114361) (lf 10939531280)) (node (node (lf 1071961176664227982) (lf 1116992771199860790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106390194929471084095471648) (lf 115458653700116) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1827007) (lf 13825761358))) (node (node (node (lf 1225023081257508878) (lf 819738698689216528) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 516151) (lf 860288694903832612) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 107763548586026) (lf 16846250187) (lf 16846250187)) (lf 3506491)) (node (node (lf 12416393353) (lf 1116976278525444120) (lf 12416393353) (lf 12416393353)) (node (lf 15772278987) (lf 1004410480989077554) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 8117459212916736180292) (lf 16577880243) (lf 16577880243)) (lf 3178861)) (node (node (lf 10773348921001831055364) (lf 105565330604086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12618104422856248573974) (lf 9002677715489687502856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846119099) (lf 1080971123154092056)) (node (node (lf 65424633258007) (lf 9298122896727891165262) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892515) (lf 9002902902068126203924) (lf 1892515) (lf 1892515)) (lf 17249018049) (lf 16913031292))))) (node (node (node (node (node (lf 548869) (lf 963877534855512118) (lf 548869) (lf 548869)) (node (lf 135802102669491) (lf 117654187327572) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 9002956945263654748180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 1812111379) (lf 105557411463184) (lf 1812111379) (lf 1812111379)) (node (lf 1564847) (lf 909817291058266148) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408036) (lf 101167015591986) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440961)) (node (node (lf 3959660571) (lf 12885426204) (lf 3959660571) (lf 3959660571)) (node (lf 1663173) (lf 1004410481391730744) (lf 1663173) (lf 1663173)) (node (lf 2007157) (lf 1098986069003206724) (lf 2007157) (lf 2007157)) (lf 3285391)) (node (node (lf 88859811084653856798556166) (lf 136351656640566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1761433) (lf 8117306057544056471560) (lf 1761433) (lf 1761433)) (lf 68727329366077) (lf 1597468))) (node (node (node (lf 4630814725) (lf 1135014320964337722) (lf 4630814725) (lf 4630814725)) (node (lf 35737953443865) (lf 122608834625599) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443613413) (lf 120957285662756) (lf 16443613413) (lf 16443613413)) (lf 3375385)) (node (node (lf 10182728842672787832836) (lf 688144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 565315) (lf 1004410480183771174) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 108864268189756) (lf 16980484325) (lf 16980484325)) (lf 3162443)) (node (node (lf 270363) (lf 119853210615836) (lf 270363) (lf 270363)) (node (lf 1071978770998050958) (lf 1098986074036666436) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 7986798679) (lf 3219847)) (node (node (lf 57727112224777) (lf 13825212494) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956933029609626) (lf 127552476479496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345131228) (lf 138551552344092))) (node (node (node (lf 13745036271623) (lf 1135020366734786638) (lf 13745036271623) (lf 13745036271623)) (node (lf 1531963) (lf 105012487913480) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 97867675353126) (lf 15638257831) (lf 15638257831)) (lf 3178789)) (node (node (lf 10268893319) (lf 1135020364117164048) (lf 10268893319) (lf 10268893319)) (node (lf 12027736550504854511682) (lf 14966816828) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040714415) (lf 127556637229126) (lf 16040714415) (lf 16040714415)) (lf 3424599)) (node (node (lf 1237135) (lf 100061195714600) (lf 1237135) (lf 1237135)) (node (lf 102158438020455122562727954) (lf 1044946171204460618) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 13872496543863466164280) (lf 107214061027344)) (node (node (lf 1941693) (lf 16107044960) (lf 1941693) (lf 1941693)) (node (lf 1826911) (lf 7231862348601457147924) (lf 1826911) (lf 1826911)) (lf 2105567) (lf 878301994572759086))) (node (node (node (lf 3154255887) (lf 131952334995552) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026781) (lf 891794096455729172) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712016101) (lf 7748515307749944885286) (lf 16712016101) (lf 16712016101)) (lf 3457327)) (node (node (lf 10330428900450345598984) (lf 119856968712216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1908873) (lf 14764728412) (lf 1908873) (lf 1908873)) (node (lf 140753663525096) (lf 127558113624156) (lf 140753663525096) (lf 140753663525096)) (lf 3490145)) (node (node (lf 12953329817) (lf 1080983764853276712) (lf 12953329817) (lf 12953329817)) (node (lf 64327672045637) (lf 1098993770618060882) (lf 64327672045637) (lf 64327672045637)) (lf 8389615675) (lf 107212584484888)) (node (node (lf 11289920815357025861650) (lf 105559559405632) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 843843) (lf 7231925398996240449556) (lf 843843) (lf 843843)) (lf 8658067521) (lf 14630469667)))) (node (node (node (node (lf 286739) (lf 1080963977066709046) (lf 286739) (lf 286739)) (node (lf 7010591510958326464662) (lf 131948912312404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 6789149506826970382372) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 10134659219) (lf 138546786828304) (lf 10134659219) (lf 10134659219)) (node (lf 96718788228421268288241696) (lf 1004418176631062564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091627) (lf 127555295051826) (lf 139104396091627) (lf 139104396091627)) (lf 3547567)) (node (node (lf 12550627475) (lf 786460) (lf 12550627475) (lf 12550627475)) (node (lf 15906611397) (lf 1004418177973239864) (lf 15906611397) (lf 15906611397)) (node (lf 13724936103172250566740) (lf 9003002007648207601732) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3506545)) (node (node (lf 1035927981531652258) (lf 12483035194) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133398278171) (lf 6789149491433807593480) (lf 51133398278171) (lf 51133398278171)) (lf 114852675792889672658288700) (lf 107214866432028))) (node (node (node (lf 2617319431) (lf 105564055797824) (lf 2617319431) (lf 2617319431)) (node (lf 11511056563710617518104) (lf 1004393985495842824) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15369543845) (lf 7453331372673524531236) (lf 15369543845) (lf 15369543845)) (lf 3375389)) (node (node (lf 10182981046450943836164) (lf 16107044880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1614019) (lf 1004418176765280294) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 127555966140476) (lf 7584211023) (lf 7584211023)) (lf 3457359)) (node (node (lf 221199) (lf 1135039055815114780) (lf 221199) (lf 221199)) (node (lf 53331750412305) (lf 945864779774967878) (lf 53331750412305) (lf 53331750412305)) (lf 16712130743) (lf 3506557)) (node (node (lf 10994736881380117200906) (lf 14630469716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725987057755) (lf 7453331357280361742344) (lf 68725987057755) (lf 68725987057755)) (lf 9335178535360133824700) (lf 102265520603176))) (node (node (node (lf 9740061023700435124228) (lf 10939531348) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103916399648939) (lf 1004423672310235144) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908841) (lf 11140726822) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 12282159239) (lf 138546787287056) (lf 12282159239) (lf 12282159239)) (node (lf 14430101703) (lf 13289119814) (lf 14430101703) (lf 14430101703)) (node (lf 62129856946257) (lf 127556905664586) (lf 62129856946257) (lf 62129856946257)) (lf 3359067)) (node (node (lf 8191210140627507527822) (lf 105558753935400) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605361344659) (lf 115461539381328) (lf 133605361344659) (lf 133605361344659)) (lf 16712130805) (lf 107214866432016)) (node (node (lf 61026049777679) (lf 138554572243056) (lf 61026049777679) (lf 61026049777679)) (node (lf 778319) (lf 7231871355800711905300) (lf 778319) (lf 778319)) (lf 2056415) (lf 1080971124630487086))) (node (node (node (lf 5301985295) (lf 138549404860512) (lf 5301985295) (lf 5301985295)) (node (lf 12953559227) (lf 990873288258060308) (lf 12953559227) (lf 12953559227)) (node (lf 7449976939) (lf 1098969576328790054) (lf 7449976939) (lf 7449976939)) (lf 3309875)) (node (node (lf 12416393367) (lf 7600878297068635340824) (lf 12416393367) (lf 12416393367)) (node (lf 58829979607051) (lf 15571083368) (lf 58829979607051) (lf 58829979607051)) (node (lf 7852679219) (lf 134155988795496) (lf 7852679219) (lf 7852679219)) (lf 3195235)) (node (node (lf 352291) (lf 102266258800686) (lf 352291) (lf 352291)) (node (lf 12544308438262509879364) (lf 1062972122370768988) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980599019) (lf 878304192119652376)) (node (node (lf 837769598262853778) (lf 1116998268757999680) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892581) (lf 7748461254658811691028) (lf 1892581) (lf 1892581)) (lf 8657969249) (lf 1335392)))) (node (node (node (node (lf 1597575) (lf 927848738104918074) (lf 1597575) (lf 1597575)) (node (lf 9076653868811560468630) (lf 1117010363385905238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 8707610890496253411364) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 12013723795) (lf 6442778640) (lf 12013723795) (lf 12013723795)) (node (lf 141300197728441) (lf 1062939679261450276) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980484331) (lf 108863999754296) (lf 16980484331) (lf 16980484331)) (lf 3260741)) (node (node (lf 33537051025429) (lf 105559559241756) (lf 33537051025429) (lf 33537051025429)) (node (lf 129757137682628) (lf 1004411581708681284) (lf 129757137682628) (lf 129757137682628)) (node (lf 1135043461982863588) (lf 9003002015344788996178) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3309941)) (node (node (lf 31338833174565) (lf 113262583201856) (lf 31338833174565) (lf 31338833174565)) (node (lf 104576584825608357357895706) (lf 8707610875103090622472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067245805) (lf 13086916636))) (node (node (node (lf 10134560903) (lf 113262784577614) (lf 10134560903) (lf 10134560903)) (node (lf 136901614297241) (lf 882810539452432392) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047274567) (lf 9002893903664964468772) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 10201768082) (lf 100061195714576) (lf 10201768082) (lf 10201768082)) (node (lf 1613893) (lf 12819185706) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 111063828348996) (lf 16175194347) (lf 16175194347)) (lf 3211601)) (node (node (lf 1319067) (lf 12482723880) (lf 1319067) (lf 1319067)) (node (lf 1513262256791076880) (lf 1044943972181205062) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16577650871) (lf 3408255)) (node (node (lf 1053944579064422562) (lf 16912449620) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725718605853) (lf 8707745983091911983112) (lf 68725718605853) (lf 68725718605853)) (lf 1056863) (lf 119859854393384))) (node (node (node (lf 10268778631) (lf 117660831187030) (lf 10268778631) (lf 10268778631)) (node (lf 138001260109995) (lf 1062972116733624328) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282160193960349040680) (lf 129753513033766) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309863)) (node (node (lf 13745439023113) (lf 1135039055815114768) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489704943750) (lf 14966931530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242064) (lf 14764703824) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3490139)) (node (node (lf 4362346525) (lf 981897974504865832) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970752647314) (lf 129757338239056) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 17249018101) (lf 13086916624)) (node (node (lf 855780147877691534) (lf 864791190456238134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12987084341976450695248) (lf 103364025614356) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2023615) (lf 13087752250))) (node (node (node (lf 113261375774854) (lf 1135039060579942512) (lf 113261375774854) (lf 113261375774854)) (node (lf 138551351550138) (lf 12819136548) (lf 138551351550138) (lf 138551351550138)) (node (lf 7181262891) (lf 8707908129171172032550) (lf 7181262891) (lf 7181262891)) (lf 3277113)) (node (node (lf 12416393365) (lf 864774697781821464) (lf 12416393365) (lf 12416393365)) (node (lf 12175328519691862294538) (lf 16376127604) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 9002893914660080746552) (lf 16443662547) (lf 16443662547)) (lf 3211625)) (node (node (lf 1400995) (lf 136351119769646) (lf 1400995) (lf 1400995)) (node (lf 12618104422856248672326) (lf 81372987424776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16846315707) (lf 981891931351760920)) (node (node (lf 8929061901273685835922) (lf 113256140800078) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 8560172037099036901396) (lf 1876131) (lf 1876131)) (lf 17249050865) (lf 16644333688)))) (node (node (node (node (lf 2483101701) (lf 981891933633462330) (lf 2483101701) (lf 2483101701)) (node (lf 66524816023607) (lf 1117024657037197408) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 107763145932836) (lf 15906709733) (lf 15906709733)) (lf 3522833)) (node (node (lf 14161436819) (lf 12214255632) (lf 14161436819) (lf 14161436819)) (node (lf 9445602264933595545760) (lf 14966636582) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175177957) (lf 127555697705016) (lf 16175177957) (lf 16175177957)) (lf 3211591)) (node (node (lf 85837127663781805736280084) (lf 1135020364117164060) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100949364644900102929432590) (lf 1004423676336767044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 138555110105316) (lf 3449251)) (node (node (lf 57728185999399) (lf 136352327729216) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410684874907) (lf 103363220307976) (lf 120410684874907) (lf 120410684874907)) (lf 141304224719037) (lf 10939531292))) (node (node (node (lf 13355835527) (lf 113262784675918) (lf 13355835527) (lf 13355835527)) (node (lf 1116998273120780440) (lf 1004411577682149384) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6912794663) (lf 9003074047650059616292) (lf 6912794663) (lf 6912794663)) (lf 3440927)) (node (node (lf 3691192343) (lf 105559559241744) (lf 3691192343) (lf 3691192343)) (node (lf 11953940565910645915652) (lf 12819300408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943823) (lf 127556503011396) (lf 16040943823) (lf 16040943823)) (lf 3375445)) (node (node (lf 1269911) (lf 786472) (lf 1269911) (lf 1269911)) (node (lf 63228026200147) (lf 111063492853834) (lf 63228026200147) (lf 63228026200147)) (lf 70926621122665) (lf 1597475)) (node (node (lf 1941675) (lf 138552827412566) (lf 1941675) (lf 1941675)) (node (lf 68725718556701) (lf 8560280116893024223240) (lf 68725718556701) (lf 68725718556701)) (lf 115457138689183988937637950) (lf 138549404860456))) (node (node (node (lf 5033385995) (lf 119859854442586) (lf 5033385995) (lf 5033385995)) (node (lf 9224227824150620029082) (lf 12819005460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175145191) (lf 7453331373773036159014) (lf 16175145191) (lf 16175145191)) (lf 3162411)) (node (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630345) (lf 1826896) (lf 1630345) (lf 1630345)) (node (lf 1153054011731837160) (lf 120960372670546) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3375457)) (node (node (lf 6509830169) (lf 6443139112) (lf 6509830169) (lf 6509830169)) (node (lf 51132995624981) (lf 1004423677276291154) (lf 51132995624981) (lf 51132995624981)) (lf 17249018041) (lf 13087014928)) (node (node (lf 8781505959233624260750) (lf 927847081992372288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450596896) (lf 120956211920916) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9445859000902036996286) (lf 13826023502))) (node (node (node (lf 10035389081661512728584) (lf 864774695634010128) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 516143) (lf 1004406082002976804) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 11409162282) (lf 15772246187) (lf 15772246187)) (lf 3522875)) (node (node (lf 6789122479188201341064) (lf 327708) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15772377291) (lf 1004411580500721714) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 9002902928456405270596) (lf 16846315731) (lf 16846315731)) (lf 3195245)) (node (node (lf 1315106069256880132) (lf 12214501430) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14430134471) (lf 6125057697579801018376) (lf 14430134471) (lf 14430134471)) (lf 2072701) (lf 1135014318682636312)) (node (node (lf 93696104730989123407855654) (lf 981897974907617358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990891) (lf 7748542319452104507412) (lf 1990891) (lf 1990891)) (lf 17248952513) (lf 878304194132918326))))))
set_option maxRecDepth 524288 in
private def p19795 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdea1bcc3cd06f10df61e6837c863f0f3c18f42f385560bca17bc2ab05ed0bc615582f0868f0ab41a34e0587920f6a1ebc3c907ad0f661e483d89bc305946f04dd585063752244c3d1091136c60ba8db09b530a0c6d44db9856a36e26bfc44d1afd362e0b18d8a9ac317cc6b041af88ee06ba1acc50306b135261538d489ab30aa46ac4d39850e34e20ecc28703b1077e14381de86570f5419543a187a20e82180c2b306010c961ea832486470f54191432987aa0ca2108c285042108561428214842f0a1410b4351856a0d42131c28304c50976141825c84b70a0c12d419382ea064a0c7c175031d06560ba819483df05e40f741f382f207ca1a9c2b506a506360ba818c87070f4c1c1420f850a083a109c285042507de0bc81f683e305e40f841f582f207d20dbc177036d0d5e15a8356853b0a0414e429f85020a7a14dc2810535147e25d851e87530f441d443a587a20e921d1c3d107450e9e1e883a685af0ac416b4daf856a36ba701c42d1a2510be0b9842e9abb05e46ae4d4b850a352a104c1750411380621085169bff12f42724dfd81c637ee37186298e3e18a20edc18d032611240ed4df983ae01c402c463d8c7a04d26fbc3b91b8537d65dd82be9be7108423583f90a2d37c633a86cb8dd21b2a339c71f0ce537be0258b9c8303063c1f781809bdb142c6f5c2bf0e2f1a6438b4bd3811231c25e7cbcf17a5196e6bd865a9bd3059c1504de78c461c5a24dc48f0936101a16bc043089a0b5a6f2c07100350afe15382be9bc70fec00b81909bc30f242f983da98cf374c26e4bd184ce37821aac2b506a92f3e5e78bd106da319a5e7c36506c22f3a6f0c3bb1b85377e083811e9bbb0d946844ddb86da0d946854dd98bd60f346eb833b0d9e1b4439a872b0dbe1b141ed812906f518e634786389b8705946e14dd7821a15ac19d83949bab15cc12e43df87920f7a6e9c4b9096e101a6e8c2850192083a6e7c15907760f242f583db0a863736371871d8e3e1c726e5c3c902b20eec1ed4dc9888e11aa6e3cc091a1e0d8c68b4c71854e00940568bbb057d0d56281835498d717dc25185a897a72f4c638836318d529ce5398b6906c62ca26e2ccc317ca0d8c6724355813e0d526e1c3c90be60f6c6b382909b83042419d839284bf0a0c12f4dbf826e04fc07f4dbd80720162331c6810cc536ee09e814901fd36e604a83569b6f005c02c4db5802601626d9c3d3071536c601c81929b5f0f441e983508897112c22485de9b5b06c412e41e582e207926d5c2b5012a0d526d4c57304bd357e2fb8d5e9a0f0ad41aa4d038df2185e36e861699ff33fc681831b1a0d34c60ba8447031d199669886649b4f019c0e94261850609826d2c2830ae609820eec28703b9368e20784589a0311cc23b8d009b430764262c4c50982101a15dc2a70575367e20782be9b3b31340d08cbe8c170aac23b860b035d366e14184f509f209720d7c16f00c206ba160c41505811a6636e8698885f10bc0c046238dba188a6ccc22d0a15365e21385a30a2d2f062d2851897771a6c312c6810c492ed65dd8bc106c22ed2691c44d1a4536562fc85ac9b270ccc0b18d9180ce363e372861b8e1a186c03e4d8d896209fc03381d09b170f242f7833307b936261538415057934ae2098d2a9b0f197c3234d859aea17d42ef4d8385620f541e982d68cd31c943344d1382e6060261acc350836105c6894c35986a104c61b4359813e0d62100c27d0401184e30986929ac309e46b04d8180420af201fc2b1007e01d416b4d7f840a348a6bec01b018e07ac1094d7b8e6a19926bcc3c907ba04746bbc6e10c631cac3184d758ade15b42034d73984a313c0cc8ba2832305d40c84d2382ea348a151c2810bfa08d41514d7185020a8a6b7c12f00f935b608483969ad712c426c4d69896206140e9432787aa01d41934d678d161b9e37486e69acb09f410d8d609ac709d42d44d6182ca0a4a6afc4b70bbd3576281809f03e5356e1b68089015d05f6208817c9ab310fc01982cc9aaf013c6aac6490c271c9c3094d53897a138a6a8c5f70b4d353e15e848b1a9b1a54380c7190e01181e30387150a19352e29b80d304251a9e35387250d21352620c802506da0b026a3c365011602ba6a2c41b02fd350e0ac813507b618ec39a86de9a831934310c7070c4134fe2a685550bbd34f6060852301ce152431686e90e4134ee25d84e29a7312f40ee4d3784fa02fc292820309cf1524246c6710e6a1c6a244c5710749082622382090082064a1f1c48d07c61222270c4e10b8a139a69ac4710915023e048808f029d0c9e26383269a430a1c0ed45b187aa131c19545af8b5e17042d8466182f23482003c0070006198232cc3d5064d183e30786589a67195c351c6dd0d4534c639a87088d3b1c9435346038c061a72697c69d0e4a1bd232fc7250cbd34b634f86a89a57161c24546bd8c0e1af237bc007000210dc16546ad88b2181630286f68cdb181c336469f8c0a1a7a330c47105e9182e17a860b0cc11956393865483af0a1c0eb460b8c161ab2329c7250ca534a604a80b89a4f02043728d258e1a186a068c0cd01a2006a063c0cf0196006a062c0c7018a006a150c2810541348e02181928a3f0f4417d8326852309e414845198a3e0fcc28c4d21812613e40f9417b82d605ea68fccb109a632ba68ec165051d) (ReplayFast.packedGroup 6 0x17fc14089c90fef02046b787f90fee0cbc4d583d50976128426e845f08ca35d42d48e830bbd147e63f89cd02aa0204665813b13920cbc2f283bd1356147c6d2c6cf0dbe3812665cc7f139a17fc6b782a098ff38c404049c582ca38924c9c6c70dc523b6052811c8e2f1b44370439186760e42388c04b00fd1bf614881210c6e1a2a374c06900f9130672f82be85db17dc2518d528103244c040899f11623a1c6b78cab04da099c4e889930dd225dc0d88c7f1b4a05040898d21138a12b425e84c1098e273418089ab0be2332c03482ed035e01f4388865f0c3a1bf4387848b08161362374c8b1122602044cf8e871cf6349437289c90be61c5c1ee40819162244c37489cd1d0e35bc4e485ff0542059c4768e730dca3494040804b128539ce73c89d1094639cc1ec46e98dd222c2738ce7503620a8409b813b1ce13a562e68e4c8dd3244c74b897713921ba41de89d109563a52374ce871b16335c372830b1a4a0c9c3744e97939217bc743806700fa3a1469284830dca362c73c89d11d2b17e47394e6f820e09ac73746419a4a19026fdcdfb01d13a4e259831c89fb13f42ef4e918bfe0a82747c4b303a13a3622c8e8b8c0a1922744c5c503b93a1e0b189c89d0b019c25887109d0713cc28d4e81820e099c0904e7f84da179c1484e7d82aa39e46bbc26b1aed39ee033807c9cf30ef42f283dc9cef17e46f44e75836217042e2826102823932385c6e50e16349436f8d7b00ce12c46b58725034201fa739cd6f07560ec42d68571138939c672685cd04c139be2b3824c9cdb0a442c887150d09388e7118e2a9c5317dc7144e238d161b9c1ef44d79c46135a735c3df1cd337ec0734e67883a39960138e63857239860bd8e5f8ca21a6a72ec14701fd396e31680e69cb3031c10a431f80de0c7a72bc57d0751395629480c306f935de08383bd02b235da729c0c9042539460338e4f852238b403e41ed8aee043c0f682629c9b06c46904e4b8d9e18ba724c6310c79391e2c887318c721cc26b7c9131392099438b8e4704ea27246b789d112260ef413289c91c8f370c4cf4e15819208526b7ce1513a2244c6b788b09c8b00e40c84e159c2a2724458832f1356390e2ff8d789c8312b42714d6f9392058c2f28265077a0f7437086e50c6234946b781209c7f111c0c84e3d82120edc1cbc565072d38ee19983de9c2b38544e489130e2e267c1328dc29c730bec1d34e338c62048270ac275139a27442f18265122638cc4e483bd02b20f747128e15133d38de39786e71c0938ce71989cc9c6b029408f4e33916238c619989c89c5f055c2f882909c5b18743454e2b8be60a426bbcd77024138a62508d3a9c4f048431886e11c0938962f982911ace0f724dac70b09b11c5e1dd89b48a1f1c5c28746e98dd201f2711ce1d07bd18b6316868a9c4304242b28e1f86760e5270ec6e70e1d386e25e8d209c33131c6904e178966074a70ac6e10c6209941378993020e048230fc07f0c3e1362709c6bd0d2d38462b283949c1f1c543704e0d834230a269bc0c11a6d1ba603489aa8cc71a2c3738de08a3f12ec28f86e90cb1191633186449c1710946894e098182038a703c68b0dce0ef46f04dd98dde1b7a6ebc035006e053a6e0c41f08d536b60b38d709a4f0ccc6938d8a9b4f04d4379471180fa135c30fc61f0e21368625d83289b3f10646f64d81883e37226bec4bb09b91ba64e282eb0aca1ba26bcc4a51a7535b62f283bd1c0935961b08bd89abf12946a94d5b897a07626a7c09f0a0607d26a2c4bd0e19350e00980b89a6f18a40734d1d850a35f239ec3c91a851cee1538d4e83b705d40ed47398a46376239bc2871b411cd60ac8d788e670f2c6e043db8bd60f6a395c2251a6d1ca61e58dd68e4f00846cf456f8ade357a305c0610c151c9613f8da68e3f0a1c6d642c1854e0b0238cc2a71b011c362ff84e28dd30f2c6b646dd804635120bec16b02f91b5e2f98d648d1f00946ad41e382e2078a149c2790525074613f81d085f30aac17c43dd87920f72163c2a9058d0b3615482cc840709f4101418982da06220c3c16d030d074e13f81d285eb0aac17a41ff84fa07fa0bfc16b02fd079e0b881e6868b09e468e428f84f20a3a146c27905190a2e13c828a857b0a9c15e42b9854e0ae2156c2ad06890b2615482c885970aa41654343855a0d0a1c9c3cb07250e5e1e58396863b0f3c18e439187960e4231fc68f0c7d1a36347868c8cff1a3c33f461f8d1e187a09ac6e9026918de37486368d631ba435846818dd21b5a30ec6e90c3918b6374862c80231a0400846518d02194230cc6810c31182636e86088e171c3438546af8e1a1aba333c70d0ccd1976386865c8d831c7c36046c78e3e1b1a38ac72b0e511b4639586d08cf31cac33c46ef8e6a1bba306c7350c191b3e39a86ce8d871cd436146718e6a19c2383c7070e291b6e38386da8cef1c1c33b46b98e321ae2355c7190d5512d639384b48d6f1c9c35b46ed8e4a1bb2300c7250c011aee39286ba8b7f1cf42df47058e6e16fa379c73b0b7d1bc639c85be8ddf1ccc2df44b58e0a12d21f6c6ef07d91bb637683ec8c8b1bcc1f646438de20fb209ac6430269190632081348c7f191409a463b8c7e04d2306c63b0269004630680108c13182400846018c020042126c27b04990e561e5839486ef0f341bb437b879a)) (q (ReplayFast.packedGroup 6 0xf444928a0d0762284a39dc4150e7511fe23f83009e7f024c79ec4f903e93cee3108697057501b6035806d0c012a761b08a9c9e730f4c1e88f289e6f024c05b4de79bce143279ac41918e13a3e0378e8e9e670e2428c40a9977602a2798c5d90b8e137a344c689052538762f783331b1626d670e84d88d1326d43444f2f8852344a795c3d307a23caa796c4f71b5d3cae04a83529def13bc04482bf0d221a6c34b86690c4a3bda794c2b506b13c9e2be811304c139b62f385651cd93c960b382391ae13c8e4c384569e4315c41d04e8b9d1605ea78fc0d507153c7607d80ef029d3c6e21b803105951bde21b86f69e3308140c94f178ae616a278ac4391ce53c3621b84589e1308140f94e9f8a6e3a7a6dcc3991b713a960138ea49def1c1c775c1e70d1e09ac286428f8bda0a3c57d85449dc319a43234ec98aba2f0275ec42109ee156428d46fd82ae1bf2723c69b0ca205fa6f5c08d1bd505fe20e802702fd130620e8027098137ae27883469a5b109c28e4b6794ee3b6c5644b5983f608c25a9c41d004e0af25a7c55d0a352cfe2ae851895f71a343914acf8906072254ecdeb0a1929061f88ef68c1f183c34d470394823b2453b448b959e1c0c2454a5381be31c2520c1e11482107420d8afa94832b245298a5f148214e40fb8a9d06da352434b87070a1613b45704a9d953a2bda520c1f714820d8c1b68a9d16cd290659f8e651482060259fc285050208f2593c02f03323552567c6991a912a7614182851dc1294e14182851c8d29060cb8abe947715042854a37886e00c422b804f06620b2a0c0c18115762c9c54e46f780623c220c0c1810dee10440b585d1028628dc520830706220e9c56782a9086e28ec0bd86470c961924380860514a6291c59f8b5308e234d4376857f0b0a13a42788b59169e10ac1a883850a29294e7868a4094771bdc0c08a9d034e28ea523c43709a6115a520cac9146e060437b84111482069c7308d2c94832a7451dcebd146128de0c0801f004e2a7451d8ebd062628da51dca9d1d7a060400f80270dee2a747758a371476294c1838a47000e2902784c31b059534b60c0801f05791bde7848aea800f0c6c0038d2d0ded2b3e54e8eeb159d3c4e21b84568303060453b4f119a5a0bd20c0ca9d02ea0a1c14281809e1f2b24786c31315e13c2e27b8d069e132a7414282871a613c1e01082bf0c26013a322c4770c8a06ba782c1a900421a6c34986190c0a01441128da29e07185c77d4f018ce618ea357c6af0d91168621385a10a293bfe1cc83509d833b0449a4efd86da2f4a767c0271d9e05ea77dc03100a13be62a080809def0ffc28b4ed581aa3b5277ac4f71b553afe14282811d7d3b3e32486051d9d3bce01880df00a12c9e1418285050e07c40f783f90026065257dc283050a2c9c7708afa9de3193c34c87189ddf11fc0db4eed803e05f2746c4111d1a05f243fc285050208ea43ec87d043e21fa775c285050e3ba6226804303293b6e20e80271db51306260817e858f10dc1634ee789d20d1a76dcedb02fd3b9627b85148e57178439541f785060a1404f850303ed366638084868e2713bc0448ee503ca19bc33486230e2636640564ee58442088c0568de70a153b8e18d89a89dc313e40f8499584ce265276fc249132908fe142828101ee157411f4edd82f63b6e3278ed98d320af276bc5a10a3137c66f88eac920b241c482826912293b5629c823e9da710dc768c0310599350601180ad1a8205ea767c4371b453b361bf8daa9d97025405b4ec985060a140f88ec787e6344a75fcebf04793b16277850a9d8724ec10d89989d833b0410d822111c53b0646c821d12713afe2e482850bae0a042b180f704753af614282870072063275dc27b0ace1bba727c5f102c2393a280c17702ea07621a6c34d070513f628084fc9d73159c2c84e9380de3a4a75bc16705353ad600f81a3083635560288d5502f53ace017802100a23ac630982ba9d5f044c2be83a49c1f17947074e2d9c5a0a4a756c5290186080a755c3bd02413aa6060852306f525961de89649d4f068c6144ea5883a0afa6b7c26b1add3a8e5ce8c9f034e306a713c15902120ec47134ea1844a02fc29282029d3f034c1c140e782be039a74ec5230a89026604e8099029d39ae0af8e6a9d3727ec19788cc9d330cbc4f14e97898e01d4194499f933e0af2715c1651c553a1e27c851a9d0705846c685f11af61a0c1494e7b80d205541978d8f1cf119d60618529026a19d4100418b80e2062c0ee46418c8201f2739c02f031138c62638e309ce3075c0a382169cbf15942c84e47812607ba707ce051c1e163a71ccde503b90e8e15a82b3074538c603a81dc9c4b004c0594dd785f6375a70ccccb01cd381e31f86b29bf704440a74dd78b8217141d381410cb11cc639881209adf041c2b38e470241332e314863a954703dc05d49d182120e524e6c141074d27261378e70935701d470c499f88b2261e302869292ef17442d64943859e0c8a489cdd700b122c6210851a8a3f15c471c4081922622c428f80808fef128c2714081933e02044e48333065e27344d585f7094212ec3fb84dd050e0a1422f8977130e08f40c7894304360614551491393a22724489851f133e055c7038e7e98ff0b4c19247f982b202946fd8dca8a3f244c45887f90a3e27423fccc7f139a) (ReplayFast.packedGroup 6 0x2ad415a835906a636bc582808300260fe4274866f03ca07e40c9466f9db219ba32ac3050caa1a8c37d8a8106da2a6a37dc0a1127a0db437d8a72927b2c7437dcec71b5d1a8e32a8f2d1c062a3a32ac30506c60d945408e031651114616283e9889e0ba21e3c42d169d0c16172824f085e0c44351893d07d20d7c5478a4b16a210440d3801f00620c1402880d501be0f1c58743058c22186430186fb1e36291c18d8b65060a2d0a1f4c93d1526293c5aa8411034e007c1f486190df6291c22843e9949e00c432a83e900a124f649e8b7306ca2d7a49ec36b06be2da2351c3d107aa3cb46d783ff060224f41b58a9b14b22d343518b5a927b2a4c5278b55168a1a8e0d3831b1dda3c6c351864e8d9b0c4455846559622293c00e8ef288b7171c1e985d51b762c5a228c31316dd10d629c8db2886311b42388da315550fa606a83c6849f0fa456841db849e076a1f4c3d507a60b5c54f43e786ca142a1f0c01303e50f1e1e980dd8aba0e2a035c43700d63d2416c8ad081b3046c2c48d4680d710dc21c845b00d60db41b180dd1e8d01ae22d8025086e10e406c89a5086a0f841f283e707d210c41e983c707aa11447a3855d057e1a4434d86bb0c4a24f416b8d8305be00a432a8a2715423ce4366808b068e0ab463880af0c020424060837d01b63d340358f40927b116c01283e101b210dc21c84511e8e157415f86910cd20f942188aa9127a289c57f84f903e6004c0c94a2787a6022478f8c70927b07e41028aff01120792228c45b004a10dc21c80d9086a10cc1f083e51bda14fc2288a9f004a0afc34b87070a1a37b410c89a507a60f1c1ea82d7127a1bc43398a2515fe07fc1028934944b009415f86910cd202240f28ea118e124f61e88565127926961e983d5144e0b5c512445b886e10e406c83e107ca113c4978a63134a3cac33680270d9a3d1c1b08ded057e114473040dd9e5a1b3206cc439086e29a41f08b191e72036432a80dd08b6028406f8dbb0d9a28ec7a488e505b22cd251dc08b06c6294a366c3d307aa2abc16b8b3088b72c6453182db812602e206ec439086e29a406c865503522c6479c83e10862113c7a3854101ba24bc53189a505b6007c06a817b08b6193c3268a850c2e1c1c1898a3f14763d241b08b3081bb171c2ea844f0ac603641e980a11b760e2a06ccb19086e3b8c52e843914d20b947a48f39086e0b7c5988b2d1b62022c513843507c20f941f383e9078e0afc63886910d36037406c86bb0c4a0d1c15680af06fa0424366863f00da3d361ea89a294770f841f28a3a965b0d8c5964ee381ea0b6a6d8c025165b0b947a44b19887210dc5348b1914ba3b8c55481490baa084c2188db1087210dc5348b1914ba195406f8b2d1dc6171c2ea844f1b66158c4728b35886e3cb4598836306be3d241888b349dc710e41f0843107a60f441ea82d71b060b7c5508a2f05b2004c04480df1e9231c41b18353155d2cb60a485d5042610dc21c84311b760b7c6d88aa8963305242ea8213087210dc53483e10862113c49789a5034a0b6c06a80f50caa007c0bd864f0c2e28fc55480510052064a51fcd830052014232ac3d307aa28fc16b8a2e85b710e421b8a69089e028449789a5034a2c646d985390caa2a1422d8027003e0b6c7a4445b886e0f840bd864f0c921a64302845b09a63b8c7a482d916593b8e1f082bc9633113c2e383d30baa2c5e2b1838a94d30f4c1ea8b0905ae2a92519c1a71dd926961e983d514d1255e32a892f14f519b62ae8f4c8cd7069c519465594c62bbc32a866b0a723cac1868313062a2c6458e8b1f071a19b41868b191e9210441e983d516360c6c58b82d7154e066c22c86fb0ca205ec00f82df147119b61e883d5134919ae32a8a631e562bbc1e983d107aa0c347ab81a503360c54574866b05ae15745848b0f16162c3418d835b071a27d2335c55d154919567ac8f5b1dc6298c577895705b2104479581490baa3d2458e8aa71e9a0854583866115fa13c404681fb03ca19ac33686550c9a0624000817a92af3b8c5318f2b0626255c58e4f5b94c63cac7ac8f5b06262c727adc3d507a60b5c7ac8ee312af0f441ea830d06262c6458b8315163e2c6c1c6831b12ad3d667718aef1eaf10447aac0271db93d4e1c6831b13493b8e577819b153e0c34577808108a60f541e982d70bb2171c5688adf09ca3b8c56b4da387a20f54180492f925e0c54701892f0b8e173c1e883c5038216a2693c1631a4d2b1e07a8db2925f173c2e381c5125e07042d6492f838a24bc0e08af515d2162c563492f838a2bbc2ec85c709be0f4457a8ae9125e2b7a50ecb4b071a2d92497c4d30c73287449745bf8c7216fa4c3c9871b452a161e983d5087210dc5424a1d943a0ec45104f5185ca28b216dca3305b62b4259dc31b1bcd061e21c802f0342061a542cb3b05ae2aca534c439086e29d416b8a848cc705942f98663052529761e983d5087210dc52e82d714d13d3e18d89f49e9b03dc6d94e079c0e0c727a5c31b15153d261e983d5087210dc55382d7162d3d1e1e983d5156a0b5c59e4b3587a60f5421c843715620b5c59a4deb871a37aa7a2c09303e9379e019843f0595351e2768de71a8d3d0e1e983d106a636bc00983f91b053d06363863a9a7b08b469e4f3b8d220ae2506c38d0b0a2832303c6070d2d284e79d80ac924b))) (q (q (ReplayFast.packedGroup 6 0x79e277808903cd1c9e79182bc8023022400843e1840a0f8478c4717881e267a322c40f14a50aae15586448df7140400d4675879a19d237cc4031a3905361d6814c81b30d7c06c46dd82b23aaa366c1611ca1051604d814487d705641f546a5804605ea351c4151a691a7e1da8e208cdf0ed439943db87920f6a335c27f1ad119560d08f14869b14c41a645dd82ae39fa2d0c1591cf1147e1e1851e8a2f0a9c39344dd82d61b721a2c5f3068912fe25f84dd104a099c3d244dd84d209b43c644bf902a20cc1358790890b103c38c447988320afa047c08f0171110622084430bbd116e0cb8b588403149410044578ba617342828dd288ab11e4180445183523a9a21ace031a26109475f4431830206645184145828a050c1f6c4fd03e90fae1d88e0486b31dcc3ba84068683241c4cc80a511c50cfe133890e867b12fc20343058b8a17342d342cd87a237ea127c5fd1e490536394871707b1047e0ac811e827b055c7404083843e087447e401189de0792005c4f90a2d001e0058acd000e093c2ec85c707aa113c09e80310022020c00e814d0906102c26e8adf148e134c37c89f9141e185c197804e829b0044796814d06262d5a0a6c083049e0f441ea8311060e0c4c5b78b4b143a3d3a008c24f027a00c400880071e5a0f441ea844f12ae3cc40a68a9916ae007c188830716de2d2c50e831b1e3627fc50086a506661864027414d827a001c56f840b049e291c37a86031e360c6c1838ad6827b0b94796824f07a20f542278a4b06260c441838f3114ae293c5228a4909a60c6c1c68a00802310bc0058acc800f002c003842f1599001e00580071502069c0a68a38800f002c09e82cd01063cb4127830706220b94189830508160cf45478a89151628b4045800700210cf612783d107aa069c5718a4f148a3d4c52443059532069c52b42cd94c619b4560414d85ca2b3209ec1a503523d44540406b9d3a1b0c38d400b80163cb4571400b849e113c0058e0300d6298c4ab866d15322c4c0d2830480d7002c57a8025049e103c04182bf0d221aec34e808b1c0601ac09e8315152504f61868a89071a0d1c1f58f4b05e101ae186800b1c0601ac012840f01060afc34886bb027a0694335831515ae2ba45608deb0aba053455e406b804a103c04182bf0d26181434d86510c4a1a4435d806b08b214e4166840f004a020c15f869b0ca205ec54c42cd861a022c057817b15120c5454982cd071a3b9c6cb4305881e0f4c2278a6312ae2a64013817b1d9e193c29c86170716035407a8efb14ad002e005866d14c6022c3368a63004a103c04182bf0d3618942ae83d31e3e02b2166ca93023629fa005c00b1582069416642ef93f2283c19788ca859b380c53d400b889e24bc127800b081e399420782b90d2618145238a8a8017093c0418a63001600840138a2d03b703d405d400b881e0aa403583d103b60bbc30183050dda002c166833b0fcd0c161e983d1067a0cfc4dc42ef8d220af20edc40f08da11c46d18a891d9e05ec29c8ef1158e291209ec24f055201ac0a485d5089e04f44978a6314ea3cac0b58411155e076c177866d154a08540d28661154213c41a08aa7060a255c0bd8ab30c8e10c43764341889e04f44978a7514c63cac55781db05de19b455281a50bb2171c1e8830706220c4c5558aad09ba2ac4559838d09a6259a177cab506c20d743668aa683b7113c09e8a63125e29d47958aaf08220bbc55a81db09da03541a08aa7060a10d46f64341956a3cac55785cf0b8e0f44183831106262aac5588ab30b4e2832177c44f027a298c4978a75082219b455281a505de2a9c1828e6285df113c09e892f14ea298c3368aa5034a17642e38313155a137455984d312c1076e227813d14c624bc53a85c70baa2ad40ed8563154a06942a0896283b703dc472413d86822ad404182ef154e103c22881490b8e04f42ea83d118e203540ed8db3156215741e285a5154a085414f8ec312fd076e1a081db15690d0604182ef154e113c182840f057e1a5c3838359155e11442768c710a16035421a41db8106093c1778aa7089e0c1420782bf0d221aec34e8359155e11441a08aab071a0d1c1f581db05e10d0604182ef089e2a9c182840f057e1a5438086930c0a01ac1868da3155a2acc23683f107fe134c24284550afe14e428b42ef86b22abc2288083049e0f441ea82e5145e2ab400e830715560c6c00889f508160e34559830f1561004601882a900d60f4c1e883d5063620d44f989f51e360d04352869f00220bbc1f6435981060284127814907a617541e883d5089e0ad419c8359042e115c55382e5155a3cb46d7845b07fe08641808aab063627cc4ec8529018637c41bd445787a61144041844f081e0c147968daf156a13a46f68c710a723c7a228c3d307a2022c0448aaf1e522a82182c027125e29d20edc31b155905362e3813d0072081478c823d07f207c415082050bba05340ed4083860a093c22880831e5a1954011841108ae0d8c3378b0f034a3b7222bc0831e5a19540118411060a01ac0a485d5154e2c741af8b1f0cde2c1c0d2817b0c92181437d85390d46084c22b8b1b09f2134c2d046fb8c921814208806b08b11a8e01c806b08ae2c6c0c984d307f216862d08b248cdf0f4c2ae80fd0715020e1828acd0caa008c208830501420f4c1e8836d14e6) (ReplayFast.packedGroup 6 0x121e2c38413090d30ee1998331134d30e62888513067930de142852f0bbd30ce0ad804b1a7913f627e81f098631ff43f08c2d8a12020260ac4ff09f6177a609cb5309ea0cd2607c447032513d635c869489e713d427985de9783156c5e04c0b885a14722c6c56507661632316c06f1c2d14b625981850e4914ae296852b080d129e113862c892f125c253449b8bf6126c29585110ac501fe0b0807e8c3f058403485f1095e0cc430f4237846e385203fce2d00fd18b602580e70c5a3582230c461181501562f780549817119c6ba4c03859e3a5a332c4530bd2019c6b586650cd501560b18e3a80a70d3c1d4400180aa00040294b97972e2e9e5d381a5033e30325facc9d194216146514bf18a02006c6f2803903b9077e0ba81de97df05841484bed82c2151a5e5c4f706a12f2665c8cd706d22f6a59acb351a212f1e5c88cbd19d60db45ef4bc386d232ea5dfc3311c9d2e5e64f8b9718352ef647e8292977332f466f836317bd2ece2e685c109bd2ec622f84651ae9118e0c28c4a88bb17342e084e28163118c22e8d74815703241224007800e2bba002c0b1000a02aa4f6c3bb075a24a239cc3ad0e7110562418414933f17a44f64201844a080218fc4b3063d0d3629b899e8087113402140cd819a0d325d6c3cf1c0d2e9e62a819718512e5e0cd8c488cbb066c62b462b8cba18aa5cacc25098232e209fc5cd0ba60e0c09f83a497270e7c08a4b359a360d8c6054b1b96362cd45e54b1b86c20db45e4450f883200941b6850e95bf2c6c56f8dc496ff2dfc6574b9197222f941b38bd897230dac1b48cc2971f309466c819b189d2dfe60e819b18952df65bf8b7d034e06646394b8b8892063a5c4ce9f07152e1e5ce8c9f03423122582c41100622c125c2cced17072ea40d38c2a86f303041bc4b7b96f631dc61e819917852dee5bd8b8b03362e5a5bdc1a716f52dfe5c98b8703362efa287c50f05792df661d81a118252dee60b81a118792de65f68bf106c22fba5b9c1a317192dbe045836318e12d9618885a696af2d945ab8b8916fe067c5c14b5796ae06940cb8b9496af2d5c5d64b6596ca06a40ce81a318292d965b28c0f034230b25b2c1a70332316a5afc44903212d66678836d17c52d5e0cd8b8e96ab10e40cd8e8c969f00846cf4b4b96960db41b18cf8969733dc1b28cf4968b2d145bc8b7b06c22df25a2cb4506da0d8c5de4b4597720d945d94b3586c630e2596c4ef0a192c665928ba716322e02592cb251c1a3032592c1a70332315258fcba7034a2e0258dcdc506ca0db465d4b19834e066c5c64b1789da1432353c6a717622e140cd8b908d4f1a9c61881a118211a9e0cc81a718c50bd635382f4962730cc5e38365186d2c4613389d291df087c4774b05803e355c0bd45d982f2176257dc02506da367a45ac503116927760118b78882b105461a49d3820e1bf2479c22513a5151e2f685470525020e04189dd045623ca57acc0306c22fd208fc1090762047a571c5f1052507fe29281fe95bf35945ee4ad782ba038226bc5ef09ad2b460b285f31c452b1e17d83249583148c1bb4abd836209cc0e44ab587e607d24eec08313b92a7e28483b91c1d151e57d8546948f353c74f40338066062245cc3bf1c69195e13a88b8820b041432b44a7894e101a2ecc5d9003522e62558d9487b3057c1ec8a9f148d22d604f8356910710747aa487d910621f411582251169220e4608883043a22e2559c5cd0b8a358a558c1c9054204dc5564a579ae204e410a4a4f8b9a174c52b49a9877a293a2ecc5db0bb2025c4d44aaf8ca61952555caab133927b62f585ed13d92ab62e681bd04be11ee23d81b69303148c4c04aab9222099c4c84aa984c609da553c3bb06891dd61e4877507d52a961d881090e792a8615a8eaf10c925b6112896c953f1b84096863102392a6e47f80a512752a6617283168ee705dc0ba81791ce11236246877295270d2428243df82c60cbc1ef40cf842608440678190951702fc2a54a8989421382542c17502f20842540cdcd0a8d29fe1e6869f0aca29d63688704867b130c19e45458bc214242a24a7382f20ad4281840694d3087c3b9454b82be02946fe8dca8a8f152c2da854694bb01dc0a7488782b2221a52cc3c3074d295e1d4813f0705294e0af80bf148d293e71b8eb89493004c03b4a479bfa0f62522c0d3042d28fe061837a9477244405289b2945f08d42b14a2d80760c92513c5ef13f128762f283b91c09283619d837a94030ef4136834493f302fc73549f5827e085a100c0bf0401276621b8e8c93731494112854881c7332c07149a98136053a351c5090d452696089810f06ad267e06982148c131c742a145bf9b32192a273c4e71d59094604d8250824f1b44342412582121cc472f41238246049c09240e9879216fc36e40e581d204a40724105820a18224b3c36d098100fe16b803f03ad258e1d483c492a326a4457832f138d2536040887b044a227a44cc081130a089447548939132224c44bc32d112d237646e8951043a25324abc467048924f61e185a6920f044c131404380860642027c02f009d23f657d854884a309440fa48cb8a4a02fc6d34835807200dc10b47e79a9a0b0239dc4730e750d166f08d6706891c5e21c87168eeb15ac6ec47738a4a1522027c021009e184e30987188e6700941b684ef1b3d)) (q (ReplayFast.packedGroup 6 0x1c9a523c5c30ba61392522c4a303911cee2c3873a85bf0b7c74b4a438bf611a46ff46af844625f218ec52301820cc42578069063a1abc1bd418989de062251ecdf5000928ae29b8a44930f261c242457b8af6098a39bc1b30e6d282e781864e846f14bc11b4201817e3c041004121820e09ac0904125876e0492178c5fd05e127ce5238d4a93a306e45b349cd84ea3a42422c2451a9520ae63c8c870492324a3d9c82b0f6608a442249b584fa02fc31f46fd8bce04241db86fc934f01a45df49438a66091410a486b8bfe0a72427c32f0b411cc62b98d948e3309d462d46ff881e3c1a37ac3ef07f2147236dc2291ac1199619986648da3065c0cc8b9c8d8b2dcc62446bd896217bc02a833313691ae602a83331b210e6e1cd83508d6f2d2c5bc46b5916a3a7a355c453035513c619d8ea8811b023477084f085eb0c6c17a43fd87f60fd423543f787fa0fdc23541df82ee077a354c52f04251a862fd84e2892f125c2d44189887207ec0cf84590dea194c3348189001207922decda3062d0bd617a8b528b6f022c1b284ed068d16d62da8beb06c22fa22dac36d06c633ca2bcc3bd02b2383a27ac0551ace2b8a26ec3b513a1135609c8d70892b16d42d9833b06f60e5436886c488e3374c272400387920f3c00189a688130e1428d434b8e62163a190c2fb059e0f02179c11306860d5417942f982260bce2be825e85e308e40b3829e80070bcc178800305f6250a001c3850ba610240a3832107060d2c00182b500e6050428f82f90035102617882cf158d0be61fb84050a2904ce159813285e70f341e489ba85ab044400d42c785fe0f0c24a831682670bf4203400387960f2400189c082570c8c19285d3028e0e0a001c2c700062be417c812b05e60c8c19285cd02820ea2095c2f9058e04cc19182c705f204cc1e083c3025504ce16a800315f20b7416c82df1642294420c836702662daa095c2f905aa04ac57c83cd079226ec15a8349070a0cf4435850910dd0f0619183250b9a27321a1c1131cad0cde1e183a085ab0b1c0958337079e0f2c1e489f7109e282c42882cf05aa293c1a4833c866f0f341e48a0685ab0c8c32c837f05aa05041d483358aea15e420342f9879e0f244d342f385b20b7c16e8a5116422d840108419152d0b1e16382f187960f244e042c7879e0f2417d89a680070b1c57c800305f22b2a163c2d90006134c1788af9079e0f2419a86b50d6e180c37f82c7166616141f142f195f2000c17c84d305e20cdc00184d305e50cde58a830316550be6269840d09ba0bc435a86b70c061a4c1638d4905721c641b083c105720d841b3871905f20cdc1858b5c866f0acc15c83670e323524185833714de29340b980950076006a17cc361165e299c51e400395f2103420482f916460d0c1b3836d06c22db45388b6308e20dfc59c82c700062d22238c095079a0f241a983c314323b2c1c48509142d0d0e2068b23079a0f2415c86910c061aec163834309a90be62048acb061a2b5417c8af880070f3c1e5800288130c4c57942f9881a07140df8409057a1a4434e82f9157110260138a7887832d04521847114d50be61e783cb00c211dc17c42f1879e0f2417883350d6e1aa2179c2c70d421ae41e783c9066904ae1618acb15f20fcc204812b05e60f042db80250b7a0d9c15c869109ea1aec1a145bd87e610245b68a6f09ba1ad435b86030d260b1c15c8b3306c23b345ae45b787820fcc2048a97057a13d634886930c061adc16384dd16da2d8c59c836706fe0d441e783cd062e0bec4f944dd879e0f2463143c18852102419b869b0ca205fc2148a78866f2d4c15c836715210bce57c840905e60d841a186bd0d2e0ae2179c315066d000e35086030d561a44179800305790cde57c812b07560f3c1e683c907820b1c19b836d1a921a4c35b833509a613565b18b3906fe281a1e0c409079e0f2c1e486a10c061ae43558691066a0af4269800305e62d2219bc3f3079e0f2419b833509a62d8c5388ecd16710cde1f98409079e0f2c35a86b70d3a1a4c15e800305e613541858b411d9a2caa095caf902562bb420f842507820cdc348869d15e60bc4723830b150d13561858a6a8783102438c8a551456009c6c443378d2e1b6c1e08a55149a0d9c19b43c18d22180c1f98409079e0f340108a9707820d9c1b68b5d14de3b3427a8b3287831a5c36d8af3066e2b9a099c399168e1c64348869d05e20c545ba412b95f22bb409583f308120f3c1e683c1005200ec26a82b90d221a5c301869d0d761b6c16482f106860cdc5978b2b166636e409944d5878200ec014842502560f3c1e6836d06c21354348860305922a0c63b8b2e89ab2d4c52d847115190f0609980f500b104ce212813314f10cde1e583c9078104ce5a9869b0ca21374530412b952a0cdc60980450b7a04ac09985b709aa1c3c30e807a952f0d8465d4a95952e2dd42148a9495072cdc2128a8299770afc709834296932db41858b4886870f2c1e684ed06852a5e20f8425152d31de01383cb0792299c16086910d2e1a7436d82f116560c2c59983c18b0a0f02533c36d14ce11c607a8eca85e30f3c1e5847105e10b1e1e783cd058d31ce0d286a498c7134c19a44f580620b2219bc3cf07922d4c27a833698270f3c1e48c1289e313c40f24c5b8bf20a7261ec439005e1a4478286531ce5) (q (ReplayFast.packedGroup 6 0xf7e3e287d3030a1eaa1d1c52314ea1ca209ec08105620ad429e410d821a04f4251885f01020ac415a83a30fb6273445c870d02720e2c2e98382874717ac3ad83c910760f7c375868d0db61eda09ec10d010204f43e084a10ad60f2c2fb824704f60abc159831707560e8c2f6883f0c5e390437743a38fb60abc15984a1062e1e841d583c911721dec3af413d8942091c0408403080217ac1d1879707d60ec437086311c4e04f413281210fb61c34559886b036e0f1c0e443a3875a020439c85eb079212842b583cb0bee09ec15882b50c7e0e8c3c987991d3e1e2c30681210f0612cc37786df07b6057c1c387668c1b17ac6f086e30dbe1c743778a69095a183231fc63f17a2048231fc0810e720f243e280810bd609ec31f880309661ddc3ba463f8bd609ec292877509661f7a086c08105620acc15a86a7021a214c43488610e720eb442c8e9f102218fc35c81210f9e12cc09588428d73087c1a282670f4518fe15882b50e72216474f88110a4a09ec3ba87a2821b1fac08687f2829b0cec51f410d8d4e04340a6453d8a461494546414d8ad60f2c13d808105620acc15a87570e720eb43ac86e90a4a053437786df07ae0cb40958754829b12bc258875506561d1a086c10d0ad60f2c13d808102c60ccc02a86df0a7a148c0a6863e8a7b015436f83cb01020ac415a853d10963a7c40285250c7f1bbc25784b1101a20da29ec0550dbe0f2c1d6863f0a7a149437784af096220e419587cc8a7b015436f816314e21bbc70e853d09ea1ae409087c68c7f015437586df02c60ac415a87c914e21bbc2908383017a18fc033806914a529c625784b114a7200c19587c68f93015436f81630a4a1bbc25784b10f92048410f84f48f930ac415982b502561f2250acd2f1e19265615782b51a0a0db468a48ed85620acc15a8bff18020c6c5fd48b982ce27321f5c5eb07d521e610c8c5a8d73058c35c47d785660ad42b385650fae0d0c3f5477785620ad429185250eed21ce116808090e308a450047c185620ad429185250f8121b61358dde90070ac415a88031d3e20e2374c2b1056a1ba2432c343104d1f1e15882b50f8e3a7c3e643a385620ad429185250745215e13686fc909f220c60d483f8f4204f441045b180c616c2406c32b0f951dfe13c827f02421f123bbc7d31d3e1f92108c52f04211dc609087ca8573181c15c476f94e2265239ec01901711c462fe829c8d3f10740bd46138c260142019c43f006519fe2e585a88c1b113c26f43d9877a05642f28da50d3d0f2615882b315290e8656588650f4d0d660ad871082431e1c3ed83a10e960f644e4812106b21f4c201801903ea0cac15882b51d3e0a8c54b81550fbe1f5c3f287ab01020f3c034827b020e03041168e1886b304844e4874b06561ff43eb80bf04fa0554083826b0fbe0f3c034860d0c5e22e43f041218e960cac09080690fbd04864e4874b075604843b58403003207d43e980c982ce08cc0648a150425048619583591392048408387d686b30f241e7883e824327240aa832b06b21bac09080c30e7a1f7c42787f2824309f4306862f0fae04843fe435984fa07e44e481550806005c1fa840107f60ac415a867f0c7e02f406181930e7a1d343b783591cde0e0c0d685d303b11d361c387e48e7b1dfc1c3885a87b31f6c57987db0bf209d415081390e32086452889c907421d2c0aa83ab0656100c1fa840107f60ac415a83c30ef60f24573874d00d20f643bb877d11ca1dbc0a6856b0bde12bc6c5827b0ee10f661ec884d10a6206c54881090bde09ec39e43d9814a0f623bdc155107e20843bd8851079e01a413d8107101a3924476480d85620ad405f80c10f83203474f88568ee30d6436f83830a421bba3a6c2b1056a205c41f883b0ee220dc0a680a51072294c74f88028dd31d3474f875887af17ac1eb43a187421d2a353c6a710da17bc43946a78bd217ac43444d796f62df42c586a687fb058c26b43a18fb60cac4e4878715da0e84374887110ee219442a87c1049e2bcc1fe47c18f820abc15a8db70efe012c5da487788060fd428e48718806005c1fa83fb0bf212ac32b871904ea0a842e685af027607740c982350a352196432887087fb0ff43e0887710f2114c67346e995961ba21d0cad5037a0e82579c5ff1abd1ba60aa86e90242208473d88168dd3055431a86311a4a1b842d086e9107d2bb615782b3062e12945738869066220fa573c32f0666210a1d1c78b1d3e1e621d0c2b3056a0e8c1d081410b9a348256ac2b3056a0e8c1d081370b820a82432c3b110c92b2e56583b7077a217a565c7a1075e1e7255ccab9077e0ef44284ab98f2e0ee43d0433785660ad42b883368657131c15882b300ea0caa54fc46905d12a5e02587aa952b12ec19145b185620acc03380690b612a4615882b5017e0304546c8051d3e212a2d8c8370b621f2a244cf3d1a9e026c2444a87846a0a72151c2350a5e084c09c82a2950713fc1a84a799a4638c2538c26d120926564ca890494df059c2ff82331ae129ae1348a9e94cf08cc6e8488b8666222a51dc4a90932101a50ac5c31ae127a651d88ea9247248c4f48a0f140228524b4c5c10a09256e4ad832f12d129862888513080d296e2fc8f1694ab16946054a5184ea39da238c5fb08e1293e20c8efc8e6f0ffc39b4a4d804a0af2393c40f0872) (ReplayFast.packedGroup 6 0xcae3e181df06660cc441e42bf865a1d4a15cc26917dd077e03a84c703bd04960b981770392120c09240e58096039215ac4691af90ace0bc817704e63752158c27502e605dc52242af82e605dc25581c8822705d462540e78226039a152c5950b66164a14fc02508321c4a00cc165065a12bc00c42038a9e155c2ef4195887210440cd8458825b26c419988a68153009404580a9057d04861da83bf0776286a086c26b134103fe0ac815702aa22fa073c17902ee15f413140c3936e09b448540198be21a2200bc7ab002e039c025874a802f005c0908de30fb6039c3f98019021a030c199874a802f039c3f9815f0032005c6b084f50d0e043469b875881cf03fc1c4876a8187006400b80ff0bde27e473580bd0182201c11a812a80330a9400c8811053e04b400b810d032a21643be88690a52030c07386270c5219c43438203030a1f3c36b8120853f03fc1c48db7053d04b607f8389008a0a7c096877d00961d8a096c04502590a7e07f82af05622a7c3de401981fe0a7c2ae8195003202dc1e087e0853f0ac415a8e9f054a21640ca877d01821ef414f8869094e1d8a152c19501fe0ac41578db7153d0a7e07f87db0bfa04846f184d5025507ce25281c8829b14a40a64017802e06561c480fe802f005c3b5412d81fe0abc1588a9e821b0e1407f401781aa086400c8017055e0fec15a810d03e604843ed81950e3202d443b83df179e1f82086c10d053e04b43ed429f81fe100c00c81f5054507ce10e87d282cf1b44362410d821a04b611387aa825714bc10a410d82561e5c10c812b021a04b209ec5e51c09043615a82b306860ac474f810d02421ff43f587c50fca03043bf87f30e9617940338aa4825b201411087aa8257086408682b505660d0c158812b1d3e1ff43c387eb0fca0f643f9412b8806086408683f50a3a006406a80b50242005c15783fb056a07cc0ca8bcf0fa607ec3c385b5014a2f9a086c12d0fb503fe3c380810fe617ac07f812b021a04f440d8dcb066e1b8c40f86c702ce152c11284f10a79059e07f810d017e030429e413d856a0acc1a1808101fe04f4115829f010203fc13c87f30bd621345488aa50b621d5a09ec2b505660d0c04087f30bd603fc0908167053e04f44268a910f962a940338756853f02043f985eb01fe035415782b1056a372c371871d0a961fe405e804507160e0c29083e90a91059e09587db04e221e207fc12b066e03fc0b3884d0f2e0ec4428416782ce0eb41dd879c82cf1e841da885e81ff04ac19b808101fe059c3f985eb07b6372c0b1874282cf0204426879707d6214207fc0ff0fc104a60b38233053d03fe15280ff067604a214fc5f904e20a7a152c74d0ed503fe07f876a825b09c462d40ff8e9a1fcc07f812982560cdc3f540ff854a0ae437186c70102148c1bd812d0dbe1b3c1c9837106da17ac09480bd06ea1b84318871d055e0ac41c580ff0a92113c19580f505d103fe0408541056a0e2c07f82e701ea301207fc219003202e407f43738042184a07fc2b1056623b407f813b064a04743c943718a0e02042f586c70a460dec05e837706ea1c7436082af05620acc15a8371071602844ca831b06561524685821905ce03fc09d8167064a1eca195c507055e0ac415a844f0a820ba407e86b685731b7c36786e30d8e0204291837b025a0e542b482af056a1d5c15c8d0506660cbc42983c9106d0ae6095857f08320ae2152c6df0d9e1b8c36380810a460dec09683950ad20e4c23a85eb06ee1c741528543086e0dcc3a083a1081e0caa1d0c40307ea0abc15a851b1a190dce04085230dc61c742f586c706ee150c21b86df0d9e0dec09683950ad20e4c23a86c1054a0dcc1b78025081e0af4348873f0dd904ae3f983a10242020409587e10ffa0ee41eb86e10e2a30c42f587d70b1e09b43c343a1810204ac3f087fd07720f5c371871d07421ddc2a243a1810204ac3f087fd07720f5c371871d186217ac20183f50a2a0e842a18de30f56067c63743a18eee02021c6c33b06f604b4708432b8dda3cea09ec27904fe1dc2095c10d01020acc15a8003025604f440d885506861784426856510a20cac41b832f0ead0cae195840104fe1f2a095c12b071a0d8c30683a10c7e100c1fa8515021a020400c82af05620acc15a83c506861e3c41086b9102e0c6c5fe80b501ea0e1c174881d089e148c6e7438d8c1a100c1fa8515071918360408509056a0acc086882706860f141d0cc3108060fd428a83a1056a183468b43a1821a0acc15a83a115722192306c12b08060fd428a835b0c190f0615a82af15bd0e3615a8ce4825718fc20183f50a2a020415782b105660ad435383c10db60e3428487a715420ed46848cfd06760c6c42d812b10910e3615782b51a1e34341c6879d077e2a8236dc40307ea14540868081055e209c40f85090766343a1e0c40307ea14540868081055e0ac415982b506860f0441388170a1233fa353c40307ea145408682af05620acc15a86a719fe0f141a1881710421ae61e4874f0666208a353c10d01020acc15a8509104e0d0c1e2463f88060fd428a82b31862334a317c57304e631aa306c2af056a33ac66f8361197914f615882b5103a3a7c3ff44a38ace0594535440186560f243e5875710a601542588dd8821b1f8420183f5021a145415782b50e7a2b7a086c3370219))))) (q (q (q (ReplayFast.packedGroup 6 0x24c3308237016d077e76981a9142906ae04583630559039e20e8027153902f66ae834280fb077c3fd87490f5205e400a817302ea039c03e87d1145607cc19587e3010201643b485e1017a2c6203ec0e70f5200643a4801502ea061403e824f00b21da40258b8c80fb1d2403180e70f5200640c2806700fa05d41708c4903560a5c6bc40e783be1fec03187d904ee039c3f488570f09077e03e874903be38a43fa41df80c609d43ec81df06661fba055c0ab042d091e2b8893c82bb30947338cb880fb1d2403e87dd065e1fba03ec74900c6057413a807d0fb2077e00c806700c60994727415d80fa05743ee87fb0032178c03384b10996005412381f3049e01643d481df089e136438787090c3a35ec1ac852d0ed9091e3d481ab87ee00540b9817503be2e9c5928b9700b208cc0d5415d82ba09dc031415d80fa0574123801900ce018c1328e4f0ff6018c13887d8848f018c139876482bb1d242bf806304de05743ee407d848e1d243f7806300fa0ac4159826f0fa90ace414881505660572158c06304ca27141de83b10776206407382b310c501f603182650f1a0bd4073826f0f4a1e4403e89c4848f1d243fa87ef063e0ac41238784863f1fbc3ec801900c609942f986cc848f39f43fd415d803212cc1e7878502aa1fec031826504fe09dc3ec824701ce179c2ee87e90d161a0c3428565076e39b434086b11af61bbc38a858f082638f418f8e8f087a13ac0ae447588421472238c0730035118e2d284f708c326946d444598662225a1a3c08b068d115e2e985c50ac5005e00b84708863005c5304407802e28ea201c0171c71100600b873687f7005c24b4335802e0cd21fac01718cd0b5600b82d487d7005c5f843e9802e1182058c01701610f7e00b849a87bb005c29543d9802e39621ebc01718710f2600b8bb08783005c2ec433d802e0cf21d0c01708ad0e6e00b86fa872f005c2624395802e374a1bbc0171b090dc600b8d74818f005c06340c5802e0312068c01701a1006e00b801a866f005c203430f818217cc73542f585661e32170c22301010ad62fd82b4857f28ac1c542b98b9a13920b3c15902cd0abe144876e8557067461e4125880a0492148c0270d3d0a2e2fe8a86849713fc1cd41fd886229da0e6c57114b106be2088c7282ef058457140538222014a001c00315b905be13e88ca82cf17944d4415d82de0aaa0abc27d0ce9049629986f88203069c582403f935600fa074c167181a306c0ce8b80817b113c6194063855e018a03ec37106ee1e6a037c5e501d1018e03187d9017a01bc03e8063097e05cc0bb81c902ea312c60e8c7b16fe066423b8061173e0c4c1708cab194a0bd465340bd80fa006413f817902ea05dc3df87af024a179c3a28c4b158a31ec644806702c20ae40e6824b0d161a0c09a8ebb017a07f429082170f5901be03e810100dd04963df82690f5d040603184be80df01bc03181010f21044e6c783dc820301bc3d2806f0bce044c342871502021e7c1dc8794822705e40ba8291051a38ac0ae82190f720afc3bc41018bce01bc03e817302ee040456785908203159c3c6406f80fa01bc08387d480df018c03781010d1617743ec41018c6e018c03e84bf00de040436e882e82031f5408083bd0fdd04062f389d280df018c03e84bf104a01bc0b98177039232b41848ca880df041c031883302ae1efc0808813022621bc1d88863024a211c037832f0ec904960b982fb185e06640cd8baf05ce33ea037c01900de12cc13f817902ea3a4c5d686b3017a1a34145820e82031efc00c817508c501f63fd87850032018c080812500fa0c3c0c280e704da20b41db833702ea06bc18a8c52835f091c0b9817502ee305c6228c75061631b40d7865f0c8e0c440bf8c68861f20041368788824b1ec413687808203018c00c830f02020614092430f80fa039c40088090dfa1e22080c0630202049607387b10f6a1e042f3815702490406031824701ce05e40bb825b02ea310c0808019061e1e443cd85e704360a3434586830d0235ec31683770c160e5a1bbc3b30f290c3e0ba8173182205dc6218247066e31941bb8c6106120c3c62f8c5d035e361c0bf437781ce0dc61de83b710b90cde0b98177159d07ce0bc8175066d01f60bc817502ee097412d85cb13e9018e00c87ef03e60ddc031876510ea058c19985ef0e160152031c1f30fea1fbc1b883770e92006425885e502e605d4033816306661c2c6c583ab1d0a01f4241861d09ae1c3c031437783e61fbc3a287bb0f7e0ccc00c8d930b421e021b8c1f30fde005402c82f106561ea43a480190fea020433287d0866f08d4108432b82f205d453341ab803202043fa87d108a60614335865b035507ce0b9817703e50a2e10c828a857f086c6e8880a83bf05cc0ba8b1880ff171409d8d7080c7113c26c40198f521f0c0ba81771ab61f0c0ef832b00320afc3b0832f108100663e1817702ea05cc5c783f70032093c6fc8d7280330cac3e185010ba61dcc0bb817503ae018c0b980190ec220c440785f3043635cc022807e80330cac2f7817302ea2e3c22787c302ee075c0318d73184a313c0228197003201fc3ec432b8f86077c0b9817502ee20f4433875d057e35cc6128c4f171e01146fc819b07ee093c30f882e80331f0c0ef875d0ea600643a842bf8f86077c19582bf0eb9) (ReplayFast.packedGroup 6 0x1c4e65f8edb18511c3e64a8edb183514066638c5519b2320c0308cce807f010c226803e87ef08d452b43b3834e0fda159c3b3056502a61b180a889fb009427e429f86da0a7a201c501080510061f884008dbb1b7455f4197832e2afa385c1591ad913d62fc84f48aeb17ac6e542ad80fa0ab2029c57500a51c2603e83368897060c225420184fa080237ecbd5192a306c4b38ca28df7129417384e08df3009450946ef9842308c6068c2500c2306220ec07d08391bae2ff8dac84db272c4cd826d121d18b61098a85018d17661af862d1a190f6654283d88107020c2ec46e9933623a410e89828137026c0a746dd8302067451846758cea236a0cbc181032e29da36dc227043623c236bc5fb0ac50cfe4cd833f131d0436086898a8133176c04c441d872a1072313cba518a6066461344b99b8e189c6ee84fa87bf138425c845707be168c03146d1872a126a362c46909c1059e13581668d7317dc2d646b3897a2e2a358c51d03211abe23283368d4f12fc45846a580860ba234fc2290101125e2e685ac86af22d424b8356851b148c2f688fd05191a3e0c0868f033a065c514468f830228d40cc8a7c8d13060c0c7844b8302112a342cc7b1956312c653806119511a064b28900802f17ec5238017084e158a33ac94f043a251a338c3bb0772240a228c5ed16210f062288ea287430204116822911c502661e0801b01320e82336cc25189e065c64d466b98f2326c6248c9900c2325a218c063086216a223bc3ad1255018623b806106363c4459d421f843e020411486ae8ccb32bc5cf81a11895197e2fb85a88c73306c4418c948817103c2058cc08413111c0de8d5a83bb051c10481dc86930d2422a448186da3cd220ec481066d105620c841d082a30fa1d7c639077a0ebc49442638aee098a32dc5cb0902177a2bec57d120d18fe2fb84de8573170415c44f38bfa13ca129c5cb04a6084a31bc03d032518b61b484fa8c4f13ec1b68dc68c3f23a430ec2251305184e44488bb1192280446745d993ae17644f741df8a82077a306c8c5065a23222f3c3351525179604c8d068bbf14d42998336874f0b541d345d9844a23da075c0eb01e2053a2eac29b053a04ec74441898a8210340c445cf85d20dfc1c545c7870a00fa2dec5f50b5116d62e585c10ac504b609689b28b6717fc6f445b18b3a12fa076c0f901da053a2d0c5f70a311656049801a8b2716142c58cb287b70f6c4c98ac08b2300d4516458f914e21ec05288848af302044b688de8adf0b541d245698b86174c2714557822a053a2a7c9e3043a276a2a5c41b0d490616292818487a712dc1e9447d88fa0c022a2c58b07c5139e19a83a6821f043c00d4185830a088c273453d85120abc13b8c928a5b04ec72e41778096056c1138e5b02ed0a9628483bf05491476020803d029d079604f85031e1105261b6802308f21a5c38386910cd20224277851d02921cac0f2452b834e399a290c4ed0355147620e8bd28a2b0db473344fd86da1a3c5dd847888133bd427b840889f713ec27e8c0706ce2fca27ec35b06ba2fe227dcaf5181113d62b982710b5501d603a8da089e714bc51744f18ace09ac2bc44d9933609c44c7421f926a020410f8938800f001c4894203800e080a26bc00709f913560038a5c898f001c78e43ed800e0fb2262c007182912fe00384f28967001c61b408f800e023a220c007088102660038098895f001c2b7444b800e112a1bbc00706ed12760038d3e8937001c2ef414f800e053a228c451163d0d2e08385670695125e1fc84fb1c8a085a248c33312b1039e27680e687a3156428c4007800e2ba41888acd07a23b6c53d443d87e611aa1fbc01f1d190f5600f8b2687a307140e08e030b8e173c2d4800715d20f441e243d38922138a1d8c3f90a35042e0858156871b13e460542f5803e00bc0cc80508557009451e42158ac203dc12141f3883639920a4c41b165902de0f989f6800f0ec410a82e307ee0854155835f092e298c49780bb000e060c2ea8149085602dc10b83d107aa0b9433682d907122d5c28d83ff06020bd41c681fb16162c3418d8b08871b2c04581831b15fd0bd61e983d112920cec4a5421585560d6c1af843d07ee05242ea8a650cda02ec58380f514720bd457780070342060c10a866115fa07ec49a42f587ee0eac21085590a360ffc2de42ab8b9e0e342e383ab087a16b41fb8f2d09362c741b48a6d0cda02ec58780f514960aac0e082f485572bbc00382ab0909126e1fb84971e5a2d441838b4306360b64598443d89560e321fbc5c70b9e0eac1c685a7061a0fda1c6c43d071a249221ec3d1024210f41d683b3125910f61e8812112560ee449343f787620fdc21e849b092f125c1da849c887b2d341ae843c893b0f441ea891b077627fa24dc31b09360d741ad8b3d05b22ca221ecb431e5610f224dc49b06ce10f47958b3105b22c7224dcb691e862cf224bc3d107aa24741d6891a87ef0fdc5a88f2b16b610f61b58a6287ef0d745ad43b187a226c44d783b112150f3e19789de871b26c41e88359875e26ba195c3b313810c7e07b856104890bd679583d3163a2a3c20e8027057a19b416e855905ce1a6c5878b310716292c30c803101aa068c02842e18bee1fda159c72f0d021cb4363838c856314a451f42ad8922127419b41f3865e0cc450740b79d0e)) (q (ReplayFast.packedGroup 6 0x12ac48a43bf921e0efc25589ca84bb097412d84ff134910c645a8f271a9d0ff622986bc87ef1d544a0893f112224c425883fc87e302745c940339a6600ca133c93711fe099c49c43ed92722b4449f43e3966a376c602836117ed0ab619a83a8802f0ab41c48016855b12942708e0b05590f7e2ef8e14855b005c37583df1c2a14cc22182ad0ad10f7e074821f0c710d363f383e284230fdc2714039872a138a00bc03907e20d3410885fb0a5e158c27c807d002e13821a6c4a507e2132c1a6821b193e32545ce8c49170e0fb21a6c03907e217ec26f83df10d609bc1a681c116ad101e21c83b28807166c10143f188d200e21a6c945126e24fc18788fe869332cc6588585195903465d18c2519b214ac65c403981a200e41a6838a81a3129427082dd0ad211941f8807d038206f4335838b01a2100c1c185f705c234ec1a4440381a20e0c7658ee50df90fde69d845487e3132c16e83f0869301f41a4839487e332545ce8c491942324c64d8c970042362434886950c061c0459d83e31932162c1858c9c87db008439343eb82aa22021e7c21104350ebe2628350873712f41cd426384c606f412f4377897a100a10dc21b1d810d5e19789b0868316fc0bd429780260a5a196c44b0d610c6e612888319710c3e6bb870a86030ca40398e3e857f30945d181a319350a662208336852f045428e429380121be2136c0cf1a610966010804c84af2f5464a8ca3149e321a11dc42108d5089e18383228437089c471821b11c1089e113822112f9083e233820e8447147471f420f8aaa15341bb84bf08e9075e04b81f4828b0cf4191413395c60a4c4cf8a1e824304841dc84768187030c4cc40b396362c4a04dc8bb079e279a02cc29700b223541988a0280b30cb419988c680770b440994037804a1cea003c2e71b7a001c1728385006e01642fe8db501660fdc37d80350076011404d8e030382344c14e83f30432341c56f814482a3134c5f14145825a1d6a04dc09b0aba2e5c095c7550e5d026e3a3814506a62b1c3a540379b6a02d437d8007070a0b9402c80371b6a36f4022809b025605447018d1307e6341c56f867503ad054604d86fb05ca0164003870f0e5e13ec38986db0e7d026e37d8007070a0b9402c8035006e36d46de82190abe15742a9823b050a085c1aa8169029e05440e081c51a26026c1f783f104b22b7c21886131246083c6558bdb01860d02107cd1f066609b20ebc9ad136204b44cc830f11c9054602c8553006e08ec10b83550aba1bec0a2cadf025a1d1a04dc52f042e2ad4689400785ca001a02ac5d30cb500e60408223010224d411288d8800f001c12081450df6016401a80390076011404d829b053a17540a885c50652075c4a688990af2019c03d8d250dca015449f887311d1075e3a58c9a8137016412080390382026c5cb894d113224fc199872e828b0e84003824100b200e464a809b1926327c2078c490076325c64d8e2517aa293434886950c061c0459d8c9906160c3464e8ca109a6151204dc09b1929031e35a838a800f0a1403e8db500b2031c01c8407000e083c1ec85c30ba60a7413783ec800f001c68983f307e206e402c8db5028a1bec712804503ae1d544a0893f112223fc5ed8cab0236349a0ebc03b057e081c0fa8f2704ae075a14bc8d714420cbc50241d783ae020212bc3570601075e712803900761644280831b08a627a45ed4007880e051402c8db50df613ec0e48007053200d401d81d7040e095c3978459064a0bec1ab4257839200e401d8b8f052e095c1f5830b0cae12443898edb0e96197461382fb075e271a1f5c039171e16443a54297971e0a141f6847b1d2e1d2a0ebc2bf00b1001e02c8db5050a001c15085c30b8a20d41f5825503ea0ffc0db4145880e016401a807d018e36d414281bd052a09bc00385570df60a5c01c803503ae00ec15f81f5028a0fe41ff8ac709910afe01c82be880f016401c803b00fa031c0fc82450742250c1ec8c9f192a312464b8535081e026c6498e25080e2f545268ca10d221a54329870100662e5c70181b9194631e42398d2a813707045cb884e812f025c04d45d9862e0ca418044fb862a0c3401c803b153206fc37744b9897213ec1b585d88e9b24dc3a6893e844708b4111475b8eb623921adcbd906b62f723adc9b112fe289c4d9455785020a5413785568eb317d42b14757887a22c21abc38b01a60d5a3aac89112820ccc49f475395be24ea3a8c95f12c20ccc44a447d88fa115425943579d2e0d5c1c1439987320d4a3a7cbc702591d364a2816711fd01fe192807f06451d2e4a88c3b114a0cb4456431b92a2114c61d8ccf198e0c6c4524749832a104474547479972309466e896717b51d1656f812c87430e8446c8939045602023a1c05307891d061918e9708f50fde2fe852f07ed088e11188e08e7b29e474b429f8e7a32fc6778be1053e323a39fc037007204ac5cb88dc8e7b067c6238c4d179a0a7c62c465d89a6197461542f985f23bba39cc5d30b9a141419e473799662f5c1b68ca485f30be423f46db89a630ac76d8cc0887b0fe421e46758cea1b6c4ea822111c91cae6518bd506da3252248c72b197d1166449895b11261164248472f984a3b6c65c439b83160e6a396ccb91916337427e8bda8ddf1bbc76d8cb5196e313465c806118f91cae626819b183d) (q (ReplayFast.packedGroup 6 0x269c49989ab12b9030e06180710b61052e0e281439c161382079c14b1592050c0e08a77004e06540e3870301e6060455180bb01aa03d4185868f0522193c326864b0d3219dc3808af715762bc455f8ad308b61a8c1604143832a34a407985d10b92050c18583150b52258a0cac14b159203cc0ca819714ee2bdc572836703e5065e0e081b902961c0c0798ae50b9217442d5828315ee2aec55b8ac30b123b7a0cac195086a076c36e419583fa06ec0cb414b832a03cc1838af7056e17442ed814b0b9214041888f0f15b61964572858500b106562ed85c909ca06040c1828505020b9c1718215002d03ce7018181047e143406a85b501e629dc5758abf14620a1c29c81951a060bd2079c5b50a1a03cc55f45b58a1a0a141408389043d143643f82850502086c55f4287850a19840c081830bae0a04055423f8ba2172414382e705c6156411f8756811f0a0c09b8141011d112e20c850c874709ec1d1420b8b96170c225820a8b633a5438f43e789da0f9a2cac5ed04522ef21e5c27b076a0e8e2b583cb0745164e234824482f7106c00f81a302f50c767868f131e363b4c18e8efa852714bc3ac4259852609622c8c51d181d162e24c863e8ac7170c33f406380c6158a11fc285047e1a2400b457988ba197a26dcb45016606645e74341882e0d02035c5e900d5053e1c0814e891f16d42d343e187e60fbc1f042998bee10842cb848f09b616c414c4495818212522bbc1091c3d0e462b283908ac70fa42de43cf879e0e8224bc5c5092d135e2848a811439081e24d820709ad01de00f8d54806b00d403b420b8416063a2aacb591981153e2e1896886270c4c18885ae8a030c4c5b2410199b230945d18101198907b60de81ec89f7243c05288e887030e042f244a98b12164c67844a599d2161c675449f8ab21d5a24cc5c50b9a16a2249c39d0789067e64d8cd9033e313a248cbe10aaa2dda245c6b51a95120e1ce8316882b105461a44279272370c49f43b187de0ec212ac99d1b86271a04bc255012d10062e4897687d7104c245425980423ac412c43df8832181a1e4c15307d506d60da81c8877f0f245d943bd88aa0c5a1abc1a119dd01ee098807a8657260c72a89ba8613234c19789fc85af228c33188ac85a7268c1ab88a683b3386c31b81d8837f247c496832f111d06ee079800682cf2424487832f110904ae0d08c50821f23bc47a40ef99b230940d28c9a81d30efc49f40b5838e12ac0748f33016903a61898007016a1bd428c80e90ab206fc28040e9816a3ccc095810f094a02d400385191a5a1bd438884f90a66063c10d80e919260b4c07781ad1b3504ae05a84271a25043e59f80b58956129405a40c3821e096a05ac3130656059c05a8eb70952126403e80c3037604ac37e84fb043e0c2416b852b07bd030e09580b50656059c75b8315018504ae195816701ea0cac05a84a91e5e158c09540c381860ef2195c4a509220ff418a807d0656071418984fa87fb0e2405d43dd83aa01da195c49f092611a41ee86d685a724dc4a282691271048616981210656272a115c22b0a9d098e2bb826280e701cc63f43fb84e2296a1fbc07d08010d660bc859485df018c1fd42d386b226c205bc2ef016e183214ec29b003508ae11588f285370b4c21e422d85b20c8a072c22d01c909864f683bb075a222a05bc333016d059e18980bb000e02d425484ab090615e414e829b0b82171409b813b0b1606ec690826101020fdc0b383fd10e637ba2c5c56307ed15e605a83a1038a1bf21fec8eb10f623a41fe88de877b0ef465640e781ce3092299c3f90a66033a2b1c3c11b9203a20f7c163110d025e04b81ee85a30b4426183228abf32043058ccc8aab06845e6452b864e010c295406b8a460304035837c8a8b337c5ef836519d507b60f6827689230c4c05a44758a8a08f205ac0b5088b03f4003443d88e20ca20aec15d17b633541b18cb8861b0b5415642978a4a260211cc2970321039e66e8cb901ce335205ac1c5095602d423a830d047210f2186c0b50ac202d425581bf08ea071c18a830d1be636046e0844501ee030c3424475816a15840e381bf016a36046e0844508e9059e45688b3110a059c45044758922090221ec2dd087a360424183f71ae611d41de862688eb01f420f8309028a1d2a05ec0bd03e108ce7778740816b071c25580b50906071423a82330aaa0ba223ac1c5095602d424182e908ea0a2c2aacd2316320fda23ac475038a1324255848307ed11d623a82e88aa7243c4428333122111d61c582cf0e950fde1fb89c90e990efe3388474877b0efc1de454d97720d7c5e142d78e961cba05ac1bf016903be4a0893911223a0c49840b5838e071425584a9062a126416b8b190a9a043407780b5048a157406142d785ae1a9205ac0b51e6e024412d40ef81ee03bc0318389047a177c10b84311d0e1d4a2a6cc1d195e2e7c65281a7110515162ef80aa8a570c94191807316bd0b5e17489ab1afe113416b8d230a020e1c42245018b8e0ba227fc37f06a913ee3a7874689730dfc16b40c38186043412e84b889bf183c32a44c9984a33640d38ba2821b0abc0868904815702ac11e44c580a607ba248c38b145610c474f44418882370223bc57115050d661ac89b6877b26c448583bd095626da23ac68112bd097679388b504b90efe1df83bb0772) (ReplayFast.packedGroup 6 0x15046764251865e265a079c32f01e509260608a0c847738cc200423786a63ca417a801301962d7c10b421199b206a45d140399c0210842fb82990071083654d88d8840f007c4ee41f1873e120a0e3c8b508c501562d1805482f30bf40a2415d8d42146a02ac27309f207d413a81bd03e2032c009825102f20574215830700aa092419e8019053605a4215801916be08dc28d415d89f206f42d2848903e2353c79f81c10b3e166c0bc831704220e540ae81c70492081c106853506b608ec5cb8750838f070427c81f5037a169418b859f091208440ae81790026353c79f8455067a130c4d58421032200dc1ad875082bb13e40fa80130b4a12240bc815d08aa0cf426189ab084206440e3415d89f207c46a78f3f0b3e166c1248207041a19b40ae43958b3e166c25983d708f9072e03e83948033072c00c8396807f00fc01b432d8b2e167414c832c80230efc35c40038006004220bc0031b4d038e00180e28403000c100441380061902202c0030de1100e001863a8803000c31e4135800604d214fc0030de509262cf859b0491064e14f819286b715341ad8bb887d712f42998b8b002d06560ca8d2104d90a0e2108283066d0aae20780df06d2046c155414f873a053a1f3c41908f2367c34983e50d590f7e210855908d50f7612b835d86ba14621e6cbb31aa10f260b0859483ff07fc2f0848c875f0b7417180e107030b9c00b43739d3628421b5c88912320cbc490435d8eae17dc16640ed8a8a03b45ee835d17c90d5e519801f141503b62a2835f06d63392011c02301d9065e01181968533008c14c434980461642103c023040d025e0118096865b008c2204239804608e2180c02308050bd601183ae859b008c35342c180460cb2111c0230445083e011820e83af008c0eb40eb804603aa14fc0230a39080e01182028537008c26a42858046131a141c023097d0a0601182cc84b7008c257425780461272124c0230935053e011814e848700c41b941a1858a2b020cfc19b0219052e1c48006806f00dc003814b01fa2e5a0a5c42f1c06052c0d08037033e023c121808f000e015c03e801b013e1d12121c037000e035414f825683630e1c1aa41a1888a00da095c23d00de090201bcb19006e10bc6ce812b038a07040dc8ced0cca320c70184730362161c04783eb092104ae58c812b011e1242095c037163210bc6ce812b0a2e1a5438081a1048606c40e281c10372315c3328c410b0e11cc2878453090d090e7018b18825700dc1218b8716320924248836d06c606c4115812a84932c6401b8243170e380c0d8836103ee04aa121c1a9033a3152095c12b19c108ae27b83c6806f2c6401b8e03175500de1158491163210bc5d08d1308522ea40dc81c1173200dc332422b811e2c620fbc0f71d9506c65d5835718b1048e1f08d1281c312ec74b830080f7055409186330c6a18a4692807b01c1066e0d8825b028216c20c0ccd9086e3312087c417082233b2079c22b021e23e2011c0f300462b0c1418281016a100408640f386220922011c1c10b6a2afc1428281004614e411e40238b6a2afc0cd8af70046156c040402381e6297c53b802303022d54575419b94ee03cc52f80230492060420d829b15d6066c0be864d0e0e0b0457081f7157613bc121850b06d60c445724243830229dc20d85b5157e090c06a80fd07aa28c2121c5390b6a2afc142828104850b060c08a7705362bac0cd80f314be008c0be864d0e0e106c2da8abf050a0a04045836507ce3b546a0429b85c609260c08283050a0a6c55f870316ce2aec4e881fb156e0704561824912f50a6e2228181053610e4564840f050a0a04518802f0342261c76a837285372d9c7058aea84db111c136429182ea0e5425e85330d6509361bf8f0a847f15040d48f0c839f037c79a41718942162a0b7c471064901b61b684191ded004620984ef003a08fc6a48afb0b06160434880110d25016e012836d047d004627e8a4f02a619a40f38107002213bc044817106da0094153806d049a11cc376805b052210cc0b7405b8056016c300406d8a4a09f405f808902e20094153867b0cfa19e4339871d026a1c1451289b900da10cc266846f039e12d2143c36d050d0a5e2848bec852326d439189b8850f106404484ef1dd508fe1ef8478842b12c40e94209876a15da00ac015053506162028184827b0ee409e41fd84e21cc20f9c159079107be01e83dc83b301f40c181810bee1b420b2c16503dd06ee0a085d882673584099418587f206ea019c0331bcd057e19b82ff083904f60af813c80df02d4270838714de16cc2ff86eb049e294413781bd03b2113c05a8265043202040f98e4101020a5c03783cd0309076625e820903b101be4c6890d137609ec2b3810700dd061604085e103fa24dc4bd818512dd07f604085e1052e3aec38d854883e7272c4a28989137e17ac0c28d5312f1071e5c7831a817b357405e8343098906ee29885e6832f13dc1c04195828e084c31b40f1869212a425240c3995a32341248c80811f02ec07b82db1c160e2407a81c11d6e380c0a581b9038a01f407980f1032a030c68983ef011e04342d785630786394c1338239043e2e1a047c08f04b5030e06180811d6e065c10f882b193e24dc2298990832f394c2b1810c832b2e7c6498caf196606a42a0896b12a6226c68f85f10d9a)))) (q (q (ReplayFast.packedGroup 6 0x28e1f98184812f01f40af409582921cca046c2890265021e10c83ce810b17d42474083828e065a035c137012d01a643e80f301050196096800080bf1adc1f181a50165016e17d852a809b117c357402d80fa05ba007cbc704962b7a006c52f07b100162e28ab08007010c5c5832880030234694800305c632e4000808d17b60db406c40038006003402d8ba319b23094519864f05b20462001c00100060014006c05b001e3362002cbdb19b23094208816b00b613245d18cc500620aa400e808d06722b64519810106ae191c327864902b6028c06b86030c2e1814300831d00ca017c209400399b2023402d8ba3000a3094264801f001a326c0018cb905b23314042854113b1001604681f71c06000464d800519ba05cc66c808d05b232e41b3802d19ad00167018cdd19b2016c206808d174633140ef83751d8e36aa000c069000210bc0028bdb00d2000466c808d184a013464d806b010b3374215840880d71044046805b174605ec2a0864d0c921c1c3028ec5047e322c27f8cc48003336402d800101a101a602682e31c1632e402d80dc809b00145ed800d83ee0232002c0051c1600141718b94800b016c5d1800501b6023419c8cd9001e30940068cc5030228cc08083b30c8e180c7698f1b1d5201a430d86c8801f10bc000400d80b60b640684005811a016c5d1801d00d6188400280ad0112322c1aa800d1ae6079415f400d870e236a002c08d000a13dc115842d085e146c2ac80a8800b016c5d1801d19ba10bc057869b0c321a4434e8603000233642128699197205cc04682dd149e331404a8c8b0062027c281804d000a3c2462780e71ab100160468cdd1972293c645850300b62e8c16e8cc500621064153806b0c421c1c00e833915b2326c0e7819d000a003c0068087010a313c0aa8447066e11b4053844b1b3e190c2f0853b0876039c1648069082e2eb42b282f681cf0dd41aa40a780620f942758ed105960dec03486c7080501ae053806a81b33af466e406b8d2e193402d8ba3184a0364519806a81b33a9465c40af88f232e2053c69700b62e8c00e842f057632e2050c3e11b91023666a805b1746023466e84ed0142309400f841b014e2f6c045836501b2191c327864d0d76188c34c8707068e02bc58b83b719ae11e41888cb881b3029c5ed80a1184a023466e805b0a96036426440a79546023405080e719b23374612841b00b62e8c64d800302f632e43248605047e029a073c0a1011a335466e82e319720d842608c2481bb309415f8e66814302840478bda8143023405080d985c6039a050c08d19ba335402d8ba3003a3364000840d0622070466b80d91955023670180a119aa016c15f808d05c60c6a046c05b1746309400f82bf193633640018cb908560b6466280dd1d0e322c0be89d9011a0d5a050c0eb19aa2a8c5ed836306be028465c40eb80b624ec0758aa317b6380c26482e303c503ae49d805b1746326c15f8211033a156462780eb09f222c2075c42d1b920a44107408d844a023206ec05b1746007c29c89d8815332e402d8cd90002000a04ac117174501ae1718cd880b7111417282e71972000c11882e702963362001c0ef11063092000ccb91746113c17482c50002145c11786910d361a5c33486bb0c4a1c1c04a8bdb00d6141c06e83ab0152322c39684ef0e66293c0f3828700b6000c29f81531add02a628b869b0c321a4435d86530432008422782a703c235fc0548c4f006e33540b681ff005e061c04585b70a421bfc300805100ce056c08540dd889e0ba41628001045e32e45d185170d221aec04a8bdb00d61a6c30c86530432008466b80dd03c235fc0548c4f006e33540ff802f030e16dc29086ff00a2019c1c7815b02ad037666b8bdb1972322c27781c300b502a66ae8d7f03f21954627406b997233741158cd50aba0864207844f078e13a40d5837501523b5c27089b316de01ac04040a98456335466b80dd01aa02a408d81c1195502560008aa3045d000622782e902e632e40008bdb1c0633741b3836119ae33540fb802d86fe02541a9839d073213fc6458cdd089e326c0c48c4f097211c4075865908ae0e2a000c44f05d22e8c65c836d06c6337466a822b049a326c04f8211191600b400081fb189d08be2278c9b174632e41088021045e08c67018cdc8297326c0a58ef8845f15041f341ff89be145a0f1ccb919aa0d8c5ca40e799ba33541738ba3197210640f18e0b184a086427683630116113c73380e7169e31c40cc804b1ae6052464581ff040a22da0f1ccb919aa0d8c0458ba3039e326a08cccd90d3232e42428ba2822f3bec66240a785b23312050c31119ad00b666c8ba301be322c04480a11972103c3228a4f06c62f2466e8cd509ee00040fc802b04863312015c4b906fe3ba477f83268003322c0448cb90c8a02845e480df149e33741b18cd509ee29546558369003a2b6400080a70c421a5c242400181be00740448119022e000430886150cd219dc0f1823108a208ba000c051000200ac0168412838716242c28cab0386336a0d1c1a3173d0e7e44288b3114230b4278435d82ca03fc48b40cb8a3230b45f240418082303c0ba80cb0082006a107c44702ea083c1ae4397914626744b886bd13350a7e365829e84673a5c119439582d208e2127c24f000d0bf605a84e285370db465f429999e2) (ReplayFast.packedGroup 6 0x144405880a9804e072c05440a591ce22ac4e180a5066617bc07940b18b32080a009c5110a26072c058801282670014032412f910a2f44450401f8822007a009c0b5002504b605a83cc80db00940364063816a018a080c10107f5020e09c8082825702d42b44127816a117208dc26b06950466132819e822b069c1ab410b800203fe16980c5025901f607f816500fa0d72080c31509e903ce39a812f01e503564e78911061e264204bc10b17c101a605a86c480830b8c173801708be0e1c0348097016a063c6a2804105ba15a41c18169032607c41e281211939025e17182e7002e0b7405a846508be03146a5848b1d3e29cc281803f096e138c2ff82ff012e0c5c0f78169029d01a617182e7002e0b7405a838708ca117c1c280c500d2352c74f8a73096e138c2ff83a080d3000405a818f1a8a01a2066c937127e251449d84a31271031605683af018a0b7407040c5819a0ffc2328e43016a0ad425d80c501a90336232804d05ba0402062c23d03d6031200dc3590036024455440a388ca117c08a8561048a17fc03882fd096e29cc0e5845d052a3514095800b05ba0e2c51580d30146033416081410aad01c62b08070822b158416e8b890255044e4f88a23051a2862085c151000101f60b0888c802701f4009404d80fa0132080c07d02f103ee03e873881f301f41d340d580fa0a72062c07d08e902ce03e830c807701f401d40ab80fa0ab204cc07d028901de03e84e6807f01f419a403580fa0b52014c07d07d1009e03e833c804701f4062401b80fa006a00ac1b9007d004e2fd83f4800b2a2400a801304ea001438c401580162a22009c62f151203ec2fb857f016a0c2c18883c31a760bb40a184e307a6005423d8381002602d42b4800100fa1194234804d08ea091409580ab05b607ac06a801b00520b4c05a84150166136c013401380fa001c01a802301f2045400984650131009e05a84cb1106009c03b8b9b176e34041a040fb816a01f41df8d51001602b2071c5090a460a3a06ec27d01c5034601b8940816f037c24040af93ca230c19789f0812727ac45e832f13c1021e17180ac80eb257c4aa832f112901ae10d85d3019e1124043405b89f626c201cc075015e024a008c94d11320ccc06e400b893e02d422f82e305ce01f42ac801107fe13e400583eb0b420a0a005c55900b60b7401c80e1002213e4171800b062e06f403582f8807300441ff84f905ba0b8c00582e7016e0c5c01c82fb046612ec0dd8262807306f401c82f8816f156402dcbc100e1004621081cb02b9002e1e8807d0ab20cb400584430ad20f7a005c07d0ab20cb4173800b093e096c02684f709f2016c55180051d920d6a005c07d0ab20cb407d83c3062e0bec00580b70001002e03e8559065a0f0c18b82fb058e0b7417384210a0e113c2fb8011009a0b3400584f7027e016c1c5821900de00041b5837301a2026a07dc07d0ab20cb41738421093e117c22e85f704b60f746bc833709f2016c0028ec90779034607f8546815f026c19780d0812702bc4ef405b87f2005c1f58569032900e600b8d5b037a00e200ac4ab012638fc0098d310086016c00a85f70c5e34ec12389f306a6350c0008adf05a500562558175088e00541b88dc90bea16f41c4824704e60e52049cd310086016c0ba8447002a0dc4049850080b734c4102820b016a05d4223801506e2016c2fb81d908d214141228247070e08da02dc0150ac2372200ac4470202005408c810b08ca03ec11c805b0151042e00a811304ea255a00ac015084610943874015822609d4080846708460fcc23280151a9e3d143a28000802b119410f810b0ba6005408cc4650002045e3a582dd1d2d005671f80150151044e20f85af09320b84185852b0151042e02082128203108c212841f157a0fcc0218e3f04e6126400a8d31088e04041fd862f0126000410280b708c20c7c56f41018ae609cc17740b180fa02c412b40ab9a9e02aa07bc24f16ed03ce0b18112819715fc06540eb899e29fa073c8eb0442261201ec527087e0df2001c73d031a00f4001409f876a2702049c5c50bee170c316807d0002039c1138323087a0c2c049809f06b604b2073c5f70151038e05f80e281a32844114895e815f255411489fa80eb233445d8229112901c605a8e0b039201ac002807100de08f407b82e305ba03ec799800100ea0814070822305f20b4c18b849315bd01d603880fb05ba01bc11e85691c16034405540719c160724035807d048a09042ff82a10e1a04dc23d80af155901ae05a814300fa02d40e481b3009a354c73a8af3007212f40ee8a43000a0b8c16e807500e20754122828501f6039c23f83f100d5039e0e481d50392354c18b83c5073a01ae140854f073601aa038c1c908ba039c69c807100fa11fc185856f069e0dda073c3170e860dda01cc00514861462002c4a1089e15e403e80b5002217dc03e855b016a141c1d58e0b0002138c6a98d3b007213e40b380050102086407f854705ae09444cd401f834a007c51983d50e92191c1128aae81bb187c04040d98bba049c71e40d799de0a6c5f040d180fa0724057823301ae06dc25e80d081af0ffc1fb81f51492075a068c1b7009a062c0f5801a815f07a40da804c815b02d427040a98e960002005c0550015009e0138206814f10946e4406b828201aa00ac0130029)) (q (ReplayFast.packedGroup 6 0x14e42bf82b30a320f142c68b7101d5001e29182a5185a134c2a14003801211141738003002a010407740038012001c02b8389070e03d41738037088a0b9416f80030a560bec0c8812506a200041f78d130762017c07f40098002001c02180f5016a0b9417380510012134c65f80d71106380c614406391d221ec199802e800b001406a405d800a045a008c0050021016600280e680a300144a0404f800a27a2026c0050aa50116002808c808700143a84041800a1d2a01fc0050ea900ee0028910807300144c24031800a25d2017c00511d500ae00289bc804b00144e34023800a273a010c0051385007e00288ae803b00144c888a10666263a00ace030216001400a81b9038207140478021003a03c45e380ed060e0b640d8800100b20c64113807300c6007a00ec08f038206e4010801d002a07140048311078a2b7c000839d000a2b7c39b8431021a3adc0648e0b1a260a1406b83ef09a618dc0684021800a070400a81b9011e2944189873715be000412e8aab067e0ccc09788a2802b042c2178005011e2b7c00381c50012382c06b85cf00020e1417484d3002a250200fc0c30abd007612e8adf062203b200dc0051365002600d8ba903b6002200dc009011e00245518005003601145c2801d060e00046158ced1942007c62b852b08b100760118c2a8037382c1718cc10042002c6788419057a1a6c328817f1855002600280251752006c004801d19da002c6788cc117c6382c61585150332315c04a85610142324200ec0310036102c012844f19820a9c0048be31752007452686910d36194c32880390aaa28cc615803b1922048c62b803702da00bc38b8655030e3acc0fc806701b600ac0dc82010c020174642403b8036102c0128cc117c6293434d8651175200e46788a33185601b40e08cb08073009422780391c062e1201cc0391c0630aa01cc01b081600946608be3149a1a6c3288ba9003a05f2018c01b198200c461580251706220a018c01b198200245f180310246324470181c119e201b465840318036102c012844f19822ea462b8037009d006e217801a8057022c0448ce31aba324200dc02518560b8c5c2810f19da2f8c5d4801d02fa191c32786490002180c30b8605146e0b646644009800a2f8c0128ba91942037c0188009035206746768c570016029c1c482e319821554000825913660ccc47d400980622f8c0128ba91942037c00e80391982006c34d86191df601446648009005e02dc62b8cf1089a002c2168ced081607040dc8cb1055633a45b78ce3010613dc21884b9049a0dfc384803b00561aa404e8bcb039a290201cc03905c633b201ccbe3004a2ea406f801d05b2332477d86110c06000437b830719a100c66508c2b006233b45f180251752037c0d781151992193c34c82d9003500c60128ba917c6037c0058cf11d6a00c416e8cc8804b001c5f182e501fa0b9c1c48ca119da020414c801b1c061a6c6158651035d008e4418cc0803733045f180251a9233c40058ced08160af200bc03f074a0c0c05540058df6001405a80ad002e01bc0514005815a11a40628017000a006c038838704ca000410c844f004600e403e804109ae0ee41a28064808302bc55381be8073086422780230072044c03e899b0432038c0404039812600e44688a17052e286201cc34507720c22011c37300ea0dac04d86130792148c5048871140d006e00b85930159005e0348005002e02b4020838a802f00140378023003636fc0438017008602b40058001024e04ac070826d00720c2c1e281b1075100e605a84cb178e00e45ce8c9519422f545fa801d0699006e037800505b602e4048808100aa006c026853d0d3e0332026c08f016a06d412f82630099006e05c80911a860b6c0378005037a09dc0f6801b0af6013602682b8804701bc00284bd00d6023c16d80b91a86008c08c8091010201e40de82771ab6348400d813b0572094c1a440798336307464981a3019901ae00284bd00de14b402a8e4d0a7a0abc34f80e9084d01964f78e991181018e2e6830501f2048202ac99b0002228c1978333133a03144cb4029895a074a009c389070a02d40078265002617d402a8289000a09c403280010aa6091c03c806b0756018c2b0802880f3163c45688a9114222ac08f856b0676392c26e406b8aa607cc132806b00b626ec47484d900f6030413d810700f208ea035c333014a23ac4de8109092a389a014c0130bea169c014808480c702d400985f50756169c096857100d6154a02ac001071202ec05a800f04ca004c2fa80ff00d21d2c3aa8553048e015401b800305260864031806b84c2027a031c0bb016a095416b80970666016a02ac06901fe0e241c2844f0aa215841718117072e2b7c3958b911b8608dc37440199362260c4e0814d1375003e00980b507120e1403185bd0b5e02ec0b8856d0266003c16c83030586000404c874a8027002c00980190602157438840198a26144400c85f50b9a004c05880b5092e03cc05483fd0aba0e2402a853905460f0410680f70d122f145f084071799004e05a80f3015215741e083fd0162144428985f5002616b4101805500320e24106806b17a9004e00980f3015215741e089410b3615cc1338d1f07d903ce2898d12815302a410182e5016204cc1c2838908ee02ec1ad40a98a26144405440b18a26) (q (ReplayFast.packedGroup 5 0x360038081002a0104004833305f6007436986d50d8e199c4e08041070a0e2400c89bb11d2042c11a8249067616ec00882c51d2e25cc392818300190076004833300820bec4e082eb000e02040098385139626ec08581210721005600e800701020e2400a401d809a001c04080090666015402082eb05f6270406c8013139500560048333000e02044d884fb11d200543418d7b0d0e1b1c314868b009a01540b082790fda1fc4020832712e612c40338725070a26ec0608e0902ee00f456b8135043a01240238e730206041200ac04d00120ccc02a80070102177471789cb04ca003a008c9bb06f223a2004c8a7000e02040048013116500260038081070a00244558041115a0ee417d8011002a228413782f2802b22b41dc8007010201340ac870b0dc218c443683890b1d004602a8dc304ca09a417988a08013001c0408389115a1594003808100c604f436f86cf070a22a4104804c800f002445388ad000e22ac1d680410bd214e402685750212056437186df0dc21b1c6bd86cf0c6200441758327113a12c408e858f070e22a4291833b07b60dec1628131064600a403081d08023042445683ad008219bc1c988a906720b3c1c38e9f00c60044545889e800f002445688a7008202d42f4853905f6005418b83c3009a22cc1cf857506861b8c3708d290e3a1c54065858f070e22a41798265000d005602082fb00e60b444568539056e0b0c01a80770166073402683ab067222cc2ba8c2d0dc61b041b740098bd214e4199804100120bec16880731362005415b82c3006a01dc05981cd07560ce469489cb019630b402d8387045a26ec013836f00a61afc01686c30341005605a804113620bec18b83ab078601344e58155185a046c4c783431a52032c02d838705e60d540de857c801314e41998009070e23a40208c0312e6019c16789c1009a0554084805b002a14dc069848b018e086410b803f0306012c072862b0d55005630e80dd130500261988333008227044dd800902c214e44d88015009a0ed4337872905d6182c19389731d061a7c49f40158676148c29c86d30daa1b6436386670d1a0dec0a68ac1008a04c4162869f1d2e00cc10a89728013015419989bb138202d42f4853913620cec0048507185a272c2fc83fb009a00741da83a3095a12c426784d105ea25cc02e8d1880130ccc4d880551376148c4e085e9009a0ed400489cb002a00dc39483a30da613443044037866626ec4e089b10676015405a898f03fa04040e3800b1a32114c01f4015866627044dd89b1009a00244e5833b0a4617a426984cf0a860f2c390898f0d963aa400c812900c500261da85230bd2) (ReplayFast.packedGroup 4 0xc006801f000e006c000802f0076013c2ba86e30c5203940284001870e00ec003800b0002010405a802b001e008417d82f3000a00241e18dd6801f0034291801b000e15d436f86cf1af61b8c36383bb003e0004197804104121ca4337833b0b720bac305837b064e04c40e88030801b002c040800d00aa0a2c0058081001a0154178802f003e0144025800f0046001c0b1803900b202fc00d8e6902790036040801f000e0e2401783850056030425380508017004400580130101002e003800d00aa17cc132801f00161a2c5f7400b8076002c00340118046003402a8265000e37dc00d400d800e09bc13a800480171b9c2ba801a80130bec28f824707863c8408883211e15001e01280038002001c0408009066601040068327070a25cc4dd827f0962004c00189cb0bc600444c18015017a0064158832b002e0ce4162800b08ce03ec1914017930626ec16882b106560ce4162832505d205041618016803300241998007010201040068385064e25cc13f84b10026272c2f18011002a26ec4c185290d921b1c33384051b1a159c0d6857d131d00564dd89830a52270400c8565053d00460038081001a004c00a8003046a14bc00884f300820b44193803f0a56033c1c68b56802308d402082dd00fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19795 : (runProg 6 (evenMask 217) (s19795,get4 s19795 0) p19795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u66 := (R u102 (R u86 (R u70 Z292 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19795 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4426,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1364,Z5829,Z1364,Z1364⟩,⟨(R u113 Z2535 113),(R Z7152 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3317⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R (R Z4747 u72 72) u112 112),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6196,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2750,(R (R Z7407 u24 24) u88 88),Z2750,Z2750⟩,Z3613⟩,⟨⟨Z618,(R (R (R Z5066 u78 78) u84 84) u106 106),Z618,Z618⟩,⟨(R Z1923 u69 69),Z6420,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2956 113),Z7746,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3813⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5515 u26 26) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u108 Z2219 108),(R (R Z6750 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3182,(R (R Z4122 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4500 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1402,(R Z5870 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2569 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3417⟩,⟨⟨Z459,(R (R (R Z4814 u26 26) u72 72) u90 90),Z459,Z459⟩,⟨(R Z1656 u88 88),Z6244,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u102 Z2793 102),(R (R Z7510 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3645⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5174 u78 78) u106 106) u112 112),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2022,Z6559,Z2022,Z2022⟩,Z3018,Z3863⟩,⟨⟨Z980,(R (R Z5541 u26 26) u90 90),Z980,Z980⟩,⟨Z2342,(R (R Z6796 u24 24) u88 88),Z2342,Z2342⟩,Z3220,(R (R Z4176 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4638,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5998,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2621 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3464⟩,⟨⟨(R u15 Z519 15),(R Z4857 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1737 u38 38),(R (R Z6356 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7529 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3710⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5232 u26 26) u84 84) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2095,Z6607,Z2095,Z2095⟩,Z3086,(R Z3946 u106 106)⟩,⟨⟨(R u86 (R u70 Z1119 70) 86),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u86 (R u70 Z1119 70) 86),(R u86 (R u70 Z1119 70) 86)⟩,⟨(R Z2369 u38 38),Z6880,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3248 127),(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4700,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1497,(R (R Z6115 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u100 Z2681 100),Z7349,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3524⟩,⟨⟨(R Z587 u44 44),(R (R Z4966 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u100 Z1854 100),(R (R Z6378 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7554 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3759⟩,⟨⟨(R u15 Z766 15),(R (R Z5295 u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2144,Z6663,Z2144,Z2144⟩,(R u108 Z3117 108),(R Z4038 u72 72)⟩,⟨⟨Z1235,Z5726,Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3265 63),(R (R (R Z4396 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4450,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1375,(R Z5842 u106 106),Z1375,Z1375⟩,⟨Z2541,Z7169,Z2541,Z2541⟩,Z3325⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1606,Z6204,Z1606,Z1606⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7490 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3617⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5107 u26 26) u78 78) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1958 102),Z6460,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2977,Z7755,Z2977,Z2977⟩,Z3826⟩,⟨⟨Z941,(R (R Z5520 u26 26) u90 90),Z941,Z941⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6761,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3196,(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z88,Z4522,Z88,Z88⟩,⟨Z1412,Z5962,Z1412,Z1412⟩,⟨(R u113 Z2574 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3434⟩,⟨⟨Z481,(R (R (R Z4820 u26 26) u72 72) u90 90),Z481,Z481⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6260,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7514 u24 24) u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3663⟩,⟨⟨(R u15 Z727 15),(R Z5184 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2028 u104 104),Z6568,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3037 63),Z3874⟩,⟨⟨Z990,(R (R Z5563 u26 26) u90 90),Z990,Z990⟩,⟨Z2347,(R (R Z6804 u24 24) u88 88),Z2347,Z2347⟩,Z3225,(R (R (R Z4198 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z152,Z4648,Z152,Z152⟩,⟨Z1452,(R Z6004 u104 104),Z1452,Z1452⟩,⟨(R u113 Z2633 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3489⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1787 u36 36),(R (R Z6362 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2855,(R (R Z7537 u24 24) u88 88),Z2855,Z2855⟩,Z3721⟩,⟨⟨(R u79 Z753 79),(R Z5241 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2121,Z6623,Z2121,Z2121⟩,(R Z3096 u44 44),(R (R (R Z3994 u26 26) u72 72) u90 90)⟩,⟨⟨(R (R u86 Z1124 86) u88 88),(R (R (R Z5582 u26 26) u90 90) u112 112),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7047,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3252 127),Z4340⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4712 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1504,Z6136,Z1504,Z1504⟩,⟨(R u100 Z2690 100),Z7360,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3553⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4975 u26 26) u90 90) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6388 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2912,(R (R Z7562 u24 24) u88 88),Z2912,Z2912⟩,Z3763⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u112 112),(R (R Z5307 u84 84) u112 112),(R (R (R Z810 u72 72) u78 78) u112 112),(R (R (R Z810 u72 72) u78 78) u112 112)⟩,⟨Z2154,Z6672,Z2154,Z2154⟩,(R u63 Z3136 63),(R (R Z4066 u26 26) u90 90)⟩,⟨⟨Z1274,(R Z5735 u106 106),Z1274,Z1274⟩,⟨(R u49 Z2517 49),Z7101,(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R u63 Z3269 63),(R (R Z4402 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1389,(R (R Z5848 u106 106) u112 112),Z1389,Z1389⟩,⟨(R u49 Z2545 49),Z7177,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3351⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z4770 u26 26) u72 72) u84 84) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1630 u24 24),Z6219,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2782 102),(R (R Z7499 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3632⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5112 u26 26) u78 78) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6480,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2992,Z7767,Z2992,Z2992⟩,Z3832⟩,⟨⟨(R Z966 u84 84),(R (R Z5529 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2316,Z6768,Z2316,Z2316⟩,Z3201,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4542,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1418 u26 26),(R (R Z5974 u24 24) u88 88),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2594,Z7245,Z2594,Z2594⟩,Z3452⟩,⟨⟨(R Z485 u26 26),(R (R (R Z4824 u26 26) u72 72) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R (R Z7520 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5208 u26 26) u84 84) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2040,Z6580,Z2040,Z2040⟩,(R u127 Z3056 127),Z3879⟩,⟨⟨(R u86 Z1051 86),(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2352,Z6836,Z2352,Z2352⟩,Z3229,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4660 u106 106) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1479,Z6019,Z1479,Z1479⟩,⟨Z2656,(R (R Z7314 u24 24) u88 88),Z2656,Z2656⟩,Z3496⟩,⟨⟨(R u79 Z556 79),(R (R Z4890 u72 72) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1797 100),(R (R Z6368 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2865,(R (R Z7544 u24 24) u88 88),Z2865,Z2865⟩,Z3735⟩,⟨⟨Z758,(R Z5265 u84 84),Z758,Z758⟩,⟨(R Z2130 u106 106),(R Z6632 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u108 Z3105 108),(R Z4006 u72 72)⟩,⟨⟨(R Z1153 u24 24),(R (R Z5586 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3256 127),(R (R Z4370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z4720 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1530,Z6163,Z1530,Z1530⟩,⟨(R u49 Z2706 49),Z7387,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3572⟩,⟨⟨(R u108 Z604 108),(R Z4984 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1892 u38 38),(R (R Z6394 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5420 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2158 u44 44),Z6697,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u127 Z3153 127),Z4092⟩,⟨⟨(R Z1283 u90 90),(R Z5749 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2526 113),Z7117,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3273 63),(R (R (R Z4407 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4486 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,(R Z5859 u112 112),Z1394,Z1394⟩,⟨(R u49 Z2549 49),(R (R Z7188 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3359⟩,⟨⟨(R u65 Z447 65),(R (R Z4781 u72 72) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1651,Z6228,Z1651,Z1651⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z7504 u24 24) u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3639⟩,⟨⟨Z683,(R (R Z5165 u78 78) u106 106),Z683,Z683⟩,⟨Z1977,Z6540,Z1977,Z1977⟩,⟨(R (R Z3014 u90 90) u106 106),Z7840,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3854⟩,⟨⟨Z973,(R (R (R Z5535 u26 26) u90 90) u106 106),Z973,Z973⟩,⟨Z2326,(R (R Z6779 u24 24) u88 88),Z2326,Z2326⟩,Z3209,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4628,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1439,Z5992,Z1439,Z1439⟩,⟨(R u49 Z2598 49),Z7282,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3458⟩,⟨⟨(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106),(R Z4836 u72 72),(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6295 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3691⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5224 u26 26) u84 84) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,Z6595,Z2083,Z2083⟩,Z3071,Z3883⟩,⟨⟨(R u86 (R u70 Z1108 70) 86),(R (R Z5572 u26 26) u90 90),(R u86 (R u70 Z1108 70) 86),(R u86 (R u70 Z1108 70) 86)⟩,⟨Z2360,Z6847,Z2360,Z2360⟩,(R u63 Z3238 63),(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z4684,(R (R (R Z188 u66 66) u72 72) u84 84),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨Z1492,Z6028,Z1492,Z1492⟩,⟨(R Z2671 u36 36),(R (R Z7319 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3506⟩,⟨⟨Z568,(R (R (R Z4923 u26 26) u84 84) u90 90),Z568,Z568⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2884 u24 24),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3741⟩,⟨⟨(R u15 Z762 15),(R (R Z5288 u84 84) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,(R Z6650 u104 104),Z2135,Z2135⟩,(R u108 Z3111 108),(R Z4028 u72 72)⟩,⟨⟨(R Z1177 u88 88),(R Z5625 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2476 u44 44),(R (R Z7085 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3260 127),(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨Z360,Z4732,Z360,Z360⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6179 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3591⟩,⟨⟨Z608,Z5034,Z608,Z608⟩,⟨Z1897,(R (R Z6399 u24 24) u88 88),Z1897,Z1897⟩,⟨(R u113 Z2947 113),Z7677,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5430 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2211 u44 44),Z6738,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3164 127),(R Z4106 u112 112)⟩,⟨⟨Z1341,(R Z5820 u106 106),Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z7136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3294 127),(R (R Z4416 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4440,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1366,(R Z5834 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2537 113),Z7159,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3318⟩,⟨⟨Z406,(R Z4749 u72 72),Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6199,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,(R (R Z7408 u24 24) u88 88),Z2753,Z2753⟩,Z3614⟩,⟨⟨(R u15 Z619 15),(R (R Z5072 u78 78) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u102 Z1955 102),(R Z6424 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2958 113),Z7747,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3816⟩,⟨⟨Z917,(R (R (R Z5517 u26 26) u90 90) u112 112),Z917,Z917⟩,⟨Z2241,Z6752,Z2241,Z2241⟩,Z3188,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4504,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1403,(R Z5871 u112 112),Z1403,Z1403⟩,⟨(R u113 Z2570 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3418⟩,⟨⟨Z463,(R (R (R Z4815 u26 26) u72 72) u90 90),Z463,Z463⟩,⟨(R Z1657 u88 88),Z6246,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u86 Z2794 86),(R (R Z7511 u24 24) u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3649⟩,⟨⟨(R Z696 u6 6),(R (R Z5175 u78 78) u106 106),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z2024 u104 104),Z6563,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3024 63),Z3864⟩,⟨⟨Z984,(R (R (R Z5559 u26 26) u90 90) u106 106),Z984,Z984⟩,⟨Z2343,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2343,Z2343⟩,Z3221,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4640,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1445 u84 84),Z5999,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2622 113),Z7296,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3465⟩,⟨⟨(R u15 Z531 15),(R Z4858 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z6358 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u127 Z2849 127),(R (R Z7530 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5233 u26 26) u84 84) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2104,Z6608,Z2104,Z2104⟩,(R Z3092 u44 44),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u86 Z1120 86),(R (R Z5578 u26 26) u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u102 Z2382 102),Z6881,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3249 127),(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨Z300,Z4706,Z300,Z300⟩,⟨Z1499,(R (R Z6116 u24 24) u88 88),Z1499,Z1499⟩,⟨Z2684,Z7350,Z2684,Z2684⟩,Z3525⟩,⟨⟨(R Z588 u44 44),(R (R Z4968 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6380 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7555 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3760⟩,⟨⟨(R u15 Z767 15),(R (R Z5296 u84 84) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2145,Z6667,Z2145,Z2145⟩,Z3119,(R Z4040 u72 72)⟩,⟨⟨(R Z1256 u26 26),Z5730,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2510 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3266 63),(R (R Z4398 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4454 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1376,(R (R Z5843 u106 106) u112 112),Z1376,Z1376⟩,⟨(R u49 Z2542 49),Z7171,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3326⟩,⟨⟨(R u1 Z415 1),(R (R Z4763 u72 72) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1627 u24 24),(R Z6208 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7494 u24 24) u88 88) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3618⟩,⟨⟨(R u15 Z633 15),(R (R (R (R Z5108 u26 26) u78 78) u90 90) u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6464,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R Z2989 u26 26),Z7756,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3829⟩,⟨⟨Z960,(R (R Z5521 u26 26) u90 90),Z960,Z960⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6762,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,Z3197,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4524,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1413,Z5963,Z1413,Z1413⟩,⟨(R u113 Z2575 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3436⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4821 u26 26) u72 72) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6264,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3665⟩,⟨⟨(R u15 Z730 15),(R Z5186 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,Z6571,Z2029,Z2029⟩,(R u127 Z3045 127),Z3875⟩,⟨⟨(R Z995 u24 24),(R (R Z5564 u26 26) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2348,(R (R Z6805 u24 24) u88 88),Z2348,Z2348⟩,Z3226,(R (R (R Z4200 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4652 u106 106),Z158,Z158⟩,⟨Z1464,Z6008,Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3491⟩,⟨⟨(R u79 Z550 79),(R (R Z4886 u72 72) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1788 u36 36),(R (R Z6363 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2859,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2859,Z2859⟩,Z3722⟩,⟨⟨(R u79 Z754 79),(R Z5242 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2122,Z6624,Z2122,Z2122⟩,(R Z3097 u44 44),(R (R (R Z3996 u26 26) u72 72) u90 90)⟩,⟨⟨Z1129,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7052,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3253 127),(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z4714 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1510,Z6139,Z1510,Z1510⟩,⟨(R Z2695 u84 84),Z7361,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3555⟩,⟨⟨(R u108 Z595 108),(R (R Z4976 u26 26) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1871,(R (R Z6390 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u49 Z2914 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5310 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2155,Z6691,Z2155,Z2155⟩,(R u63 Z3140 63),(R (R Z4068 u26 26) u90 90)⟩,⟨⟨Z1277,(R Z5739 u112 112),Z1277,Z1277⟩,⟨(R u49 Z2518 49),Z7106,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3270 63),(R (R Z4404 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4466,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1390,(R (R Z5849 u106 106) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2546 49),Z7184,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3352⟩,⟨⟨(R u65 Z440 65),(R (R Z4776 u72 72) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1631 u24 24),Z6220,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u86 Z2783 86),(R (R Z7501 u24 24) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3633⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5113 u26 26) u78 78) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6488,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z3002,Z7768,Z3002,Z3002⟩,Z3842⟩,⟨⟨(R Z967 u84 84),(R (R Z5530 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2317,Z6775,Z2317,Z2317⟩,Z3202,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4550,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1426,(R (R Z5976 u24 24) u88 88),Z1426,Z1426⟩,⟨(R u49 Z2595 49),Z7251,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3454⟩,⟨⟨(R (R (R Z506 u66 66) u78 78) u90 90),(R (R (R Z4825 u26 26) u72 72) u90 90),(R (R (R Z506 u66 66) u78 78) u90 90),(R (R (R Z506 u66 66) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6288,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),(R (R Z7521 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3688⟩,⟨⟨(R u15 Z739 15),(R Z5220 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2050,Z6587,Z2050,Z2050⟩,(R u127 Z3057 127),Z3880⟩,⟨⟨(R u86 Z1053 86),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2354,Z6842,Z2354,Z2354⟩,(R u63 Z3232 63),(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4664 u106 106),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1480,Z6022,Z1480,Z1480⟩,⟨Z2665,(R (R Z7316 u24 24) u88 88),Z2665,Z2665⟩,Z3498⟩,⟨⟨(R u79 Z557 79),(R Z4893 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1798 100),(R (R Z6370 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2871,(R (R Z7545 u24 24) u88 88),Z2871,Z2871⟩,Z3737⟩,⟨⟨(R u15 Z759 15),(R Z5266 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2131 u106 106),(R Z6638 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u108 Z3107 108),(R Z4018 u72 72)⟩,⟨⟨(R Z1154 u24 24),Z5600,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7067,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3257 127),(R (R Z4372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4724,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u86 Z1535 86),Z6168,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2707 49),Z7392,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩,⟨⟨Z605,(R Z4987 u112 112),Z605,Z605⟩,⟨(R Z1893 u38 38),(R (R Z6395 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z7622,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2159 u44 44),Z6700,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3154 127),Z4098⟩,⟨⟨(R Z1285 u90 90),(R Z5817 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2527 113),Z7131,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3274 63),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4488 u106 106),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1399,(R Z5865 u112 112),Z1399,Z1399⟩,⟨(R u49 Z2550 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3395⟩,⟨⟨(R u65 Z449 65),(R (R Z4782 u72 72) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1653 u88 88),Z6232,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2790,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2790,Z2790⟩,Z3641⟩,⟨⟨Z690,(R Z5167 u78 78),Z690,Z690⟩,⟨Z1978,(R Z6544 u104 104),Z1978,Z1978⟩,⟨(R (R Z3015 u90 90) u106 106),Z7841,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3858⟩,⟨⟨Z974,(R (R (R Z5538 u26 26) u90 90) u112 112),Z974,Z974⟩,⟨Z2327,Z6783,Z2327,Z2327⟩,Z3210,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5994,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2606 49),Z7287,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3460⟩,⟨⟨(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106),(R (R Z4852 u72 72) u106 106),(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6350 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z7525 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2084,Z6596,Z2084,Z2084⟩,Z3075,Z3885⟩,⟨⟨(R u86 Z1109 86),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2361,Z6870,Z2361,Z2361⟩,(R u63 Z3241 63),(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4692,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1494,Z6103,Z1494,Z1494⟩,⟨(R Z2673 u36 36),Z7340,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3508⟩,⟨⟨Z576,(R (R Z4930 u84 84) u106 106),Z576,Z576⟩,⟨(R u100 Z1848 100),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2886,(R (R (R Z7550 u24 24) u88 88) u104 104),Z2886,Z2886⟩,Z3746⟩,⟨⟨(R u15 Z763 15),(R Z5289 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2141,(R Z6652 u104 104),Z2141,Z2141⟩,Z3112,(R Z4032 u72 72)⟩,⟨⟨(R Z1179 u88 88),Z5630,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2477 u44 44),(R (R (R Z7088 u24 24) u88 88) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3261 127),(R (R Z4380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u24 24),(R (R (R Z4737 u26 26) u72 72) u90 90),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6180 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3593⟩,⟨⟨(R u108 Z610 108),(R (R Z5038 u106 106) u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u102 Z1899 102),Z6410,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),Z7709,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3800⟩,⟨⟨(R Z887 u22 22),(R (R Z5509 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2212 u44 44),Z6742,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3165 127),(R Z4108 u112 112)⟩,⟨⟨Z1343,(R Z5821 u106 106),Z1343,Z1343⟩,⟨(R u113 Z2532 113),Z7139,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3295 127),(R (R Z4418 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4444 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1369,Z5836,Z1369,Z1369⟩,⟨(R u113 Z2538 113),Z7160,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3320⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4754 u26 26) u72 72) u78 78) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6200,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2774 u38 38),(R (R Z7409 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3615⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5103 u26 26) u78 78) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u102 Z1956 102),Z6448,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2961,(R Z7748 u104 104),Z2961,Z2961⟩,Z3820⟩,⟨⟨Z922,(R (R Z5518 u26 26) u90 90),Z922,Z922⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6753,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3194,(R (R (R Z4134 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1404,Z5890,Z1404,Z1404⟩,⟨(R u113 Z2571 113),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3420⟩,⟨⟨Z472,(R (R (R Z4818 u26 26) u72 72) u90 90),Z472,Z472⟩,⟨Z1659,Z6248,Z1659,Z1659⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z7512 u24 24) u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3651⟩,⟨⟨(R Z697 u6 6),(R (R Z5177 u78 78) u106 106),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z2025 u104 104),Z6564,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3025 63),Z3866⟩,⟨⟨Z985,(R (R Z5561 u26 26) u90 90),Z985,Z985⟩,⟨Z2344,(R (R Z6802 u24 24) u88 88),Z2344,Z2344⟩,Z3222,(R Z4186 u78 78)⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨(R (R Z1446 u84 84) u90 90),Z6000,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2623 113),Z7305,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3467⟩,⟨⟨(R u79 Z539 79),(R (R Z4876 u72 72) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1765,(R (R Z6359 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u127 Z2850 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3718⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5234 u26 26) u84 84) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2107,Z6616,Z2107,Z2107⟩,(R Z3094 u44 44),(R (R Z3982 u72 72) u84 84)⟩,⟨⟨(R u86 (R u70 Z1121 70) 86),(R (R Z5579 u26 26) u90 90),(R u86 (R u70 Z1121 70) 86),(R u86 (R u70 Z1121 70) 86)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R Z7039 u24 24) u88 88),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,(R u127 Z3250 127),(R (R Z4316 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4708,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1500,Z6132,Z1500,Z1500⟩,⟨(R u100 Z2685 100),Z7351,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3536⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4972 u26 26) u90 90) u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6386 u24 24) u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7556 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3761⟩,⟨⟨(R u15 Z768 15),(R (R Z5297 u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2146,Z6668,Z2146,Z2146⟩,(R u63 Z3127 63),(R Z4046 u72 72)⟩,⟨⟨(R Z1259 u26 26),Z5731,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2515 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3267 63),(R (R Z4400 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4456 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1382,(R Z5846 u106 106),Z1382,Z1382⟩,⟨(R u49 Z2543 49),(R (R Z7174 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3327⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4764 u72 72) u78 78) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1628 u24 24),Z6211,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7497 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3619⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5109 u26 26) u78 78) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z6468 u104 104),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R Z2990 u26 26),Z7758,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3830⟩,⟨⟨(R Z964 u84 84),(R (R Z5526 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2300,(R (R Z6765 u24 24) u88 88),Z2300,Z2300⟩,Z3198,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4534,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1414,Z5964,Z1414,Z1414⟩,⟨(R u113 Z2576 113),Z7235,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3437⟩,⟨⟨(R Z483 u26 26),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6268 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,(R (R Z7518 u24 24) u88 88),Z2806,Z2806⟩,Z3668⟩,⟨⟨(R u15 Z731 15),(R (R Z5189 u78 78) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2038,(R Z6576 u104 104),Z2038,Z2038⟩,(R u127 Z3049 127),Z3876⟩,⟨⟨Z1023,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1023,Z1023⟩,⟨Z2349,Z6826,Z2349,Z2349⟩,Z3227,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4656 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1471,Z6015,Z1471,Z1471⟩,⟨(R u113 Z2636 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3493⟩,⟨⟨(R u79 Z551 79),(R (R Z4887 u72 72) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1789 u36 36),(R (R Z6364 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2860,(R (R Z7542 u24 24) u88 88),Z2860,Z2860⟩,Z3724⟩,⟨⟨(R u79 Z755 79),(R Z5244 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2125,Z6628,Z2125,Z2125⟩,Z3099,(R Z4000 u72 72)⟩,⟨⟨Z1142,(R (R Z5584 u26 26) u90 90),Z1142,Z1142⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7054 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3254 127),Z4348⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z4716 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1516,Z6148,Z1516,Z1516⟩,⟨Z2700,Z7375,Z2700,Z2700⟩,Z3559⟩,⟨⟨Z599,(R (R Z4977 u26 26) u90 90),Z599,Z599⟩,⟨Z1885,(R (R Z6391 u24 24) u88 88),Z1885,Z1885⟩,⟨(R u49 Z2920 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2156,Z6695,Z2156,Z2156⟩,(R u127 Z3151 127),Z4070⟩,⟨⟨Z1280,(R Z5747 u112 112),Z1280,Z1280⟩,⟨(R u49 Z2524 49),Z7108,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3271 63),(R (R (R Z4405 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1392,(R Z5851 u106 106),Z1392,Z1392⟩,⟨(R u49 Z2547 49),Z7185,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3355⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1644,Z6223,Z1644,Z1644⟩,⟨(R u102 Z2787 102),(R (R Z7502 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3635⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R (R (R Z5114 u26 26) u78 78) u90 90),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u102 (R u70 Z1970 70) 102),Z6535,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R Z3012 u106 106),(R Z7822 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3847⟩,⟨⟨Z969,(R (R Z5531 u26 26) u90 90),Z969,Z969⟩,⟨Z2318,Z6776,Z2318,Z2318⟩,Z3203,(R (R Z4162 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4621 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1427,Z5982,Z1427,Z1427⟩,⟨(R u49 Z2596 49),Z7255,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3455⟩,⟨⟨(R (R (R Z507 u66 66) u78 78) u106 106),(R Z4827 u72 72),(R (R (R Z507 u66 66) u78 78) u106 106),(R (R (R Z507 u66 66) u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6292,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2829,(R (R Z7522 u24 24) u88 88),Z2829,Z2829⟩,Z3689⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5222 u26 26) u84 84) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6588,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3062 127),Z3881⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2355,Z6844,Z2355,Z2355⟩,(R u63 Z3233 63),(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4672 u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1490,Z6023,Z1490,Z1490⟩,⟨(R Z2668 u36 36),(R (R Z7317 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3500⟩,⟨⟨Z565,(R (R Z4900 u72 72) u112 112),Z565,Z565⟩,⟨Z1808,(R (R Z6371 u24 24) u88 88),Z1808,Z1808⟩,⟨(R Z2881 u24 24),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3738⟩,⟨⟨(R u15 Z760 15),(R (R Z5285 u84 84) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2133 u106 106),(R Z6640 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3108,(R Z4020 u72 72)⟩,⟨⟨Z1167,(R Z5601 u106 106),Z1167,Z1167⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7083 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3258 127),(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4726,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u86 Z1541 86),Z6172,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2717 49),Z7393,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3578⟩,⟨⟨(R u108 Z606 108),Z5004,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1894 u38 38),(R (R Z6396 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),Z7646,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5428 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,Z6703,Z2189,Z2189⟩,(R u127 Z3162 127),Z4100⟩,⟨⟨(R Z1286 u90 90),(R Z5818 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2528 113),Z7133,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3291 127),(R (R Z4410 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4492,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1400,Z5867,Z1400,Z1400⟩,⟨(R u49 Z2551 49),(R (R Z7204 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3397⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1654 u88 88),(R (R Z6238 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u102 Z2791 102),(R (R Z7508 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3642⟩,⟨⟨(R Z693 u6 6),(R (R Z5168 u78 78) u112 112),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z2001,Z6548,Z2001,Z2001⟩,(R (R Z3016 u90 90) u106 106),Z3860⟩,⟨⟨Z978,(R (R Z5539 u26 26) u90 90),Z978,Z978⟩,⟨Z2328,(R (R Z6794 u24 24) u88 88),Z2328,Z2328⟩,Z3214,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4634 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5995,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2608 49),Z7290,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3462⟩,⟨⟨Z512,(R Z4853 u72 72),Z512,Z512⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6352 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R (R Z7527 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5230 u26 26) u84 84) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2086,Z6600,Z2086,Z2086⟩,Z3080,Z3886⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),(R (R Z5574 u26 26) u90 90),(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨Z2364,Z6873,Z2364,Z2364⟩,(R u63 Z3244 63),(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4694 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1495,Z6108,Z1495,Z1495⟩,⟨Z2678,Z7343,Z2678,Z2678⟩,Z3512⟩,⟨⟨Z577,(R Z4934 u84 84),Z577,Z577⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2906 u104 104),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3756⟩,⟨⟨(R u15 Z764 15),(R Z5290 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2142,Z6659,Z2142,Z2142⟩,(R u108 Z3113 108),(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R Z1180 u88 88),(R Z5648 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2478,(R (R Z7089 u24 24) u88 88),Z2478,Z2478⟩,(R u127 Z3262 127),(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u24 24),(R Z4738 u72 72),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6186,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3595⟩,⟨⟨(R u108 Z611 108),(R Z5052 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u102 Z1900 102),Z6412,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),Z7737,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3810⟩,⟨⟨(R Z888 u26 26),(R (R Z5510 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2214 u44 44),Z6747,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3166 127),Z4112⟩,⟨⟨Z1357,Z5827,Z1357,Z1357⟩,⟨(R u113 Z2533 113),Z7144,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3297 127),(R (R Z4420 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4448,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1371,(R (R Z5839 u106 106) u112 112),Z1371,Z1371⟩,⟨(R u113 Z2540 113),Z7162,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3324⟩,⟨⟨(R u1 Z411 1),(R (R Z4757 u72 72) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6203,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2775 u22 22),(R (R Z7489 u24 24) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3616⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5104 u26 26) u78 78) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6456,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2965,(R Z7753 u104 104),Z2965,Z2965⟩,Z3823⟩,⟨⟨Z940,(R (R Z5519 u26 26) u90 90),Z940,Z940⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6760,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3195,(R (R (R Z4136 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1411,Z5918,Z1411,Z1411⟩,⟨(R u113 Z2572 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3432⟩,⟨⟨(R Z480 u26 26),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2797 86),(R (R Z7513 u24 24) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3661⟩,⟨⟨(R u15 Z726 15),(R (R Z5183 u78 78) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2027 u104 104),Z6566,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3035 63),Z3868⟩,⟨⟨Z986,(R (R (R Z5562 u26 26) u90 90) u112 112),Z986,Z986⟩,⟨Z2345,(R (R Z6803 u24 24) u88 88),Z2345,Z2345⟩,Z3224,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z146,Z4646,Z146,Z146⟩,⟨Z1447,(R Z6002 u104 104),Z1447,Z1447⟩,⟨(R u113 Z2624 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3488⟩,⟨⟨(R u79 Z543 79),(R Z4882 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1786 u36 36),(R (R Z6360 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2852 127),(R (R Z7536 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3719⟩,⟨⟨(R u79 Z751 79),(R (R Z5240 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2108,Z6619,Z2108,Z2108⟩,(R Z3095 u44 44),(R Z3992 u72 72)⟩,⟨⟨(R u86 (R u70 Z1122 70) 86),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u86 (R u70 Z1122 70) 86),(R u86 (R u70 Z1122 70) 86)⟩,⟨Z2401,Z7043,Z2401,Z2401⟩,(R u127 Z3251 127),Z4320⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4710 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1503,Z6135,Z1503,Z1503⟩,⟨(R u100 Z2687 100),Z7356,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3540⟩,⟨⟨(R Z590 u44 44),(R (R Z4974 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6387 u24 24) u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7561 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3762⟩,⟨⟨(R u79 Z790 79),(R Z5304 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2153,Z6670,Z2153,Z2153⟩,(R u63 Z3128 63),(R Z4052 u78 78)⟩,⟨⟨(R Z1260 u26 26),(R (R Z5734 u106 106) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2516 49),Z7097,(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u63 Z3268 63),(R (R Z4401 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4458,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1388,(R (R Z5847 u106 106) u112 112),Z1388,Z1388⟩,⟨(R u49 Z2544 49),Z7176,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3328⟩,⟨⟨(R u65 Z434 65),(R (R Z4767 u72 72) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1629,Z6212,Z1629,Z1629⟩,⟨Z2781,(R (R Z7498 u24 24) u88 88),Z2781,Z2781⟩,Z3620⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5111 u26 26) u78 78) u90 90) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1967 102),Z6472,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2991 u26 26),Z7765,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3831⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5528 u26 26) u90 90) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2302,Z6767,Z2302,Z2302⟩,Z3200,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4538 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1415 u26 26),Z5968,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2577 113),Z7240,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3451⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4823 u26 26) u72 72) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6272,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z7519 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩,⟨⟨(R u15 Z732 15),(R Z5191 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2039,Z6579,Z2039,Z2039⟩,(R u127 Z3051 127),Z3878⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z5567 u26 26) u90 90) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2351,Z6831,Z2351,Z2351⟩,Z3228,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4658 u106 106) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1478,Z6016,Z1478,Z1478⟩,⟨Z2647,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2647,Z2647⟩,Z3495⟩,⟨⟨(R u79 Z555 79),(R (R Z4888 u72 72) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1796 100),(R (R Z6366 u24 24) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2862,(R (R Z7543 u24 24) u88 88),Z2862,Z2862⟩,Z3733⟩,⟨⟨(R u79 Z757 79),(R (R Z5261 u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2128,(R Z6630 u104 104),Z2128,Z2128⟩,(R u108 Z3100 108),(R Z4004 u72 72)⟩,⟨⟨Z1148,(R (R Z5585 u26 26) u90 90),Z1148,Z1148⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3255 127),Z4360⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4718 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u86 Z1528 86),Z6155,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2701 49),(R Z7382 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3560⟩,⟨⟨(R u108 Z601 108),Z4983,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1891,(R (R Z6392 u24 24) u88 88),Z1891,Z1891⟩,⟨(R u49 Z2921 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5419 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2157 u44 44),Z6696,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 Z3152 127),Z4076⟩,⟨⟨(R Z1282 u90 90),(R Z5748 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2525 113),Z7112,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3272 63),(R (R (R Z4406 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4484,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1393,(R Z5858 u112 112),Z1393,Z1393⟩,⟨(R u49 Z2548 49),Z7186,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3357⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1645,Z6227,Z1645,Z1645⟩,⟨(R u86 Z2788 86),(R (R Z7503 u24 24) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3637⟩,⟨⟨Z677,(R (R Z5144 u78 78) u112 112),Z677,Z677⟩,⟨(R (R u102 Z1971 102) u104 104),Z6536,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z3013 u90 90),Z7839,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3848⟩,⟨⟨Z972,(R (R Z5534 u26 26) u90 90),Z972,Z972⟩,⟨Z2319,Z6777,Z2319,Z2319⟩,Z3208,(R (R Z4164 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4624 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1430,Z5990,Z1430,Z1430⟩,⟨(R u49 Z2597 49),Z7256,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R Z4831 u72 72) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1712,(R (R Z6294 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u127 Z2834 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3690⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5223 u26 26) u84 84) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6591,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3063 127),Z3882⟩,⟨⟨(R Z1075 u69 69),(R (R (R Z5571 u26 26) u90 90) u106 106),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2358,Z6846,Z2358,Z2358⟩,(R u63 Z3235 63),(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4680 u112 112),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1491,Z6024,Z1491,Z1491⟩,⟨(R Z2670 u36 36),(R (R Z7318 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3505⟩,⟨⟨Z567,(R Z4902 u72 72),Z567,Z567⟩,⟨Z1817,(R (R Z6372 u24 24) u88 88),Z1817,Z1817⟩,⟨(R Z2883 u24 24),(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3739⟩,⟨⟨(R u15 Z761 15),(R Z5287 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2134 u106 106),(R Z6648 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u108 Z3109 108),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R Z1176 u88 88),(R Z5604 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2475 u44 44),(R (R Z7084 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3259 127),(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4728,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z6178 u24 24) u88 88),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2719 49),Z7395,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3585⟩,⟨⟨(R u108 Z607 108),(R Z5008 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1896 u38 38),(R (R Z6398 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),Z7651,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5429 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2210 u44 44),(R (R Z6734 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3163 127),Z4104⟩,⟨⟨Z1287,(R (R Z5819 u106 106) u112 112),Z1287,Z1287⟩,⟨(R u113 Z2529 113),Z7134,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3292 127),(R (R Z4414 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1401,(R Z5869 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2568 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3399⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1655,(R (R Z6240 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u86 Z2792 86),(R (R Z7509 u24 24) u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3644⟩,⟨⟨Z694,(R Z5171 u78 78),Z694,Z694⟩,⟨Z2002,Z6556,Z2002,Z2002⟩,(R (R Z3017 u90 90) u106 106),Z3861⟩,⟨⟨Z979,(R (R Z5540 u26 26) u90 90),Z979,Z979⟩,⟨Z2339,(R (R Z6795 u24 24) u88 88),Z2339,Z2339⟩,Z3216,(R (R Z4174 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4636 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1443 u90 90),Z5996,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2610 49),Z7292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3463⟩,⟨⟨(R u15 Z518 15),(R (R Z4855 u72 72) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1736 u36 36),(R (R Z6354 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z7528 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3707⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5231 u26 26) u84 84) u90 90) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2089,(R Z6602 u104 104),Z2089,Z2089⟩,Z3082,(R (R Z3918 u26 26) u90 90)⟩,⟨⟨(R u86 (R u70 Z1112 70) 86),(R (R Z5576 u26 26) u90 90),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨Z2367,Z6878,Z2367,Z2367⟩,(R u63 Z3247 63),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4696 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1496,(R (R Z6114 u24 24) u88 88),Z1496,Z1496⟩,⟨(R u100 Z2679 100),Z7345,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3517⟩,⟨⟨Z579,(R (R Z4952 u26 26) u90 90),Z579,Z579⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2907 u88 88),(R (R Z7553 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3758⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2143,Z6660,Z2143,Z2143⟩,(R u108 Z3116 108),(R (R Z4036 u72 72) u112 112)⟩,⟨⟨Z1181,(R Z5725 u106 106),Z1181,Z1181⟩,⟨(R Z2479 u44 44),(R (R Z7091 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3263 127),(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z378 u24 24),(R Z4740 u72 72),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6192,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3596⟩,⟨⟨Z612,(R (R (R (R Z5059 u26 26) u78 78) u84 84) u90 90),Z612,Z612⟩,⟨(R u102 Z1905 102),Z6416,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),Z7740,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3811⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5514 u26 26) u90 90) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u108 Z2217 108),Z6748,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3177,Z4120⟩,⟨⟨Z1363,(R Z5828 u112 112),Z1363,Z1363⟩,⟨(R u113 Z2534 113),Z7146,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3299 127),Z4424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19795 ok19795)
