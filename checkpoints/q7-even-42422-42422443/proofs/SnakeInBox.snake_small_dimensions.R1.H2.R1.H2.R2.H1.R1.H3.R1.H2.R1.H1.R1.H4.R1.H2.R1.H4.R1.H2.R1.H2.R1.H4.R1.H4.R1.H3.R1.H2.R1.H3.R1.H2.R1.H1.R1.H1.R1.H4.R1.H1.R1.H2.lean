import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 972875385979420692) (lf 57349)) (node (lf 1269911) (lf 1080966172666970136) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 12483035194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091627) (lf 118759604609080) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885804043) (lf 3195211) (lf 9002956955159259398182) (lf 2885804043)) (node (lf 128655344099466) (lf 100066027552796) (lf 128655344099466) (lf 128655344099466)) (node (lf 120410953375891) (lf 14362083414) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 1062972121699680338) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 3219847) (lf 9003074055346641010738) (lf 10805715085)) (node (lf 93694038668630720082395158) (lf 1116992771199516716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398294557) (lf 860268902083624972) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905641238713) (lf 765686707470549000) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345598996) (lf 900799095949033488) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 7084369478396991160372) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1098983322371915796) (lf 7047274535) (lf 7047274535)) (node (lf 974959) (lf 6567806579146423091212) (lf 974959) (lf 974959)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 945837291111677972) (lf 1409359877)) (node (lf 4362346521) (lf 688152) (lf 4362346521) (lf 4362346521)) (node (lf 14564270217) (lf 12885590080) (lf 14564270217) (lf 14564270217)) (node (lf 110620845065368920025317422) (lf 120952655151164) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 24740152582155) (lf 3359067) (lf 8560118005998136262698) (lf 24740152582155)) (node (lf 16040452263) (lf 8855301932278463594524) (lf 16040452263) (lf 16040452263)) (node (lf 65426781003799) (lf 1135026961187029076) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434676557187076642734132) (lf 1044957723861254236) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013707411) (lf 12885426211) (lf 1062968271664152632) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1080969471201902636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 909804096918732812) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 7748461248061741924360) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 9150666003643397701648) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 900818887963639860) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 1044940128051331110) (lf 1908841) (lf 1908841)) (node (lf 9445859000902036996286) (lf 8117396131735627300876) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 8707809040083765051412) (lf 2617368583)) (node (lf 15302295684) (lf 119853210615832) (lf 15302295684) (lf 15302295684)) (node (lf 1053955576127045770) (lf 9298239982621621616704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171752) (lf 118760544133190) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973579) (lf 3162467) (lf 9002920928561263624234) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 7896134290838605381660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354006221000) (lf 14967046207) (lf 136354006221000) (lf 136354006221000)) (node (lf 8121147479) (lf 6567671468958578475016) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 702640713149677584) (lf 129756868476988) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 113255335444524) (lf 66524279119897) (lf 66524279119897)) (node (lf 827427) (lf 1098955282677751820) (lf 827427) (lf 827427)) (node (lf 70926889558109) (lf 9002902895471056437256) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663781805736280076) (lf 360472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 9297996782744185028662) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9150666052579048063176) (lf 1062972119015325738) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 17249018049) (lf 1098997065730392076) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 40133852209159) (lf 3522881) (lf 8707628905994274553894) (lf 40133852209159)) (node (lf 7046750217) (lf 85768349777948) (lf 7046750217) (lf 7046750217)) (node (lf 16174882961) (lf 1117002666804510792) (lf 16174882961) (lf 16174882961)) (node (lf 1974505) (lf 1044946171204460618) (lf 1974505) (lf 1974505))) (node (node (lf 1187857) (lf 3441009) (lf 1044932977064640562) (lf 1187857)) (node (lf 64324987412501) (lf 963865983540641836) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 909801897895477256) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393833) (lf 7305577260705321746440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838675991) (lf 98965710602256) (lf 9003002015344788996178) (lf 5838675991)) (node (lf 32439015923739) (lf 9297978763947629002798) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 909808494965243924) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719069) (lf 6567707499954620760076) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270363) (lf 963869282075574296) (lf 270363) (lf 270363)) (node (lf 178127595274244) (lf 1116992771199860790) (lf 178127595274244) (lf 178127595274244)) (node (lf 15906726059) (lf 1044940128856637490) (lf 15906726059) (lf 15906726059)) (node (lf 3178765) (lf 8707610881700160389140) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3391773) (lf 9002812830075578630164) (lf 90119)) (node (lf 1237135) (lf 927847081589604376) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 981886979791339578) (lf 7047028807) (lf 7047028807)) (node (lf 131957302051044) (lf 1062954527768805432) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9597722763) (lf 3342667) (lf 8560280133385698639910) (lf 9597722763)) (node (lf 59926403964941) (lf 7379535384781250838556) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 16643981408) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 120960775348316) (lf 2007157) (lf 2007157))) (node (node (lf 1187977) (lf 3506557) (lf 990893079265771576) (lf 1187977)) (node (lf 101717107957911) (lf 12482723884) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 747674510333100044) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956054201) (lf 8117333079141820743688) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 9298059812248247402512) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9297978767246163886132) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986798631) (lf 860285396503117862) (lf 7986798631) (lf 7986798631)) (node (lf 2105595) (lf 8560054939110678544396) (lf 2105595) (lf 2105595)))) (node (node (node (lf 172037) (lf 3391789) (lf 1062930883168141332) (lf 172037)) (node (lf 6510092321) (lf 16107044888) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 127558314950716) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 3539291) (lf 118758664798250) (lf 9887652990688889487364)) (node (lf 16174669969) (lf 900805693018800156) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748167) (lf 1135043453861691476) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028069) (lf 1062977068226936936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 702640708586242064) (lf 8707908139066776682552) (lf 12013756563)) (node (lf 66524279136309) (lf 109957605818412) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 118760074739724) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 8707691939896383438856) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 864776894657298456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899919687708) (lf 119858847760436) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8121032807) (lf 1098983323579875366) (lf 8121032807) (lf 8121032807)) (node (lf 8658067553) (lf 891789696731414540) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 1062968269248233492) (lf 10134560903)) (node (lf 56628540203047) (lf 136347495694360) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339945998) (lf 136352864600136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 1044943972181205062) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301723147) (lf 3309923) (lf 1098997067743658026) (lf 5301723147)) (node (lf 102816485367955) (lf 1080949679992766492) (lf 102816485367955) (lf 102816485367955)) (node (lf 136354006221000) (lf 1004379691844468744) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986667575) (lf 7453115184498247565320) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371454885892) (lf 819734300642869264) (lf 1098999263142838332) (lf 83418980840616371454885892)) (node (lf 8120639513) (lf 136347495596076) (lf 8120639513) (lf 8120639513)) (node (lf 876579) (lf 860280997248581652) (lf 876579) (lf 876579)) (node (lf 68727329366077) (lf 8707809033486695284744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 136347495268376) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 109963377180726) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621465800) (lf 1004403883919212594) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899151881) (lf 3227973) (lf 828753594928267302) (lf 4899151881)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 16107815056) (lf 119860592590926) (lf 16107815056) (lf 16107815056)) (node (lf 8255348851) (lf 1098989367538212938) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 8707755013380910923826) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 864790088797028396) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855771) (lf 118760074706952) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259515448) (lf 8117233999950018412552) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642899) (lf 819734302656217104) (lf 1098999269853921372) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 109962840309806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 893029) (lf 1004418175557320724) (lf 893029) (lf 893029)) (node (lf 1153060609606975724) (lf 972858892767887372) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221207) (lf 864791188308672536) (lf 221207) (lf 221207)) (node (lf 12027736550504854519879) (lf 7379562422871689527354) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16846250155) (lf 1062947375842844722) (lf 16846250155) (lf 16846250155)) (node (lf 3326221) (lf 765693304540315668) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 7748461254658811691028) (lf 1138821)) (node (lf 1826959) (lf 1116998268757737496) (lf 1826959) (lf 1826959)) (node (lf 1477237857281687560) (lf 9150666026733141884986) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1957999) (lf 122608834625596) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3195219) (lf 7453286339975785627690) (lf 11476787339)) (node (lf 25841409253391) (lf 8855274910680699322396) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433491) (lf 138555109113976) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867061) (lf 127558315868264) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1812111379) (lf 3408255) (lf 972886383511781432) (lf 1812111379)) (node (lf 135802102669463) (lf 1080966172666970156) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492374438441811996) (lf 860288693293219852) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445854497302812229816) (lf 6789203534629336137736) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107127827) (lf 131951059927056) (lf 6107127827) (lf 6107127827)) (node (lf 35738221977645) (lf 837768492375031860) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638257863) (lf 105014501015590) (lf 15638257863) (lf 15638257863)) (node (lf 2105535) (lf 7305712370893166362636) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 9002902902068126203924) (lf 10000375941)) (node (lf 105563922071696) (lf 113256140750872) (lf 105563922071696) (lf 105563922071696)) (node (lf 1486237360290619402) (lf 9298086860234290741312) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040911023) (lf 129757338239036) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 3318163) (lf 7453376411968333201450) (lf 86321394720907)) (node (lf 16107552912) (lf 113260167282716) (lf 16107552912) (lf 16107552912)) (node (lf 119311441649815) (lf 9298276025712291807322) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863588) (lf 1099005860212703327) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496403) (lf 864770297587499024) (lf 1044943972181000252) (lf 15944596496403)) (node (lf 3825655833) (lf 13825065004) (lf 3825655833) (lf 3825655833)) (node (lf 1585337444088922204) (lf 990868890211549196) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 16846250171) (lf 945830694041911304) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477269) (lf 1080949679992307736) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 138550545711156) (lf 516155) (lf 516155)) (node (lf 7584161865) (lf 909832139498405930) (lf 7584161865) (lf 7584161865)) (node (lf 8658034753) (lf 1062926485121630220) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3309885) (lf 9003001981259928535060) (lf 13355835527)) (node (lf 127005875364007) (lf 810733698323677212) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 109957605916744) (lf 13893197967) (lf 13893197967)) (node (lf 16175194345) (lf 1099000917913403462) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 3244397) (lf 9003074050948594499626) (lf 9731956875)) (node (lf 1089971177462849682) (lf 1080949679992864796) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 67626206978123) (lf 1004393985495842824) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130743) (lf 8559919828922833928200) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 9664036880) (lf 1044953874094161990) (lf 810733704834072708)) (node (lf 136902151184565) (lf 1135026961187029036) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990885) (lf 860288693830090772) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658288700) (lf 1098997065461956616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 95663954444312) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 12214599734) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742795) (lf 1004411580500721714) (lf 7315742795) (lf 7315742795)) (node (lf 3252619) (lf 6567788569145960087572) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 3162439) (lf 9002839861568947552294) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 7379508363183486566428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 138552290541646) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 122610043732050) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971768328) (lf 3309941) (lf 9002956961756329164850) (lf 1224996691971768328)) (node (lf 16443154611) (lf 98962489376812) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029675162) (lf 1004423672310235144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 6272640657369000624136) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963870385950048390) (lf 7379535378184181071888) (lf 8707908158857985982556) (lf 963870385950048390)) (node (lf 138001260044443) (lf 11677630510) (lf 138001260044443) (lf 138001260044443)) (node (lf 1908965) (lf 990873288258060308) (lf 1908965) (lf 1908965)) (node (lf 1153060609204256988) (lf 9002677717688710758412) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 778263) (lf 100061195714584) (lf 778263) (lf 778263)) (node (lf 12027736550504854511622) (lf 864793389479493690) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68726792478765) (lf 105015708975160) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457297) (lf 8560054943508725055508) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8707691946493453205524) (lf 1204359)) (node (lf 2214830097) (lf 109957605818392) (lf 2214830097) (lf 2214830097)) (node (lf 128107668906183) (lf 8855337980866691924032) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584210991) (lf 122609640030268) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3408215) (lf 828755793951522858) (lf 13624500363)) (node (lf 11745452199) (lf 105563585773596) (lf 11745452199) (lf 11745452199)) (node (lf 6241820693) (lf 9150666037728258162766) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389300) (lf 134154915668084) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422773267) (lf 109955994976291) (lf 8117513249515194957880) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 12885426220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944732) (lf 76972189777932) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056315) (lf 9002812823478508863496) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 981863890047156240) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 864790090139303988) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781959) (lf 1004418176765280294) (lf 16577781959) (lf 16577781959)) (node (lf 2056383) (lf 9002812825677532119052) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 9002920916466635718676) (lf 1006706695)) (node (lf 15369412741) (lf 6443139096) (lf 15369412741) (lf 15369412741)) (node (lf 129207314800843) (lf 9298140903429819285568) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 1004413780866187334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 3473761) (lf 972888581595545642) (lf 79174300680324)) (node (lf 32439284441139) (lf 10469769244) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571222) (lf 9298276037806919712880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 1099008066416705644) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004497941) (lf 1116971880478343184) (lf 1098989367538040892) (lf 29139004497941)) (node (lf 35737953542169) (lf 786476) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088922144) (lf 1044957718492545036) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727732084845) (lf 1062924286098374664) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 100059182366744) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 1080962874132398132) (lf 1564859) (lf 1564859)) (node (lf 136904835915977) (lf 122610043404330) (lf 136904835915977) (lf 136904835915977)) (node (lf 17249050873) (lf 9002920912068589207564) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3408193) (lf 6789167522324991524902) (lf 1122313)) (node (lf 126456052375686) (lf 900805692213264412) (lf 126456052375686) (lf 126456052375686)) (node (lf 8781650092016033906830) (lf 963880277863219272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 118760812568650) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706443) (lf 3211631) (lf 891810587452342322) (lf 13892706443)) (node (lf 31339638579221) (lf 9298239962830412316700) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 74773166522376) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 6272559592575707807752) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 79171280011280) (lf 9003056051943247773766) (lf 810733704834072708)) (node (lf 136352328261814) (lf 1117024657037197356) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990891) (lf 81370236289044) (lf 1990891) (lf 1990891)) (node (lf 139105067245805) (lf 9003056017858387312648) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990879889489084564) (lf 864790088797028376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 178127595274312) (lf 8855364996966898057270) (lf 178127595274312) (lf 178127595274312)) (node (lf 7181262891) (lf 118760075051058) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 7748380189865518874644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 3293511) (lf 1044926379994873894) (lf 1138699)) (node (lf 129205167055019) (lf 8855247889082935050268) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078758055954) (lf 16107044948) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16443662547) (lf 1044950569250971730) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187983) (lf 3449251) (lf 8707854092572713254962) (lf 1187983)) (node (lf 16443154581) (lf 12214255660) (lf 16443154581) (lf 16443154581)) (node (lf 53332555817045) (lf 1062972116733624328) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775325369) (lf 8117315064743311228936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31338296188949) (lf 9297996761853464100880) (lf 31338296188949) (lf 31338296188949)) (node (lf 1126004372998013082) (lf 138550143057966) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 1044957719029415956) (lf 1892455) (lf 1892455)) (node (lf 1056863) (lf 972868788372684812) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 1135007169977434136) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 900822186498523194) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144620) (lf 945860937456959544) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277077) (lf 801722101559345172) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 8117369114535909539860) (lf 90117)) (node (lf 1269903) (lf 1135009369000722456) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 131953878499386) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 122610043519032) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033287691) (lf 3244363) (lf 1044953871946678310) (lf 5033287691)) (node (lf 1053944579064422538) (lf 819740900531290140) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1089990970954113218) (lf 14630518874) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 1098993770618060882) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 3375485) (lf 891813885987225656) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 1135007169977434156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 666609717040283660) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641107641) (lf 7305676339897124077576) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330428896601853558792) (lf 7896107262643771342864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 100067638165556) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927751) (lf 1099000914557960212) (lf 7449927751) (lf 7449927751)) (node (lf 974943) (lf 6789167508031340363788) (lf 974943) (lf 974943)))) (node (node (node (lf 73733) (lf 3260715) (lf 118757188403220) (lf 73733)) (node (lf 6509830169) (lf 14362001432) (lf 6509830169) (lf 6509830169)) (node (lf 15638012041) (lf 117660629778496) (lf 15638012041) (lf 15638012041)) (node (lf 16175194347) (lf 122610311200828) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 3391835) (lf 8707691958588081111082) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672326) (lf 131948912312404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028083) (lf 1062970465587028060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 688163) (lf 1098997068683182136) (lf 14161191059)) (node (lf 1515577) (lf 1116998268757737516) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 945860934504169484) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 972878683709046792) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 9298239956233342550032) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 9298059832039456702516) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642343) (lf 1044957720237375526) (lf 66528037642343) (lf 66528037642343)) (node (lf 2105473) (lf 8560117989505461846028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 9002956945263654748180) (lf 4764917767)) (node (lf 15302295684) (lf 1117012562409111576) (lf 15302295684) (lf 15302295684)) (node (lf 1053962173196812426) (lf 13422461000) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723052) (lf 122610043633734) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 3195235) (lf 9002956957358282653738) (lf 1140973575)) (node (lf 102816619602099) (lf 8855364982673246896156) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564376776) (lf 14497079391) (lf 14564376776) (lf 14564376776)) (node (lf 8121147447) (lf 6789032397843495747592) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980732527781374738436) (lf 8855139796094808195088) (lf 134154915053628) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 117653516222508) (lf 4362543129) (lf 4362543129)) (node (lf 942183) (lf 1099000914021089292) (lf 942183) (lf 942183)) (node (lf 70926889558077) (lf 972888579313844232) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663780156267462668) (lf 113254932512792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601592) (lf 7379562420672666271798) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117024664621465828) (lf 1098983323848310826) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 17248952513) (lf 8560280119092047478796) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1677860873) (lf 3547567) (lf 801731997163995174) (lf 1677860873)) (node (lf 7046897673) (lf 1080949679992438812) (lf 7046897673) (lf 7046897673)) (node (lf 16107815112) (lf 1135017065582428232) (lf 16107815112) (lf 16107815112)) (node (lf 2105585) (lf 1044957722653294666) (lf 2105585) (lf 2105585))) (node (node (lf 9346855575561) (lf 3457393) (lf 1062947375842558002) (lf 9346855575561)) (node (lf 33538930286613) (lf 95663954444332) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139035) (lf 1004413776705437704) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926621122665) (lf 7453151213295266594824) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838659603) (lf 810727104206766096) (lf 8707908153360427843666) (lf 5838659603)) (node (lf 67623924949035) (lf 105564793733166) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 1004413777510744084) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653533) (lf 6789068428839538032652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270359) (lf 981883680853491736) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 1135007169977778230) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1044957721042681906) (lf 16040943819) (lf 16040943819)) (node (lf 3244301) (lf 9002758786880050085908) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 828743699323617300) (lf 155659)) (node (lf 1564823) (lf 105558753935384) (lf 1564823) (lf 1564823)) (node (lf 4899528713) (lf 1080966172667281466) (lf 4899528713) (lf 4899528713)) (node (lf 138554573168874) (lf 1098983324787834936) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10403029131) (lf 3359055) (lf 8707908129171172032550) (lf 10403029131)) (node (lf 59927477723149) (lf 102265050841116) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 16912449632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 122610312216668) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1319057) (lf 3539325) (lf 1044936275599523896) (lf 1319057)) (node (lf 135802102669491) (lf 927843783054671916) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 765688908842614796) (lf 68725718556701) (lf 68725718556701)) (node (lf 136904835801273) (lf 8560054936911655288840) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959660571) (lf 9664364560) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 7084387492795500675124) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663)) (node (lf 2105591) (lf 9002776796880513089548) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 1098959680723976212) (lf 9463472261)) (node (lf 10805813393) (lf 16643981336) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 136352327729216) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 129749620351036) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997286160605194) (lf 3178845) (lf 1044928579018129450) (lf 9887652997286160605194)) (node (lf 16174817425) (lf 900805693824106524) (lf 16174817425) (lf 16174817425)) (node (lf 135804250415315) (lf 981902372954128470) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028021) (lf 1062977062656868447) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 79167790186512) (lf 9003056044246666379320) (lf 14161240211)) (node (lf 4362543159) (lf 1080973869248479276) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 118756651819020) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 9002839845076273135624) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 900805692213133336) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 12080382004) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047274569) (lf 1099000915765919782) (lf 7047274569) (lf 7047274569)) (node (lf 8658067521) (lf 118756651532300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 1098997066267262996) (lf 11208302727)) (node (lf 56628003266567) (lf 138546787385368) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322920488879339913230) (lf 138551887888456) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 1062958370959122502) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154239495) (lf 3342691) (lf 9003001993354556440618) (lf 3154239495)) (node (lf 133603213615283) (lf 1116978477548601372) (lf 133603213615283) (lf 133603213615283)) (node (lf 16644776136) (lf 666607518017028104) (lf 16644776136) (lf 16644776136)) (node (lf 16712130803) (lf 7748263089678137262088) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371656237060) (lf 837748699420786704) (lf 1062977062656868412) (lf 83418980840616371656237060)) (node (lf 106115288719541) (lf 138546787287084) (lf 106115288719541) (lf 106115288719541)) (node (lf 13060808272824844976162) (lf 1004396185324437524) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 68727329235005) (lf 9002956938666584981512) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230797) (lf 138546786959384) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 9150485880549023481910) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621449416) (lf 97860763222066) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195139) (lf 9003056020057410568204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760533807327459983364) (lf 3260741) (lf 972878685722312742) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 95667980976156) (lf 32438747504683) (lf 32438747504683)) (node (lf 131955221397648) (lf 13825212494) (lf 131955221397648) (lf 131955221397648)) (node (lf 7852679251) (lf 1099000918181838922) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224988445433233416) (lf 3178869) (lf 9002902918560800620594) (lf 1224988445433233416)) (node (lf 11363464596172608782356) (lf 900818886352863276) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003407790235) (lf 118756383383560) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872496543863466164280) (lf 8559955857719852957704) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282159239) (lf 819734303461523472) (lf 1062977069904658536) (lf 12282159239)) (node (lf 102816351084699) (lf 900815589428756526) (lf 102816351084699) (lf 102816351084699)) (node (lf 958565) (lf 118760074805268) (lf 958565) (lf 958565)) (node (lf 1153060609606975708) (lf 8117234002149041668108) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 221199) (lf 900819985864507416) (lf 221199) (lf 221199)) (node (lf 12027664488512367419398) (lf 105565599039546) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15772246187) (lf 1062972119552196658) (lf 15772246187) (lf 15772246187)) (node (lf 3375377) (lf 7453250299084138692628) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 972878684514353172) (lf 1204357)) (node (lf 8191210140627507527822) (lf 1135012667535654936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564270279) (lf 9298239979323086733370) (lf 14564270279) (lf 14564270279)) (node (lf 7584211051) (lf 111057050353724) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3227987) (lf 8560090984400371990570) (lf 13624270987)) (node (lf 61026049777679) (lf 9150422815860589019164) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933397) (lf 113256140800078) (lf 5704933397) (lf 5704933397)) (node (lf 66528305913909) (lf 129756869156972) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 3441023) (lf 8560181064089500958776) (lf 3422724115)) (node (lf 100617327796375) (lf 1116994970222805036) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 828739303625916428) (lf 139103053766813) (lf 139103053766813)) (node (lf 9187586568371679461560) (lf 801715504489578504) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6107127819) (lf 136349106503696) (lf 6107127819) (lf 6107127819)) (node (lf 35738221977629) (lf 9297996781644673400884) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257831) (lf 122606687060006) (lf 15638257831) (lf 15638257831)) (node (lf 2056439) (lf 972875385442549772) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1155205) (lf 3522863) (lf 972888580119150612) (lf 1155205)) (node (lf 319523) (lf 1080977167783411736) (lf 319523) (lf 319523)) (node (lf 1486246156383641610) (lf 1116998268757901376) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16040714415) (lf 134148203995196) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 3375457) (lf 8560181056392919564330) (lf 86321394720901)) (node (lf 131954281660560) (lf 10469670940) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164807) (lf 1117024657037197408) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 1099005867393450088) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29138736029715) (lf 900799095143333904) (lf 1062958370958917692) (lf 29138736029715)) (node (lf 8120639543) (lf 688172) (lf 8120639543) (lf 8120639543)) (node (lf 1585320401457348640) (lf 1004423672578670604) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 16846119099) (lf 118756383096840) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477261) (lf 1116978477548142616) (lf 33537319477261) (lf 33537319477261)) (node (lf 516151) (lf 927840484922605620) (lf 516151) (lf 516151)) (node (lf 8121032777) (lf 909820589593149482) (lf 8121032777) (lf 8121032777)) (node (lf 8657969249) (lf 1098955282677465100) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208417415) (lf 3326269) (lf 8707908119275567382548) (lf 11208417415)) (node (lf 100067236438150) (lf 819740897712635932) (lf 100067236438150) (lf 100067236438150)) (node (lf 16040714439) (lf 1117002666804412488) (lf 16040714439) (lf 16040714439)) (node (lf 1974511) (lf 945866978798223434) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 3260781) (lf 828760191998033970) (lf 11745239183)) (node (lf 1089973376486105234) (lf 1116978477548699676) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 67626072694859) (lf 1004400582565707784) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 8707493781512778776584) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 79170474704912) (lf 1062968272603676742) (lf 85771907383428)) (node (lf 105565532897460) (lf 131948912312364) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876163) (lf 1004403881905946644) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672121417788) (lf 8560280116893024223240) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572181645) (lf 1080959575597105176) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 909824987639660594) (lf 7315742763) (lf 7315742763)) (node (lf 3260675) (lf 6789149498030877360148) (lf 3260675) (lf 3260675)))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 891803990382575654) (lf 109960357789828)) (node (lf 90068884532266470469812234) (lf 98966515908636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026216531) (lf 14362001492) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 990907373118521426) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 3252619) (lf 1044953872751984690) (lf 9731956877)) (node (lf 134702322573461) (lf 1135006070465789996) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 1044909887320743944) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554777) (lf 6789149491433807593480) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13745439023113) (lf 102264245534736) (lf 9003056064037875679324) (lf 13745439023113)) (node (lf 855786745484361882) (lf 11677728814) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 1004423673115541524) (lf 16443613413) (lf 16443613413)) (node (lf 1056891) (lf 6272640659568023879692) (lf 1056891) (lf 1056891))) (node (node (lf 778255) (lf 100062001020952) (lf 778255) (lf 778255)) (node (lf 118211393167559) (lf 8855301948771138011194) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 122607895019576) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490065) (lf 8707628896098669903892) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 9002839851673342902292) (lf 1204363)) (node (lf 4362346525) (lf 1117002666804314136) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125705) (lf 9150485886046581620800) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927759) (lf 14497079356) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453313361573549899818) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 7600923335263932383260) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045589) (lf 1117010363385823316) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582258228) (lf 134154915053663) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5570453523) (lf 360483) (lf 9002956965054864048184) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 927847081589604396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 122604942229516) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389615731) (lf 828737102253850632) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 1080943082923098128) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 864790090944610356) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 122610043371558) (lf 16577781927) (lf 16577781927)) (node (lf 2023663) (lf 828739301277106188) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1543577607) (lf 3309875) (lf 972892978165727252) (lf 1543577607)) (node (lf 1474692) (lf 131948912214040) (lf 1474692) (lf 1474692)) (node (lf 120410416439435) (lf 1116998268757999680) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926084186217) (lf 945864779774967878) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 85771571798154) (lf 3490145) (lf 8117477213021594533930) (lf 85771571798154)) (node (lf 63225878454323) (lf 131951865233436) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061472918) (lf 122605479125012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982748852) (lf 5460866824533992112136) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46731190542357) (lf 1134986279256260624) (lf 1044950569250865212) (lf 46731190542357)) (node (lf 66524816023605) (lf 16107044908) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 1062954524816015372) (lf 843877) (lf 843877)) (node (lf 68727732084797) (lf 1098953083654209544) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569869) (lf 102258474057752) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 1135006070466150452) (lf 1564855) (lf 1564855)) (node (lf 136905372803301) (lf 1004423674591936554) (lf 136905372803301) (lf 136905372803301)) (node (lf 17249050865) (lf 9002956940865608237068) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13745036271623) (lf 3440961) (lf 765703200144965670) (lf 13745036271623)) (node (lf 1035927981531652230) (lf 10469343260) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174932169) (lf 981894676372734024) (lf 16174932169) (lf 16174932169)) (node (lf 1974509) (lf 122610043666506) (lf 1974509) (lf 1974509))) (node (node (lf 11745222791) (lf 3285391) (lf 909824986230259762) (lf 11745222791)) (node (lf 64325255864371) (lf 9298275991627431346204) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 122604673794056) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 6567707497755597504520) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966516703364) (lf 1116971880478507024) (lf 1098997069891141706) (lf 98966516703364)) (node (lf 136352328261812) (lf 1135043453861691436) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990851) (lf 122605479100436) (lf 1990851) (lf 1990851)) (node (lf 139105067245789) (lf 9003074032256896827400) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990879889489084556) (lf 900818886352863256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 178126521434116) (lf 1116992771199762486) (lf 178126521434116) (lf 178126521434116)) (node (lf 16040960235) (lf 122610043469874) (lf 16040960235) (lf 16040960235)) (node (lf 3326211) (lf 972868788909555732) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006739467) (lf 3342663) (lf 1062940778772791334) (lf 1006739467)) (node (lf 102266259726474) (lf 9297969746852769595420) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512451469814947858) (lf 16643981396) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662515) (lf 1044957723190165586) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 3506553) (lf 9003001997752602951730) (lf 88520417976457)) (node (lf 1098979476296319124) (lf 100061195714604) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 1098983321566609416) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 8707610875103090622472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759285257) (lf 105562780467216) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 9150512897748741242926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 1062954525352886292) (lf 7449944167) (lf 7449944167)) (node (lf 1007735) (lf 8560036924712169029644) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 900822184887795736) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 9150485882748046737466) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314407980) (lf 1004418177973239864) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293461) (lf 7305712375291212873748) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 8560090972305744085012) (lf 155653)) (node (lf 1564827) (lf 900825483422728216) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 136351925076026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399416036) (lf 1004423675531460664) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885902347) (lf 3260747) (lf 1062968270456193062) (lf 2885902347)) (node (lf 33538124898317) (lf 9150404801462079504412) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 138553095848026) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 1099000918718709842) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187981) (lf 3391869) (lf 945857082320977976) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 864793387331960876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 1004384090159480844) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956185305) (lf 7453250292487068925960) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330428900450345598984) (lf 900799096754339856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504365) (lf 819754093865517108) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449927719) (lf 860280998456541222) (lf 7449927719) (lf 7449927719)) (node (lf 909407) (lf 7453250294686092181516) (lf 909407) (lf 909407)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 990873288056471572) (lf 1409392645)) (node (lf 4362346513) (lf 14630469656) (lf 4362346513) (lf 4362346513)) (node (lf 128107668906121) (lf 119859653066816) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194343) (lf 127550328660028) (lf 16175194343) (lf 16175194343))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 9002839863767970807850) (lf 80999653353768227677749252)) (node (lf 12953444497) (lf 9298023790048298139676) (lf 12953444497) (lf 12953444497)) (node (lf 12618104422856248672278) (lf 136347495694420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320629) (lf 1062972122370768988) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013723795) (lf 16643981347) (lf 8707854095871248138296) (lf 12013723795)) (node (lf 3825655861) (lf 1135012667535654956) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 945832893937762316) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 8117396129536604045320) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 85764859985944) (lf 14698111115) (lf 14698111115)) (node (lf 95507501207548606221221916) (lf 113261777895476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129454243913) (lf 1062954526560845862) (lf 62129454243913) (lf 62129454243913)) (node (lf 8658067577) (lf 8707691942095406694412) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 990910675210174484) (lf 4765048839)) (node (lf 1368103) (lf 1135026961187029016) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 13422559304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 990900776048754758) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 3228003) (lf 1044953872215113770) (lf 3154255887)) (node (lf 100617462112403) (lf 9298086840443081441308) (lf 100617462112403) (lf 100617462112403)) (node (lf 16644776150) (lf 127558314950719) (lf 16644776150) (lf 16644776150)) (node (lf 7986896983) (lf 630578718649188360) (lf 7986896983) (lf 7986896983))) (node (node (lf 83418980840616371656237074) (lf 9297861653864642740240) (lf 1044956066809086012) (lf 83418980840616371656237074)) (node (lf 8120705081) (lf 6443139116) (lf 8120705081) (lf 8120705081)) (node (lf 843811) (lf 860278798225293332) (lf 843811) (lf 843811)) (node (lf 70926889492573) (lf 8707773004689676255240) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736230924) (lf 5637505048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 105565330604086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1080992019110461640) (lf 1098971775352168490) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 1157563659344281792) (lf 8707854071681992327180) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 8707664934791293583398) (lf 40133852274697)) (node (lf 162731479318536) (lf 1134992876326191132) (lf 162731479318536) (lf 162731479318536)) (node (lf 13826064528) (lf 9298276015816687157320) (lf 13826064528) (lf 13826064528)) (node (lf 1990771) (lf 1062960569982378058) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 3482023) (lf 1098976173398392882) (lf 18143082815497)) (node (lf 64325524332597) (lf 819754091852234796) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855819) (lf 945830694914506760) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077753) (lf 7748299118475156291592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 9297969740255699828752) (lf 9003056058540317540434) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 7600923345159537033262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 860261) (lf 945860935041040404) (lf 860261) (lf 860261)) (node (lf 139104664527069) (lf 666609714691473420) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270351) (lf 98962489376792) (lf 270351) (lf 270351)) (node (lf 56630151028807) (lf 9150666024534118629430) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943787) (lf 1062947375842582578) (lf 16040943787) (lf 16040943787)) (node (lf 3260685) (lf 6567806583544469602324) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 9518673074317735018500) (lf 3473693) (lf 7305739396888977145876) (lf 9518673074317735018500)) (node (lf 1826967) (lf 105559559241752) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 1116994970223116346) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554371817700) (lf 1099000916973879352) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476770955) (lf 3490127) (lf 9003074048749571244070) (lf 11476770955)) (node (lf 1351139265865949196) (lf 7600896313666168111132) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 6241820755) (lf 136355548954736) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867109) (lf 127557845901416) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 3359103) (lf 1062950674377441336) (lf 1204243)) (node (lf 101717107859607) (lf 102260219002924) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861204) (lf 801717705861644300) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445854497302812360920) (lf 8707628889501600137224) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107144219) (lf 117657408552976) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 7379535397975390371892) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040927463) (lf 860288695038050342) (lf 16040927463) (lf 16040927463)) (node (lf 2105583) (lf 6789203536828359393292) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 972886381095862292) (lf 10000343173)) (node (lf 12953329821) (lf 16912449560) (lf 12953329821) (lf 12953329821)) (node (lf 50033081278475) (lf 138551351017536) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 129755190755388) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997285959254020) (lf 3244381) (lf 1062942977796046890) (lf 9887652997285959254020)) (node (lf 12886327440) (lf 9150485866255372320796) (lf 12886327440) (lf 12886327440)) (node (lf 119311441748119) (lf 1080983764853325914) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641205941) (lf 1062977070374420584) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161436819) (lf 810727101253746704) (lf 9003074058645175894072) (lf 14161436819)) (node (lf 35737953558553) (lf 1117002666804314156) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 122610043158540) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 891787497708158984) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 10469212184) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 1004403883382341674) (lf 66528037642313) (lf 66528037642313)) (node (lf 8658034801) (lf 990868890009960460) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 8560280123490093989908) (lf 13355786375)) (node (lf 56628540137479) (lf 1117024657037197336) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893198023) (lf 8043708267617806041160) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 1062972120894373958) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723143) (lf 3211625) (lf 8707908131370195288106) (lf 5301723143)) (node (lf 837769598330101906) (lf 1134992876326518812) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1794139) (lf 1004384089891045384) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 972854494452875272) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 864770297587662864) (lf 1099005860212703292) (lf 99516339626131)) (node (lf 136901614297269) (lf 117654187327532) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 860285395295158292) (lf 1892581) (lf 1892581)) (node (lf 68726792364093) (lf 1044953869933412360) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 900815587817930776) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 113261912113206) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 97862910705714) (lf 1925227) (lf 1925227)) (node (lf 3219847) (lf 9003074034455920082956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 3293509) (lf 8560118003799113007142) (lf 79174032212100)) (node (lf 58827831894059) (lf 6862999529118679597084) (lf 58827831894059) (lf 58827831894059)) (node (lf 16107765904) (lf 131955220676686) (lf 16107765904) (lf 16107765904)) (node (lf 7852679219) (lf 118761350226002) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784716) (lf 3228021) (lf 9002920932959310135346) (lf 1224996691971784716)) (node (lf 12416622771) (lf 12080021548) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029675210) (lf 122610043125768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259417144) (lf 8707529810309797806088) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642887) (lf 8855256889685120040976) (lf 1099005866923688040) (lf 14429642887)) (node (lf 138001260109995) (lf 9150485876150976970798) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 118757188689940) (lf 15906709733) (lf 15906709733)) (node (lf 1153060609606910172) (lf 8559955859918876213260) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778267) (lf 12214255640) (lf 778267) (lf 778267)) (node (lf 12027736546106405347334) (lf 7600923351756606799930) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9224444023324234301610) (lf 1098983324385181746) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408145) (lf 972870987932844052) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 8117396136133673811988) (lf 1597573)) (node (lf 1318945) (lf 13422362648) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 9298276008120105762874) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 122609103093820) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3277139) (lf 8707664936990316838954) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 9297996768450533867548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 963883576398102606) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 129756868477023) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 3506559) (lf 972888582535069752) (lf 5570207763)) (node (lf 135801968418983) (lf 1135009369000722476) (lf 135801968418983) (lf 135801968418983)) (node (lf 16913244378) (lf 1004403881369075724) (lf 16913244378) (lf 16913244378)) (node (lf 9445854497302006923448) (lf 7748434226463977652232) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107389979) (lf 138548129792016) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 7379562419573154644020) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 1004411579695415334) (lf 16040911047) (lf 16040911047)) (node (lf 2056431) (lf 8560090967907697573900) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1220741) (lf 3162419) (lf 8560199058696801173524) (lf 1220741)) (node (lf 352291) (lf 1117005965339246616) (lf 352291) (lf 352291)) (node (lf 1486246157188947978) (lf 1135012667535818816) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8855513644349823500462) (lf 134155384815676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 3408225) (lf 8707755008982864412714) (lf 702640716170477700)) (node (lf 16107700368) (lf 117658213859356) (lf 16107700368) (lf 16107700368)) (node (lf 9076798002144061571270) (lf 1135039055815114848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863540) (lf 1099008064269221996) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46730922074131) (lf 9663873040) (lf 1098987168514752572) (lf 46730922074131)) (node (lf 66524279136281) (lf 14362001452) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 1044940126306500620) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9298289549712696230074) (lf 990866690986704904) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 1134992876326060056) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 98962489638964) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 1004418177033715754) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 8657969217) (lf 8560181039900245147660) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 9003056024455457079316) (lf 13355901063)) (node (lf 126456052433063) (lf 837755296490553372) (lf 126456052433063) (lf 126456052433063)) (node (lf 13893165199) (lf 1135017065582329928) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 1004418179181199434) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 3309933) (lf 972878686527619122) (lf 13892722831)) (node (lf 1089973376620322962) (lf 1134992876326617116) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104575551798932480008470554) (lf 1004403881100640264) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880247) (lf 9002641686692668473352) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516703378) (lf 963849490866208784) (lf 1098997069622706246) (lf 98966516703378)) (node (lf 1116998273120780468) (lf 136347495694380) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925351) (lf 81368088805396) (lf 1925351) (lf 1925351)) (node (lf 114852565098911132447113276) (lf 9003001974662858768392) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 720662262378037388) (lf 819754091852234776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 136351656640566) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 1004413779524010034) (lf 7449960523) (lf 7449960523)) (node (lf 3285391) (lf 747678906030800916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960827576454) (lf 3227975) (lf 118758396362790) (lf 109960827576454)) (node (lf 90068884532267569981440010) (lf 810733700471226396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618214931) (lf 14630469716) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 1004423677276291154) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 3375481) (lf 1062968271261499442) (lf 9731956877)) (node (lf 12416622741) (lf 837769590141796396) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956382669815962) (lf 1044957718224109576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 747672308961034248) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 31337759301653) (lf 7600896307069098344464) (lf 9003074078436385194076) (lf 31337759301653)) (node (lf 1126004372998078634) (lf 131953073193006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1941733) (lf 1044940126843371540) (lf 1941733) (lf 1941733)) (node (lf 1056887) (lf 6789149493632830849036) (lf 1056887) (lf 1056887))) (node (node (lf 86441664369572614215221262) (lf 1080963973643681816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 9150449853951027707962) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408036) (lf 1004411580903374904) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522833) (lf 9002776801278559600660) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 873778601320824964) (lf 3522857) (lf 891794094777925652) (lf 873778601320824964)) (node (lf 6509830173) (lf 1135017065582231576) (lf 6509830173) (lf 6509830173)) (node (lf 128106595147913) (lf 9298059838636526469184) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 14496292924) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 3490135) (lf 7748461266753439596586) (lf 1155085)) (node (lf 16040452267) (lf 864776895999770652) (lf 16040452267) (lf 16040452267)) (node (lf 7852433429) (lf 119853210615892) (lf 7852433429) (lf 7852433429)) (node (lf 112434528969722038816768052) (lf 134155385634932) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10134659219) (lf 5637505059) (lf 990910677626093624) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 105558753935404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 891789698409218060) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389615707) (lf 7305739390291907379208) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 1116971880478933008) (lf 14698127515) (lf 14698127515)) (node (lf 33538661785629) (lf 9298023803242437673012) (lf 33538661785629) (lf 33538661785629)) (node (lf 15503777959) (lf 990883183862710310) (lf 15503777959) (lf 15503777959)) (node (lf 2023647) (lf 7748461250260765179916) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 8117513229723985657876) (lf 2617319431)) (node (lf 1867956) (lf 136347495596056) (lf 1867956) (lf 1867956)) (node (lf 1053962173398212802) (lf 1135012667535917120) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 1004418178912763974) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771370446980) (lf 3514795) (lf 8560199070791429079082) (lf 85771370446980)) (node (lf 92487031319406406334308386) (lf 136349911810076) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798001593970114710) (lf 122606687084582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 6124949611188743929864) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 7379400270195359711248) (lf 1098993765584617532) (lf 46732801155093)) (node (lf 3825639449) (lf 16643981356) (lf 3825639449) (lf 3825639449)) (node (lf 876645) (lf 1062926485121916940) (lf 876645) (lf 876645)) (node (lf 68727732019293) (lf 972886380290555912) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127537679366701088780) (lf 105557411594264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 7084387493895012302902) (lf 1564847) (lf 1564847)) (node (lf 136904835899593) (lf 1044940128319766570) (lf 136904835899593) (lf 136904835899593)) (node (lf 17249050817) (lf 1044953870201847820) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1140924423) (lf 3473729) (lf 7453250308979743342630) (lf 1140924423)) (node (lf 3825524745) (lf 927827290380140572) (lf 3825524745) (lf 3825524745)) (node (lf 13893181585) (lf 9150566955237920948296) (lf 13893181585) (lf 13893181585)) (node (lf 17248952553) (lf 990902975072010314) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 3375473) (lf 118759201669170) (lf 13892968591)) (node (lf 33538661834773) (lf 11677319212) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 891787499385962504) (lf 121510733439131) (lf 121510733439131)) (node (lf 9150697582724241866934) (lf 6789068426640514777096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 1134986279256424464) (lf 9003074068540780544074) (lf 1237015)) (node (lf 1531963) (lf 98967723868206) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016514) (lf 891794096455729172) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 139105067180253) (lf 6124985642184786214924) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990878240020267148) (lf 12080021528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 178127595175940) (lf 981884780768084022) (lf 178127595175940) (lf 178127595175940)) (node (lf 16846266603) (lf 990889780932476978) (lf 16846266603) (lf 16846266603)) (node (lf 3211529) (lf 8117315071340380995604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2885787659) (lf 3424585) (lf 1098969576328626214) (lf 2885787659)) (node (lf 128655344124075) (lf 6863008536317934354460) (lf 128655344124075) (lf 128655344124075)) (node (lf 12470512453668838203410) (lf 16912449620) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577880275) (lf 1062964973599031378) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 3539321) (lf 8707908135768241799218) (lf 9731940489)) (node (lf 1499191) (lf 963870381587218476) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1098953083654496264) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283609) (lf 6567806576947399835656) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84626873552489231146975240) (lf 9150449830861283524624) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026805) (lf 1116988373153349678) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986815079) (lf 1062930883168428052) (lf 7986815079) (lf 7986815079)) (node (lf 1007727) (lf 8707610877302113878028) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 12482723864) (lf 1564833) (lf 1564833)) (node (lf 8486466157489772093634) (lf 9298059835337991585850) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590572) (lf 118759604346936) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326229) (lf 7453286327881157722132) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 8707664924895688933396) (lf 286725)) (node (lf 1826971) (lf 12885426200) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 1044957721445335096) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 3293515) (lf 1098997067475222566) (lf 5033517067)) (node (lf 59927477723179) (lf 7084387479601361141788) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 16107044960) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 120960776134748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 3416479) (lf 118759604322360) (lf 10805715081)) (node (lf 101717107957927) (lf 900822184887795756) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 860278797688422412) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956185273) (lf 972870987127537672) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345582600) (lf 9150485859658302554128) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504349) (lf 819754094670823476) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986798663) (lf 1004396186532397094) (lf 7986798663) (lf 7986798663)) (node (lf 115457138689183988937637950) (lf 972870987395973132) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 106501) (lf 3326251) (lf 1044916484390223892) (lf 106501)) (node (lf 6509830161) (lf 786456) (lf 6509830161) (lf 6509830161)) (node (lf 1044953874296258696) (lf 12885688384) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194319) (lf 127556167467068) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 909820588183748650) (lf 9887580933094851559428)) (node (lf 16174817455) (lf 109961632350236) (lf 16174817455) (lf 16174817455)) (node (lf 12618104422856248573974) (lf 138546787385428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664576181) (lf 1099000919389798492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 16912449571) (lf 9003002001051137835064) (lf 14161207443)) (node (lf 31339772813337) (lf 13422362668) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 1004418175020449804) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 8560117987306438590472) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 819740897712504856) (lf 14698373275) (lf 14698373275)) (node (lf 95509714830349899919687724) (lf 12080283700) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7584161895) (lf 1062972118746890278) (lf 7584161895) (lf 7584161895)) (node (lf 8658067569) (lf 9002839847275296391180) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 1044953870738718740) (lf 9597689991)) (node (lf 3691372583) (lf 131948912312344) (lf 3691372583) (lf 3691372583)) (node (lf 1695823) (lf 131954818023496) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 1004423676470984774) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 3260771) (lf 1062968270724628522) (lf 5301739535)) (node (lf 133602945179827) (lf 981870486714220572) (lf 133602945179827) (lf 133602945179827)) (node (lf 136354006221000) (lf 630578720997998600) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986798647) (lf 7305541231908302716936) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 810727101253910544) (lf 1062970465587003452) (lf 83418980840614172431630340)) (node (lf 66524816023577) (lf 131948912214060) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 1004393986301149204) (lf 942187) (lf 942187)) (node (lf 68727329366109) (lf 9002920909869565952008) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 6442811416) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 9150449851752004452406) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117020816129425608) (lf 1099000916034355242) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162371) (lf 9003001976861882023948) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899086345) (lf 3195205) (lf 9002812839971183280166) (lf 4899086345)) (node (lf 162734700691494) (lf 6862972507520915324956) (lf 162734700691494) (lf 162734700691494)) (node (lf 131955221397648) (lf 13825114190) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986913395) (lf 1062972121162809418) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 3506545) (lf 972886383109128242) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 837768490630152236) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 1004418174752014344) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515496) (lf 972858892499451912) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159251) (lf 7084369458605781860368) (lf 9003074072938827055186) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9298023799943902789678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 945837291984273428) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131228) (lf 7748299120674179547148) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778273) (lf 1080962874132037656) (lf 778273) (lf 778273)) (node (lf 47834057990151) (lf 9298276005921082507318) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 1062954527366152242) (lf 16846250187) (lf 16846250187)) (node (lf 3293453) (lf 6789167512429386874900) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 7453313349478921994260) (lf 1106053)) (node (lf 1564815) (lf 1080969471201902616) (lf 1564815) (lf 1564815)) (node (lf 7047028745) (lf 1135009369001033786) (lf 7047028745) (lf 7047028745)) (node (lf 138554573168868) (lf 108858027065404) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624254603) (lf 3162451) (lf 801734196187250730) (lf 13624254603)) (node (lf 1433647) (lf 837755299040804892) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 138554572243056) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 127557845188703) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 3383707) (lf 1098979471933276216) (lf 1543675923)) (node (lf 135802102669479) (lf 102261024309292) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839366271999406669852) (lf 1004400582834143244) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445854497302812360888) (lf 9002776794681489833992) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959644179) (lf 9664462864) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 102266661453876) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 1004403883113906214) (lf 16577798375) (lf 16577798375)) (node (lf 2105567) (lf 801717703512834060) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1122437) (lf 3440943) (lf 8560181044298291658772) (lf 1122437)) (node (lf 12953329809) (lf 981897974504865816) (lf 12953329809) (lf 12953329809)) (node (lf 1486246157188972619) (lf 9150512907644345892928) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16040911055) (lf 129749620613180) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997286160605188) (lf 3277149) (lf 1098971775351881770) (lf 9887652997286160605188)) (node (lf 16107700398) (lf 9298059818845317169180) (lf 16107700398) (lf 16107700398)) (node (lf 135804250415303) (lf 1117012562409160794) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 1099005865245966440) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 819734300642705424) (lf 118760543928380) (lf 1220629)) (node (lf 66524816023607) (lf 1135017065582231596) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 990896930777956364) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 909801896486076424) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 85768349646872) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 136351522422836) (lf 532543) (lf 532543)) (node (lf 8121098345) (lf 122606955495466) (lf 8121098345) (lf 8121098345)) (node (lf 8658034785) (lf 1044912086343712780) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 8707854076080038838292) (lf 11208351879)) (node (lf 100617059360903) (lf 1135039055815114776) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 981894675970031688) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 1098987168514957382) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 3178861) (lf 9003056036550084984874) (lf 5301985295)) (node (lf 1089973376620331187) (lf 963856088607408156) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51133398278219) (lf 747672311309844488) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 8117197971152999383048) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626117) (lf 900799095143497744) (lf 1099008059235991612) (lf 99516339626117)) (node (lf 136902151184567) (lf 119853210615852) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 1004400583371014164) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419804) (lf 1062968268442927112) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 11677319192) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559265) (lf 12214501430) (lf 17248559265) (lf 17248559265)) (node (lf 7449976939) (lf 122607492366386) (lf 7449976939) (lf 7449976939)) (node (lf 3227907) (lf 6272640663966070390804) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900799099506311300) (lf 3342661) (lf 8707691956389057855526) (lf 900799099506311300)) (node (lf 90068884532267570048622626) (lf 7084360458003596869660) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1728595) (lf 136353267253326) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 118761349439570) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784712) (lf 3277173) (lf 8707809056576439468082) (lf 1224996691971784712)) (node (lf 12148170901) (lf 98961684070444) (lf 12148170901) (lf 12148170901)) (node (lf 8191345281055680184474) (lf 990866691188293640) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710125199416) (lf 9002677715489687502856) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429905047) (lf 9150404794865009737744) (lf 1099008065946943596) (lf 14429905047)) (node (lf 138001260109979) (lf 113261375242286) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 122610043224084) (lf 16443580645) (lf 16443580645)) (node (lf 1139548161054703836) (lf 8707529812508821061644) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 188431) (lf 927841584031383576) (lf 188431) (lf 188431)) (node (lf 12027736550504451858438) (lf 864793388674187322) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941613) (lf 1099000916571226162) (lf 1941613) (lf 1941613)) (node (lf 3440913) (lf 8117333085738890510356) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8560117993903508357140) (lf 1138823)) (node (lf 2214830105) (lf 109956800512024) (lf 2214830105) (lf 2214830105)) (node (lf 13490512009) (lf 109964048269376) (lf 13490512009) (lf 13490512009)) (node (lf 7584211023) (lf 115455096930364) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3359063) (lf 9002812842170206535722) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 7379562406379015110684) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852499029) (lf 981897974907617358) (lf 7852499029) (lf 7852499029)) (node (lf 112434676557187077582389332) (lf 129757339123820) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422740499) (lf 3539327) (lf 972892980581646392) (lf 3422740499)) (node (lf 135801968320663) (lf 900825483422728236) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832844956) (lf 105012756185100) (lf 14832844956) (lf 14832844956)) (node (lf 9445854496202495295672) (lf 8707664918298619166728) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537361555) (lf 1116971880478834704) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 105565196386356) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 1004413778718703654) (lf 16040911015) (lf 16040911015)) (node (lf 2056415) (lf 8707664920497642422284) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3227955) (lf 8707773011286746021908) (lf 1105927)) (node (lf 417827) (lf 119852807913496) (lf 417827) (lf 417827)) (node (lf 12175328519692063694858) (lf 8855419045659984740416) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1974385) (lf 909835982755938374) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 3440993) (lf 9002902914162754109482) (lf 702640716170477700)) (node (lf 1466419) (lf 119857237147676) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1135043453861691488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117027414004498612) (lf 1099008059235991647) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 29139004465171) (lf 79170474541072) (lf 1044946171204288572) (lf 29139004465171)) (node (lf 4362543157) (lf 14630469676) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450695200) (lf 1044912086343999500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2072701) (lf 1044909887320457224) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 98959536521240) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 1080962874132299828) (lf 1581247) (lf 1581247)) (node (lf 136905372803303) (lf 118760074985514) (lf 136905372803303) (lf 136905372803303)) (node (lf 8657838145) (lf 9002902897670079692812) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 9003074038853966594068) (lf 13356032135)) (node (lf 126455515504774) (lf 864776894657429532) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040714383) (lf 8043744296414825070664) (lf 16040714383) (lf 16040714383)) (node (lf 16175177961) (lf 118760813355082) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 3342701) (lf 9002839868166017318962) (lf 11745222795)) (node (lf 1482805) (lf 9150666010240467468316) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 74771019038728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 6124985639985762959368) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966046916740) (lf 981863889644126224) (lf 8707908146763358076998) (lf 98966046916740)) (node (lf 136351858475188) (lf 138546787385388) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 105013293056020) (lf 1990887) (lf 1990887)) (node (lf 114852675792886373586534460) (lf 8707908112678497615880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117288054694580748428) (lf 837768490630152216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 1004418177570586674) (lf 7449960491) (lf 7449960491)) (node (lf 3293443) (lf 7453232284685629177876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 109960827576452) (lf 3260743) (lf 990883183661121574) (lf 109960827576452)) (node (lf 102816082649227) (lf 810733701276532764) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972429395) (lf 786516) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16846332147) (lf 1044950575089516626) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 3424633) (lf 1098997068280528946) (lf 9731956873)) (node (lf 16443187381) (lf 864791188308672556) (lf 16443187381) (lf 16443187381)) (node (lf 1810525) (lf 1062924286098661384) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 972868788104249352) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143619751945) (lf 8855274904083629555728) (lf 9003074085033454960744) (lf 18143619751945)) (node (lf 1126004372998078618) (lf 136351119769646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2007269) (lf 1044916484390510612) (lf 2007269) (lf 2007269)) (node (lf 1056879) (lf 747674507984289804) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 1116992771199516696) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 9298023806540972556346) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630956) (lf 1004413779926663224) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178773) (lf 6789203541226405904404) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 872488965) (lf 3162411) (lf 909808493555843092) (lf 872488965)) (node (lf 2214797329) (lf 13825064984) (lf 2214797329) (lf 2214797329)) (node (lf 15638143177) (lf 113262583201856) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 14967046204) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 3539287) (lf 972878685990748202) (lf 15944059559947)) (node (lf 11745419407) (lf 864776896805077020) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1117012562409111636) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 1044956066809110620) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10403094675) (lf 107214463991860) (lf 1044953873154637880) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 105559559241772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16913244316) (lf 1004411577950584844) (lf 16913244316) (lf 16913244316)) (node (lf 8389615675) (lf 7453313342881852227592) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 1134986279256850448) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 109963242962996) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266164902) (lf 1004423674323501094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2023615) (lf 972878683977482252) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3506485) (lf 8560235087493820203028) (lf 4764803079)) (node (lf 1867908) (lf 138546787287064) (lf 1867908) (lf 1867908)) (node (lf 981897982089117834) (lf 9150666030031676768320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 118760544919622) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798148) (lf 3539297) (lf 8707773023381373927466) (lf 85771571798148)) (node (lf 92487031301390908245950482) (lf 138548935098396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136903762043081) (lf 122608834625599) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147507) (lf 6272523563778688778248) (lf 8121147507) (lf 8121147507))) (node (node (lf 46732801187861) (lf 85771570872336) (lf 127557845188668) (lf 46732801187861)) (node (lf 8120639541) (lf 16912449580) (lf 8120639541) (lf 8120639541)) (node (lf 942181) (lf 1098983321835044876) (lf 942181) (lf 942181)) (node (lf 70926889558125) (lf 8707754990291166740488) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280084) (lf 109955994976280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 837769592691966006) (lf 1581121) (lf 1581121)) (node (lf 136905372803273) (lf 1062942977796333610) (lf 136905372803273) (lf 136905372803273)) (node (lf 17249018097) (lf 1062968268711362572) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1677795335) (lf 3506497) (lf 8560054953404329705510) (lf 1677795335)) (node (lf 7046897703) (lf 85767544471580) (lf 7046897703) (lf 7046897703)) (node (lf 16174932113) (lf 1080973869248675912) (lf 16174932113) (lf 16174932113)) (node (lf 17248952553) (lf 1004423676739420234) (lf 17248952553) (lf 17248952553))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 990889780730888242) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 95663149137964) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 1004411577682149384) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 666607515668217864) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 7379508356586416799760) (lf 1098997070428012626) (lf 3691192343)) (node (lf 33539064487979) (lf 9297969756748374245422) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 1004411578487455764) (lf 1876069) (lf 1876069)) (node (lf 141304224719085) (lf 6272559594774731063308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489035404) (lf 98961684070424) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459221260487163908) (lf 1080963973644025910) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15906726091) (lf 1004423675128807474) (lf 15906726091) (lf 15906726091)) (node (lf 3260681) (lf 8560036929110215540756) (lf 3260681) (lf 3260681)))) (node (node (node (lf 5033271307) (lf 3162443) (lf 8707809049979369701414) (lf 5033271307)) (node (lf 128654538793098) (lf 7084369465202851627036) (lf 128654538793098) (lf 128654538793098)) (node (lf 133605361377491) (lf 119861129461846) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 1062964968028889170) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 3187075) (lf 9003056040948131495986) (lf 9731940489)) (node (lf 31339772796967) (lf 100062001020972) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 1099000913752653832) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238745) (lf 6789167505832317108232) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330320810210796666888) (lf 109960827043856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026797) (lf 9150666020136072118318) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 1062972117538930708) (lf 7047274567) (lf 7047274567)) (node (lf 1007711) (lf 9002758782482003574796) (lf 1007711) (lf 1007711))) (node (node (lf 1826977) (lf 102261024309272) (lf 1826977) (lf 1826977)) (node (lf 7896134315035445444742) (lf 12482936890) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314358828) (lf 118760075100216) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375385) (lf 7748434233061047418900) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p33005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47660478442a3af217c45dc8bd117547562b891d3806608fa8e8c229079146961d982470c320a5c0f78304a2471c840ca8364a22b0ee43988e018c461e826fec52b07721ccc3d041df8d0a04b416841dd83ba07dc0ef49258a96482c2fe48d185c2127443fc113029121c61a1833117891f762c5804507dd1f4648087dc81f703ec8f147c986ba0efc1d34717820a02e2333d1fd1f3d03ee8e880fb1e46008c43891150aea44842e8840f0abe0f7443487d111a217d42d780fb1e46008c43891150aea44842e8840f0abe0f7443287c910fe199c03c8433088e10d4266801b002e223c2d085770e26448c2a985510a9a31242138405234a157c07d8f23004621c488a840f0aea44842e883dd10ca1f2443f8079086a133400d85772246154c2a891d48ccf03ec791840f004621c488a855f0aea44841ee88690fa2234443287c9118217442d085770e26448c2a985510a9a37fc7018dfd1c02098483591d323ae17d42d78639124a31246489209084e199c334866d240e015c8c390d5003a08e438b8257062a0b4c15091c38e521e8238bc7a30f7a30ac6448787045214e48e1890c8e271c5c3c58712a3a703ec791840f004621c488a855f0aea44841ee88690fa223442e885772246169c8eb85f4a3a315d4890857723ae448a8e5c7bb0ecd44760d58150a22f225c48787fe90e315dc891911701f63c8c207911d10ca1f2443885530a9e47c288ec55f0aa6153c1ef8497092247b4221511781f63c8c2bb91230abe103c8e591e710d21f44468808f1f3e026484f91e90aee448c2e991d8a2231d1c2fe40fb8aee448c8e8866b222e151c07d80790036157c2a985512222447424b91e507b221943e4887f23b63e7c04791e1222944462bb912323a219ac88b80fb0036154c2a8920d222a023c8e984d91f3e122c013849f0aee448c335911709b2150c2af85530a9e10f4223844d222210241ef83e9241f467c432520d81f615dc89191d10cd6445c2a380790036157c2a9855123ca472c43287c910fe478621a84cd091147662af91d8a3b715dc89191d10a8e03ec8f285752242009c8fe91daa3a7154c2a8849123c147468f380fb00f215dc891855f23ca472c43288690f921f4446091d10fc6445404c808f213e3e7c11a85d3004e0a24054854b01c215fc8e98417222147462e880fb00f2005c2bb91230abe21fc4608433088e4834888857f0812152c8e88235213e441c3a4808d0bfa0a2c7cf520d8aa6153420b8400a34b122424f85511c06445c8e2849108f6046c08a90d5234a404a8e8c0790036157c2a98551119e23443e487d110fe21a421a83d9099a12448e8520b919e23fc46052098ba2152a903c66b0cda445c09690d4a40b1d1c24d869ea40717442fc5201835605228ffc5d3051217e207dc0fb005e47ee084806ca3f303fc03640fb81f60124023800f1bfe380c01380291f3e404c07e80b5038e073410940fb8092011c007854f1bfe380c8fc909f23f63e7c14080fb0426066c07e807681f7003c07d80b8a3f715d4890804d222210242bf80370abe0f7443287c910e20fb422391fb23fb0a2c88351fb8aea44842bb91230aa6153c8ed85d1088244528edc55f0aea476c89051f98aea44842e9804d222210242bb91230abe441c143874923ef0f742fe91f590d247ce47988d0a3bb1d2434f481fa3ba207a8f2c40723c947c62208447089a44442bf91ef807e0fb28e6c02b239947b688e84d9222d1f563ea88ef0d3d47ae36d816f063947a614491e78aea44828f2d1e3002e00442078f23021201c28f1c571223d478688b84d90911477e43f91dd91fe21928e9c017002215c488f91dd081e474a8eec5752242174c2bb912323b70f7443487d111a247662fe91d78e92441a8eac66b23a1474e0388f22a3a3122488b51cf802e004403851cd81fe01ba8e5d1c92026006c00883d907ba125c013911d1f3e074c0a951c98ad600a424e83e0a38f125408a8148a38b1b6c0b784b8a387243c45951c18ea203bc48289070fd91fe646d87f8a37f21fc47f87e0a37b1bc437d87a0a377058436081850dda46e640288bd11f510962128074a36f1c9c278415b8ae208f20aac15b0026055203bc08d016901d603b800f00e946d620f85c123671bd438287a0a35f0f548d745ff861a17ee02982588a7b17fc29e85faa36317442fe51af8bd6026422051ada0560bdc80551ab8e620dd28d4c08d053209fa8d3c11f023a084a3b8c52f0c6611623b7c76f0f121dc28c2c2f3230921e64588878a34b0bbc168518da31a207a8d1c90f11b9468647f887ea33f1f2443851978242055a003c007000a0b7c8cb519d91fe207a44ac7d5112923362bf83ec8f9b1f34466519b8246054a8ccc01b02a5465e1af866d058120e63ea883890e71f34439519585ea08ea8c9c571047d46462fe918f90fe463647f88ce910f19842e247d98fb2221a41bc837104323cc410518b91721fc647287f08c1f05a40b6801c8c17183c2a7860a82d705ac0b3801ca3130314077518780ae096235dc847121e240a1e3c3af078d039e05180e68d6b1aec2a886b497df0e145f75185824219ec168518383f208040ed518183320674221517f8f221e3c0e481cf04253cf6204840f1e7945f63c8878903360dda2adc121003a156c169517b809e014c1094159806205628bcc2290789) (ReplayFast.packedGroup 6 0x203e45e880e911b22f44464855917a229a3f9c8bd0fe5201645e8804801b2154006485390aa214a3f4c8550fd120f642a883c8faf22c43eb47e791621f9a471c8e511c5226e47c889a90fb23e443e48db920e2412451c9071145212648388489053241c41448c5921e23123edc90f0fb5228648788a0912f243c44b488b921e222a423c90f108d2106487884091b3236c47748af91b622ba456c8f31159220e47988828fc723cc3f146219202188240cc8ff10311f1e47f87c6911f23fc4474787922e1e1a465c9110f0d232648a8786918f244c3c348c5921a1e1a310c8d90c41152e463854a918723142a548c19186152a40cc8c10a95205e465854a902723242a541f5902e07d2404c81903e91f6e40981f4801b1f6c00647d78fae00323e9c7d300191f3e3e7800c8f971f2c00647c78f8e003229bc21d0a4614dc45a89071012062c0df89050e3e1d44459890f108e0b841b2436987620da21b2c3b106c90d9e1d8836689af149426b44a38a4e128a252c5270949129e29384a6889714a422552cf8a4614d2298c5230a6114ce2918532a4bf08a492f529787724a5a8dbc52b236d0f461db83d0a4cb0ee4932527787ae49da966c227245547463db91d0a4831764920520b87aa482a906c3d52419485e3429216a3b30f548ec51238762448a8f4c3d523d146ae1dc91aaa32b00d48ca42a3877a0a8a22cc52f08b113b629584ec888b0f54222443f87aa10fa21ec3d508790c6e1dd831a863f0eec18f432187760c82241c3d709050dee1dc837a86eb0ee41ba437387720dca245c3d7091512161eb848488070f4c20144bd8a5a12f225dc52d097512e629684b886330eec18c431d87760c72202c3d3080910061e9840087fb0f4c1fe43ff87a60ffa220c3d50881110e1ea844289130f5c24444b58a5a12d225bc52d096d13d629584f489e314ac27844ef8a5613ba279c52b09e546061ea918081b70f4c06d52cb8aea474a935c3d724d548a62bb9228a38b14b48e251eb877647aa964c02d24e20542963c181258b22dc400c8f910014b0e8c382590b26109a908c59d2421205640a81f4a5833f6c84352bf80520f7a95ecbc70291206e47c881a913b22f444e484391f2210a95dc19b03a94ae61298255001e153412052b78d3a4ad61ef92b38ff623c2840c11325053f667ec9080a5630a6c957c09104fd4ab60ea819d0a294aae32f88f0a5531804301855c8aa7012c02b842681b7015c2ce840481af036c06b801c802b00542a9823ea4bf148c3db8534a077124424e903a97872f0c1a1925ea54f1c9c289876a978728141988bc2890f0f5c2434fdb893a3f6a7ecc491093a3f62952c3970a0e49f2951c02f24da153411f52a18b26464c0078258a53f062c0df40d1834a0344109529d8f5e149c94c84711142228c48789071166226429a81e309494a6e3d785072516087445f81bf1023218c408527d845249f294cc1950e4211c426b52978e520dd213cc27906e914e62918538a52b14b426052938b26171a948c29904ae005c13d528f8c4a188c2ae528d916e23de47c88f6a517148c10e85070a694a1e1a48333068a27a2774d2871dd206e40dd8eba9dd33ba40da8ecea513164c2e152879dbe3b140db8f34a50b20d44325161a0a2124c8b052838052051c5e3d23707bd121e342848693ef2f1c4fb50819fc6124c84052819b06124c7424a3da056124c89e4487825a121a4cbca3d00c6265a93fcabd0a0e322293ec5230f6e14d48eb83c697eb2fd45918381162549ee524806313390dde1dc8376a4f300bc025806c904f21544134bc786860cc45e349f793ee0cac50852778246122293ad26924d949ce016815324e30064036526f8a5a131213bc2d5003a09dc0d18378a4db012c12c526b8a5614b424152698b36165c3d042bf846e0afa5fac38b072e2fd2933c3d70246121a932c72906ed498e6158abd07023012700c7bb1c010f463de83d0a4c30f5c243525f93d60cac502525d8aea08fa92dc02d00e5468e2c982549057468c4155259818a0a5a1bcc3b906f1495e1dc872906f149560cd81daa4a717ac04c8280a4a318c4316855ca49f08d403e8272a49b25fc55380a3164d21b6144886ca2a3103c2059150a49726cc49c80a313914926207856507bd491e01a8150a48b1e4c3c48714a487009c91f5241846a021c139523f8ad20f82436c5690ba608d403e802704e6207c1f047fb916221b2359c5770d65197e45887fa8ca3197c32887a0a47b00cc11d523b8066090a91cc1b72392234491bc86f0ffb21543fe47358aaa155c39a52358a9e154439a51878b3a461a919c7bd0ed948c630c83b5018a0a52917c905120e237a916c6190be6190a1e2c7ab078948ae29187b30a6d48a617c9218a44f159c3a485fca44b20d43fb5223817e1ee43d0522187a614bc29684048def1bdc38387a0a43f021c138483591fe20d290ecb390be6322a90dc2f5243300d41205217825a122a181c3b30605485601183dd00d61f463e88866a3a30ebc8e8521380460f72908c0570542095a906c08f087d482e0ce8199087d4826487882aa40f148c29b81bd23e322d48f6c9071011469636191a4817f1c94391855c817702ec00880bea3d3023c22051e7876e0f428f2c56f0e02170a8f1c7270a261db2570c955054a2b828f0c6190c89476e30c8247052d)) (q (ReplayFast.packedGroup 6 0x499a2afc4a9083216442014355a6f24f9c6c4855f27de0eec1db8da906aa35149fa8029093a4fc45c0866d057e20ec41a865f11d6051c34e834727d94fc69f382e11b110d566d483b907760edc9cb803527e6362412082db0ae236349f883548abf157c11e53ef87760edc1a993eea7f719b434e53f587720eec0868113059a36229f7d3ef076e4fd46c653f986562e629fbc67924ed4fd6195833113b14fce6d483bb076e00d412085711b424fc45d783550dca36329f8c79107761e7c1db83530e1d4fbe9f38d8907760edc9f78da905b64fb29f7d3e71b120eec1db92291a8a0b649f6c3531b194fae01793e98aee09029f3c3b907760b3c16693e58aa24f8e0098240a7c30eec1de804b04a519fe341867ea7bf1c7c3a953dd819e11229edc22327b3060440088b70a714f5e0d3873309e14b563d492d4a6134c241e453d583164f4e38f8364a7a31b6419053cf843222cc45c87db0fe206b407453cd844e14e29e5c6c902ca0c129e4c3a304d64cf29e3c1610d821292485c38f12154f1645b88b911ee238c37687810c794f0e0b5801d058a0c722e5c21d0b954ee619a93b8a7830cd40af86c30609487690e8c86a77f16bc89453a791ea062c1c7871f274d4b962d792e4a77b05bc25e53bb8446061257ec15f02c22bf29dcc15f27654ede0cb81d4824f04ac0938212882316c420853b5945a14244d653b38f5e4cb6111932ca7630ee40cd8212a75f066c1bc53ada5661a5a9d5c2ef24314ea62f0827ea74f211c1b3538d83364992958c20325620de22e5c18b0e4213f41b3938d038117262e4854d0b954cfe30c80c5100e203490487f111c64cfa9d2c0c70432245648a80eda31603b29d1c22726534ca407753a180ca06129cfc21d12294e769c681bea73700b403751238572448a9ccc50504464b529cbc12105994e560b784baa727141497352d5a59e4b543a852d78f524b5a9c8c19b03b14e3e051921ea71b203c426490b83161c7c48581c0902b20540df52e78be64b9a29bc5090a6d4e2e05493898fd221ba9c3c7ab264e0f229c2c02d24b200729c1d143093a408a9c0d25900d94dfe96a92cea6fb200442d83c8a6f7153c2ac86b6a6f315dc11e5377847608f400893758a9e09fa9b9c89b116d4dc63928280a6df15bc35b536d827606f29b5c8a311694da698491d0a6cf087c03180eea6cb15c42e3533b83164cea9b1c61923b620ae4158642a6c3065c0cc801ca6770e3c99d535f833a076a9aec21306260a8a9adc19b24ad4d6629c92c5030d4d3e30c80c5116622e490487f111c648c49a780eca6af1e2c3c9876ca6ab1fa446b53538246055a369c6d30f41112630f84488cff19fc3d053518c3e0a529a7c2890c854d3601380aca69717a414153498e620de298bc39b262d18761c7861ca68f031407653458f360a8a9a1c7a9259d4d0645c88e30fe222cc90480c50c324cfe8f088d104c203ba99ec18b26771c7c1b353398bc209f242cc7ab078e1d4c46d8858a66f215426b5335911a2322999c06501dd4cc69758642a65f089c032932d8a724b140c2532b90021fba994d18b0a714c9e9748184a64b05ac18f5323819e112a990c509121d4bfe39984f4921f087405192cd25fe22e40f587f101d9187638f818b076214243d4821d0a4622cc45a884723da236c1b38365037e07043a98751121e01f42e9866d022617e4467919d106a206413882bf0d8e1874462531f8aa20b4298ec031016d4c6e4748642902b47b440a490b8ea62046408890aa63306543908366a62f1eac1e353158aea08f2989c19d09e54c362ce8402a5ff087497f52e78f4e4c3496649018e3e240430c826b11ba482442392e70529191e0d3873309e5190632387770c814c4610d930ea61b22d445c88db11c64c32987c7b5078d4c363a9877d0c854c2e1358294a6131fcc42f530784521edc1e3930590be4c0e45d8538a60300bc12052ffa59a47c40e052fd917620c297dc7f101dd4be63d9861725d6191297bc8e30c894bd60c581c0a5e70f6495986a0a5e3023c05e52ef8e4e13ca474c86111d14bb63e38864a5d74b8c29c52e9900a217a973c1eb06cd4b9630b8644a5c722ec47352e1821201d296fc5b123c14b7630f8296a40f03bc9038644a5b7225443552d98e3a135a96bd2cf0ea64b5646d88b4a5a74b348c580eea5a31fec409529d806a15c4120529982c20602943c063014603c292cc0470092084a924c56d0b8548e60f780eea45b07d4464521f81da190c903c7f511d1481601591a5816a45e600b806ca22315ac95b4e0187e612ea4fbc0c701dd245e017823a922b1ea428492ce9227213c45f4911825a1a14169490f8ea2159c3a9490d8d824a72483c21d240d241619991a48a6b1ebc29a49018f4e48b247fc567240923e62b3911081cf086407340d18a560342479c525253109e61de827891df008c92448e58e4a3802468c3b524b10f1694389f6875f0ebc1e248bd805248e2458c5d9243d229e01488d087930ebc1e44295876a0a52137c23504dd09ce11a827284eb08d413a4271846a09c2182c3b306090a5e1da829686030ecc18042c1846e0b0215ec2370579218e1d7917887870ebc1e143c1875e0f0226ac52509a9112629484489013218c404486190c62182427c863109d20ce4318832903b218c40e47f590c61fd20fac8bd03e9) (ReplayFast.packedGroup 6 0x3a840ff82071af207640dc89aca9531e5c3c794a90ed552be0a394ada5561a7aa55c7970f1e1db2a54c52d0d56131474854a78a0a28da51cc4ff147128fe27c8a3ea94b19ec35c5351819e4d42a51c41b2901288e2968a22a94300a48ca8d78a93f48dc0a152f7a5ee0f22a4ed2e30c891f3e3f187cea5ef4bdc42e4d39809600b48fd4d1f9a3e34e2a4dc7fb07b95266296852b2929525e387926ea91f1b7c93754898cf249aa68fcd1b1a3e1594a448d15291e4c52a4ac1230909524e95b94918dbe1312a47c2d705ea0bdc1768d051a86343c014849d1aeb19b408983df10ca21bc43588350ffa35d2a46c3d7242d522e2ba9300a913098c6649487805e497290cc57524315216295852f2907177c21e4d1f8a5a14bc203840f0812332468f9481809a0ffaa3fc733034e0de2a2dc56928b551f6338871f05814c3602b930ca8f7148c282868f0a6a4a3437454798f7e1c528e1c7bb2385489691282c0a8ef0d7414054758e16171aa28c07f28a151ce2c88400a8e30ba40da91c689db1c9c276546f899e31d2a36c5e10c1151ae32d8608a8d3177c22054678bd6110a052c05b014947be28b851f0e4e47bc3b45465888e4642a2bc07f0151509e28a819d0a3d500628a851f27cf067427a53bd8cc61e849cbc4cb0d9e130a8f7c7b90995464603f85d108653abe2bf840d23dd3aa62e98289249d3a0e18382589cfb1ca43b44e778ffa051a716c7930f16389e35787689c171b6c9de4e098a9e153422684011bf3005c2204df180fe17448c884329b7b006c05e4d858cf2136493b4d7591b2359616088a71aa30e3c34f4d3b803602e2697c1050175348e47b880a9a2f046c339847c9a03002c1604b8987062ba25afc7030d6d09261aa82330f321e441dd83bd0d121d243b48b5f124a09245c4487991b2234a40bc2c1107a205a428c87910a129f61238a7c97eb0e6c58a404184660204020800c9783153c2ac86b0977b0ee41dd83b7177a2f041cd8a7c96c34f9c5fa8d8d28ca36a416b82ed1a762d846a88df91be247745b3c8f10ff647225b0cd3b05da2fd46888d8d28ca36a416b835504662d846b28d011aae19ac2488d450e92352434f85d311d620648ea85811ae92d863c885ef0f321da416b83bb0f3e00a424e8d851a4619ac08a8b671a8a47543878dbd1c4e0a1c3a491dd16c223ac5ad9457065e2c0a5b3c1150cd6127401481fd040a345c0ea91dd11d623c4447865f08fa471c26681b90a3634ba5b0c3bb077a0edc5b3940116c1348e73b91d51a45361612f83549a770bb416b8d111b1a51946d483bd076e360469f8e831c16509c24991d51d5e34d46c28cfa9a6b05eca344bf59a222fd469f92cb1d6934461dc83bb28cd2fd66c694651b520ee43c8879f076e1a246888d7b1a7639f4014849d022a19ac9cb8e0905ce38b48ea870f17ea3aa2688cd8d259634d4688939785da4f9a6c6c3b907760bbc9cb4d3583fa081468b81d506461a241dc87910f3e0edc6c68d350e1e1b949314d8d877a0edc6c65469881e4a0a5fac6e517ea1a749558148a8cb15ac1dc83bb0aca5194a33c67b05e20b3aa32cd3f23aa3abaa31c5d30bf1518600b80b8a8bf155c2a885c6a83f00aca0f545d8026006c05b545b87c247d42fc5427821a509aa2cc5d30bfa0e3c92051dd892a19ac8ee545786aa08cc1dc83bb076e2bdc582824904da2062a2ac04d00dd514e2e988f8a8a3133c21a4825a7ea20943f393fca89f0eec1db8358a89b19e4930544b8dfe1702a13c11507720eec6d482d50cf63a0a3e8c7d107bd0d56a138354a893127c9305447866a0d1c57b542787760ef4a1342438aee0be41215427a84e511a306c5550c19511e1dd83bd04a65116007823ea8871554302544182361f1aa1fc5730d621564302543d805a1084037543ba3720602a1cc5730eca1ac2a1bc8d90d3950d60d5851ea86713642415081893a4202a18c00f0032055aa17c3b907760ef4129801905aa155c12a542d80fa02a2a15c3b9077a0a0e2f58099050550a644e88c8a84f153412a54258ba62062a11c5d908654c0e2aa8440908b4c0c42247cb90e61f2a498c92f065e24c2a10c5df23b1507e037941d802e02daa0dc6ab0995506622691ae87d315fc1f4541789b24762a0ac4a9282701342015411810e176421a540f80fe02b2a06c4a90985502e32b860aa81320140c0540789b2145a9f9c6790d6136a61dc83bb1b4304b434282d49b23177c3024d8d8cae0aba28ec4d90a3920ce46e86448f0f20cc3c34355a80a0d526c4c577047d361607e82ac9a8b0ee41de93f29a0f09f413d854f002208fa1aacd071b1236341aa83b903fa08141dd83b71b2236146d082f91a8a07540da8a5314aa295c197838324c61aac5324da19a0e36446c28d891b1a07f410283bb076e36846a281d5036a294c1958a569b4336a46838d851b1236343c8879f006a464c6d0870f0dca501c4e44d8585160a146c2540787760edc6d2cb23065a2c026c4c35505ee0bb417a8d911b5236246a294051a0e06d4336811306aa0b5c24e88a70fee1fe441a886b0582490c1af8d859b4a500c6c25405877a0edc08282aca8070ee41de9338a8030cbc196814725561a729ffc67b059d48ee2ba923aa7fb01f405653f586be174c927415983a605629f9c08d04f54fc6206857f27df00fc1f753ed8952))) (q (q (ReplayFast.packedGroup 6 0x19cc9d58dea924f14b429785810afe249a206c407247639342068cf91d423a5a268c4d10812357a6a3c86f0fd250b268bd11d27f92d465ab84fd16a132ee08d82c0989f0e1c6a84a438a56290a626cde310cd2b1e2d388189583103c9094a4390de21a43f491f3015a17f4517c1ab147d249e72680db1b4d128e106878f03fe1e7417791e7063a0f12021c9270946010c3cb878f0a5600d412194b2924f20fc251489d9d0a1b946fd483f806a4972371c2290f6e0f248eb925e8bab4e241ee44a38946010a215c1ff040e10aa268c52d0a5e101c20783ff009a3332251c1ff040e0274215c1d502a314ac28b4043819a2b1c0a88d631b0635cc04e81ff040e075c0218d831ae6125ca5e4043919a125c2b1802707c221ac46c8865233e32ec29685210a56133c2688d6907ae485c6a782370cda20fc37086e31032175421588c9113a249c25184a50812010c1f649278a5a14bc64a84fd15812336296852f0b0215fc6a380db1abd20fe33686970e96356a3a0c52d098511d674e86e51c0505467598ac7019a1e5c3c794c329321594013815108ea3954735848d0cd60f844328549103208dc6ea94a10ece399c3a389268a9314b429785810afe365c06d8e3888eb03342b294990a9211d413191951bf51526013848d28a2477c1f04475a932339c175c42125c105467598ac72986009c06685652932054472a8e8500fe17442ec84971d0236d41f0886510de21ac3f488d9115e0bac67381631c7a102423a8045145e366223ad49902c638f48cf8e5500fe3a142a485470f8e2334086842b0e810baea4c82eb01c2196c13082b105323662175c497004e15941f0886f0fd23a440534151819a0bac0a88ce304c646546fb4151958e0bac7358eb32986009c0668565091a0f8443588d90a8e14b40a88c7709f620fc34b43e788ea0f9c3e34a2f884253120b1c52d0a5e528a0a8c059004e159424683e110d622bc46c886f0fd22194447852b0a5e11dc23e800b021a058c0a88c97145e088c0bf84210ffe20046268897116e102429c8775094d0bae7598ac7004e03342b2848d07c2219444785d11a2e0bac75c94a11bdd1d0603f81518a5a0164016883f0d2e1a743a082d702a206ac053850f146f031c9d142eb8a8e3acca61848d004e03342b283e110ca223c267847d021a21ac46c809d03fe081c175802d146e1a7416b94c8946f14b441fc6df08421322175ceb3091a009c066856507c221944478d17099e174429582eb107e103c627483f99a6528467c42eb958e3acc2468547004e03342b283e110ca223c267847708fa058c03f8d1710d6236443787e90f1e1e742958407248e4adc34b874b0e82290c3878323146e32741758223281220fa521c52b195e290c284833d265a532e03180a6a48f03343728547099e11f40868d17013a07fc10394cb03b6491aa65c2ef05ea3722a64c1db02a1331668b811b1989530e3ce8ac70f1e1c3475980cd1d3a530c37291951c05531e296852f1b36036c72154c5805a012c0394e518a5a14bc6d580db1ca1530e74e87970f1e14ac24b8c9f194a13ec3b58ca89d672b1c75954a78a5a101c2644eb3804e397c03f8ea7019a3a2ca4c8e750ac614b42958ea119e21244207921318e631d44918eb310c952862ba93aaa92f14b429785810afe4cf66cf80db1c8d2b1e9148ac69d6711d43e38ead1c8e00fc7458ea119e13ab601b852d0a5e036c1ff8d9f082e00f46784e078f66381c29945018a5614042838c829d4314b421084c29d2306ec70c4e07a5c6190a563d489013a07fc103852b1ae6358c0eb8d69099e381c2468ac69c0f381c6b94e7b8e9a356a703c1bb1ab5345e2678d169bc71f342da4d798cf6048417982d299eb4ff49c4923e918f14ac297920c909f23dc46340cd9d22378c066884f0a5a13143818e071cf635e40bd842119e939ee914884e9cc701142c583ec9bc714b42618e90998b22543e94a398a5a14ac242926b0032155c910484f9d6628e44278cc52942381a662ce910f1e1e7419194969153088c3d792cf114b4a34376484f909e1b7c9378e90909f3acc427866b297a15ac1f0886b11b21a5c452873714463a82452c4cf0e8e398ca428eac909f52f4759856b07c221ac46c8865106a21bc0668cc50a5a14842958e7b07ae485c6f194a7008319b43fe856b05c2229c089869f0d3a085c0c6947d05820afc28184d7071e057c45288a91086213c40493c100824cf2a60c16104461ea4a5fd2c7259d52f62958c74a3770d248dd54bb8ba2224c44a888310d610d4001923ea973153c14054b7809a488251cc49d092228e46bc54b58f2e1e3c29594b38ed21452a58c7d510d518362a6860ca94f52646bc54538512514a73bce7710dd38a6295852f013217ac2224a458cf60b4a51fc7370a3128e6a4c8e7a819b033439b8a39144714ac28a40cd947e28e451187970f1e14ac28a8a25144211c473d926b0cf21da2064c0c9019a1f1a51fca3f147214ac7148a450eca3acca4c8a37092239ea714ca3f1446526451084711cf528fe5168d7914721d94759849d144128e651f8ea10a5638a4750852b14722902714c4fb294d28fe750852b1c52291451f8a4aa95314b4295948ca47714b4295852f07fa0ffc2aa8017088938a6a5487970f1e07fc103876d1c5248ec0ed4e299c5252a40aa4e299c52) (ReplayFast.packedGroup 6 0x227c728870f0a420b5c17692b70cda1522290cbb3256e247c2904bb385d23282466c2f70481227e2a28d170e062eca3a0d48f0d3915162a28d950afb042493c4545882e290a290c52d0a5619ac3368741242e15220c9c49307c1058e41a823710320b042e6947682670bdc9f54083809600ac8fc405f8b4215e42c0857f00be345ca5b82430b0215fc02f8d1702c60b5c2bc930127d6154472882e705c230e42a48d95060e0b4400c8e8280bf1684121857f0b023344728840f0046058c29d85430a56127417083df10ca21bc435888f0ffa23642a494a90e82017c08a814308fa06ac2d486970e6e140c28d949680bf16042bf8cd11ca2058c170854929521d0420780230a7612741ef8865111e150c099847d02ee15fc2c08cd11ca2058c174849d0266020c65e81730a4215f42a1840f004614ec1ef8865111e0b842a494a90e8211ec253889f101215140c9805f0f8d1526296852f1199020e20780230a760f7c432854500721f1c04080830a9238a46d74cd18afe1604a638b510afe16045d9c263187105e612c834d0989058e2bf858102f2058c2d5c49d09262ecc728416382c615fc2c094c70b563944381926f298d16ae0bc80290b5532fe01483df10ca20d408982bf27824a0a65ec52d0a5e32fc06d8cbc8b5714ec2a185ab0b524ada5d9d4890e81058e2bf858102c6531a466cdd101b6362a0b1c5810afe30e429d8cd12952058c68b81790e8204542498d348e8314b42978d9901b638f20bcc5a10485058e66894a90b0215fc61c853b0a861e3c296879d0b42058c71e8d05119a357c24981791ca21c3c37284c9080e4ada0bcccd10afe34144668581187252a42bf81631c7a124c6af8115197e15f429d85430a8a14843a0840707be4a0c432886f02f205d444787fd08fa11ec0a484a7031a227c40480c905e214bc5d94d698aee0bc49804d5f8b42352e014824299a316042bf8c391a0a23346688d95041a1e7418e857924da16042bf8c3904c6345a668c5810a7615e4296852b0a5e036c1fe922102c6362c66884070032044c0bd9283092612146cc4d178a5a14bc66f80db19a134162d0889d825e2272658c78f0a5a1e7438784c499433844296852f01b6364a61cc52d0a5e37d406d8d8e97cf023413f4b518e0649ba521c52d0a5e520235fc48d28dd090e35f86b3113a1afc12192cb1afd090e2f794b50485249e0828468913b090c35f815183a6054235fc2430086341435f8d1f29691afe6a8878f0f3a48a4387926f1a59134611a85612849090e3cb878f09a21db435f84d1113a00d41218a431d72249c7534a4394861d1c3a58e3094873a94461c7491c45227635f803509a2010c066878f0f3a090c8ca870f113a34cc7528ea71c0a1b945ad88c323a6153c8d48dbb050e388a461ce05041a1e7418f8d9f17ce0bfc6ef812105de4c7c9d5489d8f1e1e7401a8243232a1c3c06688c3148652645a88c39113a32dc27c8ca89873133c0668c39118e39aa61cc6e5091e32a25a8cdfb118e133c6fb4a4383fe46543c791e7006a090c2958cb11872526444e83451c1a123c65048c383fe081c2958d431a2a076c3728cb7196213f456d473d82420bbc169855104811afe6b984d11afe1afc6c187470f2e1e3c3b380431a0a00cc6b98d7f008634140ff820703b2356c39e82871a961d1608280768e7b14ac5a88a648d7f010c68286b380663622268c043107e4b2c6824449823619cc40b43b1806a08fa021c043290a0ec2206c285037602b21d8c043019a10341d884491c52352c2b0802709a21acc1ee4449819a10341d880431c52352c6b985d30512158401384d11cf647da1d8c0cd081a010c1d894991c52112439e8db50d7e39c239ece290cd648a474e86bf1b8d1126714873d1b72523c224473da932158411a85d30d7e39c49148e9d0922490c43288190b0215fca6346bf804e158435983dd1d42101c204840f2476337a359c5d3051201f40138a428893158435994991b6a1244921886b11b21a5c3a48dae876303342b08e29076211246dd94991b6a1234921886b11b21afc33585a28d7f38a4359d2291b8d168e3a3869688930334a4c84490d7e174c1448561004e168c35986650e7a3a14246867310da37bc1ae812105de0b4a39ec57705f252ac35c46bf819a16042bf92291ca11ace01385d3051208d44618819124a1f8c43293fd0a16490a2d1c235006a0334295852f292e3a9c2bb82f929561ae43328559118611143f1801b1a2d11262e982350ac2358ca4b8e75092219ac96892428763033436f8d5f08921b7c7148429294e0ec46e386e5232a36b2224c2f929561ad21d8c027051235a435985d3051201f401385610a4214ac29791f70b460f743a2873d0d7e21944378869233a1fa48f98ea904e24ff4a1685f90762140c28480c50c72325c99a84488d671b7c75394a705f21aca6b4c289004e526436f8d631cea529c33585a29abf38a46af8db91d16358e24b945323ea490a6afce29019a36e474e8289004e0be43598407081248ec72146b38ba61b7c2b091f70b461cdc33286b29aa315dc90d45a38ba608d42b083dd10ca21a440c91f30b4617e2493c74d1c6910360668d7f081a158c6af440d819a010c6bf94991d0238a46e0840d124e14ac297843d0b9a153c0138d5110ca0f7c2488d5fa4523ae26a8c2351032)) (q (ReplayFast.packedGroup 6 0x4c4a3e7c7cf015950eea1d86e8a8a31fcc42654258f5e14e206fc01b0032037aa0ed2c70a652ede16191ea959305bc190416582ca129253ccbb7159229e25dbc13902762eda564c13d1591297ea0e8a5f14a1507609c813b15dd502603193b8a7f31e343cd83510e1d4fd61a7870e970b47c45c253e18f5214149674d15845634529ecc5090736218a9eac16909114f068168409208d4e660af932ca72b057c6c152f5843a0e2c97a48458f5e21129c4d2e91a1d4d6636084a6908b088c42253358f6614e2990c15f030145463d9853083c7078c3ff4845908a4f0279ed1511e794c7e1ce8aa0a62f1b0c19a86eca2af1d343a4912687e3162c1f8419f834e067c244515382de0c7a713cf570816455a0f1c841060907867a7840b22a5071638585c88387070c0f081c4830f1e543c68e268307061c0f18182a62307a40df45378f5214da95bc349141d4a1e4888320914b1ebc45252758be630b2936c5f318950dee0d3837a9eb3015c12b4f3d9e7a3d327a0cf4108123d6292fc0550962100a923c2230d86057c3d78539116e48ee400884311ee360c0c082e10dd1349e6939054a4431b0c0af922ca42f1ebc8fbc2230a714776007941ca35308a48d451db865e26e28ebc13927b1470e09e818090c7497c8eb8862a3531edc9828862a23b2bbc5a5869116913ae61308fe0914b229429c4a5f827a297a057c6c30dd902ae057800301553ace96891c8883b10740269472909f213c3764b159d660e541be8b149d672c141c48b249d23023405c4cc580fe3312741cb3f16120e0c58c4e818d2a1a4c5ad4e7b84560752735c44f23d1399e0b0932c9cab01342004e518cda044c1604e4d822621fa71ec01704fd38e62a8854d060e3a0c00c82d4998b08dc662482585162092708c22326b1381610c92869bef15a48fb440d80fa10322d1c5670b45064e01481929beb0ba48ee4deb8f4a51ea6f1c7a9273124061c689008a6f0e2429b4dd5a7c249d26e8c56907b1357e2c68d5e8f9b15943e64dc18772470a6dcc02528e136d601383e09b5b15a48d84da7850e4fd26d1c3a3264114d629185349b3f0ed48ed4271851209c26cdc397262136661c793d49b2f086c98b42798e6209e2458c2351161218e3db88629b2b00bc8c941438286368a560c565158109c603e85d304e1364e26c8442814b01fc05287c69b1f00b40ab4d8b8db64e526c3c58d0b1e1e826c1c6c3060535fe00d80130206074405b4d6980d20cc49dd4d5f8bb615b42ae4d4b8b2a100269ac0510425349e24b849d2099345e33f82d29a2b14bc06a82129a1f08840c04d05915a224a505cd051a1e2e6409c8a0a9a1f04fc09d89d89a0b26a4537813d15393346315855c997b17cc3d386428897031c30b844a9943025c2708442993f02341404c9b8f721c3261cc22d23cd2ece10e81be970b08740e048cd9cd638a46e3487f8cda0afa3e6c409257d1d060da8e228b6b13ec51641798b42090c2da887f02f215943a0852108121f346ed811325060b5c9f547cd9ad221fa2dac87f02f21d0429084090aca00a41ef88670f9a233402f85b5069204cc70148cd8c6e21fc297810908d121fe43f874119da05ec5af8e0290ff1d0429083e30b42109c0bc8409142d1d063598741119a098c29084090aca16841218179005204541ef886510de20d43fe8b8517664fac6b482d71b9e21fc6874bb399b63324171887e970b045433982d925060cc415f48cd96a21d043598521081215942d08d15008600940bc811507be21bc3fe85771be606d40a482d7047921fe0da81488e831acca448d270e822d7c6fd47418b42010c0128521081215940bc83df10de1ff41318ce727d635a416b8e191bae06d443f44738aee23320a1c5a1048614840bc8bb30aca10243a08dab028619945c2928305ae11cc36f85770d6d11ce5d9856502f214842048b852506050c3a08dab187236646cd852d0a56328464d8473193d3286106879d0e06363c18f832513e12e1661c8d99028619cc6c587411b5605e46cd820d0f3a334493787031b1e0c7c19882f11709050e3a08dab02f2148420485a11a9615941ef886f0ffa21944478c391b322ecc6cd820d0f1e07fc3ce852b08fa050c0a481ab197a49bc6cf87030a32363c18f86ab23ce4fe45c2414382f2148420485a11a9615941ef8865111e2ecc61c8d9908fa21bc3fe852b19a2050c0d58cbd194214646cf4cd18e8236ac6cd926f0e060cf46c74ca18e6e05e429084090b42352c2b283df10ca223c5d98c391b3211f43a08dab10d247cc65e8d9f19421d946cb8d931b4e0e748d84cbd82f213f463b474182f2148420485a11a9615941ef886b11b230e46cc8d9b0cd61d041748d929943017c71494851b0e13446d34c399872101c296852b07ae485c6c581791b3616842b28d4b291249ac6d5866505c2524a61cc1791b3614842d085651a961024296852b07ae485c6c584c1291249ac36f8dab0cca0b8495b4bb38a5a14ac08a81131b3252346c541798b422ecc097852d0a5630e424e92811b563a74242926b002600642ab855102f2090261cc49d19623a725d9c493291215dc5af85491bf6098c6734b5f8aee247e17b823c913f15dc17b8b5e8b5715dc2a4c02f047d15163b485188a4315942d082430b56531c2a28d17081e168412180210f1e14b43ce84c50dbe) (q (ReplayFast.packedGroup 6 0x4d660b09358aac74bac8f053a1843e4e822dec5b90b790fde39387230f2612fc64d86a927aa0fdc05f55618f7a0d44a80555f806a08eaaaec7b32799556e21d84588b7b16f405f55598f721d9a373c7ad279a22dc45c88f711c61b9c3c08644aaaf0d1c8e855558d9e12eaa56c56b114e19b4a56555387fa53942ccc5990f4154166c385c0a2ab45547a84d27a2ca12746935443a4a60a8a9a2d3450641014602883fea6371eb4a8247878c3e4f7498d8296876b14a41da861f0f0e0a5a5f7d13b081e3cc25ccc67909052e462ab85c0961b2e645c88aef06fa2c325c8c39106fe2e425cccb1d17de2e620a5c61702952e262a6944295cf2b9c5c48af2aa0f1eb4a83528782de362c8e28f59250d55463d8930584524c12aa7c5bb0b6e02fa98dc88d10610f0e0bc80cc82971ed498d83c2828b052c0028144aa9b15b42aa85dd0dee170aa25c58d2895552ea138e7b0a3d55263d987a91881551e2d886409beb159c6fa490d89f22432a8dc1d32a350b1e36a82c6a72b0cd49ca53238c3e4c8a989c7272625454e36d91529eb316747ac4e6b8bc639aa124c5670491029600f80a4902f08dc40b5459850e51629b1c3b526c54d761de935caa8b0d0c58c549da93a4cd26a5c4531a95545e3249516aa83550caa08c2aaa870d141a48a069a8f351c1ee5541868628aa56fcafb048e2b7aa86cb192a1a296a974c18525d20f02a9fc3e12a7b1434456c8ad10d154ee04b84e7035154e66108397156545968b2849320a94ad62b58029093a4ad435051d78ca6475aa9bc345149154d610d86428b2f165c12a54fb836a2092321c6432a05475ea9391d72a4a0054a7d55338b1a54c62b885c4aa5f17442e9909aaa5b2c5c3718b289de33c2c12f8ef09d7b3b4412f8ebca9f753ec1574efba1163d5c12f8efaa117098c12e908aa3af1e543c691d6a9a3087409d94d0a0d33c6c8348261221554ae2d79150a83b088ca0e4bf18aea1822530ca6117e14c3e321930ea2b3103c7614ec79d8e102476848e9881e102c8ac464391d2190aa11c087284554a65318b20aa4f15d4a535525845e0f42808d01b09224042a91c11509264a0aa90c4912221547e0119110a2371274249911a9e2b19ac3368f14aa3b547477284911ddd547624e84931e95546e018919a9b7b004c6de55198cd61a7a5c2c21d1709545e2c695158ada1712a89c7b3258d54463ca878d0ed2061c353928ea0d741ac88f82611e4553a62d985b11919523e5e48c43291e2da2a71c029093a44424bec68512f92fc65f88a9e97d353a454b8b1707162fa2542ca8529c536966d289bcaa1f1e543c6876ca93b1ecca4e54ed843a53b25f8cbf107162c7aa77c4fd18e953a6a74839707022c1aa74ca5906fe2a228edcda523b62722a62c335298926cea7789b2a9c753a4a71550d87020e5c584550b87162faa588c1270909298e5888a6306fe2a42a77c34729dd54261359350aa0f4cd42d6949caa0b16b4322503d892240f25d9c18d09fa2ecaa81c7b50791190e3da8642a2a34544a7ed2e30c814c1698291d09f6b102c7da53318f664cc29b6c21726d92986a7e8a8f06fe2982a80c6ab0e1d53fe355871096230e5c1c08b10a9fb0e5c1c08b0e83474a5c0d19264950b53a4110821b135d26ce542832d136553ee3ca878d0ed2061c353925092274e7c489933a887b178c227843ca9f3244470546bb8d764ceaa7bc3f30979303e1d08c0ea9eb08a429c54dd91b61d3a4bec12d0911259e16194dd06ed0fc602283f080df00ac037493192fa24c41a3833512cd25f64be8939065a25baa79c227114945562059154a9e307e418f4cbb8cda32eaa39c7950f3651caa77c9a9065e269aa76c18b170953ae1c38be8a6ff14249bf430182be0c02a74c229043a088c4d454e7a27e103c79954e58b2a0ff231ac54d0c69434e16e90d68ddf443c80582e121a50f4e1e986eea9c7283410b8a9e8c6b153c31a54e18116022410954df812a084aa6ec2010639536e0078017017953662078ecca9af004413f54d58e42228426b46bb8d764f7aa69c01708015346283941ca99f179413e54478682511aa66c5f3176153260198076a5374b1c0f4813b253548ee0af86c3247552f63d494bca623155c2ac8634875f04ec110839b0a160ebc42d885f1002203c98854c582be1b0ca1d54c386722eba88bd117278d295652a8a5107022b9a52ac39306fa29520d1c1a304fd52ce3d481390a1252ca408c50b102152fe20984bc889308dc22454bd844604f428294bea58b4b1496754b78bb6181aa5ac19b05860dda946d28d0dd552ce10b92cf116e22d440091ed26234c440c054ab8f2a1e343b4539d8a1636641c7818b2739529e2ed860899a318bc66854a38a0e04ec29992c502fd40b6816840b1dcd52861d08a56a88f04f4349943aa3af0bdc3b4432782be088c19391d687af00c40a943d387ae0f4c25a4da5a88e3692a4bc1cb01790b1e163831ca58f088c09d92c725150656390819509ad297e52f89b7138a04fc4d246ef8c1e12ea375c6ef0eea1baaa49c19d0911523e1238fd8a8f7141459f4b85970a14ca9eac4bb27aa12d2a3bcc910d262ec2a39c4f5040212f26b4c15f1ad151c60c591ed176520463a88811037d51be34a8baea6ff4dfc9ef4de3873629823bdc2231bd61a3c3bd8de2a8a704ec0e153138a26) (ReplayFast.packedGroup 6 0x474c694424b8ba615a41aa823310ca467440c85811d1a4754694807d04e2092c01387c696c3174c2b48355046636346d48b611ad639b4013807d2486045433588650f8e467440c824b04e157ee736866b0922082c3cf84b90a9a57ec2b88e8cabf715a41aa858109a2219456083d919d2101c20494131c7d1b4e29686d2abf319fc16a40f1853e095a075c0eb03ca03c2404c3b302be2022afbc20106ed57d62098458abe7097413086ecabe31ca491955ef97124922af6c551047957ae3e0822f23cd573e3e095ce9c7b095412985551c7957a61cf92e6abc71f0461c55e1a9fa4b32aefc289214957768a78289215d571e3e095c6ab3f196c305557d833a4c4c28981d92b3e076aa6fd19503b9024613d809129bd530e1a59152857b19b41af82bca90b0d443558712a8ef0d3c3688714a237136c2415011a23640429bec33d06922eba99ed57d28de51da95bc97d1c15476e8ed94c31455476e19d834713b93ab6110937c898f1b6c26342bf82360afa753c793097936966d28b3f07062c226d2c39906fe301a463c8c71b493a962b485650ad645da745c345256d397e5268343187d391e2aa854f0b85388e2aa854f0b8136ee6c58f5922a535ce368831c9a674d840ea4a7d86aa0ee41dd8a7c99e30b740da8a6c948700940da80ac918f0efc8ed48c38ba617f23a0cab318fa142463b426d806a464a022c741019a0114af18a4319e1011602287410486578424995eb1d4d01163a080cd0aca090c01483dd10d247cc43787e910ca35cc678826d1cbe011469980ff118e36ec04388c2918f00bc44e81ff040e076403b40458e8203342b2824300520f74432886f0fd221a48f9826d1cbe00bc02f807f008a0f0c75395df24ba3a942e88923103101163a082430052577411987c71d5a011472348c38e82090c01495dd019a017c2b282350bb21f1c40c8ead2bbe391c7538045078509b68ce8741048600a406685651c52231ca4288c31b7634cc7528ea904e209b49fe85fd071e388a73ac23500fa1f1a6b9c741019a1594121802907ba35cc6efc261078535ce7538741048635cc1748e229ae73a9caef886b11b21d0406685650a5a1a7436f84c51d15230e71488c7290a36ec69982891d491d060ad95e91cea377c72f8e29118e36ec699807d290a3a942b492430512174c3a088691ae647cc17c85fd11863a9a6efce752bd20b5c29691d51a6601fc3a08d7305f23a9c2b595df1b6a21ac46c869d0dbe3a2c20f84c08e8339d416b95dd1bbe3a9c8e4886f0ffa1d040a44ddfabba0b5c1788ddf1c4608dc0da81490fee1f1c99e8d9519e139d6af08ea705f252246b984931ce957aea448e74abd315c401391d31a65290e20384091486391aaf3c6ff0995578624e84912bc235caaf2d38b24254cf6296852f007a00fc99e55e3880e14b4297840f08160334ade8e46abc3526473a55dd822a044caee55df8cda19acaeecddf295239d2aedc115092a5766335847ca1e343c480484911ffd43c624e849321e1575e11681d8abab1b3c25a55d38eea1dcc23884a509ae57464518898ab9f0d448f34631877a18c43d055bd8b220ff20d2c1a52b795676015959cab9b388424c8d58ab970bc41bb55c98ae61812ae3c34f1871570e0d392ff090e570aae2c1a72b871ccc1bb55c1892639fa700c6cf097e3802adfc8cf28c556662b786b087ab0f542b99598ab7b068400e55bb8922125c73784d91d1156e6aa787a0ab6f00b48cd55b5841212f29cec13b27394bfe0d392feab671cac397855cab6312a46ae450d8ad614328ccc011233156be14c8f58ab5b00cc05a40038a52149400155ab892e3a22accc5df0ab95056013847923be0f729d5d3ab1ac1106e69295991a3a331c2ab8d2b08365052ad4c2ef232d10de2948525010e176421b55a78aaa1822ad2c7bf0d9e1c32ad1c4a91ca5568600c8152ab3f023c01880b8886312a4241400390ea467c44188650862000c1ee44798a52149423c55999a4a340c68e93ed1a554b6e24b8d058a4a148cacc450d89220f7c96d84778a4a149c335847680e700bc039448f8a4a149c335848f0a1a341423b450d8a4a148c3a3848f0a195676047801cab37006493055978a4a149c248866b2b2e48faaccc7470a19565e96d8476ab2b467c1f555938a5214942e8842e87d314a429383e888f301fc218418f8a4a149c08a8478810b46740428273031e1f1a15fc673057d4dce2e88434894f4cd49b984a6ab231d242b385f68f0f033c3c3558f805e012c038481d848e02bc133881d11f9563635186a919a1561e1dd86d10f4146ee10f80632375519e04c94668b77015cac345b78b7616dc2ae558b8d9e1c3a69dc0131a7545ee8bd825a81d307bc074558993b6018c4af55878b3a1002496c06900ce24b2ac2c6d70975560e03189aaab03018c4fd546f8d1e51baabfc6810cfa1e82abecc7d174e1a4463d557b8b260962abcc217043224d24bfca1500c625faabbc6770cea1e82abac2190746028c0e055738aee1ae2ab8c22507320f1a9c7c219271d4b760a6814f01ad380e06792dc9bff380c6ff8212aadf187c12388d0a60b1edc982556d8f6a4c12365c6cd0d9615729d0c3c903de216c40093a0aad71f041a88c38a5531efc95486cb0d461c3a984c225261155a636086ecaacf16fca3c5565844a018c984d30901dd))))) (q (q (q (ReplayFast.packedGroup 6 0x58ce10f80632c6555c656484c48f571eacab855358c2e54d2ae8c209054555961a1956491e75744479565780c6060ab2ac0631e3505f610f806302f957ee33085c2a5ef1e9cafd462d8c5a0a8a3b9c7b126111d5e2d792f68eab1d5c3b98754aca70d2c61c420f802a083aaefc7930f16577c1bb5651827604f4539564f8f5e02bab26c4a92619592e1bb83730bd22f9a97bc2290c2e4bdab24c299055d591e37986fd0f4159160e9808f2639590e32586592aed446624c8493223159063cd878d0e1958fe366859ea93f00a408a949f07bd3d2e00984888e63005439687310b6d3c5678a8f190ce63d2a3a9c5090ea558f627a84ef0e4e147ab1dc2ab06b14bde3da92f68c0b15b430256398816102479b56378ad60f7ab1ac7b32745444e78e84091e4d1b26205840f222505963648164ac671ecc99456318f82479ab17d58b09861c4aa80c7b92a0158b60fc91e6a653031c99450b3881e42ca759c245052d1ba6368831e8d1b1a343458eb2865f1b0c19786e8ac571e4c3b556298f5e14c2a81c2212a0505962388164ac4f111c2344bb382722ecab12c5b3066653cab11c5650f9a15fc96856218f8630e2b0fc2c305f54a7e1c7929eac3b0dcc1ba81f70f12479aa6ed4dd1169586e231846d01ab035422c421b843606340df5619840e1e82b0bc65b05695856368831aac270d34944483786be0b0441b9240ac23066c1b955bf91624674adf560fa25e102489f446b8c6e111c23555f785860c6c18c87932bed58362b49212ac1715a414485f923ea484ab04c7930f121c42a7fc7b929fd581e36894f1a9e2479a8afd03b2096124c8af5605a4520772b01c7930ed1580606280ed844e03b496752078f5a031c30b85af240d57fe1878258abfb089c70355fb8be64f7aaefc1f723cd574e11683d0a74b028c9d251bb8f5a16bc8dd55b98c2e4cc2ab1d39f0a6e1872a7cd13b091a4512a3bc1fb05451dc606e8770899f407c81284cf204150a60cb814d03b150963408482a807142c55c538b8f42139453e536b8ec61d743d046bb871e1aea9acc6ad0e254cde2269468a45f142410e92d6a31b130c38a51498bb617743d04e9982be0cd49dd49e794f226c409f89e68d0f1e243434e938f361e3438a4e8d8d461aa42ae4e878f8251da736c6cf0db60d5a72bc7bd1cf938fe824849d22dd386e2bb82f90d71376613f827b0bd20dda6dbd243004e4e2a6d4cda91b6e45b417b911e9b6f12748234da985ea447a6c6c02907b934061af8d0104e521f601484992579135623895d309aa4dac2984411a66a22dc43e8410978f16c43d995628e9f089ca12463f8e9e48bc31f4145978e05126b5cd6b00ce01a44954d6b929e018c4df4ac98db62b22694c4d912f9344689695df1f4d33c617b82f123d5330e09384d9162210742568559198533a62b8921a998732841094bbd8bce137c2214b61889a16ea53ed57f091129d60498451087d299e2ab85510b8123262c98571110d21fe33085c8904b164c4434791801e004498184008c9f19842364589911e11f2269c679083b136424443e7893a45221d6c5070dc50a0e14385fd231a4902126c18b071e0702124d4f923d5083e3dc864f2b71082e2a785590d71001e1058dd9049a35ac124809d000e3a4ca018db7077207f410283bd1c3607540da835f14fa299a105c2830416083c3c881fd040a0eec3cf83b71a220bb46ff871107890a0e1268d6b049202740fe82051c36075414181b51bb234446d48e9920760ba453a4283800e3a4c70d94031b6e0d7c1268d6b049202741dc81fd040a386c0ea8cf0849b001c74992190492001c74994031b6e386c1428d8d1bb20d7c1aa820b0772083c0fe820507760bd46ff82ff15e909260038e93259634a20c8c10d0911056624b8db4800f001c74c81591a2237620acd4051a52009c0ac8db7000e3a640c88e1b036a48a46b54191904a386a0acc159004e35146944159800e3a649148e1b077a0ee41418e571ad6044c6a2856906aa08cc694828b00fe06d405687e10fd21f1c4378037007a0f74674840700e5001e00384911cda36a46ec849d1ad6048c24b8e870d1217bc1aa820b0f32083c3c881fd040a1da470d81911a5235140ac81d31b6e0bd41af8dff05fe2ef20c8c007092239b470d87491b5237642b4828b0322395ca158db7118646346d34191800e12746b584911cda386c14580270e921e642f787910d121da46d48dd9032219b42b483550466082c10781fd040a0eec2e8807f1b5a37c412489251bee235422382f50af2162c20387e71bfe38fc72a80a905fe33a403289f883230b7c70d40078ad20ee41de80071b6e0a0c72b85d11a8a34a4013924300fe2194437886b23421ff446c84352322111c0c88d6b049a0ba470d424d911e17441aa823319860eb41258dd91b5239b4335811508f6546426983e710321a740a386c126b21cfc2c29428849720d4119866d022620643e3824d10fd06461aa823319860eb401a8d8d1bb219b440c858b0b0216242c28e3f1d1a1074674803d001a046c0c8824b0d3a1a7c3d287390e8e4cdc464424b8ae20b5c1204007800e092c736454b8ab21222003cda91bb219b42e9856906aa08cc5b08d2923aa3a342c084d10a96219441c83e1000e386a5b0cda91bb221b41af8e1a84972d846ec866d08de046cafd824b2486) (ReplayFast.packedGroup 6 0x387c67681b5081e08f417b82ed11e61f5a6a1cb5f1a862d460ff94ad16a1350e01984730f2e1e3c511c76903ae288c0224545a3aa15123ebc05f1bb635bc08983da8a8b1f5c0ad82f7295a075c02287970f1e07fc103852b03aa151468dc5710cae391c3044cd3883e1722666c1ff16a3081c0ea81d7008a1e5c3c7852b0a8923362b5840b21011f5e0ad81ff295a081c2b891d303aa1c2c17682f70fae2334479c1d7008a1e5c3c7852d0a56457c28c84850ed2004c92e48cd919a3a743368dda919b333436f805f22223a723ebc40728c20902290c5570d6d0906ad08e42828714b42958cd3291a339a02fcb5100be050ca4494a91bdd050e02f8d5b16a2050c6f7813319a65a5c3eb414385ae056c3cb820702860de402f82410486009447980cd1ab652b44668e851b8e33fc9408115046a01f429092ed11dd23ce16b891684830b5c48b8797040e050c1bc805f019a356c4668d4319fe00cc12082611b55233616b857711e5050e68d805f05ae5a5c066824326f2050a0c9c5650325050e0a1826905ae23346a18d4f122e33fa6a7c1b51ab652b4012807f1d0a4a042b288ef081e21bca4f87e92995346e02f8d5b05ae38d433d967b1ab6017c71a813319b61f5e6ef80cc80bf5a5c12182e900be346c0a1c2d72479017e295852d1ab652b46a7948d2d2e090c1748e19092a045433580cd0ac6017c16b8025028636bc11a807d1b9e206440988650fae148466d948b248638c26e7c52b0a5e174c2ec8e31290638520a1c52b0a5a356ca568d4f291a5a5c12182e91c52385403f80251c3203342b182d70326050c48b8cda82875a5c066852110ca14ac2968d5b295a353ca46969704860ba470c811505ae1f1c1198143060e0a6495c4d4f96a2373c1748d4e9ab74f8c16b8d5b1c1a37cc1748d53253a090a6e4c01b0501356e9f18b511b9219ec16b879d041a356c1e18245063e0b4400993e89ab74f8c108820d03fe081c2808dfe96a30b5c5a882dd02b6090a5a8d3e31ab60b846f98e3516a2387a6add3e31be6356c67482428e031c042b7936f0aae57ea9f1c2d702b64f8ab4bc2d702b55a560078256a7c7090c17382e327c60f0c71a53e384860b8c1738e3504860b6417182d7048a0c8c6e785770f3a083418f867b27c60b4267ac28919e95a4e2a98258a1030b848405437a392219441a81130cda39342b591c91cee21ac19a9436999b00a40118cccad230cf419b8a049baf084410681ff040e375aad0c40b19d953be2c985c4a95b33a444e487d836e21f2a30c52d0a5e56f20a2c02902890f6e0148149246e0f6a94ac69f0a8e489a937c2e1295949ae2b2802907c139de8e480291ced375e6ff8ced02f635ba642c00f2b411afe332866b0cda49ac6eb45018dfe107c94a432d865a2f420ebc1d70a0107668ed8c2b140e0d045cb41d789ee07fc10381d7190a1afc0ec41d78a0213dc0ff820702b648f444e81d680e300aca308070990b14ac27fcc7509fe320a35fc4f70f2e1e3c295852f0eda1daca4c94830d5649bc73886bf1cb513fe64584ff18ed31d663a850509f232122dac5b514492ade27d8c8b1906140c55c44fba9de2afc27d8ab698eb31f427d8c74a9df13f42848c848a0314ac28096910a0e53bab48cab709f22acab47c5590aa21822290c03d007e1482b46c00f28c1140655c850118ed58b624486790e461daa315c79b0f1a18bc31586a50e214cbe3d4932e8ea71e9c1d185f30ea5259e1a595df12ce0c743c4962cad171f04b168d72ad130d44a925179802245e2b43c02b27011a9635686a50ab95a167ac8d8aad0719b42b387490ba61a7c475919d106a340223dc115092611eab40c56b092e1d1cb3fd4b1247d069e0d3873328fe0ddcb3981df25fd245605189148ecf144c3b3567d814653b2b3dc70126dd59e6461918f282155d68f69574acef1a3c09d8eee8d7315bc35c4d3580aa34d2b3ac1a70e664f5c2438376ace702642f5827eacbf52d4161816b2cbd59c6a1084430bce1db2b37c41f098559b61a39550acd70e5c93e52d3844e4b4a23ec11508f959a63938768accf1e6c3c6870e84830bb471c8240a713157447285c09d1b04f419c816127120f02479d3e3148916662ca859882cb23cc0b24015802a3a32acec0152b3956ce00a95b2834b00540d24d33802a34ca9b0c01526c116f600a85bc87ef00541fb554f802a553a954c01525511b2e00a86caa5bb005496e5325802a4c92ac6c0152b1916de00a85b6aa230054a884cd1802a33426afc0151abd4f0e00a93c2a4a300549285385802a4e12947c015251d09de00a8276a447005491140bf802a02fa0b5c01502d5183e00a860e803b005400e455d802a1572b32c68109b6122ab31c7470a79598620c85c4a42b15a490a5625822619b440b52e984424ba22dfc5bf0d9e12fca3c5619840a58629bfc21d26fd4bde1c692f68eaf0d143ab55498d86589215ec2df05792f1e1118bc6a89715bca2554f58f6e53d288dc681223505662b58158a9471edcaa440d7802a035a020c525008148861d99220a6ff1ea49bf523b842e528a194c329247526ce1df89b2a5371ebc94d54b3874252ca923c341248d597e3c98320a46315a42fa482b8c321ecc4159230a7fb009c9fe565d844e1ecc9a0955ca6bf08b49af565b8f5214e2b2cc5af0c894ca611380632651)) (q (ReplayFast.packedGroup 6 0x45aa936c6d1069a5402934c7b90a7538a611d823d001e38a292cc21304b1488e18780cc996312646585161996212748b051bd8e5a1572369c6d30dae15728dcc559050146d624e8fc0a367132cac584c2a34f00cc748517b802a599a8acd053081e3bb28a4c493093a3eea893c6bf222f049c9304f679ee212447b34ca9893212748934ca5892e4052565cca5195214245654ee195b6141456946d98db23bac205902e8db3103c2048ee08dab1b6436a855ca22b0a042ac82d4a223179c06650b38a9e327a840c5e10ab941fe00d8170a0a31be438480cc97cf2f9c2a791d2998b103c83c9145226e4384a7c803d1989373e6e78faea087475ca5b503d95420e2c5f94f3fa20e44fc37291429e1711349054e279c4e103c2048f3e9e073c2c8598f029e1710242058f0a9e5b1efc3528ea18d961c3a6ead6391ba93a76a6c8fbc9d2f45647d14e85a0fe12448464e718b3e02fa6fdcef520c63f546fd907c9cb737cc3c995009c9b0234b25827a9c87022c05a4e359eca3ecc7c78e4d093a4a14b1b4e3182f63ce2714c54d04b1387e2cd95fe9ab7356c7d74daf9b5e181a673cf3919ce452a70cc24506aa128c18a89d70ab9385604594969c1b12b427dd63d0a2d133e81284cf09f6320a6ffcf352a3a1d026fdc023199137ce3558def8f721da26efc25926c205ac02f4ddb8f261e243874dd783a2072c02f4acd8a5637f428a4a9d953a0e641cb8acc986b127c2624a9d986a0e8c54e4dd5a262103c7964dcf881e3b126e3c4a92275370626593829b5f1b2c1034dab8ebe19fa6c3c67f0ab935be25883fe9ab71b947d94d538dee02e26a7c08f01710406a3c87130ae61b2a079c10101e6017a6a1c60f097934d604b805e891700642454d2d89460b42274c4e92c31347e1b882808507174c14144f3ab6613ca398c3b90e62033268bc7c10e2133fea3f897c8823088c034841092cf0b0c4b34cf981ae0a8a676c2992ce5339e131910c99c7104cb26405380a6013c02f4cdfa2a6121a66dc56b257d33568718ccd85c23932664c49d114e48dcb1b4cc38036055a660c1c700bd32c6658848d092e410a658d03d20a132ae3d7931723723a625c8c6d127e92d4611692ba96232c9c9368c4694fb1b3c25f87149473105c21084ba8ceb1ac451c86750cee14b251ccb910d6101060208d34944701049c049f180825a1a2ccc0410b31278e020938893c30104b21420f8082083a4efc0412c8d275e0209148921b01049c548f3808229f2472c04126d5227602091b28123010404847d7808257e23d0c041198518c602086308f3b010458847978082345a3c7c0412a091bde02094e08d7f0104abf467f808255da328c0412aa51516020917a8a830104aa6453b8082561a297c0411b0d14b602086508a5701046e0450180824ef2251c0410cfd11f602093b0824f0104093447580824e12222c04126b910b60209258878701044724213808249a2108c0411ba9083602086f6840f010491141ff808246f20ebc0412229054602091b4828701048d340cd80821e8202fc041042501160208d350801010e0058005015101062228041080e14bc29681432902390c204847c8083050c108820d03fe081c2168445082e108c72180cd008239c40218045078604cc12f8dfe808b017c74e404383ae01146b7804302a234b202fc4910aca1f34437886b0ffa23642514041885a050c2228423019a105c7218cc100b2017c296852b08de5224a4c94a91d3a35bc6ed8029093a1f3423a866d10ca21bc43594e3106a1ff446c86e50082393445393b902be085c65591170309128e24e802900be075c022852b238e28bca8c447d9b2a033223ad48929523a740bc8dda88e3091c3c344459d42050a216c52f08ca04240a1442b8aae15442e242ff818e4b4a121c673058109062a885c282f315ac84041438482050c94e889c828714b417f966f028609040bc805f0f2e1e3c29682070f3a14ac3888baf1bae277c4f189e513c2090c4868e7113ae52a41bb42ff848205e40a1805f0f1e1e74066870f196211d45d7424182f2050c29682ff048213146eb852d098a3a746b7852b05f6523473884951441090617f82410286128a17fc1790f3a050c3c7870f0e2214b4b37424182f2050c02f852d0a56335470682410986131420386df00460bfc6a994e30cca19ac2418dfa85ff017ca4c82ef1bf61afca9042418286084410681ff040e37fa0bcc2410286084410681ff040e37fc0bc8501019909060bc80cd0a020904a4481431ce2090c9148dd68487017c296852b13be278c23889e0848305e40669489028608343ce82f905e2140418e8ddb19da35bc7388dd700420904203849304860bfc4f84241828605e406685011bae52247388d6f28c209042498a168487017c295852f1ade375ca638115250600fc0a385410a7e14ec2b487f71d2e467c44787c729060fb423e842d1cb505e60a1817904c2097c66a414388561e5c3c78143006611cc511414388561f5c2a28243019a52b44798cf91992050c2228ce2828700a402f85d102860454249819310de1ff40a481b519b5050e6738143291252a451c823719fe1afc66f849d2c451116666852b0a5e11cc44f80110ab21112479c545019a377c5a8842ba95a4b2c0eb842b00891f5e2a280cd1a864b2c0ff94ad040e075468f85750486) (q (ReplayFast.packedGroup 6 0x29b2821c041208533260148cc8865f1ec419743f78b7a0fda67ac49d24dd1cf60138cf48e5b00d439e42cb8e5a0b2a9c0c7ad270152661a7968a8d071a0ca4c4213848a084a26ac4f909a95a863d3863eabcb008caf2481d866620729e2c7ad2789582e2e9960a810b08d404252e58f5a4b92adfc5692b7d4a1e36d92868a83176c2a05537aa6e2ce2b42c35922f200bc93c8d6f064121c64389684ad3f5a7c506833d17355a7e19b834313c95a761a189daad3730b42848a9882d705ac18e56998f8e21941ef54b398ee288455994b318f9156e01a855aad2b155400b8256946b0d141a18a3485530aa41a18349187517de8fa85f6865b0cb451356878252017a165c2cb06e95a16503832b13d959ee33d9572a4c71efc38751a99912498c8d48c2a875f322c55c83af18ed59be3b7964dacd2145ab25c4e30a35591e1118a06ac8759a40d4563baa9e520a1dac0cf076941967f082e120c9537609388f2a9431d042828507157d041e3d494dd259d03de08380f700bd1b4e36980cc969f4c4c5a74a5195e629445744ae7962a2b9a532ca6529422c929bfc38f26fd378e52c8b2f16524f6458b4b1f9bc62c7aad4c0352b51428e12a90a304a558e65949305162d10fe04b843e876b1c7c1da560589b61452affc47d05012b8e57f824715c54e1e0af9386abf30d0c19589b8ab430c8c98255878f5e1a4c946928aaaa70e3c5824bf587022fd2528c39b14a10aae3949482808301041559553163155fe39380ccaaef0d0c9825553808227041a193051671554698289c695fb2bf40c054e1a9c2396a6f1cde316ad55360a6814f003954de9828b1894cb0e541c98a64aa43548479b825d20f15486131825f1de9541659c930716312c8ea828b2306862722a82c345069226f2a70d2a90d9a5402a6cc6230c4a1a94b3354d7848a0954109c3550425534e5648f591c1551ee26f85149d1b5a145644a7b84423a32502d47b16651c5638a8a05068a286a537d48114de0e6453d54cb871629baa54c37f072e2a2aa4fc48722bd52661b7812905a929b61bf839714d91ac62b986b0a20f441c7cf8285213d525e2448e0aa913033c1da53758a122aa290ac14302a54636610930718ed41ce1238e02a0b719fc35840418cb60102328c65116d13e0e36b859e9ee70ee402f4f49802a1da274bc78b06430c7c19082ed06b53a16007801726ea08fa713c54d0aaa535c11f4dff84c2416a6e7c289215535be0b583589a4f00fc90a4acd847a08ec2a69694952b3e0c1438f9a923f15342ab86b08f3f3d6c2488f488e2b0d241a18c1a8ca3091c5e444cf8bd209f2230d48b152a2a1c1c68aa488bf00fc01e907288033c041448ec486e32eac3718b96855354dc5064041820a0aa43308dcf00821b443df846108be042415586530a760dc411e823b0a9a15dc007870f08020c8ca6593e886e30d346ed8cf106e10aa633080411b9e1efc23082a901f2194c08593771bfe0dc6368834d2319010608282ab08c201045e193e8808319840848dcf0f7e118422f82a901f20aac329810b06e20104a6594d30d9e133c11e83530aee1c3a267c6610212117c2308dcf0f7e0aa407c82ab0ca6042c1b880412996534c25484b10d9e1e442dd86510646465417682f729c251fc295847d159a133ca828a9d1d0a54741308d268ca31c3ca8092292a965814a6c95050ca2426474b465190e2422c77489ac80830104a5443718212373c3df846108be1944a6594d306e21b3c2bb891f0e29194615481091b9e1efc230845f26ee194417b94e706e2389c1458ec68ca31c5436794d31e790dc63df870d0f3e3dca020d489077201041b8865113be4144ac54041808235bc02f4f738f7e1c34ad2949e9b9f118422f81050552042433082ab0ca6198ca4c8dcf047a08ec9bb854d001e1004a658f729b9f042c07c8109020a373c7b94e098db605bc7044f7da41639ea7b9d54127d1373e6e7816f0db637fca6585bb1c130c7c1768ac89bff525c6834dcfa9a652a23c8ce090f2208fa662cfc91da609847be4bef85160a1c7c48ebf04c23dca267cbef1b9e133c6ff80251989541614582871f12103c75f54f99e72103c8a554e1a9b236943b784f727ea54747ec82611f1245dc24e91589f130a2c1438f88a9b3373c83d82891e02103c85554d387fa0ffc851c54d288941ee83d8f3904c2452a84cd09905160a148515099a21a0a2484c54cb9d8e3c0c1448e26a98f145cb34851ea95b427c89082891f3d52a67638e2705163752a4cc2ab0cc204240828461078a58ec9f494991d2e3ca41458f1aa93f1e4c3285499a7d201a45158a272aa2281aa4bc3bb02de1b6c02f837101995236622927d182d2a561bf8399152936966d28beb071a30b2a45c39707460e2c5fb548984fa09ec2aa94d2a9071eec3b4548187220e741cf8aa4a8c31b3c0b853f598ee1b8c61053e9982e4c1462253e38daa0c8273bc49d1ced4ef625980cca7630254140538b8ada4b4a9c4c56d0c114e163d686eca7031ebc3d28cb4a6d73c5c20590e8a6bb457c51051bd8f361e3438841d7877203340eb91bca5db1b2c38652d393ae181a1bdc73306f541fe00b907ea57f47ac9864a3b8d7e49824f3ca7913ce28ea5c8c7c117214a7602982528a8b084c2a252858daa03327dac34d0d4a1c3a763cec7081e3ed2940cf4f081e) (ReplayFast.packedGroup 6 0x9f412d8f7b1c12441c1318f079f7a44fc14290c49def51b4a5382a29d3b3dec5e5425b820a27ac12d82b50c16389eae98d2e84b727a47bd825b179609f498e94ad04c63a748544bcb979641aa12dc9eb1ef627a48e980fb0a9a2f2c12d90a91c4e098c78382871e65389e8628287227d2f2e7138bcb1ded3dee4f589d913d647542b88f7b25123de67bc908305163d3c12e9084a1073ccc12e90749ef33b3412e8f789ef73e7c8fe912093df18cc92549eb93d619844f49359248a53643df800713de5114b6649ef93d61984a3c86d10d9e1b344f493590e263dec11f800f2dd2100c79e865b20d63e1c5e182a713dd3dee33089eb0d661c4a4f5c9e91ef627ac13e865b1f0d3a767de8289218927ae32d89ea9c4f097c12e8f4c9797098c12e908293d73dec33089e91c4e3e1c83589eb1d3a4a0414594e693d7010438a87c3054e30e468389671c7a27ac19883491795389e7bd8f870cc2116c331804113d241acaa082a71872389c68389ef12ce395c8f38215125d3dee8e980fb1ef65502854d16b04c63d3a7dfc04101753e1e7c38fbf218e0a148a04fbf85160a248544f879f0e3efc1438faaa63b3d3c76682891e0d492e06e82a29ef701043e18c3901753af600796e893d727ac9254e859c4e27ba71ece8513f33af4131825d1ef524be497834913e70cc45ea492f925e28aa4f7cd070cc6194c2bb82f12bbe075a4d3c0330082194c33191a7017602e461c8089134d09f614c8e3d055a259c13e969504f527ae19989ea934f0a8c156492f866627cc49789ef13f24c744d355df9a0e577c15656eb80c6263ab74c42708b61012b73c5f3074641eab72c3d103ee495a71ec2991c791b7606685990db951de72387c12bd6479ca3b82b0adaf008c035531d818e2452969c02300523b72948c28b20d11bc62b786f10df61aac96950a18b9257e4a7f8604a1334a84934860aa0b328a42f98a2c8bcb17942f481fe9f4b5b5cb724f75a1423bfc13090589d0b3e8c76182611ee9096e94896490532259c742825a952b426454a8fa4823f0f5c8cc811f023a03cc98e5275a4ea30a2b71c12505a9391e15a8e4705595b4ea3f93af0a2d481e031821f240d391e07c82a281b70ad422e80da97030ccc4f946a1820a0ad234dc7130d56182a29fc6a10a7e1a6a4f4c9e92da62e0419f89dc97035b8c51589e9adc64df4b6949d99c8e4e224eac9e91702276419589d497030d0c1988b80adcb461c2fd9554adc74de40ad871293b74df450d833f13b55b868e29187096a12dc2cd85faadbf1b3ca3c56dd876e0ef415655858be619026ddcdbb04a63d6412a816d2b095b4e07d823cad0b16c4793565f8c324cc2ad2d37d13920cfc4db52ad8f824ab2a94cf250e8e3ca2572c5910b890cde19b87c10a762b9419e832513714abe06992ae95cb26dc1988ae4a55b1efc15a5279824a0b4a716d5eb2bc602ea19bc3372da538267668f33050a3c1a6b7d2ad03b90abe08482ae8f3b42ac7d7828922950abe3ce835905d60ab41de891705da15242a79195026600bca43832322f249c493c96851ade035c7048e2d268a0a04ae2965f04620aba3cec2eb122e0bb48ca813306460d343ce4df381fa00aa3ced487122e00bc8c996b31be64a8c2a4854f02125accb2082ad077a45e493882b501ae569415182812b8a0ddc0fb819b055f54a43ce915e855b0ab402082ae9837312c60b839b154d306660d85af18315b6e62286e3182d0ebe1d78a26adb300b40e781c914455b5e25f8d8a9b5f15b42dc8dae827f04fc09e89aca86f0804a1b56d5834a13d2015c02b2d0f45e405c55298e824fd295ed2b709892c061a48331160140f601492bc824b0494b434a6394c640f4a945161ad4a182a846c0412d76182a0abc14302ad4196832908c996332c48b047358e6a14ba595cb2d0b5e2caab54c161247555feabf96a889d313a4a6e56d395d20d0c4db4bc797562eb44ee8bc716b95aa64ee8343172d3dce09481251ee60b3aa74d4e92d515b462f18442866f0cf419b89bc93d30cf419b832513d15b3e3dc870eaaff0cf419b8a06a2231ef4abf45e38bc644428f2d1e50f7a1d6429741838272060a2f3c5e30bce4142b4ec4d909094b160c1822325895a46b48969d17295b3629d9258ad972c9c59c8b3b13822f1c56e56c987460e5c5ce56c78d52081ab62c33d14415b0e1dd86d113ad4f7654d93dd14d15b06afc8604ad7f16cc2d88c3e90b31df442c56bd8f723a82a7fc6cb29fd4c0eafc93889cab11349818e54a50b0eec94252ed8f724bb2b5dd1d711c95ae6930915e8a8315049c4554586920cc45ed526f893a49ba745d5451381397e7458e5ead6f29241988be0abf315542a785c495ef57e457b83311379411e823849d22d95ad62838505155d1d3658c8b39167e1d3437156b38f261e2438656b1967a270458c966d167132aea408b3d13822ce46558af8ad5f481c4a842418aae0902b56c77108d15aae0fe81d4ad5331242d78c46a207440c204910aa7b32aec6148c8727b2323ab53cabb0b5e2af2b52c5730ebe275c30456a38e6a084ab45cc7b0b5e31e2ad3c54d2b4d49c60099270ad0716bc4c95481967616bc59e4c4d8aca31341ef543783f20752398c7bf0e6149be1709436a3870b7cb414a6d8446470a2adc2ef0ab529565368a5494cb52045324a6d8722)))) (q (q (ReplayFast.packedGroup 6 0x37e219bc6c922250c66255890c83af4044a8e825d1fb1059e18c8661066e1b44b0a87bf0e1e075c0b343378c46075c330831926f2275491e8ddb2cce0a9c19b93770681188e0eb86610632189436896150f7e1c3c0b3c6e902ce2914b3d852b8c4614aa356c45100bd18ae93090108c4b0c6433081d7262a18949bc86ac8c4b198418c81d70c4a29fc9bc862a8c4b1efc31b83b7054e08ec91e955f26ee4de40098a952cce34b44fc46238c4618948bd46ad9bb6520a0ebc66106321efc0eb96150da20bc438741d7adba075a1fac3f507f2130a0ebc65b0d5a198418c874d03ae1bdc330879e865b0cb4613479f8f3e38f253fcc2d260a322a37bc04129b21efc6ed958b0ded294e8ab912d0e964492315c62b1d261d2483446ad8cc20c6402094d90f7e1d346ed958b29c21ab437bc0bb1a76469c9d787d700660bec05c81cd0ded1d3632d874c93f33a4c8348e3d1eea15a403e91ff119e23548ce87e71b4e290c7fb49a5ab8a14523a6c1d70cc20c64a7086b31c7a1e7c74990691ef21d323cfcaf71df60a2ca9041d78cb6075c4d283190cc255ac02087bf1c5a1c3cac582a70f3e29fa4f5d5a919611e7e4fc952106820a2c58b95df2116121c3cf49a586321984a708e2d0d5b3a4c834862b1ef216fe3a48b3e83af198418c94d92ad6036c15394e10d5a277c2df89eb03ae133ca9091d3068232ac4d2833114a60e3c57a49a5934a0e3c4dd4a5994b20e3c58341d781b60c6426186f30d5a198402094d90f7e075c7c183f908c927ae18c80db0d5a1984a6c84131c5a58fc79685e9068229fa2dfc31901b61ab43308041054e16fc4f584cf1d2641a47ba91d307620bc49698bef1c7a35ac78894fb1db927ae15382f11d0a58722dfc6ad00825364ab585bf082638b4b1f8f2d0bd22a544f54bcb8bc64762551c227268529fe57c833113811bde83f86f6949346d47b44a0d9952329480d49b3936629fc4d4833515450d064fc9521050a0d024d3c02728b5024e04984428633198418c84cb179524be8fa83dc8e5b124479843419de2098c12e905e8633196c18c433b94920d0419d8a0c86830d0419c8c3a8c5744ac83882611e5510069be89dd067e28aa18ccfa5134e198418c96b11f0e3e7c54a43198ca6198c22d80410c56479c61c8413042a07dc0fc906b152a0c6492b892f080248cc738876e880313dc3968400925f27e45f7828520dd100620089ad13fa24d4b3e8a268e5b48a4b264319952a38c4497937d0632259c39689f908020a14145906fa1163c32835c9c116722cf4598895100c63ef63d78a369f4b3ef433089a708b6198c7d295409f7b19844d3845b0cc63e947bc96b09ce34d5c2bb8e709f4b46bc8f38c39042a3e944dc82a700824ddc6838e8512ce395c4974fa580823e9452d89c116722cf44a890691c7a06d43d7806303764b127d2c2a726ee341c7428e570a3e191c55b91091f420a2c8924f9f878a3dee8a984c49ef341a4749828b1c792e6e16f82e91fed29265d78b9b068e279219dc33b14913a0e6d28e829d7b1e4c2cf4929844e08744944e31935a28b449a8a27274a287a60ac38b1829100621584011c612a4e1d1838d15251006215817b08013a761cf839118593a4e794906f04c244a2704c6bf0905282651a8a088bef15a42fb83de96b316c45ac4de392a236be03189c09957272c1988b0296471d943054b179566028c4c549e9866627b237dc1d30175179609282d088573fa47b282892051096e12782ac81b718ac4f4842b0e261aac9ac92451d26001c12d82d7179608fc8e982f12452003cb6687c101b6179457b8d7319e208040fc930d03aa3cf458b89be8bcb3c8c88f8f9f21aa404c2b2840f022621f4a9640db8c5610ac5e59245000e3a4c4f49359047e003cb6687c10e26179421392c319e2036a350c6330ee20374a21462b84b626e421585e504b6520488f45e58856096c4f485e50f7e3a4c922935928f214ec36686cf0d4218ac57b46a180823c8c6b58ebd047d18ae21585e528f21b343df8e93248a14ec15382551795187630e939e8bcb010431b842b04b627a42f28b231e4603ec6b584071796474c13e8f9f213e196cb0591208bcb0104215825b054e17946b58f2317963d6479e89bf06922cb22f2c2a70856109c7ac8bca8b730984837442b8b72198421595f90b92096c4f4864f020a03e408585e50c56464c13685710022004c2e286cb29fe164c2c8963108b2391c22182811bfa4aec37d851f13824f5c58b926100d21a847914b17962e0d0c6f145b984b627a433084150bca117415a82b101ba1dc43198cab0b7255ac4f5c9c112a22ce452d8b3313d62cd2655c57104b627a494482a324a6259c4e0895100c632aa2f2c6610b42096c4e08b3b16722cc411192f88b7316e436795551f4a08242f24d1793822cf459d8b3916622c0690b92e325c927ae03196a893732cf41a489c08e2313a402f45e5adba0ac415a8d170d4a179431646a18d9e454c38887c115ed1a6e58089c9066626e2333c52f0ab9096e12d89eb13d2199c34d866704b627ac00389e90de258248de909913d227ac12d8667000e1bc48de856d28ee42842f08dae8ccf27a4333827d1f0e27a412d86a113d2199c13e91d51f0d199e3338bca8d434d648e946678cce3de44f5825b1c5a1a82333d12123aa199a12dc9e91d3a) (ReplayFast.packedGroup 6 0x3dca04ac095024a0dac88a4f03885628f624e8a3c9d8f3c0c1428ec69957395cb214c5f8542488a5acc09506d646e493c45e5824a1792595c04101c2305462f4a9785c24532544cf5b05d23bb2537d4eb152d0b2e8d582ca94cb159c2fe91f5239129465328a508fa35b5c01187d094a329bc5284a5994b232ac557838d1511296652c8b2e8bcb17949888d2c960b2cac2d98b58887f138421f4a57a28a3cd41309076870f2c141c38a56a2a34c3415189ef29c937fe6ff8f00a1e715aca584c5f9baa317a862d3d914fe431448a93052d36454493a8b18a18b452c2f995049ee7409c8a690e12276046c73b4d27a296414c174917698bf452c79b8d2722612a1e5438ae8983332249728c6a8297309c643814b18d5305660a9305183130fe30595a71ee50b2e165855c98335afc60c4c1598be305461f4c5f8b6616bc62f4f83a18a45b47c190f2a0eb44fc799826120e94b263cc8768982b16c46304adbadb24b2233ecdfd06165712296c67d0a592a4e5498c1515b54c762aa825127a20a04ae852f9aaf20b3c55c52e387160e8c6034f819f020a141458cc921293e066648f81050e3e5a75ec7691d7a1b22662cbef25c60a1466252e3a19a41841308f0ca10342047d750e7804e3aea6a9c0bb03a2354a537d6c914dd34b68738d2ca4af495c4e052df9faa0b8483152c585be0ba47e84afb95f6271292bcb3d15f2211459c43d587aa4c528f2d5a704b10f5632d83d506a20ad2840cec504c23dda6fcc5d904e90f5ea2e83d6956b091c42243d5ac2e479492b865b05620edc1ea83570ae611a4a3696a5061e27ba1eac3d523ca495c32d8ab50ae60ac41a586a72b4e5a4c8408df8a3cb196ca1f9256956b0edc8f295ee87ab196c15886dd0826569cb4783d52d591296252817f156a04ec6394c958a46149c2948c94802b00543658630875f52841d78c26a5872e5c4318baaa53b32c4a59528197562e9c2828bb0a4af196c36e41018cae0402925c06302fd4926a1f95c90dfa1bcc4eb50c7a3ba431a8e1c0410c11395620b8e549f070a1c8e14bf78f664b7a58acbf7162918be3178f82a48b19846e45111876e4442125c2e1049538361008e0c8f2311343c84fb58da23ed233ac56f0ce948ce0479670a3fb0b84b124f498f723d227b3cf67184147663098615103113ce279855124cd46f61a49656a36b455c0dd81b91ec542967d3910f050a42926adcd5b1f3545ee9b081daa2cb028c53b4a87873a29541c28a8697ef0e441c2839f17ed3eb61d18faca2af402c88481b71f352c8698f8b20823b047425e4e19a3d6131258fcb1f2a191b7641f86dc834717840d1933893b355444de46dd93b2386498a95a72d1e182c8ab8575290e02fc15a83b70f7a0d2c36e51578aea18242ef841308d21dc41584c3d987a0332311c7630eba188c4724e19a62a0bec2ba925d00260ad4a3694a72b4e182c1db87bd2dca0f443eb81fb1c320ac277bc6e525691b76213846908a60fcc36e4e199c323bda494c4130ee10b3e111892882530b44167812924ad2bee5a28afb108a2d22574ca551716532c5744a17942e2e9a61fccb3260a30fa718d3050a7238c4614512d8e9e16bca7e5125882a1162890c2032c79447e79584911e411bbe76584911da90b6e16d86ee8c7b1eb431e511380c64cb204dc1990135094e8c3877104a513cea4a819d09e51c4625684ab0e21441ea3f8442a1cf0ee416650d5834a2cd2863d45d2b3942a620590e6a1431d643af878ea13f053c30781c8a1334b742cb4ee18efa381a607d0992286412c16e90f687130e241c38c0e95972b2c77085070a1632da84cd09905d20b8486e5099a0020b7c811508b8906457a7cfc6bf1f3d42160e48c84972b2e345ca838114e113ce93394950aae13ca841c499092e46b2838d5f508d1165e10181fb03a90dbe184830b06de586402f42539eb2094c2cb804f08b132e69c087a90f6632e21bec37d151141be09287d6a0d71e2cb154f8387f23e0a356cca10d5941a6b1b856b275940fe2b68ae49fef0eec14f830d0393073c0e4805e9b432b246d091c4998700446614fa5959236847054f9fa4ee136c9de8ba8980b301455e838f19213de6a8e8fd904c232a2428c85107553dd629792489ee702fc3b54f67984e13e4612436f80be0dbc93c4f418e4e5092796c1b51f853be6b51825697531afc9334a17975213e45d54981942e018c4c04681a8fe25f41ba83730d02067a1f3c3e720493bc62d786409d0b4c1454c44ef833a13ba738d57106b138c62d793c48d0750bc3414df993de11a26d0cda112f9372620f81c49b4351fc488468384aa4a743418212951f04aca9d438995aa0e245474d1f9ee60b4267fc34b055d30be4f791870ee128d667f8da0941305bc36d87111c1524be51a8c2f069228222fcc92f0bf132ae1c583a317f932a68b2849d092240fa474c8e91e81329604a8d1e987b17a41b68dc90fad2cde12f82631df12cd6ad984f482cb2be459a8b0902ca2cda61dd1491ecd2c7ea54950b15312a7e58c86e31671245648a8b1e93f3263c0518ab8922b245461e83a3153d24561cc839715a91e7e11389148e9b5284a018c8a85cf0ab432982a285b71d3417382db1ff11d3681582d921c910e621c85168def00a40118ede8d9302fc3b44625850a50b2311c4af0db90d061fe83ff0aaa)) (q (ReplayFast.packedGroup 6 0x106487b50ed87b620842078f1887b746541ed90e4a013237c83343dba75a40241ed88211e3244047cc828b036a15a42ea807f00fa43b484b8ced02b6419c13090fe87b70bd480490e5275a3e640da910105160b5c4108f1921ee0f6c207840b21fe106487543db8ad240242ea800b00fe01f41ed887d21da425c87890fb277b1364a3344198ae2164420c9474a75b041401988211e3243948808de3050e3a4484b4821a20237b401790e510420a1c145823f232a425c7cc854f011a327c07e95ad03364e940e88a22a74b575c1574821922e44040178821274703f4b43482185ea402401790e51f3206d46ca90ff1bda08fc52d854f286e20849d18281276203dc8bc53a396a20aba410c561212e01f42ea840725c11f8e970810907a902b603e88210fc647cc75480ad071e230a9d0c5d30ba243029c4cf5122db103c8b6491192222b22333c56f0dfe199cacc50e787ba484c87348519f663e2c76a8fcb1f323edc1af88511d5d4e0601480271ee14d86b68801b11e54d5623483c30881434e16d8b9b9736434c80d534585d6059a9a1c44d084d41c6838846c85ab093c16a532f85d6001a964ca07260a289a8bfc76f039245fc964531d8f16580a984c2052d55199e3b0875b0cfe199a845d3d52115361e29085771b0d30ce8a8877094232ebc619813d142131fe293852518fd4bee67c82b0a5d74d6402f48ad915a0f82971d35527f945ee01a917aa51b144c39387bd0ed5495e2db96b296f7185c30c8b7a9b57042406d4d1f844e462252ec203033629721b7c36f1a3d19263dd856f0eb218043248dab0ccd482e084802f28a90d5612283552d8d47862d580daa2d719549c4514f8a76518282cc4db29b93e0e02080748dcf16bc3734e358f5238d49974ea7917207bc97d4e97a4d2553c5c84e718f5e39469d98e3583de4e8a1a3c21f00ca1ec41a393a12611373e3d992eb25c9350e3be95fc9a2f0104b654bc780822f1c5cf4cdf83a6047a0abc035045e0edc0ab4cd58082345a5b7d1e116dd16f62de8dee84e7174c13945d5804e17549a64cc5867a4eea114c229184e088451342298452591a60ac6cf1a852de68c580ea95f701d406d47078e0e19742e44ae98d1e4a349f04465930e028c556446388c6010423246758dfe107c33a4adf8cc2334a51accdf14692ad61708e5091bf0a6413e93768e432c6c38cc0410d71015625880548d730f54343c65b08d915163b88459040607ec1048ea70a8918be31795b289af196c236961706a21b721b5c30f04a90c8658f94e683130c8c1b5822b020a39ec95d94370332237c1a582ad0e42475c176931d2d62062413e93b10642153c35c418983ba475c27b8e7b033a06640c494370b2e08ac95d93450e32093c6ef82390d9202fc3d185ed0aba1a1c2378ab508ba135a55ac4cb1f0d1c861b581050e41237e1b581051cf60674a1b859704560d6415283cd0122428c39091d70ed253743c988df1f0e29be26594bf0989237e7bc8adf15f5228e7e4914b050a4332390ce7b284e077226bc04109ae1b8c2988beb184a5354459471994de482c22e8f8289af320c6438c1918021c8426b88a311bd0dae1768ae90e322ad4082834b16f20bf43b784f705ae0c8c58f836b080e305413e8e7120e9305621580291d4a0f7471a8865106a30541448cd5229d30568478ccd215d2f5e6e7914a96f3499494b8729040209f474b876886d70104a74948d1e6e539c034836b09912ba655a834b2d612ad638c876f06b21ef4a634a57a0f6420414487579bfe42aa38cc2ed0e320d2c152810514fe428c0208a5720f6331468395c5156e146c3ab93432d4d295e8518041243a29545748c1514ae0e8c5eb8c91156a2de252bd081051237fc68395c5156e146c52b4c158eae571468392e3218a42aa53fcaf924ae091c56e4757956e146c7e18a57051645c238cc323182a117438c875720b20104b538a7f2dce4f6282cc32320b143161449080a0b30104862475780821d5a38cc2ad00821f141ac832318be1c64b5890c514fe4f64b5385f30b5e0e8c9178c88982b01041918c1521893e0e02084c9182a44fc8b590471f052fb679d840f22991a1e3c58686870356e41c04b59968e16b45a448a594c60e04adc8a6082e31e04452405580aa05c2574cabf0be62aea048d437012250dc23e430986122d6402f4a87992217cc6464a55808241621c0c38114aa2a341bf8a9a94ab0e2c1cb8bec870f2954543838715d14d662569116a6873f140da904e964b554c59248639632218c59c448b8916101298fc8e50a2e12acb1e4ebda9563af2365c5c92bf215b4a8b96c10d962392785cbab250249f45cb49a5a71a26925cacf7927e929be0ce819723023c2c2ac949694bb4ec415146b98f161b222ccc6b90eb607fa1c9c59908050df65ca8a6f07260df23e8c03d0fa1025e04b8a5d2c314c463948deea0ef1c2437c845920a2025c83b52b780fe4dca911c4812c7947d62e98a64a3733c4c20590d8a22b4adc8f54e81a8de3a0457950898ec21d6cb0c4f53a20a1244887405780ae007258dc57528d92c2e79b828b1da11d5e59c8b3b16622cf43ab8b1894bb13ac2214381963629741c08b0a966f2cdc7a9825d211114862a68520a0ef13acb684b1d968a4c1c58e4ec79d8e37527b9c6ef1e720a247804b2b8a3e4f5a1b5cb2b0952) (q (ReplayFast.packedGroup 6 0x13a605c8d5301124d62102c20509d133062b4920298670374619430b8f360c2a078cb5f23c1013e02780f081b30364aad4a3b80822c6a0e6c1cd280a330218cc319147517e62b485f889d307dc2744ff5895650ca303c041163646ac94b86069fc70e1498c4f7189962bea753cea7276522c64588aea891712a42454eefa36a455c7d081b520293606a9282ac8a835b742a04d7faafe5504936887098931d6400a481d8b2e53747bc45cb84d60e2c2e5474d8082182c1528b692a4a311c98a968906963124a748bc90f5a20723a0c74d0e8122c64af80a314e11f8e8af8127a82e13642ac8a75091235fc09343b5876a412a312c4130f210fb601981051a9d0ed61da83ed11be3f8a1f6c2eb1dde098482a857121fd0ed61f682eb1dde189482b856921e23fd41da8fe304c241542b891d50b8a3dc42c882892062102c410902a876b0bac77790f107da426c82a8ac110ca468412283b5206240e478c43b58c4a415c2b4840b242621a48f98865233e46742e9857f1d5e4fc426888b10d8a3dc4876828904e2493c31d83b511850fb61758eef0c4a415c2b48407083e104c909905520622194434857f007e46748cf91f307de0fb41308fe311623dc446f8ff52c161344138863b0d8a5224144871b118502fe05f81508c4b43ac87287e301b6439477787e31b024154560886f0fd2008c1919315235a1ae439080e10c49360687290f11b02150406d47e3a1ca3bbc2ba931521fe415413190fb0fc6406a87fd0f1083e53bc9228fe304ba406a87dd0e51dde008c560826304c221bc8d68fe30fd2237c312c6251fe943de37d94eea073111c2269423207143c687b90f11dde09847f1865b20ae43c4777863711be3fd4207960b11623dc2878c04121e201d287bc66120a9083644e820d01b520869c08820a1e3108482550ed8ba63dc49c082890bf143ae9658f70916300cc0828d4f2072475482a92cb20ae3a9481590eb0c6e4e8c777840f0ba2475482a8023116217e4147828717ce3fd2875d02b006604146a7903923aa4154965905705620a3c875840f116143ae77790e585d6412a458d60d10ca09848ce8fe311be3fd414388b0a1af00cc38b4d918bbe13646c9843d0036122447985510ec619646c847cb807e1f2c9f845018c4e1402860d47327ce11643c995b48c5f18bc369406f80de507c02380491bad0f5e0ee8a5a80a34c344f7805122a10c6e5db930d0635071e11b944080630f5c91e82f5280a071c0e6803113e2036a018d1d5247a0bd401890c12c420ac2860c031055942fe0b382b0829b153412b4031806202e4046923d039a50140e392dd00be0bbc17a9229029a0a8c8e9854d0bf647ac18b90bd056a55ac26250bda4c613120a6c08d247a4b740a682f500620a8485850bba1c61d1c86f50b9a65e27c2858c2e7187258843c692fa85cf0b9c15a4a5394a6443c88487472219429e0dc90a189322e4e0148149246e0f825c5c5730c9242822e0c56d1712429c2e04b15899a25f2579d2ab27f52b9e64f93b103a90dfe58a8ae7173a2bcc1bf8b9295cf1cdc573838d07322e2a853c7050dea4e2a69ace1f1c8d1f562b5869e86d70c3c1b582a506b10dbe251836e824b15946c6849d2c4621ac2f887d4803b04941898d350039303612c85572dc52f865f089671819426e2b894ee86d71e4c3c5821306d50c2e3c5830b1a59424647b9316a0cf1aac2de8e5aa0bb55944d64f858d5658ea782c6ab1def1ee4b374cdf9b9e307a627c9ad06861b8c55c41c59e0a071482e8f8502b6313c17a8cdf2135313e7f58cdf21360bdc17690c1212242e477b883b156a23c433690a720ce42f420c90b10ad612742058c4f1991419e0e2826120b93bde0e2905d0ff642e477b8f8584c242f277bc4192162102c66dc49d19b5337e0e2825d20b9071685381c51f0a010466f9067232a42f47f5840f036a2d7c8608cc9212236c617683071c51337e02c80412136036c13190bd0ae2107ca7741c5804636c401992cb217e3bdc848823b1b120b5c860866d2d0242ec0e28cdf05f507160198d8921823bdc84892cb217e46547f5849d03893bde96590bf0066464c11d8d892b5242f416b82ed21823fac207909b0e923bda0e2c2dd0ad2008c020847321821d24336869f11e21fec47783df217242f420381c4a12f06d452d4f0582123c12833c57102b6584c95050098b924a4c0b34f998952498278cc4130b7537b62c8812327da12a424285510e5656f422981508097012c8e64825903e09c226bc6d12d9d0f6e26b83db02b643fa1edc3db21ae135c48b82631e3120861ee80ad10d11bee20f80da89af135c88086fb1f322094203856910423c649098869003e0f6c86b90e5051602b484b825d201120964108f1907b6435c412826321fd20962b888211e320f6c86b825d104a419a572c57115c9221e2c8888690430bac87b44258212109237dc10501761bec01984d722020f6c6f691d3056a153c61c822d21ca0bec8be81c7193e288c84b8f19050e378a37dc3db05f6135c1ed90e501761bec8d396210ede584474144d787b620fc17d43db87b6135c87f8ded104201042a048218d720f6a3f1c0e10d71135e41090e507b61f8c78c92cb1f32103c2b28721212e0a1403e90eb01c2135a875cf990fc6579478c4821a62a0f6e4108f1907b643b487f840b21d6) (ReplayFast.packedGroup 6 0x75c0f2845d054a010475282b9175a2e945ae89dd04ce2e0a15cc2a5076e08bc1e685310082079422e80f90bca04140ab810926ee0a5459d89c116622b741338af883af14c40ad40cf8a6208f42a8823b00260a94566955f26f24ddc0f2810901b6107c2038105019e270415c84bf144249840eb42b9808228a44ee8ea501c210045158d110b5e1a4c79387d120d9033e298823d0aa208ec00981e50212036c20f93791d4a0a94566955f0122117402082230572033c18083891ef62f4c5e68dcf17a90e269238c8d16ee099c6374301897e2e443158c79179e319c1338b70819f088c5d68ba516ba373c13380cf175d0ae6200833d0662033e5c88b828123079408480cf01b6107c29880f9020a0a9411783b707a257acaaf8041243a182c67382b901222ce42008a948573010418082b916a6271c3ab8b54860301045d78bb90eae279215cc39f073a2b52067c2a516e6079422e80cf18d50a560ad9379159a0c02067c10501f214c41e6815703ca117408482a5045e01041db82b9048a091c067874d052a0d3c5af85e5170e056c98a937706010a5614a93512412237460c4295848a056c5648295262a4de42d78471175d0a561348ac9262a228a067c2b9048a033c30f83230a620a940208b5315c60d3c5aa842d0f5a16bc47088e711ba23dc44692092ad24c8c14a8b4d07c609a47d242b98c3e380c90488dd16720794298874d08ba32f41c487751832145c98a82b92be2322a15cc1e518020a941db822f079a14c4020845d01f20d3c2f2862305711dd607c83b7054a041429883cd02ae08bc04890ed03ca11740848041262a056c9bc8acd047a0c0431a881d17690e2608280f90a62055c1178389033a07521c4c53103ca117460c931503ca0a94298834f034e30041db822f079a010422e80f90bca0ae45af9668857348745f18bbb07120ae4871474d8082321a298c5310082321c2988831105e079408482a500821d344b3834b01b6549420f860b243a23043abc349277d1d3629888310dbe079422e82a517a22dcc3ba8c188a6320c40f2845d054a14c4a92834b0e9a1d5c11187351b9e2f323abc2a503ca117441885312a4a0d2c3a68323143e4b9447088f713da16bcb27474d808228a43ab9217116648243a64757808228cc39a8bd88e9b01043a689d320e627d2298c831105e079422e82a5008214c411192171172238c422875718da2dd490b88b324124d441358c028eaf1ebc3ab4845a42e22e447182230f5e259c3a687578b5e373c5b7474d97a61cd690b88b70ca323dc3d788450d8657cc9dc4531906220bc1528a550a62259c3288ef111ba273c3ab89ec8ca301045144531905e295441887af054a010432893b50a6222cc45c884711c63bc44d889d3149e4f24500465183ca20bc52a80410c1620c436f80f9020a0424152822f076e19441e6874d083e09b45af857126ba07740ea85c309ba1cd23a6c1090e99194606d841f1a0e2a5445182630dca194417c8f5a906320c42088a2a918301044ff8a4b13a224045234831905e079422e8105054a010441882fd12ce0d2ca9288c1151232e41118905259e22cc45c920911c62da45bf8c992a1230425b4cb7b197a3242544ccb316fa32dc4808be091830d2caf54831906208bcae78c889063041441888c1120a549427b8a8924fe31ea544c10529bd241627b8acb26be31d2460d56b2d125282418c1e508ba0a940208411044632345bb8c6f17aa48ac06792fd1b3d20be0f2845d082233523bac8dd0eaf4824420890484cf0cc41334301860211c45648bef0ead11c6693907b04c22a22180cb6920c9099e0af80cf048e11c46cf882f1062206c421888d04ce0994182830127964c8c2d387750cde08dc9f8936310e617444604b6995922fbc6ff905e96172bb41d08b3e83cb07942314ac9850e43123a6cb5f232a0622328ced301223ce41428f0c8c472d7c3b7441186a257aa193c0412a4d079602081e50c161ef43a6968f2b4e545451d82a51a2e0414084822f076e0f4498a857508222d7c763834b208653a461f86231e0d07961528d17020a042402081e5188a28546238b690c322b24af58b5f232a0d3c1a892b9179219445e3823b047a4ddc0ad80130aa20b443d982232cbe0c9c5f78dfa9593285462282230082311ca74949c83cb0a9468b8105021208bc0208411161601a451389cf145228ac5fb86192a0e239c46e81e5159222ec90482952c5209ac27b925513f910460828109054a57ac8ca835108224ddc0ad8ec6961721fca748b0b1ead2b260208a27139e28a44d686190b620874a4e4411845e0f3407c83b708a60dbc08482a51eb20f8c1918b5f262a056c11d823d001e15342018e6d159203341ab96b3095212c402f90f1082259bcb25929ca1e30a945e34411879a0a94a478e7b033a08bc02083b7103a288463b841118f143b611792bb276e57b416950eb82be091c062806301ce1fbc3f5884324120c143c08296885b1eb4b2c410f8f7659ba01dc07d0ad2174c0d781ad003e37dc2fc92132bca1e9c43280e3233a09c430c864511ce07d4087803b1ce9072e87581cb03a210b48fc50eb81fe4692872c1130cda52ba82bc105006120de17481130cda20da82ac7610a3d412e2238462a073194c2365031884201ba815d1ef0a3e1d843ad93970199406e0e893591bad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c17586250db1099e17b82f5076a159c08c802700861d2403b81d70a7a23543fd83dd080e0b5c03981cb0236411c9e08ac11dce04248e78e5483af0bdc17a83b505ae010c08d807705da075c8008163033e3fb20ebc1d70232009c03982f705ea0ed402187490ace0b5c15282670dbe0d4434c82af11e21b64a4d42a58c4a046a133c1d705ee0bd41da82d700861d240398119004e046c03b856705d61b646fb83dd0ba621bc435885311b21a6413385af1fe1099e31b87490bde0bdc17a82d72856062492987c90569075e31b82f705ea0ed416b80430e9201cc08c81cb004e5a0408d85670ae2075c1ee886b11b21a6436f82410b86163c2c88cd303cb0ed481d904509b2422a0ebc4070b92171438592e10b2240b20e5c5670d3e4acc921411985ea0bb408c8f6105ee0ed4021807705ae072c0b18f5e83970bb408d819fa8ce571492940738a8e01dc17b82f5076a159c021874905da04643368f610bfa23543fd866b1ffe199408d802702b20f748019001080e50cc20e84a900323fec039819e8237046417b82f5076a010c3a480770ace0bb408d85470cca19b433585fd1ec23ff47ff88cf11aa01fc01391a10ff610d41ee84cd0906400425482eb1ff6067e2058eda82370bd4021807705ee0ed417682d702363ff40b18feb2066491481a82eb1dc6237c1308fd682370bd408c807705ee0ed402182ed05ae067c7b081d70235067e17a807705ee0ed402187490ba2067c08480271bee101c03a419f85ea046403b82f7076a159c02187490ba217f446a87fb05da067c76d8ac120024914802419f85ae159c3a485d10bfa234c46c86990dbe23543fd87e7046e058c4928579033e237c0e581e51dae160477541e5803e515c03390e6839715c4afd419f8e92159c13390e7033e101c9b24119a3aa04641f6803305ee0bd41da80430e9201dc2b382ed05ae07940cf82671186058c46a8d4d0ff62b040e58eda84cf3f940eb8fea83cb00cc17691d31c2a2cfc2a79265193d075e33682370e92159c2e88dad124a234c46c85a90d31058e3a485670ba6230c467919d106a058a0cfd005206a3fc41af828282c719b4680411985ee0bd402180770bde1dbc2df83b481c700cc978404385ea010c07183ed203d038e17a80e31dbe010c01981192326103c813411981c6010c17b82f5076a0bb47fc866d046e01dc2e88edf0066159c8c990270dee58342fc8ac710c9038e6f9804380864b8417a80430842408a021c2f51eca038c7f48edf003e0bdc1da82ed1ff219b403b82d72d02010c1b0807d0ace058c08c95e482c7103c0cf411981ca01f42b385d3003e484c6fb85d50bf2219439f81bf233a045e99f827081c70bd476f88df1faa09840cf404385ea3d9476f801f05ee0ed41768ff90cda35546ac80770ace0b5cb4080431582490c87390272706102c20c901c8087219443788350fd20b040058117008604649a680e301ca205203bc2f500ee058c0cfd027248a408a0b1c2f500ee355c0eb81631dbe15242a7819f04ce327a0cfc2f500ee0bdc1da81d702c63b7c2b38f65004e067c1ee8407055e079403a419f85ea01dc16b82f7076a075c1768ff9046e19b40b18edf11be3f542c0856710ca21ac40c88d90be21f54175938282c7237c1308fd480ef075c46f96dd05160bdc17a83b505da01dc336816280ef075c46f96dd05ea0a2c176807702c73d847e891d523a640142a78c9f04ce03de1308eda80ef075c46f82f705ea0ed43a4828b0ace0bb416b80f700465a040b1819100ee09847ae407791be5b741da8be70066474c046829b0a9e15441308c9f1fba57147ec8fdb033e120c80d860f01e601da0c8c69f256623ba0b1c2f705ea0ed416b80f700465a040eb88df0e92159c1768323054a47548e98fdf209a153c2a88c9f2b8a058c2c5902f032259fa15cc8f10ff648fa0c8cca9086236a20b1cc9f06ba02341da856702c632a4a0b81910ba240d2152c2f50516046e7b692451ed103de14581d705ea03dc08d8d9523aa3aea08dd6dd05ea3bac7b680fd22f2474c13394b881ef075c46f82f705ea0ed43a4828b05da0b5c08d8ebb1eba00bc2a485810a9e154407b8295821245e207bd6dd050257140b18c3b033e120c244860f01ee49c20b1c5670d3e23ac47881630ff6001491f411b83ae237cb6e82f705ea0ed43a4856705da0b5c8e9808d0a9e1544140835d2b8a099c76b8581023606442e883ed1dc506460c8881682370ed4a8e8ee50d3e046c0b188ea84cf0bd407e94c903364e940e889f083af0bd411782f7076a159c17682d723aa474c0eb854d0a9e15441338235050e174c7fc866d1be63b7c37b9681204a0a54477886510d6206446c85670b524fea14ac40f0ba608d41da8567270612448109417203e021cb06886523422064a0884330afe1334223848b2039099e17a822f04ce37cc76c426785ee0bd41da82ed1fca19b411791d30a9a47540eb82d700465a047f781051a9209847e785ff009e375c05d422f8bde10ac143828b1ebd075e81382871fe1055e7768f1719923d6a067c1e9116a47b49b640918a624c5406780910a62079422e804103ae0d3c0ab8bad174a27745808bae82af079422e80cf03ae0d3c66a810501f214c41e6815703ca117408482a5045e01041db9377047a0a5431a836e83af033c5af8531019e) (ReplayFast.packedGroup 6 0xb5c1d983b7020a0f6c3a491a706ce3bf21dbc49d0e920edc1658ec0893706ac697442ba89e06221d9c29305da0bdc1ed8043093a008416b840f0ace0f7c43491f30e924ad40c885470b5e17d21b3c28723e90a4e17682f707b601b40a5804321c64384789829306ce16a4345849d081e0084871856707be2194268908f033e237c86d90630ba208cc346436785ae127420780210ace0f7c43588d90d3a150c62686372d160d448c64293808601b41768f1300420bdc1ed814b21c6159c87082d7093a103c1ef92b510ca1b7c8cf90dd0996104c86c8c3527e1032617682f707b6052c021876f019242ec86f849b18f903260a582f70ede0bb41ed8043019243e43a4849d18f9032617682f707b6052c3b7804309361d2c63e4081999205e410b8835156a062c666866d022608dc24e802901920d9c2e98819007210ac2bd9220807300e404087c681931b0c1d9815f022608dc014884b109a212442188f703ea232c65f9317019215ec31c85cf052618822bcc18b27be242c35d89091cea00e40fa454b893e12a49f890e88a7b20d455a4087850e0d7c0438272815f472443588d910de1ff44328835093a044c3368ccd156a09d49fd8e770faa452c3d282170e8e02bc691824c84eb127413a40a786ba046202dc7fd0fd20504006805b014d14760da8fb91f963b54560886510d246748f9945909d33e2c46f82611efd139e87181b51f2d122e14583208373122c0dc81b71f5d122e796914488e321e429f43a5874a30ea230d11b22bd10f62b48820886308b40ea442b901223f498b40ed8f6603b21dbcec105163c5a1d3d49d0f0222a21d2cf03050a3e0414590d08713127424c916886d706e40da8fc686431d242b392948603065c273854b23010b2e0e5854714c909fe0da8025022619b41af9225029109d62b581130cda3592036c2eb1be60abc15e802f047e153c176806d033e04248bc827f0ee20a9c2344125ad062642036c06d02963e1a036c2af06a200bc11f855119fe4a8c17b82f525c20494157806d054e29fa036c10900da012493882b113de33e43cd8a392d7228845a08b471692481c4a94125855e0f2c1a883b7057a0494017823f0a9e016402182ed033e04248bc827f05021dc451182a70336296c0d88b3116765abc59e4125824a0bdc17a9383166504966ca802f0296010c17682f705ae0af4092810904e9049689f90dd2286450489782370cda049215ec02f009a47ea13ac40728aa583a0ebcf3b19923c4a0a5c14b0aea010c17682f705ea1ae40208a3b2086181c92e92cb290e5b74048800f1c8e387c84681dd1dd209d40eb8f3b1d8a3c4c45e8f3484eb3afc7878efd117a3c220ebca5b08c20a1439b8ec119ea3b520a5c6b9259615d48218a3b0082052c17a81dd261249748468091001e34d20a5c1d707aa1c84020860b0aea1174048925d001e1824ad382ed0596410c2f783232dba391c70f89d7040e2a144528041150a1e8c2f791a91c62052a0ebc71924ba003c17685750e420c040eb80590d724c0cad3860b294e5b740488e471c3e081c265832083af1ae4191809127d1074687996368237560c49e40438236010c390857524ba003c1a882ad069a1ae432d80f92086479415140778aea01ce2ef946a80870bdc17a83b500860bb4803866d02360d441578eed00ee414c814834d0dbe0b5c8ac82552a3e01cc82784910df21c24820915920a6158c6bd9029200e0ab40e8826703ae15342ab8631047e136c7a5426789b210f49b041d79dda40dc8738865233a075a0e8cd7b0066474c2a88d2f020a074427442558ac6099a0f2ce1501e6354a0ebceb911be09547f9828f06be021c6fc411b83ae0bdc17a804300ee046c15e83b520a6158c776902905da401c8e983ed0a9a456481b802304c23f8446f8ff306be021c2ec83dd10ca46740f2827505fa0a3c12a42bd8086075c17a8f6f00ee414c08d8eed057a09f475c42bd85ea075c08d807700864564776801f05ee0ed4829856305da401c81482d7057a0bf40f2886507b90af61da8563003e0f741ac9029200e3fcc1af83b510ca20d465d9041050a4674920903710de214c1df83a5074e06ac0dd87370a3a413a0f2c83504c20af47f088df1fe5075e2ba81d707aa410c176860700825b7439092cb023601dc02182f705ea0ed416b832308ba14c43058e4706b21cdc187908d03ba2a144528ff9204e409433685652106064476f41d7adba1c84965857505ea075c0ee836b0d71075e17a82ed00ee046c2ba92cb24ba003c00880130e42075c17b81e485974a5c5c482ca86d70104821908d06d602447234301a52e183416542a5ab0225c2133c74b092e06420f2c3b505ae1ae432d85310c0e182c5f487371ff23b7c8138dc10cda15940c841d7adba101c36c86b90cb6042c07c85311a964cdc30383591c8e16742ff830f00be182c84681dd064206a467184ec82370bac02182f5290e412208cd0b323a501de03b8d1b00ee195c2b88351069a1c8408c92a107aa410c72341198cae545c84d8e4680ef491402182f5209101ce71f951e80870bdc17a83b505ae159c03b80430e92046c0398119004e5a040e581d70a7a235446987fb11b20f7434c84070dbe099c2b885c728be163c2c884cb03c9099e17b82f5076a159c08c802700861d2403b81d70a7a23543fd83dd0236)) (q (ReplayFast.packedGroup 6 0x1ac8ea8fb0816f1064899406b85ae010c06481ad00f601ac071813b016e475468c8fa90816020205bc41903e901ae0d680e30356159c064866d008601ec010811302960bdc17a82d7049609fc0c48835199a0bf42b88021022608dc120806b016d09fe08986df0e164e0c579814680d70104010806b19a61f7c9c187f9028d092e3fb88eb028e23fc9c183e7298e1c2c32e8cd2848323347d440b7806602da035c0e100824a242e4845f080e01aa05bc0b723ba01e4abd845f0f8d07d68ea8faa835b010c24e80e30356032403d804305ae06b420381c18cda0084b4081d101021cdc28f8e20835b038c2b380c9008601ec0a582d7064606b420780ae835b19b4a7180810dbe132c70e40818ace19b401081d119b6538c39f873910ca020443341119c3a189470940e38ace0324021811305ae032e24e8b9280f7010c064811300da0bdc16b83230222038c79d8cd919ae15ac24e80cb04d201ec762836703562e4a03dc49d005219b408981cb248639dc5c9873f0e7221944358217035a20d446c8ccd156a4fec0af933b0d86212c4268849108607d4465830500f6173c12540cb80da038c08882f71e76010c01482d7019219b4b40849d0ad6335c66c8113046e0c8c78085d3239239dc5c9886510d621a410b919d106a206446c91f3199a2ad434f93fb02be0d8c1b0873f0482070473a91ff04e2032c8ec922084831b1c4058807108623142c2830481c701b417b82f50086032408880e304fe0b5c0898f0f05da09041af82870ad22e4ca8e86811611090613f82d7036a090476a42838ad20a0a120cf0f06be044c120828700660da213fc2d70cda1d24014849d05721f52071c11100860324089806d05ee0bd416b80e304821d2467a81ab06ce3ba2120cf550ad2429a071c11101c6010c064811300da0bdc17a82d7048215a413f8ed5036a2e4ca8e93bd1e8e0a2c03f8a430fc24684825919084ff01b417b8cfb0222038c176811923a6469c1b391d50a9a153c020938d255e2c446eb938924be23a2120c1110192010c16b866d0ace1d2412088eb093a1a7a120c111019201b402182d7106a223c55a835d02321d24336849d0faa072c67a88ed071647cc6d68ec928ce4ef426695db1d950446064806d0296010c17b8f5b1e7204447868241114e1fe443591c882230bdc0a5806d1eb6010c24e80c90cda3ce416b835f04fe2ad4769883b106a00cc32f88eb114e1f540d583a3106e4bc47a240e3819201b40a5804305ee101c0718f5b1e720a4c786835f156a044441d4293829601b40718f39080e010c17682f705ea055c120c1ab036a0d9c76940e385ee01b40718f3b019219b4203804305da0b5c0eb80292d0204540d58f350e6e147a071c4070192010c16b80e30cda1d2408ac029093a0742071c115080e010c064811300da0bb417b82f505ae0a4c12084070ad20b040d583671e1e36344328869233a47cca2c80e286d338541b98b0886cf00cc3a242c18ad200cc67d840702260b5c81e84991eaa3d446c68865106a0b043328367050e38547878e4d03ca0a6c0fc935886cf101c6c6886f10a60b5c58483ab2b8a1cdc28a42939daa06d4145843d1e1e15a485085d51eaa01fc9de8f46822b101c02180c9022601b417682f705ea0b5c78a951d022a0a4c76a8025036a05243fc886b24850a4e02180c902260b5c12082c1107a21bc6e84241819201b417b835d06be0464787411585ea0bdc036951d0e92159c17b806d05da3c54203804305ae1a7c47881118ff6336a071c0e31e8d0326036814b00860bb417b82d7019204540888f1307b647541db411185da0bdc1ed81150222052c0648571080e0d9c3a487070526090485485910b8a1b24020806912750d9e064806d05da437420c91b88527019c088c04305da0bdc1ed811501920b5c191811105260d9c20c90dc86cf372c6e6849d0042159c1ef8865233e168486c803f07d64fbc30d85430b0e538c0e8873f0e72213a149c04305da0bdc1ed849d004204542b383df10ca044443491f310d623648cf80c905ae1d240e8854305264fbc24591d51f210a4e16b804305da0bdc1ed81150e924ad436f80c9031315c42c884150b8d04461768043019204440c481b5048247547c94241a48a03220c4c2ed21ba0bb417b83db00861274064841f1885044624f80430042045406485a105da0bdc1ed82d70646044486e80c90e161312088c567093a40f4088814507be21bc3fe91c710a61d2495a81d10d824f1c2a386691132225c42488f5270a1bb42fb87b1050e0da41d441158192168417682f707b601b40a5804305ea0b5c19190e31e2e37946f4802121ea1064385936b21d215ac24e83df007e2194437919f0ffa06241f7849f022a004c0198f9709ce36e487782410ede43e40ee874b157d09066f3966524c214b41204189893a150c2c3858329c607443d2873b109d04568c980c985da0bdc036814b00860b5c064818921fa3c5c87a83db0ac612744778865111e21bc3fe886b11b20454877919f081e152c149810d24c21994a4894e2852740f40d594c70e12131208ac021022a57648e39519099a28ba0c4c2ed05ee0f6c149874900da052c02182f505ae0ecc6f0849d09a21b7c0c483671f2a0a2c165436787b61d248d383672125134624e8b670a7d0ece17682f707b60a4c036814b0086) (ReplayFast.packedGroup 6 0x1b7c2e38591248a0782052c49d0ad635d2030c00700862d9c16b80c90072001c2b387490cda1a7c003849d0085016e8888b1e80ab0b5c021807b000e0324336803900c21d2402d8039000e01843a4856700aa0274064814b00860b5c19180a480c3015401980070192052c02182f71d4a018403c80a7156a20ec32f88a7035602f2053c0550192001c336803900f6052c02182d706ba0d7c08c90cd081e016c1c78cc880c3001c021849d007201ec01080c9022608dc0a582d7015e02dc01e8061106a333455a82fd06be029c85a918720c1018624e80210fee21940a3806119b502de08982370f8e1f4c3fb88eb107209d2057c03f08165a62050c0330179015606480070072010c03d814b05ee0b5c7528055014206d408980ca814319b401081131f9212742078255207a0f7c02d81b110ca1d0c485853c80ab00e4003874902960bdc75280c900860b5c19180a100aa1d24052c0af19e9028601c80070e920324336807b00860b5c02dc40f022901560da8cf4800f00e4021807b0192044c11b814b05ee0b5c02a80a5000e02dc8bb8fcd036a3a9402d840f207a21f42499175280e459a003c007248a01540a582f7014a0bd40ee804300723f340da807b0192044c11b82ed05ae45dc752840f207a124c8b380a100b64ef418090d12c2239ec1af82851295016e7e6802122ba01fc02d40a18296015417b9177014a010c01c8fcd036a01ec01080c9022608dc16b80e30142016e02d886f1581038e6d7807a816f491400340a585ee01540a581051a5e126c0038033008601ec064811305ae02e40448eb523aa474c8bb8ea50aa2103c81e84930932459c80d917480ab01541f682ed00aa067c05280070072010c03d80c9022601b40a582f705ea0b5c04392451d4a038c31288e9016e34fc7c58fcb1f6e0d7c2e9857f102e11243328fbb09b250cc20e85170a2a12ac00d81ab0e6e4d542238850816f18940438113036a10f45c985d52426370c86790b7092601e4432857f2186364c8cf93ef0bce30d2043c28705163e2a02ac0a5000e00e402180c902960bb417b82f505ae491475280550ede038c01991a7017202ec04596112bae3a0a02ac007248a029401c804300f600840648113046e0bb417b80870066469c8e9854d2dba385405c8d3b1aa60dcc03c80890bfe0b9c1a8834b00aa050483f849f016d0506143835f15ea252c4dd8b0f28122c4a05bd0cf0f9642da043c00705ee491401c807b019202dc7e58fb9081e021c27440b7814a00e403d828b1bc5029608280b702960bdc05280070072010c03681411d4a189428e414185ee010c0a580c900f600e405280b70226001c16b8ea5064605047e5840f082614c49f4414181c2008414580ab0fca1fa43fc886f028201a490940e382260dac0ee90a71f8e0a2c52d40b7820a02dc2a882f7014a01b44748041000e00e40a5804305ea5b742158351021603e4071876f06d607745888a5b097e0a2c54e91172291038e17a82f7029601b401c80a5020a001c215835101f2042c05b82ad0e120d34b6e855111d2010c176832302e64fa427b80f9021623a422e84bf298e038caa589a5222e06ac98993f5074a05920b9c4f7000e1c241a882f700da0bd419188df053a414482c8b94816f0bdc052806d11d2001c01c804300f600840a582ed05ea0c8c8e9842b06a21c2405b845d097e038c0b981ab03ba13dcaa593f50e6e3af46f78f4111be0e949d08df682e7531c78283af06d6313c54c40e3833e3df4a638f05075e3f1c865828b087902de8e980b703ba13dcb6d40b798364c4458f40a5808237240034087ac1a207c043400782960bdc8b7807b00da0bdc003840722da4554035c571110d001e19182f505ee010c064807b0072001c2b4811305ae01ac81e81b523aa3f02035c0b706460bd417b8043019201ec01c8007022608dc1c4915f02765834432886f00d61fa486491d5277a3f048ad828b014901ae8ce8da700d502de02180c902260b5c2b4928306460bd417b807b0072001c010960d10de1ff40a081b500d74754524400785ae01ac6d48389000e02dc8ad960d10ca467404390c911be098484340b7a2be4ef486482870fc610f47e0406b8ad20084089903d07be06ac0da88651f82467401983672192021c978915a80730bdc01c914300720bdc05b914d008601ec01080c9022608dc560886500d63ecc01980e3226a00fc3e380790e2d038e01c82f700f602dc8a680e304c241f2071c03905ee01ec05b914d1582219441a80c905ae461c17e82bf19c644f2035c2f7007201ec05b914d158221940368bed008600840648113046e0bb4191806b007a00fc83e9135230e104c1a593e880d739d43e390af00fe01aa05bc2f7007249148a1406b833e44e201cc07b0086032416b80390ad601ac33680210226127492181cb1cee2e4c432886b0e7e06ac41a88d9199a2ad49fd81c1081e018498b8e75274d01ae01c807b019201b40a5804305ae45040358cc929f2102c05b406b917a38ac717856b035e127433680210226472473b886510d605cc41a88d9156a4fec34f87a50af100e60a5806b1f6238ac71780c90cda010c03d8021022608dc03682d70ad61274071914b29f206444778cc902f2538c3d28865035605dc0b986e1106a0d9c55a947d215a062c01c922d0bae15ec34640e38296))) (q (q (ReplayFast.packedGroup 6 0x21a42b494191b8a0a240568e328d1b01ac2b494152b26350444188691b1a041401883b480d700fc203806b1d621a342078cfc8d1b101c905803e8d1746448c78cc0807f393c01f868b08123ac2345ce4f007e36542058cfc8cff009c2ad403f807e33f433ac2eb1d3500fe2948527007e0fac43a88830cea3504ac983ed1cd119d62948527007e0fac8cf8865003e156e2b483dc8a8b14a4293803f08160faa18bce0b0a890c4618b831102cd12be03282c1265605fa23fc523184d0dee211846c81970c8caa088710da2559a064c0c9069227a2064c9f31455026e084809110e20244abf822b020a19d4156824f013645ec0ee409b8456041419180db0192107c33a82ad04a2093c15080f900825924aa08e8b1afe1b44305860d284e1454222837b1d06032c04d954d2a950dce90e930724e9071603e807f0389032e1b980cb1ee6098c3ce40c98cea0ab4128824f0456041407c832301b60104b24847f16c2497c201809b08fa12bc8f5909b0ab60774064954088ff03e419180db0456130c88a8e0b08fe067417b4675820a0c8caa086e92c2a56a4a1b4669943a0d0c60e466788fa122a332c10508d9123624690408cbf1b44107926c8cbb444488a464980ca087c45b88b910021fc40c281ef058119161ce814a8c6b16bc21686318f024e12306c60d0c5f31dcabb8a208c4717a41dc4621827e2aca30dc691225518360488c208c0f17cc70345fd86aa54522fbd2851a590d960c58364878708041e14267adba099a2fad6dd206117c6b6e902a83cb5b740f2407badba01ea093d6dd024d17b6b6e96e28bcf5b7460645e5adba36422f1d6dd0c5d1766b6e8d148a035b7428045d7adba485200ed6dd00391706b6e85c0817f5b7405f45cfadba2e2a037d6dd00dd171eb6e8dec8b7f5b746c345a9adba41622ccd6dd0ccd163eb6e86488b175b7433a4393adba0e4a184d6dd06110dbeb6e836e8a8b5b742a24587adba41da2c2d6dd263d160eb6e86ca812b5b7404a457fadba16622bdd6dd18bd15e6b6e8ada8abb5b746a9454badba49222a1d6dd187914f6b6e87108a635b747ba452fadba427a296d6dd17511476b6e90848a075b7450444fbadba3e7a0e4d6dd039113a6b6e906e86335b7418c44e7adba1ab2268d6dd1c11128eb6e8bca89435b746eb449badba1bc2245d6dd24f111d6b6e96d088bf5b742f1444badba4232224d6dd2d7510f6b6e96cc88575b748b0441dadba1b4a20cd6dd20b50fe6b6e925887df5b748284053adba014a1f3d6dd1bbd03ceb6e80f2808b5b7402243c3adba288a1ded6dd13c50eeeb6e89e0841f5b7410743b9adba277a1dbd6dd13ad0eceb6e890c875f5b7447943abadba23921d4d6dd11390e96b6e87d686e75b743d0436badba1e5a1b4d6dd0f1d0d8eb6e86be86c35b7433f4355adba14ba1a0d6dd09450cbeb6e847481a35b740684305adba0f0a103d6dd040d07feb6e81fe82a35b740a84143adba050a066d6dd0199017eb6e805e86035b7489342f7adba4baa17ad45f2b310bb6aaf800723cd06b624c81ac859735ac58295a51e4d0b0610f9332857f2fd459242b985ba0b7c1da420dadba0832149c063140d047eb6e811e84ff085c990425d8446085c55c4171aa0e16b40b8425582aa0e74125c139029509069ca832f056e1a240c4422f8d4e1abc2ae41fd8356055409f933d0d6a0ed209fc1ab03fa288409f89dc83fb04e409d8ba683eb491c5e241e182260b6485041cb889a0d020e1c2e90e920b2a0e0c679113d063614592268313001c17d4165800e4c020a5c14b1dbe0bac811414b80b2052c203840b081e40748119027083223240b381888297052c814856902ca3d94909886923e621bc3f488652342467c0e180231aaa35640e0901f0ba201fc8c89457198236b421a85d5018e185c07287a70a06063438e81bf100e203444588a10fb62314471844b25b212849f886448383052c814856902ca3d94909886923e621bc3f48865233e46740e18023085207047ea88df1fd209c48ff942d11860a3c06286190f0e1e9c7ac8297203a482475788328387052c81481c311be08bc0b2d1d50202059481341c39faa070613090270086097480541b180b2036a0d6c4970769067e20f846c8313101c207840b204e2b9480e4179889e118a0bbd6dd0caa1b2a0a5c14b290e3b7a0b9c9f91671052e0a59027028e0596131900a8297195c6ca8edf0ada051c80590f704ba3f520a4c2ad01220ac2043c08721a20a147e640e98432070c405880d10021fc4074817e828f001c98a41419abe599a08ccb1716650406003923c81c75b743b2924881975b741aa947b13bd03262548625015e376cb679400817b3ab468740b78ad20a249719462815f104c261841308c6114c31284a9095e0fe405384cb015e277c3ad85150aee2cd2057c4cb09f60ef41dd81fd07721e64a00876528363d249ff85ed1a8a376466181d4814f4224a13407b8ae6040494789de80db12a4a264061800e11cc0098a4480ab001c48b4043800e056a01cc97f00ce01a449a4007800e00e4021807b0042032416b856b093a029402a806921c9015616b8043019201ec0108039000e029424e811300aa20ec32f8069028d015601c8007029601b402a857100c20b5c02180c900f600840528407093a15ac0898ab5071e052432f88f127f6) (ReplayFast.packedGroup 6 0x21cc4678c77006e000469e803f092234946958d19244e0fbc14384a91a16347446f83eb1a110bde1439678806f00dc0a8404d8a4a148c26c8c9c806f00fc02695ab009a00dc01f8159004e159c29485250a46320cadd8e59232222243f48df1281e1cdca1a415985163872088c43b006a3052026c04d06c6044401f80370ace14a40139597093a0fbc1f8841d05ee05646b08df1084b0a2c0a5441d9c76148c622840b081233942128e7887e314a431284a91ca637c41458e1687df149c2918c8087d714a429383f082b300fc24e804d06c6044423184c309520bdc000815908b252ac2918c8a82b3132c0f381f103e6148c07c8457017e1ee46318a4b095e267a088c111007e00dc2b3804d0cca009cacb8e7302b20bac677415987d6009ca0a83dd1cba21940ac919f0a8a39121b1c111007e00dc3a483631c410fae205840f1c8a3a7c33085c686c700fc01b87490e6e0134231851506c61364312844f09be130c2918e0b09964e5c1f783a9019a1f04622832d22050d8e39b851f284e145402684630a4e148c1b18c812182581425685010bb211b21b1c2eb009a118c22a87370a3e509c28a803f006e1d24a06940106c61cbc395859124be07242ec846d0b6e37021b1c04d08c6115439b851f284e50043c484c30962072402f91b32a3a32a41168323081e4fa2088c497007d00de0008e95009a000401b8e4b0222503473f41598952113464a4111800200dc725803f0ad6124420e86251cc900de026800106c63aac01b840b19ee042432740378002009c01f856b009a14a429285270a4650542868e651cfe04447518159092e2194435919f115e15141f5850f19ee00dc0db8109273635f2088c5250a4604421b1c027007e15ac02680010a4a148c204869f282a143424b8e651cfe3a8c088c4d918b501362038001004e04441b1804d1d2a3904091c69d0ab50136088804d080e00fc2b59415004e00042258e651c961a7c24e84971afa3a8c09184d92d3a29d428a8517095a45fa225c56b282a009c2ad886510d6467c45783e91c6e0bdc96d8e4485ef149429182f686c70444013840700020d8c20f84211c923aac679855b241e15121b1c04d080e00fc2b594150a4a148c0a895ab1cb20bde26c8c8282a3148c63b4111809a101c01f856b282a104c088803f0a521494ad58e5909b211346344111807e15aca0a8027000214a4292963710d63a5472c88af1a0a113474484d918d10136203803f004e14340008e7f0ab621948cf804d1c76104c737404d880e0fa42a28e7908463392000c03f0cea0134203856b02220004013941502a2143472985df17e1000620385290a4e3494248850d08ee00040118891198e21cc20b83eb1a39044601f8675009a044432d968f05ee0f546898d2b083e108469b8263198d0bde29485250a46117464b8c93092e042c07c8d2b1a6209d626e82f68223013408885df17e20546294852308b631aa088c65b007e15ac0268407282a009c30587370d76397470981112c6e21948ce85750c1251b42e68db3050a493c34c835f14b6374c0da93aa822300fc026860b2d1e12746b08e5924ee499c25f84ab26261b742258154817f0d8c29692770956136c066404d82a2013403b803f0ad613ec20e94150922125c05f86651ce6044472293ed0952155c20184f319090446204840b1d3e109467740bf807e15ac02684fb083a1244a0a81510222149c29182751ace320405f84a91aee10246ae427582a214942918c830cb609d4305846d254e05549cb844a89f7054405f8675007e054427d84971a62118c13a84911a4a01dc29285270a4634dc1758cc7081e316462d84a90956136c3b880cd0c96052227dc52318a202fc69b840f0d0e05de0848cc682a3013433a803f02a215acad5841d1a55054601f8675009a05447208d2b0ad6505420481771d1d054601f8675022201340a88d2a84eb19643b1860a82a315ac2ba841d092239bc6b6865b0c16529c3b184fa809b044403b8675007e34846b081511c6e396401380bf1cc209d42078ce1009a496a13ac5270a461434ad18c5882a301dc2918151017e39842048c44817f15b432a940b2b4e529c05f415180ee3962088c0770cea00fc0a88275004a1afc24e869f1c6e044436382850d8236ca363c52316891afe01f867500ee05442b186bf04e91b062ba865b28d909d60a88d2104ea221421b8d0b14761a1a13ac65b0a4a2254aed8d2510721fe446c849d00521a7c68e968f1a320ba413a8d0d1a5604b47cc41518d8234dc2b6865522d6569ca5385dd02a234aa360c49d0d82398432a856d22d6569ca5385dd02a23962360c56b08391afe24e841c8d7714942918159092e54f22f1c10b05ed107623c91df1b690c5e20e85e309be56cc26d859d062d1ab620984a903951a7e20496370d3b483c1f44675820a19d234cc5250a462d3a33ac65b0cea02742f78d2f0c161e1429281e703e61de42919313195a487c4cc46758cb6508430580bb251a0ad2332c497093a35c201fc03f1d6e1a6433a8d410cb6199233ac6751cd200fc03b8eb68ceb19d467e8699007e3adc23c88812342196c43988650a8a2b04727903f1d611a6601f8eb70aea148c32d92cb00e63504035845d0c161a3498981728d1b14942918c8280d714a42918c6a807f01ac01f868d1cd20fb46a080270ab6)) (q (ReplayFast.packedGroup 6 0x113422783ef025e000434481e70ef2148c34680d9024e12f4367816999120596a628a26824f049c291812f07de059417e80010d12079c0f881f30ef208040fc8169065e46dc513858b298a322425f8703188a0cdc257832d0122263a0b2c0010d1214940f387790a4612d4aea84b70f2608042788caf298a2902093c5270a4632040b2806b089a049c0008d85025e1a240f387790a4657545138bd1298a32220b2c06b089e049c09780010d1214940f387790a46320c5138bd109be53141dc8c8882a30e3c4084127800236140938c95238a18947054127800236142268e0b07dd02f600085270a4646141798d79017a36148cb8011024e11347058c80824f10fc22091af269102f600091851af2049c2928527017a05949eb818f02a2315a0b2c177000102f60358001230a19ec6bc82f302ca499c0b786db024204bc0f887790a46113c70083b30d6a1ef419d8a27017a11fa093c4070002049c0bc418f8a5214942918c9682f300046bc918502ca05de33d8121230a499c36d816f08c6113c22683b309761bf426541658a5214949eb8c7f18d205462268e0a824f101c179867b230a36148cb802d024e054405791c5039505462038e0b09863cf2093d36f02f215fa004c0092b29048e00180270812048a08fd11b072501be32a9514809b1d941dc86b0809711e48df940e807f35b40da8e1c806f107caf34023a88e289a001c001000648a468140038002000c6988d2b004634dc20f858b0dfe1cdc2e78d3d0a4a148c24c80290ad254fa011c0031a62008c68e84990095008e69580031a62149c24c926b10ca223c0c78d25095231ca001c0030002124c6928d2b0cf2008c69b841f0ade162c37f875b0ec213041aa84ab0779008e0008679015e347420483e910ea220c0118d3d2b26348426984d92866006c28a84ab0ec211d2011c6790eca152ca1c96050c960ee2001c0010052000c66380231a3a00fc69e8765006e34dc025c409008d00de2b98655084652dc01b40478d3a1f3201fc56907e2348401f840708460f7c34e8d36807f000429285231a56118c64e84df0996113c1dc40378caa0bd430285dd03fd000e0018d1d004734ac05780008007148c2058545233e34ac43287cd18a2107c69b40018002047c0018037007e125c33280311a610006023811f0006008c03780310006011c011803f0096059409391a1111e054423b806f000200fc294852502ee013474a8e7f0d5a12a47328437085e31fc6df85cd0c8e327a0bbc0011d463a2473983f10d5a39720b2c047004600fc2b5886507c10546000803f1c8a0134725404b800200fc6b8804d1af9011e08f8003007e0544025849709221994ad58cef1ce650f4adb8049008e0732025c151023e000c0bb8cef009600c46b8404b8002000c751811f007e149401483f11cba023c8638e550356391434f8e9f0846012c6ce83eb10f621dc3fe8895114e576c6ee8e730ae2469c0b28a3482ef000401f81770052013467b82eb1d2905de0a8811f006235b41758cca82a300fc2b5811f000600dc0008d3d1a62331c24b848f1a0a01bc45588af0052467c43583d9080e563c68483eb0835047e08f8105006e05da08fc003006e00fc0a8811f092e0414698411f823e008c01f83f1009a39743128e45081615149079636809b15ac026411f804600fcad5811e82a300dc00081051a79049e2058545241e336a08fc10500df00fc2b58037000234f4698804d915a3412001c363000601160e9811e800701141b18003024e05440478625177a0134665840b1ab90136735841d080e00fc292849d009a01bc204840b19e633941d495db112221cc2b883eb2526333a037c625000200fc2928e4b00de576c44788eb1bea383a0a8c363008a049c001803f02a210ec670840f23aa398221dc41d0a4e148cac983f12b2e3204440849d10e6332c6b385452b6105460938003080e118c0008d7d1cca33dc205840f1c963aac22a859124be12840828001007e14948ee855f1cfe576c4498883086e469c6df41278006101c21d4003800603fc2fa4003807e148c20e850d000601bc2098c44800700fc20e850d000605440938d6682a3127466d804d08962192001c03f0ad6000c24e81508897467c2a28ce48007332c6b080030a8901be000803f1aba38ec725849d009a0fc471b404586c600fc0378ceb004601146b6844b08ae143466d8e6f10ca13648cf920d0a8a11347204457880e102c3c88e40808b33ac01180011d2a00fc22b84070816103c7208e8f0b22546c737849107e23964b22844d0206011222bc03f0a1a546c737441d804600a46654045887e0112037c36301fe1074203806e8897000401f8e951ada3964014849d07e110ee07f806e883b0d8c01f841d09221274737951b1ad910760008e9506c600fc20e8d6d005214341f88e6f024e396220ec0ff00610d8e01b83631a0634ac01b80011a7a00a401f849d07e2348429286251a3a1a7c69b841f009a3494aed850d1122102c4398cc707d60424ac78d0887e3564c8ef923e86c700dc1b18d25006e346401f849108ee223c475889510d600dc0008d3d0ace1d24a8c82d705ca0b7c6898d0d19d2048469b88ef1b1e331a1b1c03707e20d8c69043f1806e3464292852309b24ef46948d0b0d0234341af8c0886c700dc0008d3d0a461744ac988812342) (q (ReplayFast.packedGroup 6 0x10449f8063135909ae4d68abd06560b04020893f1572089c4fb87eb24120cb454086d10fde200406382a714b629ac30f829726a20914135831f151605744b38cc514e50cb6020893f2ade0cba160c32b157a0d3c54089ad02be010449f806306462ae49dd88030fe20cb455382c106770314197c2a714d50cb6020893f06562af44d68063069e2a040af832315724eec40187f1044e27dc197432b95722a64ad0832d1562189c54c8ab9157a4c149838b1f06761cc4368832b15010cee55c8a99260e2af452d839907222afca708a72865f116c5584023a5521804301855700465af2196c041127e031c55c8a990f6e4172194d54f07510c5eb288ab285fb2af41a486372d4e18c217ac091127d0bce55d8ab92aba22e445f88e310c256143d58a9905ea0bcc4d642f595761e9cb538323069e26b4540806327310bce55d8ab92aba22fc43087ab153222e447195850b421fc445b889b100217cc10f93310f025a9c2d8806326ce1f0455381ef14fa05fc2528ab3092a1cdca508d43020d09066ca80da80d701ac0e2c7c1236503b63d980ed03d6241a040c6df0c6e03840e295ef0b92020436e41c58c6e03840e282410aea0ac403983d501b6105cb56424181c207140a38afa838b18dc070846d0b5e03840e2806306920f542108f26838b18dc07082b1038a104c03b8770838b17bc89689c70c6e038415a87ad1462031c30b938f135e0f54ae986df0c6e0384a1f806a82cb15dc17c81651c3502a607081c5015107fe25684c283e71634020953083e32de43a7402ba47a198400394d90d660104b4687bf009600ac0b341ed8e9211c4ac841e78e1e376c36894d683a70d2c94341cd8b6614fa0e5c0cd2b6611d2023c95b1292011c4ac41ad8dfe512c7118a670b3106963948375053a03320c7c6a90d46494493441878f5e018c1a48e5082f31a8415841778426095a0b9c57702a219ec17886b682d3114c1fe416582a21ada0acc29d299d054635586a9047902063ac875f0b1e14c2000c001010100ee000803a824700049e740d58002231205ec6a70d5e3342057c48527ca120a03dc1210615014e029825880d71b74265405b95da270459c8b1906724c12026c389035a4112025cddb0879011e3d7892b0446057c19a804b0ca222dc29a804712ba013452d92c712a50136116957d12ae13e44a940478d86011a025c7af04462534025894d10b6555a025c33502be200442188f7065206044a3812f0481011e6f58952807f00fc6318aab0a16314201fd6b526ea3152011c75900f5000e2ef91c31a9d000600091d3000500062bb800080131bfc80440038a4a148c6418009000614a42918c6b004611740b940238002011c01180af0096016c01f8002804701ac294852318d6011c00480010f06079c0f88779017a136c63b851f20aa1d94026958d2072475c6448023175501362918c450a5231ac2938c810012000c06a80cd08da27e42558637009a1a2c72c40bd80d614a42918c6b0a4e3204004947322421162035c523188a14a463585271902011c004800300021e143bc84d909be113c2268e0b17a201ac64480bd190e16b498d88e12122289a05ec523008205ca035c3b92ba9013672584090cc23aaa025c0090a462ae2023c52318ee148c0048ab9008e016cae6404780b6000c0da81bb1ae1002602d81dd00d600040048765017a000400487650a2a0004004857300d6016c1f7804b0cb20eec3138657008e0c5c2ee804c80971d94aa5846c808f1d942b980410cb2189c32b84190d725b7a004c06b0356000c01380010a460024346851307de31dc622804702460544057844d1cb205640254151800239042c58e49081e16ac66e412380121a3428983ef0a4631dc62280470246102c0a88e8f1b2a33aa0a8c3ef00b600042c58d7719e6124c0848e79207211b426d84ab0cc60332023c05b000235f4ae084811d2a01b42c58e4b08123aaa004c5250a46320c035845b080e13dc0d5800300021a243c2877f0a4e148c28980471902321c64583f300123994b5085652829002600180270a52149c2b4855b0be6505443285d5001238da023c51300d6116c20384f70a46113426c921d00b6000434487850efe1de42918d7d1c9657040238ca30c7e329a05ec45b0c15016e00081510cf2499c34680bd0a52148c63581650c8e05a49779313040605e422c81770966016a0bcc67919a21abc0aa4177840614a42918c6b000219e422c93ed1c3905a600081510cf2386a0b2c00102a219e470d81510d1a136c291852918d6000433c9267017a04bc3b28761262605a406686cf0db605945e8416999a2061c0aa41518d1a02f409780010a52148c1f78c6b18ee05440b4875b09ea080c0bb80af28e611620bbc2010a4614a463584b707f600d40d24169825e02f4346852318ee054400094010cee386a0a8d2ff0a46300400086890efe07b40f3877909da13bc6458151157102f62948523017a31aa093ce0b1e32471205ec3ef017a00042928523089e1134093816927ee382c5ee416987de04bc00086890f06079c0f887790a462f447058d8b23d613941dc8323191250ec5134127889a113c1f7812f0002148c09393f709ca03640b481650d9e07fc1e9802d26863cf462241658a463224000868903ce1de40b24169825e000434481e70ef2148c1dc8168824f) (ReplayFast.packedGroup 6 0x562c26881051f4e3e8c7cd8f9d06222c3424a921900e1001600195d32c2d000e3b2812900063e9c0378fa30ac606cc32d82e50e6e00a47ce81150cd6124403880a50dba1b7c34b90690a2e23ac00284cd0b1102962b1810902aa3b0c16b81908053000c09481b30cb601bc17287630eca00a407986dc80533e6c7d396672b1602fc24380711f1a434c01480a481e704a40018f9b0366196c2f78a3b2a4a2a143408a6114c611741c040038cb65a3c05d8dbd0006498424484dd095a03ca001c65b2b4e536c28b85750066000c86a41159f4e3e6c7ce82e90cd60452094c1b30eca0b9432d876300de04a4ac58141062e54942f78517150a0cbc038860d2022179425584dd0b0a112430882f30c86279a197c75d0a2e1d8c0aa8c852332475c22e80bf28d200d4b6a41418eca1d8c03781292b16027432d968f03a20502195d0110c190746306883f202203fc73d41418cb61d9436e846c825304a43b285132ba6196c15a968f0906183441f9010825301bc3b284c509ae196cb4782e50e6e05040aa81d121a62c6c09441d182aa01c436f832b036a09720d9c06f0ec61d948d94141898a1d94037966705ca1d8c39b82d7065e02fc0a0910f220a3d4c335802703a105063b1876500de1314b33832f017e04bc26b865b09ee050408c833b14b62ce40d98533116e200457e89c086770974051898d132224d44c781612a25050604e8765147654940a090a5050a54e4248909c865f1d940c484872022183408c432ba56a443a18bc6dd24990c4616b8fa70ac619aca438ec309220642037c65700dd0bce0aa8a0b00e101be037841f011901be3b1875d06aa01ba172c0fb080e132c20382e5080e1d7417983a901f50bce0f9903885cb1d94179871282830b943b280412d1e05041d586cf0f721d7429d95a71476360406982a30c1a10f42fd80190a3a18aa172c76500825a3c0a087b90eba14eca928af685c7182c368842b09ad06c617282e3076903ee0d88f2301f61522001c03300050bee2c985710b85083653c81550295073638286f5039506b607e90b882570c5c0ec40ff8256524a054c3cd0f89023e20b80da811b0234084814701b50236591808d07aa1c4c1bd80da804300940108ec4811b2c8c36e4071839a01c480c808d2026195420f8582811b02347b1807120320d8c9698edd202e023c07f900f1582219443791a10fd22c6c7f3900b050a508c054962681ff01c403b9018811f01c432d9018811b01c4965901880e315a40d68f6300e23b7496980ff202e103c2ad886923e60834047808d05f6403c7f3863724060a1c80542fb80e24b4c76e80ff202e103c2ad8865234206b47b18079011e0234807952f0866111c493420d835a435c7b140ff835a47547b14071835a3d8c07f833b00e106b6805828b004e07340d68edd1b2a405c1c4855b10d621a42d5891711b247cc1da82fb05ae1d241908dad065640420d6d00b0516009c2b485ef039a01641978311202e15c433085c90b8a54ccafc8591201a102c2ad88692326056c06d820d015a00440d68fe705f60db414043118516009c2b48ac110d202b41308374839b07347b183112032402c14583b2862307341b1865b0aea3b741dd901702b6090420f8adf0622126c8068eef03ba28342058aa887770d8c76e81cd1ec6009c80a8ac110de1fa41308fd311be3f9c206900a8767073477783d687273bbc1c7c1dd04b9073696581cc8713103c2048edd057a40320e6d01923aa405c1f6900f0ba240542b4923d0d660b5c1da8a0d0e8e073491885b10b5e4bca0e6c8d511a61fec46c81cd07b1079630781e486eb3f4c46f8fe686c70bac809433b8842404a197c40725a640642ad886923e621ac46c900b065e48f435982d7076a0bec91383210ba240441958a0c865f101c96990190ab621a42b480db1dba3d8c0568fe711be3f4c130841f202d0cb61169390865734a4807432982aa0ed2188c5912cc10a5e14b83232c421984188891702ce0c540ec937924c50c46191934506460a5c1788661062a498c19196212a810a5e1918297008200c491e86b305f50a5e19191eb0cc20a5ca1b8035245207e402083c3062242f214bc32323d635cc262420f8646574c14b82f505fa0ca410786d113a90ca6191829702a20bd417e95d3062f135c4ea4023862e5b3c011931c862f195cb1d42fda9c2195c7c242f58646574c04d82b485e71ee48d942c182a21dba14bc3232ba6550212dc00f002e096c992426b87e603743198502848f141451041e386921b0c74c815f048e078a12ec9ad157209ac49f818704b909ae12e8041157626b436f826b1572485c45b88f705fa10b2135c9ad04ba239c45d9217157109764d6825d06462ae4742826b15762ae412e8abd069e2a040af832306a21ecc18b93da84bb0a5c55e95eb127e2ae41358abb135a0974540815f0f660cc4889425d957a0a5c3e086d129e20a5c17a8ab904d62aec4d6825d266a22e43f888b710020a5c55e86d10f66018c9a0936713ee29ac0f78ab10c6609446628a7314b60bcc55f95610ae2081a14bca99135a55dc55c426b84d62ac422d8abd06560b0414b826b1562189c55c8041127e089c19685392cb614cc3bb8abf09ee0a9c52d8afb14d60ca4062918900461facaf8920926162a2a196c297008224fc45c87f1067603ba135c26b052f))))) (q (q (q (ReplayFast.packedGroup 6 0x59c13e82d7010618dc156828f0346362417892290026098c121ced31d8a3afc7608ebb0aca174c143835f0226429cadf826f1d9e3b2441184d31072090c76541a38106001c15681670c5209f416b85a10c6e068c37282631da63b1475f87490ba60a1c0f68b5b0dde12743df958b0a5a3aea0d1c2631da902e614590968107010491e80071f7e588404192cb006602e40448e912d1a00c435991d305ce1dbc0c4854d04b20c4c2ae4083a596010401980b901123efcb468e91247a001cb1080310d66474c173854d01060964b0f829703120c4c2ae8a531d06068cb2a8994852f48f40038041006602e40448fbf2c423a44173808301b65a348e9854d052e096200ac7b90029082e105937a81a7027406941a58f7a069215fd48b057d08163c48326836306c45cd409788be025a07ec0fd2409080e101820482d316540b442f580820bd219dc043048102561018094865f1ef46554329a29e0332056c287015906860d092228637080c2c342c385860c6a193c7950b510c0629e8300812b07dc04a431799621832188c5ed03110aae5438b3c848f216498741e98f3e4e7c0f59575116906f614e82810e4a03320c0c8b7116a20048f6818103d206f2067c50729a2033c2994081925a562203dc7a92799006e03d8a2d0036281c18b824700360204503424780f628b41238a268037289c03d8a2d003628a44e08091126a0aac4fe838d27262882155ca2700f628b412389c1144e01ec516801b1452024449a8da304ba0c44ae282b70556273c11682270be64b34af495e10c0e22dc4ee877d0c2e210cab58967020e287c51589ed01ba1b946c1815d08f90c464e08a2700f628b400d8a29012224d46d1825d044e17cc51285b50e3a57a408389dd2ad60c4451542ab9382289c03d8a2d003628a404889350be6186441589012bfa09a44fe947f0b6904a61d1821d0a1217cc303877d245d01ee4e0807b140e006c5148a21144e55b4952820f04b9020693e8a2680f701ec00380810d12289c00d8a292a4a24d403d86ab0dce28aa040d5d30f7a006c51495252cde24d4040808f00e658bc51540b7aaba22dc45c88f711c618d203dc07b262a4de43b7407ba47a04a405b87bd13ba270427b82ab07960c9c1ce838504ba27f4394938d257601ec0664327816e27044ee84f705560f2c91e81290f7a4c549bc955f02961da409f8597144216a451e42ab8f7a006c5148c392a4a289c12e8935073a243a0d3c7bd1cae4dc43b44129a62a4de4a5540b7938227745038391260e289a00dc2ab0346010449a8637054e2704193801b0cb648f448b8acd26ee4204194907b016e04a200dc1a313820a9c0d382ab13ba1f0c1c2839d13fa097439493af02e61934301860100350c9e155815a834f0aac4ee81a3145a069c19389c1073e056c15384070c6e016491e9315159a4ddc83d90812c1604a2194c1ab014602ec0ad8acd21010c9e1558917145a0aac4ee81a3008224d415389c1073e4de491e931526ee3cec7628f391e021a54051873c834f010403a8039145a0aac4ee81a714561a4451682ab13ba27041cf93791e75069e0d18041007201d451682ab13ba0c9c116825d07420a9c3e18a27276a14dc79a89fd0a3640e40d387330a750c9e0d18a2d055627743e191e7069e2704153812b873e04aa155ca21144e068c0208935055628acab5835104ba38b428389c101460bf4516851f1f590aae51381a3008224d4193834b13da552450a874f11664824153845b139e55bc50f4173855605cc9c64327944e1ebc0d187c3008224d461c89c104ba0a9c28380a32c02273a0d1ca27140e28840d18a2d0a0a49f418bc3991381068e96486611afd006e99c93a903461ca400d85f686231a3c51042e5a57e5852171d4490fb90056354801484930424938420b82a2082a108c011002e330c6994093994211d4049907f00bd07962b883550b8504fe12e8155027e052a0e8ca270686309a0d9cddb0ed5000e54a8003107e01c2001c003025e0e4a001ca950006567a000c2e10001064633182b482cb19249e6414194be0ca2095d377257248f498a804314ad04a66ff8bd6822b1e0431e40f39d024472069c12f09ee06dc1eb40b38dfa1d849f940a5806a0292058c67902c902960039352811f0f440fd80a5056202c436e85730c1218cc2ef877120e2023a058c2b1014a1ef405885e10bbe5b0c61740b185621ef40588573189102c603987bd0aea3a82039c0a508da0f440fd856d056218cc0399124814b0244234408d83ba3ba412e405183f208248c185d6800b00143ae876300de023400195250eca04ac22491d700820bd451d83c51786562c3668af7055a034c02882a304220964a6d8ec6800b0c9c1d5875d0ec601bc002808d00820b8c263408d808217f2002c06f00821d8c3ae8765000a17f43894005800a177c020806f0ec60edc2ed8555000654941e286db2c36504c06d40058aea01bc02080032a4a1d8c3ae8369011a549400187650009023636a83c480df010404680032a4a28ec3b1875d0eca104c20f96d300de599c26b812b107e49740c48013074901be0019525098a0f1436d8449049100a6505814a800b1124095400381f6000c0028029098a01bc05980b103c901be32d968f000a000c3b281d08053000c0028a3b26b6144cae9812900de1d8c3b287372cce) (ReplayFast.packedGroup 6 0x3fc2ac8a5c80a3042400380db09960da404d822b008200dcafc81f30e0a4abc1d483010366017c028832a86df026ca9b43698136001c0828091000654da136c10901b601040378a3b0996000c1368b3b06d258e42e0968484433ca41108ec284eb010413a4297800e09b63dc91d70d5601040029501019a107c39484c301f2042c136909b22a509b6274826d03110446084809b052e44a2028c14f01f20414231811100a10da64ec80692c710c5eb2f95b916c909d61b9950483ff09d42444153a32a0c5a088c4cb022214540a887b9232a09b48d941118392130c25881ff09960444860411d82a6466c08e84c4864f0f341e5854305360d2c1844307860e0f2c1e686828637599cac5852c838712740e1402d805a32148fd43119b2a010c18286fb0b910c160218311060a57ac57d82a7033d0c463e0804323ce07e418886e90b26095c00791928623010c18292e12bd6468c85f43058086107c12042fd853a150a17bc5eb0c590ac616b95a484a7284c4de81291351093697080da80130024003870084971d8435a4231a23201c2004c009083e03ea110c73d1dfd002607d856f0011087e1a58310840f4d9c0f7924a840b07a4ab141e389520bda054c7090151073e1e5823080e70e1c3948a5080d70e841254015802a01cc15a40158f720ac400a85e1076e177c3678c3308cd005615a82b1002a01ac38940158eb200520e2c46d01c3054432d876f0cc205443dc846301c207142a685550d9a4bb40e781f907960ab426183f50ee2099c25e41cf8cc2054423180e1038a15342aa92ed0ca600ac0e7859d0636486c0ea41cf82a215342aa92ed07ea58fa0e2c66102a21ee432d846301c2144c0158653038a0c1406680750e46073c15683cb069e087c8ca93b709123de403341cf8f72194c32d8463038a0334391866102a239f4070870d00ea081c182851301ba078c0e78205054606f400880070475081671c81890476004c244822083c7118c06e80750ca608140f1821f1fee088601c951d00cd087e12985fb09cd078e06e86a114ba497c02f41c582a24c72070c1510045019e0738c430c5e30840708323038a0104153898b16e231dc03380c51a3e1fac3f892091172006c03a91f702ce1ddc75941c598f2039c6218c770f6616c4070862f18422ccc00d96c506de088c8fb8ba7293a22d4ab581c50efa236c12e875318f9038600d862f18420384048898a81c3039c3178c21188601a4070821f03c60a9c3298b7123121fbc3f88801117231dc71a874f1ad231f463d8bcf02a23a5a0f1c0e708d9075e1a1801a81cf0bf402a81e305fa039c5998221045a06ac00d824d1316018c16b8407247a08f48ca8b5f286e2d442a8859717fe199c1c281d702950bf607396c503c62ccc110801b049a262c0318c7705ae574c63e87a91cce31cc48b80db097e4de499e8f2a849b02440f1422185ae097431081550c89039e07381e38c1a0ad400d860d1316018c6108343044231dc8e8885f0fe6116c1ba40e796662e9c00d80e70f7a071402082a713162dc463b81e3179e0d2c4b3965305fa389c5ff825d023231ec1c583491f35078e03181e3064e0dea0e2c36918ee006c070818718f655ac0e28f0481cf2ccc5d3801b18fa039c63c8c77049a262c0c38da306f731ecab5825c849b104463c801b18ee088c63d8dcf08ba319a073c2a716e201044c580c50036018c3e1863718fa2e9c4918c7701ce31ec0f18bcf12ce594c5ff824d04b9039eab5825d0e82039c8c58aa286eb262c4fb8c6686df31dc63d801b030e0da6306898a86bf26040348067126d021e1af80871f650d8e84a82851f2d05061cf8ad481e703cc0a0435f810e57721aac57705e2529219ac3cb06dd07161a886ab00e6023c0e29484849b08649cf91f1049907a628481e881a305bc88a80d127850c9e19890ea86270c9c4c4809106250c9e0c38c62863b46545a8431398c62874b368c1c8553514407741b38bd23292071cd8d10de1fa40da8a43001640f2037c147008201bc22e8dab01c6182c21595250de60aa2037c0410c16051c0378313063a1ee40d9431d88ba010430581472a4a01bc154c0410bde15d496583b103ba2a141c98e5f055256e44974313862601042a04313883e36aa17bc3fd07fe155cacd4005a0d6001498e42db866a09fa0d8c1b105b50b9e17386e51eae05ec82942e7876a05ec7ad40e980c603a2170c917159a059a126c5090c3a028c12642dd8fe203aa14bc0031e52237c2dc426f800e0d6a121c29f1eb107b615c82e10295079e0f383b502960b7c80241e783ce438417483da83cf0b7454b41778f7a478a0b1c2df02c5053600382d7010618dc06d816704fa05340bb8d8905e248a4355801304c6090c14781a39c32428a0bbc14d0f76001c0b3827d05ae020c31b94832cd20a5c39182631da63b5475f86e50ba60a1c0f686ef093a49dc75d414d8346001c0b382a72146259c04185a10f8609f406d91e703f205dc75281e709960a5c0a6845b047e003c00882571df21554266844105cd0536041800702ce068c3e182a723ce07e40bb85a103ce0a5c85180db04fa259c13783150996194c0668ea50a9e053400b845b088248d426682e784c63b4c76a8ebf1d921d2417b429784c63b12137d0a3000e38620bbd0a3000e3624178800f063a1e4c0bb41a3800e)) (q (ReplayFast.packedGroup 6 0x1c03c91450002486c2a6804f0bfe07240aa400181f23cdc07288df215601f400f910b028e2f5c6d890e1000e01e48a2914b1c4a052c000914d08e6003c01d840729ce37543818d4b020d00ee03e856900761752000c14b02261a2424e800103da36dc0328e7681f3007c885800727d634e4096914c80f3007c885800700f2557c0a5407989ee04bc0a580e5013a01e2072cfaf003e040488540398ad221bc44488d70cfe101c07c401fa27e001400f846d1f0600e479b401f803e052c2108f3702f6006a042c00508d901e60dc838e80bb101c5b08dd4803f05642039229229a15ac03c8f37000a00c47d7801f107e452c097952111be42ac5eb807d0ba6358c33f960b012217546fb886501ca017439f919d010a045c0df415980f220fca90800500623ebc46f8bd7000a35ac79b412d825a0154885412d829602d48e4926f22762194870919f0d0a04b4002857d00ea0af483c840705c644c205ac49500cd01e6175913e8017002c03c92010169050e24e8066823b050c085811c82a7089c9b489f682873e0c09cc42101f504767c196210195042e2108f8282133fc47b6828920a5041e1258105a6f616fa081c0db0082588493940f9800a4644235920281eb001415940d1a2be0a9c175815b159a3de205dc005094202ea04dc3cd07960c02048c0271a8d01ce770810680a329bc25c40298a0e019a002c091000a00a4068807300a20d6cb58809b175632241c8910f0d26019a04dc073020501460398029260a026c068805101ea13dc3b740f580e600a400d8041190e540c42b884710be21540028bab16720e4404d87b901a2014407a8e7d020a03e460081092ab21c9c6418fe3032a09a42378153000504262898067190604f453d912319022f440b7810a81eb01cc014801b0082321ca81885f101e00145d58b390722026c3dc80d100a2097409c821b2cd2320a039c0d10052026c0488051000a083c07a876f09ee01cc93e969e80e701cc6f74103a60a00a207ac029000a476a034c4c901f500a60148091184d00a600d8091000a2e5c111809b00a2001402081f301ea01a43dc86d1020600a411582f502a2041407c8e7d021213dc91588b71002183409e8a6d02ba017c0cb819929560dac101917f02960ae436887b9187605240de811185160d8a014c06901361ee40028051012200a427b815514161db4039814a8053040c03480f503e6088c04d873701220144002922b11664824445802900e60e141ce8def24d256340c78a9b062e29a49ee828326a100a6048800502aa00a2081c223012201040818c3702222c845508bb309fa47b445a85328223026c03487b903e60244028804105ea054407c8e7d17e60e1408484f700ce04f4a0e815d021745fc0a5410980a2026c16080688207026c03487b900a21c9c08181510ecd040e0208091000a2c84106406980d202440208c2880d3024400281d9020601a411187b3012200140b88a111c21040e11180910206117466f8c2a8207024460b40f5812203d40fa8c2a81eb024400283530122001407a89d501f503d60f98091000a275404d87b90122014400282f30456054473e810501f2000c0ac8301065605443dc8e7d02b2050c8bf8cc328624c7419481bd2695026e07a809b0122040c58c8103000a03d40848af10672271a081c091000a03d4b4f8103021300140488a51260d040e048800501ea5a7c048800514a20104081820d141d040e12e8091000a03d40948253067a2e7207ac091000a03d4528813e81eb024402080f50452040c08584f702121b8c93a8c2d18523b8496b4109984e0424645410b820a024407a810b00a209d40ed9147033a13fa084c6e3190e4874123410381ea024459c8a0510c503d6085810501ea0244002837f24aa13dc74e8a9e81eb040c0488005250203d2081c00515d903d69618b9707322ec2068c00526f1014698a8005800e034408880050d560144084952501b6131467883c500e2019c00d813b04b9034617c8005800e0012037c67f24263b0a002c1110212036c14b84cb00a20444002810901b60a5c209806f0ede04740c4845d2a4a59bc28b878901a200cc66a80f509ba1a1407c85e281eb13142098a6f1c1638341e291af00050346028851708ba042406d823f0a9e154406880f50206536c6de91e903fe5b52068c10901b6044414b84c508261174a928cd50342000c1e2810b04b603420d0c1110212036c14b845d0aa2153c0288517098a46bc9578e0d034229bc08581fe823b00d408e411180820444643811100a207440488915150a010490e8c270f6a0f1c42e88e32a8e31120e8c11100a2010422e921d0122074412e8c272a6a31aa088c091022209b4028804104ba04a4284966b18510446028809102220da44da957715490446020811118810da60288091150a09b402094a30a7222e445f88e310c2366c1b48c1d24ea551a1b4c04108ba30c493a95b884db2cfc0288a5b273e22fc4308d9703e7024458c41b3a6fe4e7c45a91ed0a124bd414489128223010459d8111073249f4284825c822301046474051820a026c003809104da0da41b7810901b6014420f8111008259249488e3c80a3001c0828091013609b41b4836f0212036c11580410986132c028811101f20524b24829d1c7a183414581b31ea60be41dc92bb0bd22b9a0d9c4ad00be) (q (ReplayFast.packedGroup 6 0x89c299891d1e36009c04880010aca335c4e2817500ba3cc404e83df207a21bc04f81230186003204ec407281a375202ec0311d8a034c5a2800512a6089c29988b511b62bbc1788f130d120244000856519ae19cc02e84071baa506c26186251696127c797875525aa11ec38e94ba80bb044c01383df207a219404f81230186071a010c83f1e723c6c048800100ee00c4762952111be01740108f0080ef00c4762809d1e020a2479c80771e5e035479880e1107e052a070c65b01220004002819310ca4684b13942281ab00c4762809d1e020a2479c80771e5e196c78d80910002159406a886523425044266883f029603845918f351dd2078478982f1262903860a58f3b24de25f478940df8cb6127424c8f3b16463cd206ac0311d8a009c04880010aca00141ee84070d0d027678d809111be5482018c0050062052c35981431e7502460028661033e3cca020c005056900862b085d3046a16c42d380d10c7618e42d88561051202742e98cd7008219b433786711e76035448192290296008408980911bee21f43a840918cda3cec914814b05b20aec78d803b10d9010678985b10ac20a2403e85d3008236c477a80270cfe37dc2ea809110ca1c6c10c919d04e23aa414882a906c901062d88561051201f42e98f1b04be009c020867f1bee17544168865109246746cc8ea881a34b4433f405d91be3c0400085ef00ba3b1491e814d167501762e980010aca009ca3185f9119e101c02e8dd523423cbca3285ba808315842d886390cfe02444688824806f00dc078803701b6047432d810e806f00dc085804104fa059a020c65b0136020c3dd966f041e2a54a9b40378f7600dc04d8083245216ac6c48167001e03441fc875b03ba010452d88c71ddd010632d816704fa026c0418041152a24c44d980a3017503461788e188177196c0a68fc91f12039204dc09b01760a9c17085ab01e2059c35582f1034502fe36d865c81772d7c04dc6610cb6395c3dd80410176026ca888189263a02fc06880db005e49c48bc857d264a0e92068c007013502fe04d865b263a558472b87bb2a2202ec0c483412cd225f405f83cb043e082453740bf8cb6026c3dd9669017606244be931d2ac20f440fc8a6e81370a9c170865b290602fc3b780bb0136446c26180d101cd026e04d865b0ede02fca558041097e03842f8409b8cb602fc98e94ab0f7659a4153804106ae13140b784cb14de116c1d780df013502fe05d82a70cb6395c04187bb017e52aca4187230e4a133c92b82e106ae074c230823b00260dac6078f8715dd02fe32d876e81771eec32d80bb2abe54443b7931d017e558453781f905d902ee8ca8102810303f406d4075942e0dc201fced105163d5a01ec733296900ae09681170646588408b8637000a00ac01e894f14b62ca44df8919067a08145758967160d00f612e802b022e001401e8985126606cc19e897112ce257a01ec02b022e07a450c833d1c0a2e843f58967054e211c5fc93c916d500ae002811706462bec32d802b126626ac4df8a1d014600fc4b3941b13f60f443b78661071600f40fc81fb0176356a01fc323054e0b82015c11706460cf4015896713b62e8c36886610a5500ae08b833d069200ac5c68bfd0cbe2fea015c117067a0d24002802b007e2cbc32f8b2c807f001408b833d00560d241918afb007a2abc631898914b2062c051803f170900f63e183230cb6506cb3482a7004631745b6803d155a11942e5402b80ea276c5758a71010222c4015838b1d89045e08b8c170266046c00296210262056426591c50f860a9c32981d31d1a19f44be415980ea1f0cb29865b09920564040815b073e0e140b181730549058e63283131439056e3e19653054e1984566907482b30564799413182622ca20acc65b1e9e0a2c0418ecc8267046c1a79620823704b408d834f00561f0c00281331ad6000c15386530a76133c1b69498826704b408d834f000a01d4015924d1d85046e6228133155a001449e8227023626ac09bcea7242d04ce002812d026204cc4998987242e1ebc45b8801103604dc0ac895f073a4a6c1af4159800a0d2c7b84137800a060c733895f1306530c1228264826704c4051821d025a04cc0318a1b0e9e22e43f89347054e2732099c0a3043a07c450d80cf18a504c6002894f137e2cb46b58e70825b305c08bcc45260a045c1df800506461c5407086610da25404295837d260d045e1df81170e2a4c1208bc0050f6e045c1df86d1260a0c8cb48866128f24c1c2618383176e0d0c4fd4117931208941df8a1d0cd2018cab283c903de4c9a086c1c5099503e67b58fa102f63b3a066c00508cd02d6143816280f351ec1dc403d94320d24630403b89263cc40e08f32800301e48a2801f221600140038001026645342bc812c800300046ea94e7080e007c8858007232a4de411d823d02964534007854d016a371c2014001800241e479b803d0466007c8858007028e452c0728027000a19fc43280f90f8e043401d8bd72abe08ec9bb823d0296004414e854f02260a04870836d06160c9c0c880cc8077039479b801f2216051c8a5867f000241e407c823310ca009c01e87c7000e15a401d85d5026e04c44db40f981ca007c8858147229619fc432919f00fe01f489b90ab235e50642238e63226100ee00f910b232a052a000c01f2216) (ReplayFast.packedGroup 6 0x19ac0058f111e422c549b9406980fa3b0c0138569093a124c24c80fb1e563c8479280090cf201a41ee8865233e4684049849f09523c743ee88df1de5024e2419433099a4adc78f407d9d8615a477f80931e56002404e807d0926126407d8f211e4a027c0378069880e0cdc2548069223605a41dc409f804e15a404f407d813a3b0c77f82890ba6024c79580091e4e01f42b485ef2486269c43682211b6e2194434863b036a06bc0db919d23e609c446180c50e3e470204fc869015a003204ecec31dfe0a240498f2b001215a404e886500de0cdc04f80fb104e189401c8f1e813b01c40498f2b1d863bfc03e8289233a027204fc07101263cac77f8ec3051201f404ec27306ba35e47888da70019024e77f809d012601c204ecec303860032049d5a91e2202d4006403d807a021203dcb39167e246cab18b08807b1f0c02d809b049a00f4368870f09860d548f5405b8cc2021202bc34b23d60b14a61816f0db608b40a7804f00be06640ce8057257a0f4a01ec4cb049900a60148085007a198403d4029807a05bc36d8a3900b6107c014807b869647ac047809b2c4234bc3a0851f19e20bbc8b88fc322e641340e1800080b70d2c06d403d869647aca61801b0052026c15396211a5e36ec175825d00ce147c09d82ef00e2098c0464029803605bc1a586db005200f4052808500c638041f994f714724454033816f06960b1c8f5896719e20bbc006805b045a30e407f878d03aa036486b405b8e6e0974b3b8c04807b00a41a591eb056e259c08c809f0036088c01e956b00ce4e7412e403d8446045c092834915d2019a014c34b007a034c08c805d2ba6006c12e819f002a00a408b812506920e9a01ec16f007a322c647808500b631c4b19801a80b738046488187003500f61a595d304ba00f404287bd0696574c1f981e9017a02fa01ec01b00c6005401e8c87191a3ef4636403d80c6005401e8c8918de00a417f403d830e481c635402582a21c4a011c01b013a309c11381e1004601ec6159541026d008e0f0801b013a309c1138023183e27dc3f888b9242e30ac04e8c27044e4cd4b2d8533185230b427b815103e21c9c7b340238126309c04e801b08b630a40c38c2b00462d8c0f082270ee210a499a9635116e22e445f81eb03de030c06088010fe2016c0c2817f01d6308cabf8871004a02746138921002a019c61684d5026a48ec612825d0f9e00f46d293928127116c614809d184e101c0f0801b044e023c49083e3082a0fcc209844d082e308c7a68f4f1e86058425393350ad2169c2e886c51172034416e407b83c2006c04e8c27044e4b8460b8015185a1ea4032807b146e0c8cabf8871116622e460f86d1108e1fc407781eb018a2d8c042816704a2024c3b882e505860adc5f58e8327a5024e3df86d108be19847da405b8036027402d81ef018e307c00d8c2718521ecc0f0932d10e205bc700808480b71fd49b3809c8047309c04e965d185100560a8805b0126008c0f980151cb60c140204093800e016e02d81bf02a2023c6f781f51bb60f2c5c883f7263a1c943b787b92cd2024c91e8151011e3bdc0a881bf011e07d402d809b263a326ca55955f0b2e068203ac0630215016e0df8151011e37bc1fb8f4103ea376c191876f09ee1ee4b348229055e01d402d8c270a6622dc400806703c25474097801b2532308a02dc6e3003606f4006839100b506fe0a881bf0f7207a2076c0a301d907ee170814883eb023c2de41f3811e419a0f6c68903d907c632d91ca82ef023c0bb41b3a5c206ca0c0c2170301033e10e80ce83d3023cb3741e185260272032c0651c69070e14581c2828b12740a241d38c461a920e8c21d0432056a0a1cb3b1522028c0a141cf863613c20a3c25d167a028c08b408f8cb6021432d860b0cb6051c04780408393006c0318090838f0a8407a40478af60fe2002c005008d0436002810c8017001400541c5800a073a00ac005002906fe00281c4811f00140474179800a05e20dec0052dd506e600292ac836700141654125800a04920d1c005216106860029070833f001497c4197800a0b3a0cac0052d19064e0028e42832300146b5418f800a55e20c5c005132d060e002927a82eb00144b24173800a258a0b8c00512a5058e002895c82b700144ac4159800a256a0a6c0051291050e0028976826700144a54131800a25e2096c00512e9048e002899c823f00144b4411b800a266a08cc005131d045e0028992822700144b5410f800a2552085c00512c1040e002893881fb00144a140e7800a2502072c00512dd038600289a081bf00144b640d5800a268a069c005132102ce0028944814b0014234409f800a25ca04ec00512f50246002895080ef00144cf405d800a265201dcda1080900c60008263001900861d68066801b019c006802102963544052872d1e750086006849d00763cea006c0771e36024400080210296003479d86e5093a2d2401895e3163900c6002803102323b12006cf330042052c03b805d001a01b616b937880bb15dc0188ec501a63cd401380910002159406f84931e723cc433c80b300da363443787e9013a3cbc03f940f0356017204ecff504cd01b62038dd500da12a400c811e80bb17444328869234247cc21a8dad099a28fa006c021029601dc57782f11e26044c79980311d8a034c5a2800512a6)))) (q (q (ReplayFast.packedGroup 6 0x2f2070c5f30fda20a414640df817a005406bd37d13c902f6016802b080e02f40568173011e48f4578805d26f2010c8ca823b0022037c5d785af000203842f980d71f1103860218ea522ee3f247ab90530146018c0a240df95e208ec009823d0aa202f48ca804326f20174016802b080e02b40b9808f002a0d3c5dd89e51c520b442f9806320f60e8c0ab40d7834e2eea05ec00b001205cc03189e481570a3c020408597220e92016c02d25c101fe2d7861a80b30d245c04055810a0cc405e404982060cc4072402d8b5600b2017c07f014602aa016c067084201546ca8059005e15f40168027208e097c960402f80aa00bc11f854f0afa0a5412491fb00ba010406b81a3009208b4aff40d980ba036401b80de81b3574c3de822d011e4c74a5580d9012f025c8ca81d4816f031c4e480b7138d037e04793572a1e05dc3de822d2466025c0ed40d9811e1ef40bb931d094503560038e2881a745940b940038006050a068c003038d033600183108153000c05440cb80060aaa063c0031675031600181e48187000c17d40c1800606ca05fc003034102f60018a4c8177000c56840b980062f7a05ac003023502c600180fc815b000c5dc40ab80060382052c00301bd027e00180d48137000c605409380062b0a042c00317c9020e0018ad880ff000c56b407b80062eb203ac003196900e60018c12806f000c03a80a5089a00e401b875b02a2041cae5817880eb000c01b8761014a328401c845105ee05440828075000e30e407a40418006052201cc761007201ec00180071872010203dc0390ec21d6c109822f00eb000c21c80a480cb386412c405d8006010201cc76102a2041401bc003089e0292015c0030109008e00180a480430d8408280152ae5007e598839f1749000e00d80030646007c04d80210056008c01b81bd00c6045c3bd8066806f006c00f809b004200ac011800d00aa000a015c0030646322c648805d0f5e018c51b8165006d008e001801b004600ac00380748057000c011801b000e042c0328baa8047006c16b839f03922ce403280908043007c001802104ba006c1a78351004600ac01c807b00ca2eac1cf8b3880f7000c04d808317622cfc1c2831d180d0196001832300ca1ea451b807b073e2e9422d8b9e80f72c9c22d8b3080730154006402b854e000c04d805d0122042c03f839f05d60032011c2a70006026c00d80590392018c02e812b0215007e00d80030646008c01c80230452006c0018323003e0d6c98280ad17560e5400a8c8a803f008c00d8003064601ec1a69305003e322408c845b068e00aa03dc003004608a400d832306b200549828bd1270e322a010c01b00060c8c0c7807b0126008c0109305015a00541cd8c8a8043024c011801b00060c8c01081bc812701ec0d5800301360d4409f8b0b07460e745d8407b800601ec04d800703f901fe041865b1f0e001c9bb407b84de000a01bcc4b08b631c2001c0370136000c0b380830c6e1984153807f04ba428c46f81fb12ce024c03d407fac4200da03ec2f1293100de0018023003600dc01c8008806f075c011401f98d6046464480c7068a01f2001c01f01624b8422d842100b2020c0658002803f02c4156829901624b8422d84210846047402c80830046097400f80ab072e3e6c04f80f11e7e051a00fc09f023a097405892e10846020c1e281d92bee00dc15f801f00fe097c7bb4003800602aa058c2a725c21084041865b013e002c14a80c9080226e44b3827b1f0d02b61e0885f0fe64c149749239023102ae59c80230122054c598409fa5c2108433085ab0e25024e0498002813b164c8c9857100220732049c0830cb602ec018828505163c3413190cc80ff550c0a3407d99121dcc08c406f874a0d2c1b54047808e0a8a022c911238900e698281bc804f0024005c13925c10026004808f1e510026004800b1e55002601c8ec3008a00247928497004d0116145800c801748a4005402780723b0c01380091e4a48fc43491f310d622bc46c886f0fd2002c01a807d0ad217bca9488f92cc646c42a386371e3e5a042d1800d01320b5c16f86df00de06ec78884070b5a02ac28881211e4e53cc84d8a670d7a4c941684039a0ae002a004c0670072447c35980088073002c2b480451d8600e47958067013a03ec78f85d12b523c4400682370cda0a2c0378749080e37c4492844707ca078c78e4045808a002a01cc0b10015002607d911f0012027478f8ec3004e002c2b48093080e0cdc006828b00721fa4a0781ab00fe1cdc6f884471e32059c066407f80123c9c79085d100fe146459584cd1af24dcc78891a10fb208dc33988cf10261694901409d80fa02642f58d932832447c004833701270034037c00b0ad201bc43491f300fa3b0c9148f2b031a17342e88f1f0132024c88f84971b263c92049c56900de21a48f98ec3001648a4795828b10d62364190806985ae557a005c00b0126237c03e400b80e215a40b3809d1e560024793800b1d8601a4020800d26f202e414582d72ad62d64071409d801a01c40e1809d1d85024e049809da3aa002a049c0710d663cac24e91c910d621a446c91f3001a0ba4190828711be3bfa005c00b20ae01c4359849d1e55002e7798f270b0208cc2b49057006648f41f6807125a61acc16b8f1f1e56174491f886510de468440c87fd0cda) (ReplayFast.packedGroup 6 0x421087030de6479c0fb81f90dd200bc28c8ab717320d54b0e83770f2a00dc0aa81d30826167a01bc001166e08c2017d47f2b8a570c17e96728007000c00a8042800700bc00b819700ce0104028803727c214143d488b523da236c01c801b000602c4049803f146d000e1d18002807317cc97b95b9025a368c5464037832e00e43d9933511721fc401e80370716280c7028130807b02cc4da9329158900e6041809f0072141c051838b29d900de3d985072516243c00d88b5026204eca384003a8a604ec94f8002805f00bc01b80b500ce028c024801b0a160e8c09d80e8806f108402485f3007a107c01b4049809200bc020842100a6028c02b801f0096015202bc04108420e74000804b019a420202ac001000e033471e40538246005403b40498dbe010e01184c4807f006c03180b0805f005c4d7801701ce02ec0118acf0842018c8dd8ad3005e009c0068351002a050400f402f8f82005c00083230662581c5414023802e097400d818f097e005c0118043005e00fc0c38735023d00fe3d7813b0a0e14d445b88b9100223dc47182db007e0d242d7929b03021bb41458114807f46f4052402f807e0154033802f019d010e00094c304aa007a01fc7b3007e2f6c0c59545273100fe3d9813b0a0e4a2c45b880101da012413f80e4804712fc21080670276008c000839d003e530c01f81832d6e001c013403f808200041ce801f29860e8c1c5808f00b200fc0af827f0ffe201442088fb1b060adc039809b00ea069413c8e570dae08ba01fc113177e02e45f180630b5e020439487bd018a00fa011c13b0046010c03890571f36028c08c4043879a0f2c176814a804712fc000832322a60164b5b40178086001c61c878900a655ac116802300ae019400b81db03aa017c262852f095a0264a0040178086001c61c878b2ad6008c000820103364ec418f854f012a0ec45e0801680cb015c021800718721e3400080d280af010c02990990081010e0298033803e08b40479379047a557c2a785510086165c573848b0066021a029c04b0081008e08680d900460102028c02b000227bc9298928809700ac02583ed004724a4011404b820200c201fc08f007d005e0d88016808702045a8403d811e00040218007003e0e7c83d4037811e000477d8e92806707b4019811121c60a24847403383da3e3c1748f60806300b406d401d80fa2e42000c01d011e00cc018859d009e484400080bf1f0d00cead780318002008c3b88040803b017400e822d1a5d0076020829f00ba02048e985510a9a1acc91e803320ae00c400e808b032650a40c482d507cd007682b923d00820a7c15091d30a9a1acc46f801d00a500c6020829f0542474c2a686b3247a00cc82b88df032a385412c801d888a062200bc189003d00060008b5f003a005c02082a100ba0004047922926f21acc6c482f1001e004c0188037007a1ef41e884c526ae4444b1681f900a100f648f8064806f00dc28f403198720774218878b014d00760788000802f01740dc800102a20104150808f19da00b4078922926f21acc5af8d8900f255ac54a8013011a006c18c80670e8205ec044842501f1000602082a100020cec04e80c2800300b4000823b000e08fc2a783ed00ae0104150805d011e33b454a801d23ce07dc01880151bb6012c1bc80170032021422181890a3e073a018c01b00620d240f48147011e2a4c0658acb28fe146c7e2401d80ba000411d800707da33b40478a9500ae010414f878b079e00f4127801d02d646640c4403d83720322000c3ed00ae010414f82a100ba00b4676800f0022004c01a8097079a0f3c0dc80011c5209640c48555220e179a000c08f152a010402e803d0036101c9be82d70312259c2228a8f03521384000808d1962062a04bc0350026004400783ed00820a7c150805d011e33b400d809704a2028411e854f01aa0c342bd8443079613ac02f40d580820a8454a804b26f9028601a8011031208e418a81ca812f38a412c81890aaa166c1d28dfd0885015e016809701b6017411695e30142557c1d8854d0a9e13148c0805700a5028604b805d045a574c6b74001810e3a94372810900023e248b182e72a45025e02e822d00820a8408083cd01aa0c3c04b40858f824fe40424089891a413a040d05723a600cc91e854d12ce0204a6d83670142064c12c837901121e54069c2a30081020691e86b303120b24080896723a615442a7803301020cb4ab58c390f1201049588277094205b426240818102066c69740818202036c040822d035902060808080817b2d6c0c38b56815b259c00f407b8d6a03ca00fc01f15d901ce36183330b5e4e1200fc07b0216007c00a8baf015a061c4ee401fa99a01cc940801e80e702f432088e71176238447b808f003e13dc3b78689002a2ebc03980ac817b00542d78bae80e71bac99a94f5064608541e88b96803f02b403992cd1172238c00f8bb1002a3bc45d74073815a007c0ba80152a562eba00fc0ad0f6604a42f9810b044e02f406992cd25ce57f4af08073116e22e49a7838d0f02185c30a86130ac6200442188e304ba2d745c7801f045a037423e8ef102ba2ebcaf195c700360c8c5c1817d23fa0c0a069c737250102f639b8b9707323c2a056c05d15e202f419180ad02e6037c5dd80d72bc6279453b80d31c0a0e8c07040d781ae)) (q (ReplayFast.packedGroup 5 0x3e02e808f000a0c1400095e314b60e84034800f0295003602e8005011e0c1400095e314b60e840c892e10019001e00282b1004e018c05b4005800e0012004d24500010016002802b004600c2002c0050482001456f805d060a0016018805d002e002400a80190026001200cc01b030e2cf2004c019012200b400d805d00c60024009869a8033005c00c816300ba010c52d939f116a47b428481d1003600ac25f8067021e04ec94f94c102660cc4056814c8033005c02e804314b6074400d805d018e557445c87f1116e20040218a5b040e04ec0334017938e0174016815b00c60024198834915fe005c5aa40138026131200bc01d003d004e014801e80230b5c060400f85ae297a000c02b005a001c16b800100ba003caaf810116a250dc00880130e0615dc105806127c60d5a009c0110002001c16b955f00ba04041e5859716a2005caf6848a8023000400382d7001e557c02e8101086207742cb83cd079638a4ae384c50022070401092111c15004600882a104d60c0409340119eb2140ca559426801f040402e8001000e2d7c16b83cb2abe00cc2138211001e0f341e582d716a24edc00b806f059a0114a4f9641006d003e1e683cb05ae38a42a992110b3a090c1f395c7061a0c3c02f80350406457cb70803680032d7c02e800705ae557c0008017001e0d3c03381df1ef1003e003800100ba0b5c007955f002e008c02082d707960d5c11e823b14b601242a88013031e27bc169803f1cae01ac017400fa32a004401e8b5f000e000400b8041000e0b5c02e83cb06ae109c000823d047601242a6800f13de00ea00bc1e7002e0ae41ed82e901ee4b1200bc00d04c24b7c83e4011800e0b5caaf800705ae4de402680668003001c16b804b00a2557c02380170032079c16b80472abe00640e28e29061a0d3c020800105ae0a7c02f823b018e296c00880130b5e0cbc4e4806b16b5006600b83cd038a1c0c35a85210eb6013c029857b098a095ca6980190cf207fa029c70306ad011e0e282d701a20ab41a9829f05320c34127805f04de0054054851909c6011a028c00705ae055400382d71b624de4607404b96be017400382d71c520d3c000876f00f5005e183829f0542005a024c29b0611010eab5801e807f031c4e389c91b9e270a01ec0150a3d00e64e3815b067a018c0044037818e28845a48b43237605c2017c9cb017a058a003c007003d008e001805c802f0f3419a40038046131400a80170a3e00bc00180670046005cb3a803706a205540578cb0806f000c0119675005e0c143e0966709a21f048f381f7060a376c1bb89eb00cd00be1828003002a019c3e08023002e) (q (ReplayFast.packedGroup 3 0xc0184007800a023c00b805d000e056c06380050012058cae98a5b0016056419f85af2b0e05c2005c007001200540b14009800e031c002800902b20cfcb4b806d00fd002602e80070156056c00287c1001a0c1453e8ae10036019c0b0833d2979001e0478005002e001c02e8009011e00141828001001e036c0128e8700160c94581400f80ba0044182808f0002002406380050842019c01c82272aba22dc45c88010fe2003c09e82068023002404780050032004c43f80108033016c0004013800a0644013833d001f00544e54009811e001400780090026005eb4b80008027001406d82b1001500260478009000e) (ReplayFast.packedGroup 0 0x11e000c00096970009000e02e80070056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33005 : (runProg 6 (evenMask 217) (s33005,get4 s33005 0) p33005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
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
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R Z7102 u44 44),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R Z4999 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1814,Z1814⟩,⟨Z2781,(R Z6475 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z206 1),Z3663,Z7387,(R u1 Z206 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5118 u38 38) u102 102),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2122,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6668,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3868,Z7632,(R u88 Z393 88)⟩,⟨Z1362,(R Z5350 u86 86),Z1362,Z1362⟩,⟨Z2355,Z6030,Z2355,Z2355⟩,⟨Z3112,(R Z6782 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R Z588 u44 44),(R Z4861 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,Z5510,Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6166,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3241 63),Z6933,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R Z7122 u94 94),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1862 104),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2829,(R Z6519 u94 94),Z2829,Z2829⟩⟩,⟨⟨Z250,Z3733,Z7431,Z250⟩,⟨(R u88 Z1162 88),Z5145,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2205,(R Z5846 u106 106),Z2205,Z2205⟩,⟨Z2991,Z6692,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4517 u38 38) u102 102),(R Z7680 u44 44),(R u65 Z440 65)⟩,⟨Z1393,(R Z5370 u86 86),Z1393,Z1393⟩,⟨Z2401,Z6071,Z2401,Z2401⟩,⟨(R u63 Z3140 63),Z6823,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4901,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,(R Z5547 u112 112),Z1519,Z1519⟩,⟨Z2647,Z6282,Z2647,Z2647⟩,⟨(R u127 Z3263 127),Z6978,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7161,(R u1 Z100 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5047 u76 76) u112 112),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1920 u102 102),Z5751,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6583 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3765,Z7467,(R u15 Z302 15)⟩,⟨Z1260,Z5166,Z1260,Z1260⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5934 u44 44),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3024 63),Z6718,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z480,(R Z4764 u112 112),(R (R Z7725 u44 44) u94 94),Z480⟩,⟨Z1410,(R (R Z5390 u86 86) u106 106),Z1410,Z1410⟩,⟨(R u49 Z2513 49),Z6099,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3189,Z6855,Z3189,Z3189⟩⟩,⟨⟨Z695,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z695,Z695⟩,⟨(R Z1627 u24 24),Z5597,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2694,Z6344,Z2694,Z2694⟩,⟨(R u127 Z3297 127),(R Z7030 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z150,Z3619,Z7305,Z150⟩,⟨(R u20 Z980 20),(R (R Z5084 u86 86) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2075 104),(R Z5784 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6619,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z353,Z3828,(R Z7585 u94 94),Z353⟩,⟨Z1298,(R Z5321 u86 86),Z1298,Z1298⟩,⟨Z2330,Z5999,Z2330,Z2330⟩,⟨Z3073,Z6739,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4817 u38 38) u102 102),Z7839,(R u15 Z519 15)⟩,⟨Z1464,Z5442,Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6139,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3215,Z6888,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z726 15),(R Z4973 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5648 u112 112),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u113 Z2733 113),Z6438,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3372,Z7066,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z7106,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z5004 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z1821 34),(R Z5698 u112 112),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6486,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,Z7392,(R u65 Z221 65)⟩,⟨Z1086,Z5128,Z1086,Z1086⟩,⟨(R Z2134 u106 106),(R (R (R Z5812 u38 38) u102 102) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,(R Z6675 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3878,(R Z7639 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1370,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1370,Z1370⟩,⟨Z2364,Z6039,Z2364,Z2364⟩,⟨Z3116,Z6789,Z3116,Z3116⟩⟩,⟨⟨Z618,Z4867,Z618,Z618⟩,⟨Z1507,Z5520,Z1507,Z1507⟩,⟨(R u49 Z2609 49),Z6242,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3248 127),Z6943,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3528,(R Z7126 u94 94),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u15 Z768 15),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R (R Z5722 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R Z6524 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3741,(R (R Z7439 u44 44) u94 94),(R Z270 u38 38)⟩,⟨(R u88 Z1218 88),(R Z5150 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2217,(R Z5852 u106 106),Z2217,Z2217⟩,⟨Z3002,Z6702,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),(R Z4733 u76 76),Z7685,(R u65 Z449 65)⟩,⟨Z1398,(R (R Z5378 u86 86) u112 112),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6082 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),Z6827,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R Z4910 u76 76),Z669,Z669⟩,⟨Z1523,(R (R Z5554 u38 38) u102 102),Z1523,Z1523⟩,⟨(R u20 Z2656 20),Z6290,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨(R u63 Z3267 63),(R Z6983 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R Z7165 u44 44),(R u65 Z116 65)⟩,⟨Z935,(R (R Z5052 u76 76) u112 112),Z935,Z935⟩,⟨(R Z2001 u40 40),(R (R Z5759 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z6591,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z315 15),Z3773,(R Z7482 u44 44),(R u15 Z315 15)⟩,⟨Z1267,(R Z5175 u106 106),Z1267,Z1267⟩,⟨(R (R Z2293 u76 76) u112 112),Z5956,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3037 63),Z6723,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z484,(R Z4786 u86 86),(R Z7729 u94 94),Z484⟩,⟨(R u20 Z1414 20),(R (R Z5401 u86 86) u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2520 49),Z6110,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3195,Z6872,Z3195,Z3195⟩⟩,⟨⟨Z704,(R (R Z4950 u76 76) u86 86),Z704,Z704⟩,⟨(R Z1631 u24 24),(R (R Z5608 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2698 u84 84),Z6404,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3635,(R Z7332 u94 94),(R u20 Z161 20)⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z5791 u38 38) u102 102),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u49 Z2917 49),Z6627,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3832,Z7603,(R Z375 u40 40)⟩,⟨Z1307,(R Z5329 u86 86),Z1307,Z1307⟩,⟨Z2340,(R Z6010 u44 44),Z2340,Z2340⟩,⟨(R Z3094 u44 44),Z6744,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4831 u106 106),(R Z7845 u44 44),(R u79 Z551 79)⟩,⟨Z1473,(R (R Z5464 u38 38) u102 102),Z1473,Z1473⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6148,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R Z3225 u94 94),(R Z6896 u44 44),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4980 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u33 33),Z5653,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2744 113),Z6443,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3380,(R Z7071 u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7112,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R Z5010 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5705,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2806,(R Z6500 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3699,Z7415,(R u65 Z232 65)⟩,⟨Z1141,Z5135,Z1141,Z1141⟩,⟨(R u34 Z2144 34),(R (R Z5816 u38 38) u102 102),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2978,(R Z6680 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z411 1),Z3882,(R Z7655 u44 44),(R u1 Z411 1)⟩,⟨Z1377,(R Z5360 u86 86),Z1377,Z1377⟩,⟨(R Z2374 u38 38),Z6054,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3120,Z6806,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4873 u38 38) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1511,(R Z5525 u106 106),Z1511,Z1511⟩,⟨(R u113 Z2623 113),(R Z6250 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3252 127),Z6962,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,Z7144,(R u65 Z66 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5032 u76 76) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1893 u33 33) u38 38),Z5731,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2850 127),(R Z6528 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,Z3756,Z7453,Z275⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5157 u38 38) u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨(R Z3012 u106 106),Z6707,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z460,(R Z4740 u76 76),(R Z7702 u94 94),Z460⟩,⟨(R u20 Z1402 20),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6087,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3165 127),(R Z6833 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z683,(R Z4918 u76 76),Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5558 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2666 20),Z6318,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨(R u63 Z3271 63),(R Z6990 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,Z7169,(R u65 Z127 65)⟩,⟨Z961,(R Z5074 u86 86),Z961,Z961⟩,⟨(R u104 Z2007 104),(R (R Z5770 u106 106) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2892 88),Z6600,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,Z7488,(R u79 Z328 79)⟩,⟨(R Z1285 u81 81),(R Z5187 u112 112),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2303,Z5968,Z2303,Z2303⟩,⟨(R u127 Z3051 127),Z6728,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z7788 u44 44),(R Z506 u76 76)⟩,⟨Z1433,(R Z5411 u86 86),Z1433,Z1433⟩,⟨(R u113 Z2527 113),Z6122,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3200,(R Z6877 u44 44),Z3200,Z3200⟩⟩,⟨⟨Z712,(R (R Z4962 u76 76) u112 112),Z712,Z712⟩,⟨(R Z1655 u94 94),(R (R (R Z5621 u38 38) u102 102) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2706 49),Z6416,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3322,Z7055,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3642,Z7342,(R Z190 u84 84)⟩,⟨Z1046,Z5105,Z1046,Z1046⟩,⟨Z2084,(R (R Z5795 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u49 Z2930 49),(R Z6656 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3848,Z7622,(R (R Z379 u24 24) u40 40)⟩,⟨(R u82 Z1323 82),(R (R Z5336 u86 86) u112 112),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨Z3099,Z6764,Z3099,Z3099⟩⟩,⟨⟨(R Z562 u76 76),Z4839,Z7849,(R Z562 u76 76)⟩,⟨Z1493,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1493,Z1493⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6155,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R Z3229 u94 94),Z6900,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4984 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1791 u33 33),(R Z5659 u112 112),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2762,(R Z6450 u94 94),Z2762,Z2762⟩,⟨Z3395,Z7079,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7116,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R (R Z5017 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1852,Z5714,Z1852,Z1852⟩,⟨(R u63 Z2815 63),(R Z6512 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,(R Z7423 u94 94),(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R (R Z5139 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u34 Z2154 34),Z5835,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2987,(R Z6686 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z423 1),(R Z4273 u86 86),Z7674,(R u1 Z423 1)⟩,⟨Z1388,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1388,Z1388⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6059 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3124,Z6817,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4894 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R Z5535 u106 106),Z1515,Z1515⟩,⟨(R u113 Z2634 113),Z6272,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3256 127),Z6970,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,Z7151,(R u1 Z89 1)⟩,⟨(R u82 Z910 82),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1911,Z5746,Z1911,Z1911⟩,⟨Z2860,Z6572,Z2860,Z2860⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3761,(R Z7463 u44 44),(R (R Z296 u86 86) u102 102)⟩,⟨Z1236,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1236,Z1236⟩,⟨Z2238,Z5872,Z2238,Z2238⟩,⟨(R Z3016 u106 106),Z6712,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z471,(R Z4749 u76 76),(R Z7711 u94 94),Z471⟩,⟨Z1406,(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),Z1406,Z1406⟩,⟨(R (R Z2479 u40 40) u44 44),Z6092,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3182,(R Z6837 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z690,(R (R Z4939 u76 76) u86 86),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5581 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2681,(R Z6332 u44 44),Z2681,Z2681⟩,⟨(R u127 Z3291 127),Z7015,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7295,Z141⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5078 u86 86),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2029,(R Z5775 u112 112),Z2029,Z2029⟩,⟨(R u104 Z2899 104),(R Z6611 u44 44),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3820,(R Z7579 u94 94),(R u79 Z341 79)⟩,⟨Z1291,Z5191,Z1291,Z1291⟩,⟨Z2326,(R Z5987 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6733,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4795 u86 86) u112 112),Z7795,(R Z510 u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5415 u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),(R Z6127 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3208,Z6882,Z3208,Z3208⟩⟩,⟨⟨(R Z720 u94 94),(R Z4968 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5629,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u49 Z2719 49),(R Z6430 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z194,Z3649,(R Z7350 u94 94),Z194⟩,⟨Z1064,Z5112,Z1064,Z1064⟩,⟨(R Z2105 u33 33),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2946 113),Z6663,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3861,Z7628,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u82 Z1334 82),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2349,Z6024,Z2349,Z2349⟩,⟨Z3107,Z6775,Z3107,Z3107⟩⟩,⟨⟨Z577,Z4848,Z577,Z577⟩,⟨(R Z1497 u94 94),(R (R Z5480 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,Z6160,Z2594,Z2594⟩,⟨(R u63 Z3235 63),(R Z6927 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4990 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z5668 u112 112),Z1808,Z1808⟩,⟨(R Z2776 u38 38),Z6470,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3417,(R Z7096 u94 94),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,Z7103,(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R Z5001 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R (R Z5677 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2790,(R Z6476 u44 44),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z207 1),Z3665,(R Z7389 u44 44),(R u1 Z207 1)⟩,⟨(R Z1075 u81 81),(R Z5123 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2130 u106 106),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),Z6670,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3873,(R Z7634 u94 94),(R u104 Z394 104)⟩,⟨Z1364,(R Z5351 u86 86),Z1364,Z1364⟩,⟨Z2358,Z6031,Z2358,Z2358⟩,⟨Z3113,Z6784,Z3113,Z3113⟩⟩,⟨⟨(R Z589 u44 44),Z4862,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,(R (R Z5512 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2606 49),Z6168,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3242 63),Z6934,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3522,(R (R Z7123 u44 44) u94 94),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u15 Z765 15),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1863 104),(R (R Z5719 u38 38) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2834 127),(R Z6520 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z261,Z3735,Z7432,Z261⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨(R Z2210 u44 44),(R (R Z5847 u106 106) u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2992,Z6695,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z7681 u44 44),(R u65 Z441 65)⟩,⟨Z1394,(R Z5371 u86 86),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6078,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),(R Z6824 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4902,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,Z5550,Z1520,Z1520⟩,⟨Z2652,Z6284,Z2652,Z2652⟩,⟨Z3264,Z6979,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z7162,(R u1 Z103 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5049 u76 76),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1922 u102 102),(R (R (R Z5754 u38 38) u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6584 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3767,Z7478,(R u15 Z305 15)⟩,⟨Z1262,Z5169,Z1262,Z1262⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5935 u44 44),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3025 63),Z6719,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z481,Z4765,(R (R Z7726 u44 44) u94 94),Z481⟩,⟨(R u20 Z1411 20),(R (R Z5397 u86 86) u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2515 49),Z6100,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3190,(R Z6858 u44 44),Z3190,Z3190⟩⟩,⟨⟨Z696,(R (R Z4944 u76 76) u86 86),Z696,Z696⟩,⟨(R Z1628 u24 24),Z5598,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2695 u84 84),Z6346,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨(R u127 Z3299 127),Z7031,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3620,(R Z7321 u94 94),(R u20 Z158 20)⟩,⟨(R u20 Z990 20),(R Z5085 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5785 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6620,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z354,Z3829,(R Z7586 u94 94),Z354⟩,⟨Z1300,(R (R Z5323 u86 86) u112 112),Z1300,Z1300⟩,⟨Z2331,Z6000,Z2331,Z2331⟩,⟨Z3082,Z6740,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z525 15),(R Z4822 u112 112),Z7840,(R u15 Z525 15)⟩,⟨Z1465,(R (R Z5455 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6140,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3217,Z6889,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z727 15),(R Z4974 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R Z5649 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6440,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3375,Z7067,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R Z7107 u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R (R Z5005 u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 Z1822 34),(R Z5702 u112 112),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6490,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,Z7395,(R u65 Z225 65)⟩,⟨Z1096,(R (R Z5129 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2135,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2135,Z2135⟩,⟨Z2966,(R Z6676 u44 44),Z2966,Z2966⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3879,(R Z7640 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1371,(R Z5355 u86 86),Z1371,Z1371⟩,⟨Z2367,Z6043,Z2367,Z2367⟩,⟨Z3117,Z6790,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,Z5521,Z1508,Z1508⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3249 127),Z6945,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R Z7127 u94 94),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R (R Z5723 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R Z6525 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3742,(R Z7441 u94 94),(R Z271 u38 38)⟩,⟨(R u88 Z1228 88),(R Z5153 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2218,(R Z5853 u112 112),Z2218,Z2218⟩,⟨Z3004,Z6703,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4735 u76 76) u86 86),Z7686,(R u65 Z450 65)⟩,⟨(R u20 Z1399 20),(R Z5379 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6083 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),Z6828,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4911 u76 76),Z671,Z671⟩,⟨Z1525,(R (R (R Z5555 u38 38) u102 102) u112 112),Z1525,Z1525⟩,⟨(R u20 Z2657 20),Z6292,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨(R u63 Z3268 63),(R (R Z6987 u44 44) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R Z7166 u44 44),(R u65 Z117 65)⟩,⟨Z936,(R (R Z5053 u76 76) u112 112),Z936,Z936⟩,⟨(R Z2002 u40 40),(R (R Z5760 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2888 104),Z6595,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3774,Z7485,(R u15 Z317 15)⟩,⟨Z1268,(R Z5176 u106 106),Z1268,Z1268⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5959,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3045 127),Z6725,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z485,(R Z4787 u86 86),(R Z7730 u94 94),Z485⟩,⟨Z1421,(R (R Z5402 u86 86) u106 106),Z1421,Z1421⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6112,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3196,Z6873,Z3196,Z3196⟩⟩,⟨⟨Z706,(R (R Z4951 u76 76) u86 86),Z706,Z706⟩,⟨(R u88 Z1649 88),Z5615,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2699 u84 84),(R Z6405 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3319,Z7035,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z163,Z3637,(R Z7338 u44 44),Z163⟩,⟨Z1025,(R (R Z5093 u38 38) u102 102),Z1025,Z1025⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R (R Z5792 u38 38) u102 102) u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u49 Z2920 49),Z6628,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3842,Z7604,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1309 u18 18),(R Z5330 u86 86),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2341,(R Z6011 u44 44),Z2341,Z2341⟩,⟨(R Z3095 u44 44),Z6745,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4834 u112 112),(R Z7846 u44 44),(R u79 Z555 79)⟩,⟨Z1490,(R Z5469 u112 112),Z1490,Z1490⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6150 u44 44),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R Z3226 u94 94),Z6897,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4981 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1787 u33 33),(R (R Z5654 u38 38) u102 102),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2745 113),Z6444,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3392,Z7074,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7113 u44 44),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z5011 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1849 104),Z5706,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 Z2808 63),(R Z6503 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,Z7420,(R u65 Z233 65)⟩,⟨Z1148,Z5136,Z1148,Z1148⟩,⟨(R u34 Z2145 34),(R (R Z5819 u106 106) u112 112),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2981,(R Z6682 u44 44),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),Z3883,Z7657,(R u1 Z414 1)⟩,⟨Z1381,(R Z5361 u86 86),Z1381,Z1381⟩,⟨Z2384,Z6055,Z2384,Z2384⟩,⟨Z3121,(R Z6807 u94 94),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4874 u38 38) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1512,Z5531,Z1512,Z1512⟩,⟨(R u113 Z2624 113),(R Z6252 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3253 127),(R Z6966 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3543,(R Z7147 u44 44),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5033 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5736 u106 106),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u127 Z2852 127),(R Z6531 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z3758,Z7458,Z284⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2229,(R Z5869 u112 112),Z2229,Z2229⟩,⟨Z3013,Z6708,Z3013,Z3013⟩⟩,⟨⟨Z462,(R Z4741 u76 76),(R Z7703 u94 94),Z462⟩,⟨(R u20 Z1403 20),(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6088,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z6834 u44 44) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z685,(R Z4919 u76 76),Z685,Z685⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5559 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2667 20),Z6319,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨(R u63 Z3272 63),(R Z6991 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3604,Z7170,(R u65 Z128 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5075 u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2009 104),(R Z5772 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6607,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3814,(R Z7567 u94 94),(R u79 Z334 79)⟩,⟨(R Z1286 u81 81),(R Z5188 u112 112),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2312,Z5980,Z2312,Z2312⟩,⟨(R u127 Z3056 127),Z6729,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4792 u86 86) u106 106),(R Z7789 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5412 u86 86) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),Z6124,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3201,Z6878,Z3201,Z3201⟩⟩,⟨⟨Z715,(R Z4963 u76 76),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5622 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6419,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3323,Z7056,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3644,(R Z7344 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1048,(R (R Z5106 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2095,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2095,Z2095⟩,⟨(R u49 Z2932 49),Z6659,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3854,(R Z7624 u44 44),(R u88 Z382 88)⟩,⟨Z1324,(R Z5339 u86 86),Z1324,Z1324⟩,⟨Z2345,Z6019,Z2345,Z2345⟩,⟨Z3100,Z6767,Z3100,Z3100⟩⟩,⟨⟨Z567,(R (R Z4840 u38 38) u102 102),Z7850,Z567⟩,⟨(R Z1494 u94 94),(R (R (R Z5477 u38 38) u102 102) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),Z6156,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3232 63),Z6917,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4987 u76 76) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1796,Z5660,Z1796,Z1796⟩,⟨Z2768,(R Z6452 u94 94),Z2768,Z2768⟩,⟨Z3397,Z7080,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,Z7117,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z5019 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1853,Z5715,Z1853,Z1853⟩,⟨(R u63 Z2823 63),(R (R Z6514 u44 44) u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z244,Z3719,Z7426,Z244⟩,⟨(R u88 Z1158 88),Z5140,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2155,(R Z5841 u106 106),Z2155,Z2155⟩,⟨Z2988,(R Z6687 u44 44),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4277 u38 38) u86 86) u102 102),Z7677,(R u1 Z426 1)⟩,⟨Z1389,(R Z5365 u86 86),Z1389,Z1389⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6060 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3125 63),(R Z6818 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4898 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z5538 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R Z6276 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3257 127),(R Z6971 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,(R Z7158 u44 44),(R u1 Z90 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z5039 u76 76) u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1912,(R Z5748 u112 112),Z1912,Z1912⟩,⟨Z2870,Z6579,Z2870,Z2870⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3762,Z7464,(R (R Z297 u86 86) u102 102)⟩,⟨Z1242,(R (R Z5162 u38 38) u102 102),Z1242,Z1242⟩,⟨Z2240,Z5882,Z2240,Z2240⟩,⟨(R Z3017 u106 106),Z6713,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z472,(R Z4750 u76 76),(R Z7720 u94 94),Z472⟩,⟨Z1407,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2509 49),Z6094,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3184,(R Z6838 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z691,(R (R Z4940 u76 76) u86 86),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5583 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2684,Z6336,Z2684,Z2684⟩,⟨(R u127 Z3292 127),Z7026,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z146,Z3616,(R Z7296 u94 94),Z146⟩,⟨(R Z969 u81 81),(R (R (R Z5079 u38 38) u86 86) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2062 104),(R Z5779 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6612 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R Z7580 u94 94),(R u79 Z343 79)⟩,⟨Z1292,Z5192,Z1292,Z1292⟩,⟨Z2327,(R Z5988 u94 94),Z2327,Z2327⟩,⟨(R u127 Z3063 127),Z6735,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4797 u86 86),(R Z7811 u44 44),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5417 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R Z6128 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3209,Z6883,Z3209,Z3209⟩⟩,⟨⟨(R Z721 u94 94),(R Z4969 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R Z5636 u106 106),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u113 Z2727 113),(R Z6432 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3327,(R Z7063 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,(R Z7351 u94 94),(R u1 Z195 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5114,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2107 u33 33),(R (R (R Z5800 u38 38) u102 102) u106 106),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2947 113),Z6664,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,Z3863,Z7629,Z390⟩,⟨(R Z1337 u94 94),(R (R Z5345 u86 86) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2351,Z6026,Z2351,Z2351⟩,⟨Z3108,Z6777,Z3108,Z3108⟩⟩,⟨⟨Z579,(R (R Z4850 u38 38) u102 102),Z579,Z579⟩,⟨Z1499,Z5486,Z1499,Z1499⟩,⟨(R u49 Z2595 49),Z6162,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3237 63),Z6929,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4992 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z5670,Z1809,Z1809⟩,⟨(R Z2777 u38 38),Z6472,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3418,Z7098,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z7104,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R Z5002 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R (R Z5678 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2800 u102 102),Z6480,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,(R Z7390 u44 44),(R u1 Z211 1)⟩,⟨Z1084,Z5125,Z1084,Z1084⟩,⟨(R Z2131 u106 106),(R (R Z5810 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z6672,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3874,(R Z7637 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,(R Z5352 u86 86),Z1366,Z1366⟩,⟨Z2360,Z6032,Z2360,Z2360⟩,⟨Z3114,Z6785,Z3114,Z3114⟩⟩,⟨⟨(R Z590 u44 44),(R Z4864 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1505,(R Z5514 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2607 49),Z6234,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3244 63),Z6938,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R Z7124 u94 94),(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1864,(R (R Z5720 u38 38) u102 102),Z1864,Z1864⟩,⟨(R u127 Z2837 127),(R Z6521 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z268,Z3737,Z7433,Z268⟩,⟨(R u88 Z1216 88),Z5147,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2212 u44 44),(R (R Z5848 u106 106) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2995,Z6696,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4613 u38 38) u102 102),Z7683,(R u65 Z446 65)⟩,⟨(R u20 Z1396 20),(R Z5372 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6079,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),Z6825,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4905 u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1521,(R (R Z5551 u38 38) u102 102),Z1521,Z1521⟩,⟨Z2653,Z6286,Z2653,Z2653⟩,⟨(R u63 Z3265 63),Z6980,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R Z7163 u44 44),(R u1 Z104 1)⟩,⟨Z917,(R Z5050 u76 76),Z917,Z917⟩,⟨Z1923,(R (R (R Z5757 u38 38) u102 102) u112 112),Z1923,Z1923⟩,⟨(R (R Z2884 u24 24) u40 40),Z6587,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R Z7480 u44 44),(R u15 Z308 15)⟩,⟨Z1264,Z5171,Z1264,Z1264⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5942,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3030 63),(R Z6720 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z482,Z4767,(R Z7727 u94 94),Z482⟩,⟨(R u20 Z1412 20),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2517 49),Z6106,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3191,Z6861,Z3191,Z3191⟩⟩,⟨⟨Z697,(R (R (R Z4945 u76 76) u86 86) u106 106),Z697,Z697⟩,⟨Z1629,(R (R Z5599 u38 38) u102 102),Z1629,Z1629⟩,⟨(R Z2696 u84 84),Z6347,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨(R Z3316 u112 112),Z7032,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z159,Z3632,Z7330,Z159⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R Z5087 u86 86),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5788,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2912,Z6623,Z2912,Z2912⟩⟩,⟨⟨Z364,Z3830,(R Z7587 u94 94),Z364⟩,⟨Z1301,(R Z5327 u86 86),Z1301,Z1301⟩,⟨Z2338,Z6007,Z2338,Z2338⟩,⟨Z3086,Z6742,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4825,Z7841,(R u15 Z531 15)⟩,⟨Z1470,Z5456,Z1470,Z1470⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6146,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3220,(R Z6890 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4975 u76 76) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1771,Z5650,Z1771,Z1771⟩,⟨(R u113 Z2739 113),Z6441,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3376,Z7069,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3455,Z7109,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z753 79),(R (R Z5008 u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,(R Z5703 u112 112),Z1828,Z1828⟩,⟨(R (R Z2804 u86 86) u102 102),Z6492,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z7397,(R u65 Z226 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5130,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u34 Z2141 34),(R (R Z5814 u38 38) u102 102),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2976,(R Z6678 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z406,Z3880,(R Z7641 u94 94),Z406⟩,⟨Z1375,(R (R Z5356 u86 86) u106 106),Z1375,Z1375⟩,⟨(R Z2369 u38 38),Z6051,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3118,Z6791,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4870 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,Z5522,Z1509,Z1509⟩,⟨(R u113 Z2621 113),Z6246,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3250 127),Z6959,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R Z7140 u44 44),(R u65 Z63 65)⟩,⟨(R u79 Z787 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1886,(R (R Z5724 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R Z6526 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3745,(R Z7442 u94 94),(R Z272 u38 38)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5155,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2219,(R Z5863 u112 112),Z2219,Z2219⟩,⟨Z3006,Z6704,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z452 65),(R Z4737 u76 76),Z7687,(R u65 Z452 65)⟩,⟨Z1400,(R Z5380 u86 86),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6084 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),(R Z6830 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R (R (R Z4912 u38 38) u76 76) u102 102),Z676,Z676⟩,⟨Z1553,(R (R Z5556 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2664,Z6304,Z2664,Z2664⟩,⟨(R u63 Z3269 63),(R Z6988 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z7167,(R u65 Z118 65)⟩,⟨Z937,(R Z5054 u76 76),Z937,Z937⟩,⟨(R u104 Z2004 104),Z5763,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2889 88),Z6596,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,Z7486,(R u15 Z318 15)⟩,⟨(R Z1282 u81 81),(R Z5177 u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨(R u127 Z3049 127),(R Z6726 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z491,(R Z4788 u86 86),(R Z7731 u94 94),Z491⟩,⟨Z1424,(R (R Z5404 u86 86) u112 112),Z1424,Z1424⟩,⟨(R u113 Z2525 113),Z6118,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3197,(R Z6875 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z708,(R Z4956 u76 76),Z708,Z708⟩,⟨(R u88 Z1650 88),(R (R Z5617 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2700,(R Z6407 u94 94),Z2700,Z2700⟩,⟨Z3320,Z7036,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3639,Z7340,(R (R Z188 u76 76) u84 84)⟩,⟨Z1038,Z5103,Z1038,Z1038⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R Z5793 u38 38) u102 102),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u49 Z2921 49),(R Z6654 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3845,Z7611,(R (R Z377 u24 24) u40 40)⟩,⟨(R u82 Z1316 82),(R (R (R Z5331 u38 38) u86 86) u102 102),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2342,(R Z6012 u44 44),Z2342,Z2342⟩,⟨(R Z3096 u44 44),Z6746,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4835,(R Z7847 u44 44),(R u79 Z556 79)⟩,⟨Z1491,Z5471,Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R Z6151 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R Z3227 u94 94),Z6898,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1788 u33 33),Z5655,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2750,Z6446,Z2750,Z2750⟩,⟨Z3393,(R Z7077 u44 44),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7114,(R u65 Z23 65)⟩,⟨Z758,(R (R (R Z5012 u38 38) u76 76) u102 102),Z758,Z758⟩,⟨(R u104 Z1850 104),Z5707,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2811 63),(R Z6504 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,Z7421,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z5137,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,(R Z5824 u112 112),Z2146,Z2146⟩,⟨Z2984,(R Z6683 u44 44),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R Z7662 u44 44),(R u1 Z415 1)⟩,⟨Z1382,(R Z5362 u86 86),Z1382,Z1382⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6056,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3122,Z6812,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4875 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,Z5532,Z1513,Z1513⟩,⟨(R u113 Z2632 113),Z6260,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3254 127),Z6968,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3553,Z7149,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5034 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z5737 u106 106),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2855,(R Z6532 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),Z3759,Z7459,(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5159 u38 38) u102 102),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2236,(R Z5870 u112 112),Z2236,Z2236⟩,⟨(R Z3014 u106 106),Z6710,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z463,(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z7704 u94 94),Z463⟩,⟨Z1404,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1404,Z1404⟩,⟨(R Z2477 u44 44),Z6090,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3175,(R Z6835 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z688,(R Z4920 u76 76),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5568 u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2668,Z6328,Z2668,Z2668⟩,⟨(R u63 Z3273 63),Z7006,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7171,(R u65 Z129 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5076 u86 86),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2010 104),(R Z5773 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2897 104),Z6608,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R Z7573 u44 44),(R u79 Z335 79)⟩,⟨(R Z1287 u81 81),(R Z5189 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2317,Z5984,Z2317,Z2317⟩,⟨(R u127 Z3057 127),Z6730,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4793 u86 86),(R Z7790 u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1442 u84 84),(R (R Z5413 u86 86) u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2530 113),(R Z6125 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3202,Z6880,Z3202,Z3202⟩⟩,⟨⟨(R Z718 u94 94),(R Z4966 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5623 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6420,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3324,(R Z7057 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3645,(R (R Z7348 u44 44) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1049,(R Z5108 u106 106),Z1049,Z1049⟩,⟨Z2096,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2096,Z2096⟩,⟨(R u113 Z2940 113),Z6660,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3858,(R Z7625 u44 44),(R u104 Z383 104)⟩,⟨(R u82 Z1328 82),(R Z5340 u86 86),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2347,Z6020,Z2347,Z2347⟩,⟨Z3105,(R Z6768 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z568,Z4841,Z7851,Z568⟩,⟨(R Z1495 u94 94),(R (R Z5478 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6158,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3233 63),Z6920,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4988 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,Z5661,Z1797,Z1797⟩,⟨(R Z2774 u38 38),Z6460,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3399,Z7081,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3515,(R Z7119 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z762 15),(R Z5020 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1854,Z5716,Z1854,Z1854⟩,⟨(R u63 Z2824 63),(R (R Z6515 u44 44) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z247,Z3722,Z7428,Z247⟩,⟨(R u88 Z1159 88),(R Z5141 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u34 Z2156 34),(R (R Z5843 u106 106) u112 112),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2989,(R Z6688 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4285 u86 86) u106 106),(R Z7678 u44 44),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z5366 u86 86) u106 106),Z1390,Z1390⟩,⟨(R (R Z2399 u102 102) u106 106),Z6067,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3127 63),Z6820,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4899 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1517,Z5541,Z1517,Z1517⟩,⟨(R u113 Z2636 113),Z6279,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3258 127),Z6976,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,Z7159,(R u1 Z91 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R Z5040 u76 76) u106 106),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1918 u102 102),(R Z5749 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u40 40),Z6580,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3763,Z7465,(R (R Z298 u86 86) u102 102)⟩,⟨Z1257,(R (R Z5163 u38 38) u102 102),Z1257,Z1257⟩,⟨Z2241,Z5890,Z2241,Z2241⟩,⟨Z3018,Z6715,Z3018,Z3018⟩⟩,⟨⟨Z475,Z4758,(R Z7722 u94 94),Z475⟩,⟨(R u20 Z1408 20),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2510 49),Z6095,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3185,(R Z6851 u44 44),Z3185,Z3185⟩⟩,⟨⟨Z693,(R (R Z4941 u76 76) u86 86),Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5587,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2687,Z6338,Z2687,Z2687⟩,⟨(R u127 Z3294 127),(R Z7028 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3617,Z7299,(R u20 Z147 20)⟩,⟨(R u20 Z978 20),(R Z5080 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2063 104),Z5781,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 Z2902 104),Z6615,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,(R (R Z7583 u44 44) u94 94),(R u79 Z346 79)⟩,⟨Z1294,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1294,Z1294⟩,⟨Z2328,Z5995,Z2328,Z2328⟩,⟨Z3068,Z6736,Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4798 u86 86),Z7817,Z512⟩,⟨Z1447,(R (R Z5422 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6135,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4970 u38 38) u76 76) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R Z5643 u112 112),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u113 Z2731 113),Z6435,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3352,Z7064,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3654,(R Z7352 u94 94),(R u1 Z200 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5115,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2108 u33 33),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2952 113),Z6666,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3864,Z7630,(R u88 Z391 88)⟩,⟨Z1341,(R Z5346 u86 86),Z1341,Z1341⟩,⟨Z2352,Z6027,Z2352,Z2352⟩,⟨Z3109,Z6780,Z3109,Z3109⟩⟩,⟨⟨Z586,Z4857,Z586,Z586⟩,⟨Z1501,(R Z5504 u112 112),Z1501,Z1501⟩,⟨(R u49 Z2596 49),Z6163,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3238 63),Z6930,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1812,Z5671,Z1812,Z1812⟩,⟨(R Z2778 u38 38),(R Z6473 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3420,Z7099,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z7105,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R (R Z5679 u38 38) u102 102),Z1818,Z1818⟩,⟨(R Z2801 u86 86),Z6484,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,(R Z7391 u44 44),(R u1 Z213 1)⟩,⟨Z1085,Z5127,Z1085,Z1085⟩,⟨(R Z2133 u106 106),(R (R (R Z5811 u38 38) u102 102) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2961,(R Z6674 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u104 Z397 104),Z3875,(R (R Z7638 u44 44) u94 94),(R u104 Z397 104)⟩,⟨Z1369,(R Z5353 u86 86),Z1369,Z1369⟩,⟨Z2361,Z6038,Z2361,Z2361⟩,⟨Z3115,(R Z6788 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R Z591 u44 44),Z4866,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1506,(R Z5517 u112 112),Z1506,Z1506⟩,⟨(R u49 Z2608 49),Z6236,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3247 63),(R Z6941 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3525,(R Z7125 u94 94),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1868 u98 98),(R (R (R Z5721 u38 38) u102 102) u112 112),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u127 Z2840 127),(R Z6522 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3739,(R Z7436 u94 94),(R Z269 u38 38)⟩,⟨(R u88 Z1217 88),(R (R Z5148 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2214 u44 44),(R (R Z5849 u106 106) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2998,Z6700,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4617 u38 38) u102 102),Z7684,(R u65 Z447 65)⟩,⟨Z1397,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6080,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),Z6826,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4908 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1522,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1522,Z1522⟩,⟨(R u20 Z2654 20),Z6288,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u63 Z3266 63),Z6981,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R Z7164 u44 44),(R u65 Z115 65)⟩,⟨(R u20 Z922 20),(R (R Z5051 u76 76) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1977,(R (R Z5758 u38 38) u102 102),Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),Z6588,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R Z7481 u44 44),(R u15 Z309 15)⟩,⟨Z1265,(R Z5173 u106 106),Z1265,Z1265⟩,⟨(R (R Z2292 u76 76) u106 106),Z5955,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3036 63),Z6722,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z483,(R Z4785 u86 86),(R Z7728 u94 94),Z483⟩,⟨Z1413,(R (R Z5400 u86 86) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2518 49),Z6108,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3194,Z6862,Z3194,Z3194⟩⟩,⟨⟨Z702,(R (R (R Z4948 u76 76) u86 86) u112 112),Z702,Z702⟩,⟨(R Z1630 u24 24),Z5606,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2697 u84 84),Z6348,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3317,Z7033,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3633,Z7331,(R u20 Z160 20)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5090,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u49 Z2914 49),Z6624,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3831,(R Z7600 u44 44),(R Z374 u24 24)⟩,⟨Z1304,(R Z5328 u86 86),Z1304,Z1304⟩,⟨Z2339,Z6008,Z2339,Z2339⟩,⟨(R Z3092 u44 44),(R Z6743 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4827,Z7842,(R u79 Z550 79)⟩,⟨Z1471,Z5463,Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z6147,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3224,Z6895,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z730 15),(R Z4976 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1783,Z5652,Z1783,Z1783⟩,⟨(R u113 Z2743 113),Z6442,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3378,Z7070,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7110,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z5009 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z1834 34),(R Z5704 u112 112),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6499 u94 94),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,(R Z7412 u94 94),(R u65 Z227 65)⟩,⟨Z1129,(R Z5134 u112 112),Z1129,Z1129⟩,⟨Z2142,(R (R Z5815 u38 38) u102 102),Z2142,Z2142⟩,⟨Z2977,(R Z6679 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R Z7642 u94 94),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z5359 u86 86) u112 112),Z1376,Z1376⟩,⟨(R Z2370 u38 38),Z6052,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3119,Z6792,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,(R (R Z5523 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z6248,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3251 127),(R Z6960 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3539,Z7142,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z792 79),(R Z5031 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5730,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u127 Z2849 127),(R Z6527 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3746,(R Z7443 u94 94),(R Z273 u38 38)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5156,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2223,(R Z5864 u112 112),Z2223,Z2223⟩,⟨Z3009,Z6706,Z3009,Z3009⟩⟩,⟨⟨Z459,(R Z4738 u76 76),(R (R Z7700 u44 44) u94 94),Z459⟩,⟨Z1401,(R Z5381 u86 86),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6086,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),(R Z6831 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,(R (R Z4917 u76 76) u112 112),Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5557 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2665 20),(R Z6308 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨(R u63 Z3270 63),(R Z6989 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7168,(R u65 Z126 65)⟩,⟨Z960,(R Z5055 u76 76),Z960,Z960⟩,⟨(R u104 Z2006 104),(R Z5769 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2891 104),Z6599,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3810,Z7487,(R u15 Z320 15)⟩,⟨(R Z1283 u81 81),(R Z5179 u112 112),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2300,Z5967,Z2300,Z2300⟩,⟨(R u127 Z3050 127),Z6727,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z502,(R Z4789 u86 86),(R Z7732 u94 94),Z502⟩,⟨Z1427,(R (R Z5408 u86 86) u112 112),Z1427,Z1427⟩,⟨(R u113 Z2526 113),Z6120,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3198,(R Z6876 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z710,(R (R (R Z4957 u38 38) u76 76) u102 102),Z710,Z710⟩,⟨(R u88 Z1652 88),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2701 49),(R Z6408 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3321,Z7053,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3641,Z7341,(R Z189 u76 76)⟩,⟨Z1045,Z5104,Z1045,Z1045⟩,⟨Z2083,(R (R Z5794 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z6655 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3847,Z7621,(R (R Z378 u24 24) u40 40)⟩,⟨(R u82 Z1322 82),(R (R Z5333 u86 86) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2343,Z6015,Z2343,Z2343⟩,⟨(R Z3097 u44 44),Z6747,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4836,(R Z7848 u44 44),(R u79 Z557 79)⟩,⟨Z1492,(R (R Z5473 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2569 113),(R Z6152 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3228 u94 94),Z6899,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4983 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u33 33),(R Z5656 u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2753,Z6448,Z2753,Z2753⟩,⟨Z3394,Z7078,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7115,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R (R Z5014 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1851 104),(R (R Z5708 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2814 63),(R Z6511 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3716,Z7422,(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z5138,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u34 Z2153 34),(R Z5828 u112 112),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2986,(R Z6684 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z420 1),Z3886,(R Z7673 u44 44),(R u1 Z420 1)⟩,⟨Z1387,(R Z5363 u86 86),Z1387,Z1387⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6058 u94 94),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3123,Z6816,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z645 79),(R Z4887 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R (R Z5533 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2633 113),Z6264,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3255 127),Z6969,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3557,Z7150,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5037 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1897 u33 33),Z5744,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2859,Z6571,Z2859,Z2859⟩⟩,⟨⟨(R Z295 u102 102),Z3760,Z7460,(R Z295 u102 102)⟩,⟨Z1235,(R (R Z5160 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2237,(R Z5871 u112 112),Z2237,Z2237⟩,⟨(R Z3015 u106 106),Z6711,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z465,(R (R Z4744 u76 76) u106 106),(R Z7709 u94 94),Z465⟩,⟨(R u20 Z1405 20),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2478 u40 40),Z6091,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3177,(R Z6836 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z689,(R (R Z4938 u76 76) u86 86),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5569 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2678,(R Z6330 u44 44),Z2678,Z2678⟩,⟨(R u63 Z3274 63),Z7008,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7172,(R u65 Z130 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5077 u86 86),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2013 104),Z5774,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2898 88),(R Z6610 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,Z7577,(R u79 Z340 79)⟩,⟨Z1288,Z5190,Z1288,Z1288⟩,⟨Z2318,(R Z5985 u94 94),Z2318,Z2318⟩,⟨(R u127 Z3061 127),Z6732,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4794 u86 86),Z7794,(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5414 u86 86) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),(R Z6126 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3203,Z6881,Z3203,Z3203⟩⟩,⟨⟨Z719,(R Z4967 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5624 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2713 49),Z6428,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3325,Z7060,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3647,(R Z7349 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1063,(R Z5111 u112 112),Z1063,Z1063⟩,⟨(R Z2104 u33 33),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2943 113),Z6662,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3860,(R Z7626 u44 44),(R u104 Z386 104)⟩,⟨(R u82 Z1329 82),(R Z5341 u86 86),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2348,Z6023,Z2348,Z2348⟩,⟨Z3106,(R Z6774 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z576,Z4846,Z7852,Z576⟩,⟨(R Z1496 u94 94),(R (R Z5479 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6159,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3234 63),(R Z6921 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4989 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,Z5662,Z1799,Z1799⟩,⟨Z2775,Z6464,Z2775,Z2775⟩,⟨Z3412,Z7095,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3517,(R Z7120 u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1861 104),(R (R Z5717 u38 38) u102 102),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2826 63),(R (R Z6516 u44 44) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z3724,(R Z7429 u44 44),Z249⟩,⟨(R u88 Z1161 88),(R Z5144 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R Z5845 u106 106),Z2189,Z2189⟩,⟨Z2990,Z6691,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z437 65),(R Z4396 u106 106),(R Z7679 u44 44),(R u65 Z437 65)⟩,⟨Z1392,(R (R Z5369 u86 86) u112 112),Z1392,Z1392⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6068,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),Z6821,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4900 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1518,(R (R Z5542 u38 38) u102 102),Z1518,Z1518⟩,⟨Z2645,Z6280,Z2645,Z2645⟩,⟨(R u127 Z3259 127),(R Z6977 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,Z7160,(R u1 Z92 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R Z5041 u76 76) u106 106),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1919 u102 102),Z5750,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u24 24),(R Z6582 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3764,Z7466,(R (R Z299 u86 86) u102 102)⟩,⟨Z1259,(R (R Z5164 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2276,Z5918,Z2276,Z2276⟩,⟨(R u63 Z3019 63),Z6716,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z478,(R (R Z4759 u38 38) u102 102),(R (R Z7724 u44 44) u94 94),Z478⟩,⟨(R u20 Z1409 20),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2511 49),Z6098,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3188,Z6854,Z3188,Z3188⟩⟩,⟨⟨Z694,(R (R Z4942 u76 76) u86 86),Z694,Z694⟩,⟨Z1606,(R Z5594 u112 112),Z1606,Z1606⟩,⟨Z2690,Z6343,Z2690,Z2690⟩,⟨(R u127 Z3295 127),(R Z7029 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3618,Z7304,(R u20 Z149 20)⟩,⟨(R u20 Z979 20),(R (R Z5081 u86 86) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2066 104),(R Z5783 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2903 88),Z6616,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z349,Z3827,(R Z7584 u94 94),Z349⟩,⟨Z1295,(R (R Z5320 u86 86) u106 106),Z1295,Z1295⟩,⟨Z2329,Z5996,Z2329,Z2329⟩,⟨Z3071,(R Z6737 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),Z4816,(R Z7836 u44 44),(R u15 Z518 15)⟩,⟨Z1452,Z5430,Z1452,Z1452⟩,⟨Z2541,Z6136,Z2541,Z2541⟩,⟨Z3214,Z6886,Z3214,Z3214⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4972 u76 76) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5647 u112 112),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2732 113),Z6436,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3355,Z7065,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3661,Z7386,(R u1 Z201 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5116,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2121,(R (R Z5802 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6667,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3866,Z7631,(R u104 Z392 104)⟩,⟨Z1343,(R (R Z5348 u86 86) u112 112),Z1343,Z1343⟩,⟨Z2354,Z6028,Z2354,Z2354⟩,⟨Z3111,Z6781,Z3111,Z3111⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4859 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1502,Z5506,Z1502,Z1502⟩,⟨(R u49 Z2597 49),Z6164,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3239 63),Z6931,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4998 u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1813,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1813,Z1813⟩,⟨(R Z2779 u38 38),(R Z6474 u44 44),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3432,Z7101,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33005 ok33005)
