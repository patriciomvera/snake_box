import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s23295 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116976278524854288) (lf 90117) (lf 90117)) (node (lf 129205167055019) (lf 109957605818420) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191327264458147414166) (lf 990896933999181884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1958111) (lf 1062968272469459012) (lf 1958111) (lf 1958111))) (node (node (lf 1206980094371930122) (lf 10201235480) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737953558553) (lf 1135026961187078234) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 120959097700444) (lf 942187) (lf 942187)) (lf 3162419)) (node (node (lf 14429659287) (lf 819740899725983772) (lf 14429659287) (lf 14429659287)) (node (lf 11806492703664705601568) (lf 1004418175557320724) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980484331) (lf 945837291111645204) (lf 16980484331) (lf 16980484331)) (lf 3539297)) (node (node (lf 8117414155484147122316) (lf 12885590080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663117) (lf 882810541734133802) (lf 1663117) (lf 1663117)) (node (lf 16577650871) (lf 7231925411090868355114) (lf 16577650871) (lf 16577650871)) (lf 548916))) (node (node (node (lf 1597579) (lf 13825064976) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 9150449851752004452406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978131) (lf 122610043617348) (lf 67626206978131) (lf 67626206978131)) (lf 17249018097)) (node (node (lf 13892706439) (lf 83569326587928) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 122604942196748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 882782497342259212) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 119307280507029) (lf 1134992876326518812) (lf 119307280507029) (lf 119307280507029)) (node (lf 55531042054213) (lf 122606955348004) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911055) (lf 972886381095862292) (lf 16040911055) (lf 16040911055)) (lf 3482023)) (node (node (lf 1564833) (lf 14362001492) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339913230) (lf 882803389875388466) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389615675) (lf 972888582132416562) (lf 8389615675) (lf 8389615675)) (lf 14631067738))) (node (node (node (lf 13221666949) (lf 131948911951888) (lf 13221666949) (lf 13221666949)) (node (lf 102816619585683) (lf 105559559405632) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 122608834904134) (lf 51133398294557) (lf 51133398294557)) (lf 3457297)) (node (node (lf 14161191059) (lf 900803493995544600) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504349) (lf 122610043158540) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642343) (lf 972886380558991372) (lf 66528037642343) (lf 66528037642343)) (lf 3244363)) (node (node (lf 14698111123) (lf 11677728814) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 122609640030244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986896947) (lf 107756703383588) (lf 7986896947) (lf 7986896947)) (lf 3539325)) (node (node (lf 4362346521) (lf 138554572243056) (lf 4362346521) (lf 4362346521)) (node (lf 63228026216531) (lf 107758515421240) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599005) (lf 990899676335603768) (lf 16980599005) (lf 16980599005)) (lf 107214598307894))) (node (node (node (lf 1006739467) (lf 6420169582758764707864) (lf 1006739467) (lf 1006739467)) (node (lf 11363464594523139899412) (lf 1135020364117311566) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 778331) (lf 118761350226002) (lf 778331) (lf 778331)) (lf 3490079)) (node (node (lf 83418980840616371454885892) (lf 10469670940) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1135012671898730652) (lf 105013293023252) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726059) (lf 882786895388786708) (lf 15906726059) (lf 15906726059)) (lf 3359063)) (node (node (lf 86322065875085) (lf 102266795671606) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 105015977410598) (lf 1663051) (lf 1663051)) (node (lf 16913465586) (lf 118761349333028) (lf 16913465586) (lf 16913465586)) (lf 83568521142296)) (node (node (lf 1315106070263537698) (lf 864791188308672564) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 46734814781461) (lf 12818645048) (lf 46734814781461) (lf 46734814781461)) (node (lf 974959) (lf 972886383780216892) (lf 974959) (lf 974959)) (lf 1080981571400237142)))) (node (node (node (node (lf 155659) (lf 819740897712504848) (lf 155659) (lf 155659)) (node (lf 1053944579064422562) (lf 119852807913524) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 136903762043081) (lf 1062954528037240892) (lf 136903762043081) (lf 136903762043081)) (node (lf 8658067569) (lf 990910678565617734) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537246853) (lf 131951596797976) (lf 10537246853) (lf 10537246853)) (node (lf 66524816023605) (lf 12818645087) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 1062972122370768988) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 14429642887) (lf 7600923335263932383260) (lf 14429642887) (lf 14429642887)) (node (lf 17248559265) (lf 990896931314827284) (lf 17248559265) (lf 17248559265)) (node (lf 1957999) (lf 1062930883168108564) (lf 1957999) (lf 1957999)) (lf 3178857)) (node (node (lf 270351) (lf 131954281152576) (lf 270351) (lf 270351)) (node (lf 1810629) (lf 945860936517435434) (lf 1810629) (lf 1810629)) (node (lf 1693423836756623464) (lf 846770195413827626) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 12483584058))) (node (node (node (lf 1089541) (lf 16107044880) (lf 1089541) (lf 1089541)) (node (lf 16107700398) (lf 981884780365381686) (lf 16107700398) (lf 16107700398)) (node (lf 121510733439131) (lf 107759119622212) (lf 121510733439131) (lf 121510733439131)) (lf 3219847)) (node (node (lf 1224996691971784716) (lf 819738700702728216) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916399583387) (lf 882782499154460684) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 846753699786440716) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 14563877013) (lf 9298140883638609985564) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115941660810297348) (lf 14965735460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974385) (lf 118757188763668) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 1564827) (lf 16643981396) (lf 1564827) (lf 1564827)) (node (lf 16040714439) (lf 118760075051058) (lf 16040714439) (lf 16040714439)) (node (lf 16980599019) (lf 882808885621522488) (lf 16980599019) (lf 16980599019)) (lf 16107462768))) (node (node (node (lf 1237127) (lf 864793387331960848) (lf 1237127) (lf 1237127)) (node (lf 1089973376418857106) (lf 981890278326222912) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057693) (lf 1004418179181199434) (lf 68725987057693) (lf 68725987057693)) (lf 3326229)) (node (node (lf 14161240211) (lf 1116976278525345816) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 105012756545548) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282160193960349040712) (lf 8707854071681992327180) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359055)) (node (node (lf 8043618171440365453450) (lf 12214255668) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 120959097602084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056435) (lf 6979780644) (lf 2056435) (lf 2056435)) (lf 3506559)) (node (node (lf 6510092321) (lf 95663954493486) (lf 6510092321) (lf 6510092321)) (node (lf 102158438002440724053245970) (lf 122608834625592) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249050813) (lf 990900775847247928) (lf 17249050813) (lf 17249050813)) (lf 107215269396544))) (node (node (node (lf 9597722763) (lf 7379400274593406222360) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 119853210615892) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 122609640210514) (lf 1827031) (lf 1827031)) (lf 3227941)) (node (node (lf 702645114753925252) (lf 131951865233436) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564735) (lf 846758100181942292) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 801722101290909716) (lf 16846250155) (lf 16846250155)) (lf 3359067)) (node (node (lf 88521223348365) (lf 12214599734) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175256455500754599946) (lf 108864469516326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 129756868476964) (lf 2023543) (lf 2023543)) (lf 13087506460)) (node (node (lf 30239724199943) (lf 1116992771199516724) (lf 30239724199943) (lf 30239724199943)) (node (lf 1761367) (lf 129749620613176) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 8117513251714218213436) (lf 2105595) (lf 2105595)) (lf 1135039060579942512)))) (node (node (node (node (lf 1204357) (lf 85768349646864) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 981902372551442484) (lf 1433647) (lf 1433647)) (node (lf 136354006221000) (lf 909834889686761540) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658034785) (lf 118761349513298) (lf 8658034785) (lf 8658034785))) (node (node (lf 3154255887) (lf 7084333434206809341976) (lf 3154255887) (lf 3154255887)) (node (lf 11511308769138242387992) (lf 105012755988492) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1990887) (lf 666609713080860684) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 31337759301653) (lf 8855301932278463594524) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 81370840555540) (lf 581699) (lf 581699)) (node (lf 7449960527) (lf 7748479269057321205780) (lf 7449960527) (lf 7449960527)) (lf 3178861)) (node (node (lf 778267) (lf 117661166649416) (lf 778267) (lf 778267)) (node (lf 1810573) (lf 1004423674591936554) (lf 1810573) (lf 1810573)) (node (lf 1693423836756508728) (lf 990889780730855474) (lf 1693423836756508728) (lf 1693423836756508728)) (lf 13423108168))) (node (node (node (lf 2483200005) (lf 864786790262095888) (lf 2483200005) (lf 2483200005)) (node (lf 63225878454323) (lf 864793389479493690) (lf 63225878454323) (lf 63225878454323)) (node (lf 9224371956933029675162) (lf 1004413780866187334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 3422724115) (lf 837753099212242968) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 1004411577950584844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676933) (lf 846753699786588172) (lf 15906676933) (lf 15906676933)) (lf 3342661)) (node (node (lf 3959660571) (lf 100067235512366) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 107758515421220) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657395039200723052) (lf 118758664650788) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539321)) (node (node (lf 1826967) (lf 138552827412566) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 1004423675128807474) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250203) (lf 118759872757816) (lf 16846250203) (lf 16846250203)) (lf 16913031292))) (node (node (node (lf 1253511) (lf 981890277923356688) (lf 1253511) (lf 1253511)) (node (lf 31339638579221) (lf 109957605916744) (lf 31339638579221) (lf 31339638579221)) (node (lf 12839492372788973043740) (lf 990902975072010314) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3490073)) (node (node (lf 29139004465171) (lf 1080947480969609240) (lf 29139004465171) (lf 29139004465171)) (node (lf 11658900734477227950108) (lf 105013292859412) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315742763) (lf 846758097832935444) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 33537050976269) (lf 13825065012) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490512069) (lf 14966128676) (lf 13490512069) (lf 13490512069)) (node (lf 16577880243) (lf 103361072824356) (lf 16577880243) (lf 16577880243)) (lf 1597456)) (node (node (lf 105563922071704) (lf 7600923345159537033262) (lf 105563922071704) (lf 105563922071704)) (node (lf 133605361344659) (lf 115461539381304) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445872513899808129212) (lf 120960775323704) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 119857706909780))) (node (node (node (lf 11476787339) (lf 702645111196188696) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 131948912312404) (lf 135801968418967) (lf 135801968418967)) (node (lf 12987084341976450695200) (lf 120960776134748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162407)) (node (node (lf 85772108734596) (lf 9150368772665060474908) (lf 85772108734596) (lf 85772108734596)) (node (lf 516143) (lf 1004410478975811604) (lf 516143) (lf 516143)) (node (lf 68727060930667) (lf 972875385979420692) (lf 68727060930667) (lf 68727060930667)) (lf 3277149)) (node (node (lf 103914386137229) (lf 105565599039546) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698537163) (lf 122609640030246) (lf 14698537163) (lf 14698537163)) (node (lf 16712130803) (lf 107756703383590) (lf 16712130803) (lf 16712130803)) (lf 85768349704220)) (node (node (lf 10847144907794593103878) (lf 105558753935412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311441748167) (lf 1004410481660166204) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105535) (lf 990895279094595644) (lf 2105535) (lf 2105535)) (lf 83566373568528)))) (node (node (node (node (lf 1204359) (lf 12214255632) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 837769592691966006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117012018962432152) (lf 945863680263340100) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8657838145) (lf 129756868477032) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301985295) (lf 837753097467363352) (lf 5301985295) (lf 5301985295)) (node (lf 32439015923739) (lf 860280996711710732) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 7231790286609372577804) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 1261038683667218452) (lf 927827291588378652) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1630403) (lf 1062972117538930708) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 8707709960891962720276) (lf 16175194319) (lf 16175194319)) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 136352864600136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906414733) (lf 122607492333618) (lf 15906414733) (lf 15906414733)) (node (lf 2056315) (lf 972885283597484082) (lf 2056315) (lf 2056315)) (lf 1335380))) (node (node (node (lf 1220741) (lf 5637570576) (lf 1220741) (lf 1220741)) (node (lf 92487031319406406334308386) (lf 900825485033406528) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332555817045) (lf 990900782491205702) (lf 53332555817045) (lf 53332555817045)) (lf 3326221)) (node (node (lf 5570453523) (lf 864774697781821464) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 945832893937762316) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 972880883000770572) (lf 6912794663) (lf 6912794663)) (lf 3293511)) (node (node (lf 10537361547) (lf 113261375242286) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 111057050353700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248952557) (lf 118759201587236) (lf 17248952557) (lf 17248952557)) (lf 3391869)) (node (node (lf 2214830097) (lf 16107044960) (lf 2214830097) (lf 2214830097)) (node (lf 1974473) (lf 105015977410616) (lf 1974473) (lf 1974473)) (node (lf 14020102025499227553852) (lf 891820483057057848) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 113262784528436))) (node (node (node (lf 1646725) (lf 6443139088) (lf 1646725) (lf 1646725)) (node (lf 33538930286629) (lf 981897974504915022) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980353181) (lf 122609103339594) (lf 16980353181) (lf 16980353181)) (lf 3522845)) (node (node (lf 46732801187861) (lf 102265050841116) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100906021021) (lf 122605478920212) (lf 139100906021021) (lf 139100906021021)) (node (lf 109412288176133265261412394) (lf 118757188206612) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3293523)) (node (node (lf 85837127663781805736280084) (lf 786484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270277) (lf 105015306240038) (lf 14564270277) (lf 14564270277)) (node (lf 16980582643) (lf 107759119400996) (lf 16980582643) (lf 16980582643)) (lf 119859854393360)) (node (node (lf 417827) (lf 8855301942174068244526) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 14496292920) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056863) (lf 7748515319844572790844) (lf 1056863) (lf 1056863)) (lf 13087014996))) (node (node (node (lf 13624500363) (lf 100065759117336) (lf 13624500363) (lf 13624500363)) (node (lf 135252682399894) (lf 9150566962934502342742) (lf 135252682399894) (lf 135252682399894)) (node (lf 876645) (lf 14967046248) (lf 876645) (lf 876645)) (lf 3309867)) (node (node (lf 5838921751) (lf 85767544537116) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 909808494965243924) (lf 1564847) (lf 1564847)) (node (lf 1639378441600868458) (lf 846758097833099284) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440993)) (node (node (lf 6936696433977169445004) (lf 131953878499386) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058124478159274122) (lf 12818645030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880279) (lf 118760409694246) (lf 16577880279) (lf 16577880279)) (lf 11678277678)) (node (node (lf 58827831894059) (lf 1080969471201902644) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116164807) (lf 945860937725395004) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 972888583340376132) (lf 2056383) (lf 2056383)) (lf 83568521052176))))) (node (node (node (node (node (lf 155653) (lf 10469212176) (lf 155653) (lf 155653)) (node (lf 129204361715851) (lf 113255335444532) (lf 129204361715851) (lf 129204361715851)) (node (lf 9076798002144061571222) (lf 990895278490615868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958079) (lf 1062957271447568452) (lf 1958079) (lf 1958079))) (node (node (lf 1206980094170578948) (lf 117657945423896) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 66524816023607) (lf 12818571302) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 120953259155548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195187)) (node (node (lf 12282159251) (lf 837755298235498524) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 118760074805268) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980517101) (lf 118757188370452) (lf 16980517101) (lf 16980517101)) (lf 3162467)) (node (node (lf 8117414157133615890572) (lf 117660629778496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832722117) (lf 1004410480452206634) (lf 14832722117) (lf 14832722117)) (node (lf 9150697582724241866934) (lf 846770192461004842) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1597492))) (node (node (node (lf 1335443) (lf 688144) (lf 1335443) (lf 1335443)) (node (lf 1581231) (lf 9298023804341949300790) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357961242) (lf 990899676537126980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249018049)) (node (node (lf 13892968591) (lf 1080947480969248792) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648939) (lf 860290892316508172) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 891789696731217932) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 14563877015) (lf 8043744272225569259548) (lf 14563877015) (lf 14563877015)) (node (lf 11953940565910847266882) (lf 105015306240036) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040911023) (lf 972892978165727252) (lf 16040911023) (lf 16040911023)) (lf 3506545)) (node (node (lf 1826977) (lf 14630469716) (lf 1826977) (lf 1826977)) (node (lf 13893198023) (lf 1004410480989077554) (lf 13893198023) (lf 13893198023)) (node (lf 8255332411) (lf 972892980178993202) (lf 8255332411) (lf 8255332411)) (lf 14631329882))) (node (node (node (lf 1105927) (lf 138546787024912) (lf 1105927) (lf 1105927)) (node (lf 837769598262853778) (lf 1116998268757901376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605853) (lf 1062958376529264710) (lf 68725718605853) (lf 68725718605853)) (lf 3490065)) (node (node (lf 12013723795) (lf 927825092565123096) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 990896930777956364) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243913) (lf 990910674673303564) (lf 62129454243913) (lf 62129454243913)) (lf 3260747)) (node (node (lf 12550627467) (lf 131953073193006) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 14497079332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255332403) (lf 108856349229092) (lf 8255332403) (lf 8255332403)) (lf 3359103)) (node (node (lf 6509830169) (lf 819750793317351470) (lf 6509830169) (lf 6509830169)) (node (lf 50033618214931) (lf 122608700391480) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980598973) (lf 107759119401016) (lf 16980598973) (lf 16980598973)) (lf 1080971125167358006))) (node (node (node (lf 2885787659) (lf 702645108243398680) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 981902372551442516) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 118761349439570) (lf 778327) (lf 778327)) (lf 3522847)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (node (lf 1135012671898730652) (lf 81370236256276) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943819) (lf 6567806583544469602324) (lf 16040943819) (lf 16040943819)) (lf 3408215)) (node (node (lf 103914386186389) (lf 105565330604086) (lf 103914386186389) (lf 103914386186389)) (node (lf 58829979639883) (lf 107764957872166) (lf 58829979639883) (lf 58829979639883)) (node (lf 16644980964) (lf 990907372917112868) (lf 16644980964) (lf 16644980964)) (lf 107212585041944)) (node (node (lf 1315106069256880132) (lf 100061195714612) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132995510293) (lf 6980100152) (lf 51132995510293) (lf 51132995510293)) (node (lf 974943) (lf 891816087292264508) (lf 974943) (lf 974943)) (lf 119857706958938)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 6443139124) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441666201) (lf 891820491177246788) (lf 119311441666201) (lf 119311441666201)) (node (lf 8658067553) (lf 118760544206918) (lf 8658067553) (lf 8658067553))) (node (node (lf 85771370446980) (lf 136349643374616) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279119897) (lf 860268902083624972) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876163) (lf 129755190755432) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 14429905047) (lf 864776895999770652) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151776) (lf 990873288258060308) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211047) (lf 7231970434992514236436) (lf 7584211047) (lf 7584211047)) (lf 3211625)) (node (node (lf 778273) (lf 136352327729216) (lf 778273) (lf 778273)) (node (lf 1941701) (lf 1004418177033715754) (lf 1941701) (lf 1941701)) (node (lf 1693423836756623416) (lf 846774590507515954) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 13087752250))) (node (node (node (lf 1409392645) (lf 16643981328) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 100062001266742) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 122608700686404) (lf 138003407855819) (lf 138003407855819)) (lf 3285391)) (node (node (lf 149535729000462) (lf 819738701508034584) (lf 149535729000462) (lf 149535729000462)) (node (lf 138001394393259) (lf 1004410478438940684) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 801717703244398604) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 14563942553) (lf 1080949679992864796) (lf 14563942553) (lf 14563942553)) (node (lf 11953940565910645915652) (lf 105015977410596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856946281) (lf 1062968269248233492) (lf 62129856946281) (lf 62129856946281)) (lf 3424633)) (node (node (lf 1826971) (lf 16912449620) (lf 1826971) (lf 1826971)) (node (lf 13893165199) (lf 118759201955890) (lf 13893165199) (lf 13893165199)) (node (lf 16980599003) (lf 891816085010481208) (lf 16980599003) (lf 16980599003)) (lf 16107724912))) (node (node (node (lf 1630343) (lf 927847081589604368) (lf 1630343) (lf 1630343)) (node (lf 8929061901273685835922) (lf 9150566950839874437184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 118760813355082) (lf 68725718556701) (lf 68725718556701)) (lf 3375385)) (node (node (lf 14161436819) (lf 8043744270026546003992) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311901) (lf 76972794044428) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196222757368004680) (lf 765693303332306964) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440975)) (node (node (lf 1286173) (lf 12482723892) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 122610311200804) (lf 1646665) (lf 1646665)) (node (lf 1990867) (lf 129749620293668) (lf 1990867) (lf 1990867)) (lf 1597475)) (node (node (lf 10805813401) (lf 7084369475098456277038) (lf 10805813401) (lf 10805813401)) (node (lf 102158438020455122562727954) (lf 111063492804664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980484317) (lf 118760812396600) (lf 16980484317) (lf 16980484317)) (lf 1080971125838446656))) (node (node (node (lf 10403029131) (lf 7600761203478323494936) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 1080983764853276756) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 1062964973599031378) (lf 1827023) (lf 1827023)) (lf 3260709)) (node (node (lf 85772108734610) (lf 136349911810076) (lf 85772108734610) (lf 85772108734610)) (node (lf 532543) (lf 1004406080929234964) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 7231925398996240449556) (lf 15772246187) (lf 15772246187)) (lf 3391835)) (node (node (lf 103914654638229) (lf 131953610063926) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328513094792527882) (lf 122608834625574) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 129749620686884) (lf 8121147479) (lf 8121147479)) (lf 89620667334684)) (node (node (lf 56628540203047) (lf 864793387331960884) (lf 56628540203047) (lf 56628540203047)) (node (lf 12617996332616565440534) (lf 129757338239032) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105591) (lf 945859282820808764) (lf 2105591) (lf 2105591)) (lf 702645106632753168)))) (node (node (node (node (lf 1335429) (lf 1080949679992307728) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 117654187327540) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311374549144) (lf 909834883244310596) (lf 119311374549144) (lf 119311374549144)) (node (lf 8658034753) (lf 1062968273408983122) (lf 8658034753) (lf 8658034753))) (node (node (lf 5301739535) (lf 7600842268271616311320) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 122604942032908) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 6567707499954620760076) (lf 1892547) (lf 1892547)) (lf 3506491)) (node (node (lf 31338296188949) (lf 900805693018800156) (lf 31338296188949) (lf 31338296188949)) (node (lf 614467) (lf 122605479460884) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 972880883537641492) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 188431) (lf 119860189937736) (lf 188431) (lf 188431)) (node (lf 1941645) (lf 105014769811498) (lf 1941645) (lf 1941645)) (node (lf 16712130777) (lf 97863514652722) (lf 16712130777) (lf 16712130777)) (lf 13423370312))) (node (node (node (lf 4630683653) (lf 100059182432272) (lf 4630683653) (lf 4630683653)) (node (lf 32439284424723) (lf 102261024522298) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 1004418178912763974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178765)) (node (node (lf 5570207763) (lf 7600923333064909127704) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 909832137485139980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876165) (lf 882782497342423052) (lf 1876165) (lf 1876165)) (lf 3162439)) (node (node (lf 6107144219) (lf 102266258800686) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 122608700391460) (lf 56630687948871) (lf 56630687948871)) (node (lf 1657395039200723048) (lf 97860293378084) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3187075)) (node (node (lf 1826959) (lf 14630518874) (lf 1826959) (lf 1826959)) (node (lf 1695945) (lf 105015306682418) (lf 1695945) (lf 1695945)) (node (lf 16846119099) (lf 990895278289027128) (lf 16846119099) (lf 16846119099)) (lf 107214061076526))) (node (node (node (lf 13490135175) (lf 105559559241744) (lf 13490135175) (lf 13490135175)) (node (lf 33538661834789) (lf 1117002666804412488) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980353243) (lf 1004423676739420234) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 29139004497941) (lf 95667980976156) (lf 29139004497941) (lf 29139004497941)) (node (lf 11658900736126696718364) (lf 81370236092436) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7449960523) (lf 882786895388770324) (lf 7449960523) (lf 7449960523)) (lf 3195219)) (node (node (lf 51129237020685) (lf 688180) (lf 51129237020685) (lf 51129237020685)) (node (lf 14564270279) (lf 129755190755364) (lf 14564270279) (lf 14564270279)) (node (lf 16846315731) (lf 945863679390810148) (lf 16846315731) (lf 16846315731)) (lf 13086654480)) (node (node (lf 303139) (lf 7896071250339426730030) (lf 303139) (lf 303139)) (node (lf 1089990970954113218) (lf 115455096930360) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056891) (lf 14496366648) (lf 1056891) (lf 1056891)) (lf 119859854393428))) (node (node (node (lf 13624270987) (lf 8855139800492854706200) (lf 13624270987) (lf 13624270987)) (node (lf 104465887019158) (lf 136347495694420) (lf 104465887019158) (lf 104465887019158)) (node (lf 12987084341976450695200) (lf 120960775348316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211559)) (node (node (lf 1237015) (lf 819740897712701468) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 891817739512496148) (lf 1581247) (lf 1581247)) (node (lf 68727060930661) (lf 8117369114535909539860) (lf 68727060930661) (lf 68727060930661)) (lf 3318163)) (node (node (lf 121506572181645) (lf 109963645616186) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772278987) (lf 14497079334) (lf 15772278987) (lf 15772278987)) (node (lf 16712130791) (lf 14495973414) (lf 16712130791) (lf 16712130791)) (lf 89620667432988)) (node (node (lf 10847144912192639614982) (lf 963875879145439284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804250415315) (lf 909832140706365500) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056439) (lf 8707854098070271393852) (lf 2056439) (lf 2056439)) (lf 837753097467133968)))) (node (node (node (node (lf 1597575) (lf 12482723856) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594819598) (lf 864791189650931766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136354006106264) (lf 1004418178778546244) (lf 136354006106264) (lf 136354006106264)) (lf 17249050873)) (node (node (lf 11745222795) (lf 864774695634239512) (lf 11745222795) (lf 11745222795)) (node (lf 67623924949035) (lf 860285394758287372) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 972858892767887372) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 1261038684137005078) (lf 981870486714220572) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1663171) (lf 12818104356) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 972885281584218132) (lf 16175194287) (lf 16175194287)) (lf 3375473)) (node (node (lf 1319067) (lf 138551887888456) (lf 1319067) (lf 1319067)) (node (lf 1062970471896088716) (lf 860290894866645042) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389615731) (lf 882803390479368242) (lf 8389615731) (lf 8389615731)) (lf 1597524))) (node (node (node (lf 1613957) (lf 117653515960336) (lf 1613957) (lf 1613957)) (node (lf 92487031301390908245950482) (lf 927847081992372288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 990900776048754758) (lf 68725987057755) (lf 68725987057755)) (lf 3375377)) (node (node (lf 10134659219) (lf 8855301930079440338968) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026805) (lf 1004418175020449804) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911047) (lf 846753702739410956) (lf 16040911047) (lf 16040911047)) (lf 3424585)) (node (node (lf 12550643867) (lf 11677630510) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 122609103093796) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974509) (lf 990889780730806308) (lf 1974509) (lf 1974509)) (lf 3416479)) (node (node (lf 4362346525) (lf 16643981408) (lf 4362346525) (lf 4362346525)) (node (lf 16107815112) (lf 122608163455032) (lf 16107815112) (lf 16107815112)) (node (lf 14020102025499227422780) (lf 909834881834975288) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 117660831105076))) (node (node (node (lf 1646745) (lf 119853210615824) (lf 1646745) (lf 1646745)) (node (lf 33538930286613) (lf 113256140800078) (lf 33538930286613) (lf 33538930286613)) (node (lf 138553297944732) (lf 1062960575552520266) (lf 138553297944732) (lf 138553297944732)) (lf 3359007)) (node (node (lf 83417800140907063963435012) (lf 105563585773596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139101174472861) (lf 860280997248581652) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040960235) (lf 990873288056274964) (lf 16040960235) (lf 16040960235)) (lf 3342675)) (node (node (lf 85837127663781805736280076) (lf 16107044916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646789) (lf 122607492284454) (lf 1646789) (lf 1646789)) (node (lf 16980582629) (lf 1062957271447273508) (lf 16980582629) (lf 16980582629)) (lf 13087014928)) (node (node (lf 1400995) (lf 9150449847353957941294) (lf 1400995) (lf 1400995)) (node (lf 8929206034056095482002) (lf 14967046200) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007735) (lf 972885284268572732) (lf 1007735) (lf 1007735)) (lf 131954482479188))) (node (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (node (lf 35737953558581) (lf 9298140915524447191126) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 129756869156972) (lf 942181) (lf 942181)) (lf 3359023)) (node (node (lf 10268893331) (lf 981870486713958428) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 1004413777510744084) (lf 1581121) (lf 1581121)) (node (lf 1639378441399517284) (lf 882786895388934164) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473761)) (node (node (lf 8117288054694580748428) (lf 138550948364346) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663173) (lf 6980100134) (lf 1663173) (lf 1663173)) (node (lf 16577880247) (lf 118760543928358) (lf 16577880247) (lf 16577880247)) (lf 11677491246)) (node (node (lf 10994736874783047434250) (lf 1116998268757737524) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211661586583) (lf 1004418178241675324) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 972892981386952772) (lf 2023663) (lf 2023663)) (lf 981868287690473488))))) (node (node (node (node (node (lf 90119) (lf 783712100156669968) (lf 90119) (lf 90119)) (node (lf 129205167022219) (lf 113256140750900) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798002144061472918) (lf 105015977771068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445859000902036996286) (lf 972888583474593862) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1206980094371930116) (lf 119856968712216) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524279136281) (lf 122607492390962) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 122610311299164) (lf 1892581) (lf 1892581)) (lf 3309875)) (node (node (lf 14429642899) (lf 837755299040804892) (lf 14429642899) (lf 14429642899)) (node (lf 12953559201) (lf 118757188689940) (lf 12953559201) (lf 12953559201)) (node (lf 16980484325) (lf 990873288056438804) (lf 16980484325) (lf 16980484325)) (lf 3309923)) (node (node (lf 270363) (lf 119859653066816) (lf 270363) (lf 270363)) (node (lf 15906463941) (lf 891817740988891178) (lf 15906463941) (lf 15906463941)) (node (lf 2039929) (lf 882798990016839722) (lf 2039929) (lf 2039929)) (lf 12215148598))) (node (node (node (lf 1597587) (lf 14362001424) (lf 1597587) (lf 1597587)) (node (lf 1974447) (lf 900819986669961270) (lf 1974447) (lf 1974447)) (node (lf 121510733439179) (lf 1004423676336767044) (lf 121510733439179) (lf 121510733439179)) (lf 3162371)) (node (node (lf 927837190347636870) (lf 1116976278525083672) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103916399648923) (lf 1004406080392364044) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 118756651335692) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 10805780629) (lf 963856088607408156) (lf 10805780629) (lf 10805780629)) (node (lf 11953868501719538221060) (lf 122607492284452) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040714415) (lf 8117513229723985657876) (lf 16040714415) (lf 16040714415)) (lf 3539313)) (node (node (lf 1269911) (lf 786516) (lf 1269911) (lf 1269911)) (node (lf 16040714443) (lf 909824987639660594) (lf 16040714443) (lf 16040714443)) (node (lf 8255135803) (lf 990910677223440434) (lf 8255135803) (lf 8255135803)) (lf 1335392))) (node (node (node (lf 4765048839) (lf 864791188308672528) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322978) (lf 8043744292016778559552) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057749) (lf 1062958370959122502) (lf 68725987057749) (lf 68725987057749)) (lf 3277077)) (node (node (lf 14161207443) (lf 8855364980474223640600) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 990868890211549196) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642313) (lf 118756651892748) (lf 66528037642313) (lf 66528037642313)) (lf 3293515)) (node (node (lf 14698111115) (lf 136351119769646) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 14496292900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7718199347) (lf 14495973412) (lf 7718199347) (lf 7718199347)) (lf 3383707)) (node (node (lf 4362346513) (lf 864786790262145070) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 108864469516344) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17249050861) (lf 1062957271447273528) (lf 17249050861) (lf 17249050861)) (lf 1080971125435793466))) (node (node (node (lf 5033271307) (lf 6715317487938654404632) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 117654187327572) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 122610043732050) (lf 778319) (lf 778319)) (lf 3178789)) (node (node (lf 86321931657349) (lf 119857237147676) (lf 86321931657349) (lf 86321931657349)) (node (lf 138551150198940) (lf 122605479067668) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943787) (lf 765693304271880212) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 121506572230805) (lf 109963377180726) (lf 121506572230805) (lf 121506572230805)) (node (lf 50033081278475) (lf 107758515421222) (lf 50033081278475) (lf 50033081278475)) (node (lf 16913416420) (lf 120960775323684) (lf 16913416420) (lf 16913416420)) (lf 1080971123154092056)) (node (node (lf 10773348927598900822020) (lf 100062001020980) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1531274456545771540) (lf 14966128696) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 909407) (lf 909830485801779260) (lf 909407) (lf 909407)) (lf 131954482479200)))) (node (node (node (node (lf 1106053) (lf 85767544340496) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 131948912214068) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136903762043033) (lf 891820484734795844) (lf 136903762043033) (lf 136903762043033)) (node (lf 8658067521) (lf 1062968272603676742) (lf 8658067521) (lf 8658067521))) (node (node (lf 1171471) (lf 138548666662936) (lf 1171471) (lf 1171471)) (node (lf 66524816023577) (lf 666609717040283660) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 129749620686943) (lf 1876131) (lf 1876131)) (lf 3277113)) (node (node (lf 7896026202252887867526) (lf 8043645193033766928412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 1004423673115541524) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 7305757411287486660628) (lf 7584211023) (lf 7584211023)) (lf 3309929)) (node (node (lf 221207) (lf 138551351017536) (lf 221207) (lf 221207)) (node (lf 1613965) (lf 118760074985514) (lf 1613965) (lf 1613965)) (node (lf 1693419988264484920) (lf 882803388063350834) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 12886237248))) (node (node (node (lf 2483134469) (lf 16912449552) (lf 2483134469) (lf 2483134469)) (node (lf 32439284441139) (lf 981884780768084022) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 1062957271447494724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443)) (node (node (lf 149535729000460) (lf 8855256894083166552088) (lf 149535729000460) (lf 149535729000460)) (node (lf 102816351084699) (lf 891817738975625228) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 6936777489418304241676) (lf 6778560549) (lf 6778560549)) (lf 3260741)) (node (node (lf 972865490711134356) (lf 1134992876326617116) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026930679425286276) (lf 122608163455012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 70926084186217) (lf 8707854076080038838292) (lf 70926084186217) (lf 70926084186217)) (lf 3449251)) (node (node (lf 1237135) (lf 14362083414) (lf 1237135) (lf 1237135)) (node (lf 16040714383) (lf 122610043469874) (lf 16040714383) (lf 16040714383)) (node (lf 16980598971) (lf 909830483788398648) (lf 16980598971) (lf 16980598971)) (lf 16644333688))) (node (node (node (lf 13355835527) (lf 105558753935376) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286643) (lf 1135012667535917120) (lf 33538930286643) (lf 33538930286643)) (node (lf 12839366271999406669852) (lf 118760812568650) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 963853889584152600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570810909) (lf 122604942589964) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 801722100888141844) (lf 1925227) (lf 1925227)) (lf 3457359)) (node (node (lf 33537051025421) (lf 12885426228) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259987013) (lf 12818645028) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990835) (lf 118759872757796) (lf 1990835) (lf 1990835)) (lf 107212852920336)) (node (node (lf 12953329821) (lf 9150404811357684154414) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020456222074355730) (lf 111057050353720) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980484285) (lf 118761349333048) (lf 16980484285) (lf 16980484285)) (lf 113262784675918))) (node (node (node (lf 11476770955) (lf 7895909108658213191704) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258023) (lf 1117012562409111636) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585337444088922204) (lf 1062964968028889170) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3309861)) (node (node (lf 83572884127876) (lf 138548935098396) (lf 83572884127876) (lf 83572884127876)) (node (lf 516155) (lf 882810540257738772) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 7305712375291212873748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178845)) (node (node (lf 121506840682645) (lf 136351656640566) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328519691862294538) (lf 122609103093798) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 846774590507466790) (lf 8121147447) (lf 8121147447)) (lf 107212853379100)) (node (node (lf 56628003266567) (lf 102260219002932) (lf 56628003266567) (lf 56628003266567)) (node (lf 12618104422856248672278) (lf 882810542942093372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105583) (lf 990910677894529084) (lf 2105583) (lf 2105583)) (lf 10200743952)))) (node (node (node (node (lf 1597573) (lf 11677319184) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 1135026961187029044) (lf 61026049810471) (lf 61026049810471)) (node (lf 136354006220952) (lf 1004413780731969604) (lf 136354006220952) (lf 136354006220952)) (node (lf 8657969249) (lf 120960775422044) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301723147) (lf 9150368770466037219352) (lf 5301723147) (lf 5301723147)) (node (lf 33539064487979) (lf 105012756004876) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 666609714423037964) (lf 1990891) (lf 1990891)) (lf 3277117)) (node (node (lf 1261025489527685140) (lf 8043681221830785957916) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 680003) (lf 1062954525352886292) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 8117414150532183326740) (lf 16175194347) (lf 16175194347)) (lf 3309933)) (node (node (lf 778263) (lf 13422559304) (lf 778263) (lf 778263)) (node (lf 15906611397) (lf 122606955855914) (lf 15906611397) (lf 15906611397)) (node (lf 17249018073) (lf 1062947375842525234) (lf 17249018073) (lf 17249018073)) (lf 13825761358))) (node (node (node (lf 4630814725) (lf 105557411659792) (lf 4630814725) (lf 4630814725)) (node (lf 63225878470707) (lf 1135009369001033786) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956382669815962) (lf 118760544133190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 5570224147) (lf 864774696976515096) (lf 5570224147) (lf 5570224147)) (node (lf 9224227824150619963546) (lf 909804096918732812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 118756651499532) (lf 7047274567) (lf 7047274567)) (lf 3211591)) (node (node (lf 6107389979) (lf 105564793733166) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 108864469516324) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194349) (lf 846774590507466788) (lf 16175194349) (lf 16175194349)) (lf 3219847)) (node (node (lf 8191210140627507527822) (lf 131956025983066) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1974479) (lf 122607492726834) (lf 1974479) (lf 1974479)) (node (lf 2072701) (lf 103361072824376) (lf 2072701) (lf 2072701)) (lf 107214061436974))) (node (node (node (lf 1646727) (lf 1080969471201902608) (lf 1646727) (lf 1646727)) (node (lf 33538661834773) (lf 1135017065582329928) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832853149) (lf 111063493050442) (lf 14832853149) (lf 14832853149)) (lf 3473693)) (node (node (lf 46731190542357) (lf 10469408796) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557187741) (lf 122605478903828) (lf 106115557187741) (lf 106115557187741)) (node (lf 8255266891) (lf 909808493555646484) (lf 8255266891) (lf 8255266891)) (lf 3227987)) (node (node (lf 51131384569877) (lf 14362001460) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646791) (lf 129749620613156) (lf 1646791) (lf 1646791)) (node (lf 16846315699) (lf 118760409694244) (lf 16846315699) (lf 16846315699)) (lf 107215269134352)) (node (node (lf 319523) (lf 8043645202929371578414) (lf 319523) (lf 319523)) (node (lf 981902380672499858) (lf 122609640030264) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056887) (lf 129756868476984) (lf 1056887) (lf 1056887)) (lf 6443139107))) (node (node (node (lf 11476885643) (lf 95667712540696) (lf 11476885643) (lf 11476885643)) (node (lf 135252682399922) (lf 138546787385428) (lf 135252682399922) (lf 135252682399922)) (node (lf 1585337444088922144) (lf 122610312216668) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3162411)) (node (node (lf 3691192343) (lf 864776894657495068) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 891794096455729172) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 801722104512135188) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375457)) (node (node (lf 121508719730837) (lf 12482936890) (lf 121508719730837) (lf 121508719730837)) (node (lf 15772377291) (lf 14967046182) (lf 15772377291) (lf 15772377291)) (node (lf 16712130775) (lf 103361072824358) (lf 16712130775) (lf 16712130775)) (lf 107212853477404)) (node (node (lf 1400875) (lf 981890277923356724) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 909830485197799484) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056431) (lf 1062952873401057340) (lf 2056431) (lf 2056431)) (lf 864774695634010128)))) (node (node (node (node (lf 1204363) (lf 12885426192) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 864791190456238134) (lf 11745452175) (lf 11745452175)) (node (lf 1794139) (lf 118760410701892) (lf 1794139) (lf 1794139)) (lf 17249050865)) (node (node (lf 13892706443) (lf 900803493190074392) (lf 13892706443) (lf 13892706443)) (node (lf 67623924883483) (lf 1004400582834143244) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990819) (lf 8707529812508821061644) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 1261038684137005076) (lf 85768350105628) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1728707) (lf 14965588004) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 8117450179329202356244) (lf 16040943823) (lf 16040943823)) (lf 3441009)) (node (node (lf 1319063) (lf 13825212494) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 1004406082942500914) (lf 1695823) (lf 1695823)) (node (lf 8389615723) (lf 8707746006181656166450) (lf 8389615723) (lf 8389615723)) (lf 14362632278))) (node (node (node (lf 10000375941) (lf 119852807651344) (lf 10000375941) (lf 10000375941)) (node (lf 92487031319405306755432466) (lf 927847082797678656) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 1004423676470984774) (lf 53332555816989) (lf 53332555816989)) (lf 3408145)) (node (node (lf 10403094675) (lf 9150449835259330035736) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026781) (lf 118760074739724) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 8707709956493916209164) (lf 16577781959) (lf 16577781959)) (lf 3162443)) (node (node (lf 14698127515) (lf 117659421818926) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 115461539381284) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105585) (lf 1062947375842476068) (lf 2105585) (lf 2105585)) (lf 3473789)) (node (node (lf 6509830173) (lf 16912449632) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 107756703440952) (lf 1728595) (lf 1728595)) (node (lf 14020102025498287898684) (lf 945863679390810168) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 13087014964))) (node (node (node (lf 109961364422788) (lf 138546787385360) (lf 109961364422788) (lf 109961364422788)) (node (lf 31339638464533) (lf 963883576398102606) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 1062960569982378058) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 83418980732527781374738436) (lf 109961632350236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565801365660) (lf 1004396185324437524) (lf 105565801365660) (lf 105565801365660)) (node (lf 16846266603) (lf 1062930883167944724) (lf 16846266603) (lf 16846266603)) (lf 3391829)) (node (node (lf 85837127663780156267462668) (lf 16643981364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14564270277) (lf 12818251814) (lf 14564270277) (lf 14564270277)) (node (lf 138555110080740) (lf 118760543928356) (lf 138555110080740) (lf 138555110080740)) (lf 10939990040)) (node (node (lf 1466531) (lf 9298276001523035996206) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 120959097602104) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007727) (lf 8117450201319434911804) (lf 1007727) (lf 1007727)) (lf 138551552344148))) (node (node (node (lf 9887580933094851559428) (lf 109961363914776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772813337) (lf 1080983764853325914) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 129756868477023) (lf 876647) (lf 876647)) (lf 3457327)) (node (node (lf 10268893319) (lf 85768349843484) (lf 10268893319) (lf 10268893319)) (node (lf 11806208975238779568160) (lf 945860935041040404) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1639378441600868452) (lf 891794094777892884) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490145)) (node (node (lf 8117414157133615939732) (lf 109964048269376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1810635) (lf 129757338239014) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 14496366630) (lf 16577781975) (lf 16577781975)) (lf 13087653934)) (node (node (lf 10994736881380117200906) (lf 1135012667535654964) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804116066455) (lf 118760075132988) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023647) (lf 990910678431400004) (lf 2023647) (lf 2023647)) (lf 83569326358544))))) (node (node (node (node (node (lf 155655) (lf 85765396856848) (lf 155655) (lf 155655)) (node (lf 837765199679471754) (lf 117653516222516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798001593970114710) (lf 122608163815484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067577) (lf 972892981521170502) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537246859) (lf 10201333784) (lf 10537246859) (lf 10537246859)) (node (lf 35737953542169) (lf 105015977697340) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 1062970465587028060) (lf 1925349) (lf 1925349)) (lf 3424565)) (node (node (lf 12282159239) (lf 7379562406379015110684) (lf 12282159239) (lf 12282159239)) (node (lf 17248559293) (lf 122610043224084) (lf 17248559293) (lf 17248559293)) (node (lf 1135039063399416036) (lf 81370840236052) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342691)) (node (node (lf 270359) (lf 12885688384) (lf 270359) (lf 270359)) (node (lf 14832722061) (lf 909832139498405930) (lf 14832722061) (lf 14832722061)) (node (lf 70926621024313) (lf 118758664765482) (lf 70926621024313) (lf 70926621024313)) (lf 13087719478))) (node (node (node (lf 7158066364012550996100) (lf 786448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974465) (lf 963870381587464246) (lf 1974465) (lf 1974465)) (node (lf 138003542139091) (lf 107764958167108) (lf 138003542139091) (lf 138003542139091)) (lf 3187075)) (node (node (lf 149534722342924) (lf 7084369463003828371480) (lf 149534722342924) (lf 149534722342924)) (node (lf 138001394393267) (lf 882810539720867852) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 76972793561100) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 119307817394325) (lf 981870487116922908) (lf 119307817394325) (lf 119307817394325)) (node (lf 11953940559313576148996) (lf 12818251812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855513644349823500462) (lf 990910675210174484) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619)) (node (node (lf 1269903) (lf 16107044948) (lf 1269903) (lf 1269903)) (node (lf 13893197967) (lf 1004413779524010034) (lf 13893197967) (lf 13893197967)) (node (lf 16980599027) (lf 118759202029618) (lf 16980599027) (lf 16980599027)) (lf 1597536))) (node (node (node (lf 1171591) (lf 1116992771199516688) (lf 1171591) (lf 1171591)) (node (lf 1089971177395601554) (lf 963875879816708160) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555767837) (lf 945866978798223434) (lf 53332555767837) (lf 53332555767837)) (lf 3293461)) (node (node (lf 12013756563) (lf 83569326850072) (lf 12013756563) (lf 12013756563)) (node (lf 35738221977629) (lf 1004423672578670604) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860044900) (lf 1062968268711362572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342667)) (node (node (lf 14698373275) (lf 138550143057966) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 14967046180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023667) (lf 120952453529636) (lf 2023667) (lf 2023667)) (lf 3408255)) (node (node (lf 6509830161) (lf 95663149187118) (lf 6509830161) (lf 6509830161)) (node (lf 102157552558725185994768402) (lf 108858027065400) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249050845) (lf 118760543928376) (lf 17249050845) (lf 17249050845)) (lf 927848738507571264))) (node (node (node (lf 5033517067) (lf 7084252369413516525592) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796951) (lf 1135024762163740756) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827035) (lf 1004423677276291154) (lf 1827035) (lf 1827035)) (lf 3195173)) (node (node (lf 702645114753925252) (lf 10469769244) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138551351550108) (lf 860290892853379092) (lf 138551351550108) (lf 138551351550108)) (node (lf 16846250187) (lf 6936741465019331723284) (lf 16846250187) (lf 16846250187)) (lf 3473751)) (node (node (lf 103914386186381) (lf 12214501430) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328519692063694914) (lf 122608700391462) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16913465572) (lf 14496366628) (lf 16913465572) (lf 16913465572)) (lf 10940022812)) (node (node (lf 10773348927598900822020) (lf 1080963973643681844) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1531274456545656852) (lf 129755190755384) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 115457138689183988937637950) (lf 972892980850081852) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 138551552344160)))) (node (node (node (node (lf 1138821) (lf 963856087935844368) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 138546787287092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136903761928345) (lf 1004411581708681284) (lf 136903761928345) (lf 136903761928345)) (node (lf 8658034801) (lf 118760812642378) (lf 8658034801) (lf 8658034801))) (node (node (lf 1140973579) (lf 783709901536215064) (lf 1140973579) (lf 1140973579)) (node (lf 11511308765289750364184) (lf 1004384090159480844) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925351) (lf 129757338239080) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 1253401) (lf 864776896805077020) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 105013293416468) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 7453331363877431509012) (lf 7584210991) (lf 7584210991)) (lf 3506539)) (node (node (lf 221199) (lf 13422461000) (lf 221199) (lf 221199)) (node (lf 1941725) (lf 990896932791222314) (lf 1941725) (lf 1941725)) (node (lf 13872528070710259417144) (lf 118759201636402) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13087801408))) (node (node (node (lf 4630618117) (lf 95661001654288) (lf 4630618117) (lf 4630618117)) (node (lf 32439150206995) (lf 864793388674187322) (lf 32439150206995) (lf 32439150206995)) (node (lf 8191345281055680184474) (lf 909835982755938374) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 1204243) (lf 9150404799263056248856) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 891789698409218060) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1941733) (lf 7231925394598193938444) (lf 1941733) (lf 1941733)) (lf 3293509)) (node (node (lf 1946378259) (lf 11677368366) (lf 1946378259) (lf 1946378259)) (node (lf 1630279) (lf 107764957872164) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323242088) (lf 103358119854116) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506553)) (node (node (lf 1564823) (lf 131955757547606) (lf 1564823) (lf 1564823)) (node (lf 131405532717255) (lf 990896933328093234) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315739) (lf 945859281344233528) (lf 16846315739) (lf 16846315739)) (lf 16912769148))) (node (node (node (lf 13355901063) (lf 963875879145439248) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579237) (lf 981894675970031688) (lf 31339638579237) (lf 31339638579237)) (node (lf 12839492374438441861148) (lf 122610043666506) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3473689)) (node (node (lf 1220629) (lf 981868288093667352) (lf 1220629) (lf 1220629)) (node (lf 11658900736126696767516) (lf 1062926485121916940) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7315742795) (lf 81367618846740) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 51129505521677) (lf 13422362676) (lf 51129505521677) (lf 51129505521677)) (node (lf 180324806475844) (lf 6980100132) (lf 180324806475844) (lf 180324806475844)) (node (lf 16577880275) (lf 990895278289027108) (lf 16577880275) (lf 16577880275)) (lf 1335312)) (node (node (lf 12953329817) (lf 7084387489496965791790) (lf 12953329817) (lf 12953329817)) (node (lf 120410953375891) (lf 122609103093816) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980353213) (lf 990907372917112888) (lf 16980353213) (lf 16980353213)) (lf 119852807913507))) (node (node (node (lf 13624254603) (lf 8043483061248158040088) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1135026961187029076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457348640) (lf 1062972121699680338) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326245)) (node (node (lf 85771907383428) (lf 7084333436405832597532) (lf 85771907383428) (lf 85771907383428)) (node (lf 516151) (lf 882786897200971796) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 7453286327881157722132) (lf 1941613) (lf 1941613)) (lf 3244381)) (node (node (lf 103914654638221) (lf 138550679928886) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291233317385788735498) (lf 115461539381286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 882803388063301670) (lf 7986667575) (lf 7986667575)) (lf 981874339434151964)) (node (node (lf 10847144912193109418018) (lf 900825483422728244) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12618104422856248573974) (lf 882808887433527356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105567) (lf 118759873118268) (lf 2105567) (lf 2105567)) (lf 783709901133381648)))) (node (node (node (node (lf 1138823) (lf 426000) (lf 1138823) (lf 1138823)) (node (lf 11142112669538808283150) (lf 138546787385396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1117012018962432152) (lf 945863686705791044) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8657969217) (lf 1062970472834891868) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301723143) (lf 819738698689445912) (lf 5301723143) (lf 5301723143)) (node (lf 33539064422427) (lf 122604942049292) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925315) (lf 6936642381429482881036) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 10330428900450345598996) (lf 900805693824106524) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1614019) (lf 1062930883168428052) (lf 1614019) (lf 1614019)) (node (lf 16175194343) (lf 846758100785922068) (lf 16175194343) (lf 16175194343)) (lf 3342701)) (node (node (lf 778255) (lf 131954818023496) (lf 778255) (lf 778255)) (node (lf 14832672909) (lf 1062972119015325738) (lf 14832672909) (lf 14832672909)) (node (lf 140754200477912) (lf 8707709977384637136946) (lf 140754200477912) (lf 140754200477912)) (lf 13826023502))) (node (node (node (lf 1155205) (lf 113254932578320) (lf 1155205) (lf 1155205)) (node (lf 92484965266054652776169490) (lf 900825484228100160) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1810525) (lf 122610043633734) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 5570256915) (lf 8043645190834743672856) (lf 5570256915) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 945860934504169484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 990868890009927692) (lf 7047274535) (lf 7047274535)) (lf 3227975)) (node (node (lf 10537361555) (lf 109962840309806) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 108858027065380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1974511) (lf 882803388063301668) (lf 1974511) (lf 1974511)) (lf 3375485)) (node (node (lf 2214830105) (lf 138553095848026) (lf 2214830105) (lf 2214830105)) (node (lf 16174932169) (lf 1062972119552196658) (lf 16174932169) (lf 16174932169)) (node (lf 68726792364093) (lf 1062952873400696888) (lf 68726792364093) (lf 68726792364093)) (lf 107214597963828))) (node (node (node (lf 1253509) (lf 1116998268757737488) (lf 1253509) (lf 1253509)) (node (lf 29140480991253) (lf 981894676372734024) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103053766813) (lf 111057654505546) (lf 139103053766813) (lf 139103053766813)) (lf 3490077)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (node (lf 139101174472891) (lf 105013292875796) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181262891) (lf 945837291111481364) (lf 7181262891) (lf 7181262891)) (lf 3277139)) (node (node (lf 51131384569869) (lf 14630469684) (lf 51131384569869) (lf 51131384569869)) (node (lf 14564270279) (lf 129757338239012) (lf 14564270279) (lf 14564270279)) (node (lf 16309182643) (lf 990899676335603748) (lf 16309182643) (lf 16309182643)) (lf 13086916624)) (node (node (lf 352291) (lf 864786792409727022) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 14497079352) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056879) (lf 120953259130936) (lf 1056879) (lf 1056879)) (lf 10939531348))) (node (node (node (lf 13624369291) (lf 10200973336) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974220161174) (lf 981902372954128470) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 14496366687) (lf 843877) (lf 843877)) (lf 3244331)) (node (node (lf 5838675991) (lf 900805692213329948) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 1004411578487455764) (lf 1564855) (lf 1564855)) (node (lf 1639371844329750628) (lf 8707664924895688933396) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408225)) (node (node (lf 121508719730829) (lf 12483035194) (lf 121508719730829) (lf 121508719730829)) (node (lf 129207314800843) (lf 120959097602086) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 1062952873400696870) (lf 16712130743) (lf 16712130743)) (lf 11677319203)) (node (node (lf 32438747488267) (lf 105559559241780) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804250415303) (lf 1004413780195098684) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056415) (lf 972886384317087812) (lf 2056415) (lf 2056415)) (lf 927825091356721168)))) (node (node (node (node (lf 1335435) (lf 13422362640) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 8855301946572114755638) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278219) (lf 118760409915460) (lf 51133398278219) (lf 51133398278219)) (lf 17249050817)) (node (node (lf 11745222791) (lf 83568521281560) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 105012756152332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 846753699786424332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 10268893333) (lf 1116978477548601372) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 105014769303588) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 882786897804951572) (lf 16040943791) (lf 16040943791)) (lf 3457393)) (node (node (lf 1319055) (lf 138552290541646) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339945998) (lf 882810542271004722) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389615707) (lf 972886383109128242) (lf 8389615707) (lf 8389615707)) (lf 14362894422))) (node (node (node (lf 13221601413) (lf 6442876944) (lf 13221601413) (lf 13221601413)) (node (lf 92487031319406406267060242) (lf 981890277923520576) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725718605909) (lf 108858631249990) (lf 68725718605909) (lf 68725718605909)) (lf 3440913)) (node (node (lf 12013707411) (lf 9298023787849274884120) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 118756651819020) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255904018630) (lf 972885281047347212) (lf 135255904018630) (lf 135255904018630)) (lf 3195211)) (node (node (lf 12550627475) (lf 119858445107246) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 115455096930340) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 103358120001572) (lf 1990771) (lf 1990771)) (lf 3506557)) (node (node (lf 2214797329) (lf 136355548954736) (lf 2214797329) (lf 2214797329)) (node (lf 50033618231379) (lf 107764957872184) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599021) (lf 118760409694264) (lf 16980599021) (lf 16980599021)) (lf 131954482479156))) (node (node (node (lf 1138699) (lf 85772107743256) (lf 1138699) (lf 1138699)) (node (lf 33538661720085) (lf 981897974907617358) (lf 33538661720085) (lf 33538661720085)) (node (lf 794719) (lf 1062972121162809418) (lf 794719) (lf 794719)) (lf 3473695)) (node (node (lf 83418980840614172431630340) (lf 113260167282716) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138551351550138) (lf 860285395295158292) (lf 138551351550138) (lf 138551351550138)) (node (lf 15906726091) (lf 801722100888158228) (lf 15906726091) (lf 15906726091)) (lf 3424597)) (node (node (lf 85837127663781805736230924) (lf 16912449588) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1777865) (lf 14965735462) (lf 1777865) (lf 1777865)) (node (lf 138555110080740) (lf 118760812396580) (lf 138555110080740) (lf 138555110080740)) (lf 13087473688)) (node (node (lf 1315079680977813508) (lf 837769590141796404) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 51132995624981) (lf 120952655151160) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007711) (lf 882808888037507132) (lf 1007711) (lf 1007711)) (lf 117660831187030))) (node (node (node (lf 1206973497100812292) (lf 113259898847256) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524279136309) (lf 1117012562409160794) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 129757339123820) (lf 942183) (lf 942183)) (lf 3506479)) (node (node (lf 12282175639) (lf 7084369465202851627036) (lf 12282175639) (lf 12282175639)) (node (lf 96718788228421268288241696) (lf 945837291984273428) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091627) (lf 909808493555810324) (lf 139104396091627) (lf 139104396091627)) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 113262583201856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1941707) (lf 860290894329774122) (lf 1941707) (lf 1941707)) (node (lf 16577781943) (lf 801734195918815274) (lf 16577781943) (lf 16577781943)) (lf 1335348)) (node (node (lf 102816082649227) (lf 109956800512052) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571270) (lf 118759873044540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023615) (lf 118760409989188) (lf 2023615) (lf 2023615)) (lf 1080947480969019408))))))
set_option maxRecDepth 524288 in
private def p23295 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4a15bc2f5056d0ac617a82b0855f0bd4157420d83b608322b3c1db0acd090e0ee8242848f077412343db863a0f6a1eac31d07a90d1e18c8346880f11a4203440588d21012201c469080509ce17b827284ef0bdc13b424b83ba092a122c1dd048909260ee8248841f076c107434986320d221a2c31906890d0618c834086870c641a143d9863a0f621ffc46907fd1006234840086170bcc185443588ce10d2218c467086110be233842e8867119c2194ec9863a3b2275ec1db1d79395e2348e569cf3077473c4e6785ee399a77fc17501d53bf608b8efb8df21936396864c8cbb19740cc4ef980660ca277bc4910abd1a2e396868a9deb0874038820a813f027c04d802686530c3c1944ef385ee15dc07f82769de3117c30c847087af0c741eb4eef888e3b8a776c13102b13bae30884631aae0efc37486eb0e8a1cec37a86e308e2061c1f64ee98c223b9e2238ed91dcb06f438081590cb31a9432c4ee383923b526abc1350b4a0efc2114d538b5a0ac266bccd71aa6334c1ef8d5688eb117c23a432d80760cb2770cdff1a520f8c70a4edf8a2e145424f4edd85ee03fc1394edb8df21cae396872a9db3117c0de844708e13b5e187803301be3a9c19443d78aae032c1eb4ed588be18642388e8106013b4e01e84f885670bd41594ed181820f62767cd6107ba3552766c46908293b2e125802703fe050c15a4ec988ce11a41e9423b83b208ea763c31d01820f5a6f4c3e11bd13b162d682b299af358c66b83dd19b5358e1f183e11ac53b0e30f830a9c8f0c741eb467b9c8e19ea760c09104350ad617a82b49d7f0bd42d682b49d7b13ac03c820c9d77181c2dd49e993d23ada75cc4a50995147e291851f093d0c9618783249d6f075c03181fc93f70e941bc49e99c8618ca452c8af114a27ec4f0828d13d127ee140828513f5229645788a5112e0a0c44d4eb58be617a42cb4eb38c1216ea758c2f50a92153415b4eaf805e3aaa756c1d700ce07f2755c4a90655189e25484d1061e075c031802f03fa189c19546af8de61aba323c6f30c8d3aa62e785609d4f1ac4324c6970c913a9606c81589d47187c2e84ea1838e3a7e0488e9d8df61906390864101553a6e28782f10122086274cc60d05fd11ce22f861508e53a5e25584d103ae018c73981fb1c86199274ace870c361812749c31908d611a41a44e9180ce07ea340c7330d013a3e06583da84df0bbc1374e7f85d639fa746c4691c5a009c09b81b49d171d1433d4e898dee194e39d86529d0f16a42d3849e9d0b16ac22b85d09d07143c2994e818d421bf637f86fc9cff07241814e7d8b4a04d414f4e7b88ce0bd42d986049cf3155c06582468307151c24f85730ac506060c0819b0305079625381e483c7078c6e94e778cea19a273ac6b30d4d07860e981e09ce7074c01681e69ce3133c27b4e6f89a213da736c1cf025939ae0e5812c9cd3022c0b081690369398e0248047001a18bc72fc2a903691c4e19384fb0d5619d639387128c5f05bc04541e3894212cc6a28dbf061e00d40f186750cda18bc35783268ceb35142598dbf006a39a2313ce630ce9078e72f8d45096636fc01a81d3095e3754250848b090a0d2c1a68dc700960d141d18dcb099e189c0f14e5f9a8a12cc6df8035061e128473583270696397a735cd45096636fc01a84a11cc31abc31786bd8cda387a313c66d0c5e1abc6a284b31b7e00d418784a10c4e340c19384b31b7e374c246848b090a2f5c5ed834b069a371c025834500720eac01380bb024a0172313c66d0c5e1abc33286270d7a35142598dbf006a0c3c6e984a1091612147308dcb06560c9c1f1834b069a37446e3804b068a0e741b58065072232d2730c4b31b7e39ac1f18e609cd735142598dbf006a0c3c6e984a109161214194834b069a371c1d1804b068939a62508e1e9ccf160408582769cbf399c72f8dca9ccf399c5eb8bdb005e00cc65a8d031cb701ac72d4e67861e1284242805f0042005c2578dd51ba63514267834d1b8e0d141ce836b0d7a189c3328e1e9ccb1af4731c7330d4d39861be8dd09cbf121401080171ba60d346e383a30689397635e87330cc9396e00b800f00d2017472cc125023e06d272bc5810216100a72ac1bd033211c432d87450de9394e05587390e7618f2322c66b0e321912728c0831c9f1af439986329c9b163c27ec6510dfe1cba078c5ab086103ae078801101d513e6036808a88f313f423c84f89c97133c27d40bb817a02ec0da4e4988d614941d84e2583ba389235cc6f30d7138f671e86749c8f1d1438d4e458e661af2359c6270d65390e39986749c8316dc27d470b89a2390236bc101036918ae31586d68c5318a438546b58c521ad239ac6c10e4e1b52341c317065919ce33987350d05390638884fa9c7f13ec35e8e3d8e661c4271dc6090a6538e639a86729c6f02fc07746c58c5e1b12338c7330ce119de39386769c6b03040774e33815a38c637d8e2f8e421902716c1050212009a083c1070206009a07ec0fd01f6009a715c5ab027a10c2510c09101550c0617583008acf01c410e820e8ac3159c2448560915f22bc510828b04fe229a510c8af144209f445e48af851209ec14388ae9c5336fc1ee8dcc9c4f0d1c1d983489c4b02fc2a682469c4706740d2817e9c43067c0d3817e9c3f074c0f14e1d807a03ba70dc1c905fd) (q (ReplayFast.packedGroup 6 0x244055863b1d1618c414c82169fdf00e407680191fde2d8c02e834b06ae3ae425a8b689fdf00e47f6c4b306ba1a0a014c5f10bfe00a401a8b6309661a0c1ae85969fd70bd417b8fe98a9a09127aec2f505ee02bc058824316b13cb62a58ed08e330b2438c46e785da168438145558c2e071479645518aaa1542370c56b0b111b3604c8f5c8baf024c37386e10d9a1bd41d085d71ecd3f9e0e18fe5822e193437c84749fc7051c2d984309f37182c7cd4f139e260c0a7f0c5a1053d3f7e305843b1e053f7630c8f669eeb071c7ba4fdb9cc616f232ac70f0ca9056e0de8133087a056a7ecc15502ae326a7ebc43b089223927eac10b080d03262b5858a818b032406281b49fa700e40744fd18c223d0e0e18f429f9f0bd409d81b49f9b04ec15a4fcb827a0dd42194fc982d602ea348c3010d221a6a7e3c06d1f893e2e7c583269f8b13841054f6985b23da2785c1c91e153d1e2298f469f8704ec762484784f6211a7e0c54d0ac51d2604981b90e923efe71880a89f7b3dac0544fbb838e3ee679d80aa9f6f00dc0454e3388be03dc71984749f5b3eb40a082429f6b12bc2af4fad9cf23eb41224fb389d208327d8c0d3036e05627d7c1bd0e913eb62aa84309f5700e402e4fa9820609ca7d3c6cd0df53e961168e7c9f4708b414f4fa1888a070c7cd4f9f817e090a7cec10b08093e6e7818f999cc616ea7cbc31d063610ba7cac01901cd3d267a486ca9f273a440554f91807a022a7c7c133084504be31c86b081a303440974f8d84fa3d127c5c4cb1f1318a43544f878072389c0134f859cc63c0a7c1c64d0d3a0c0a7c0c4bd068d3c8e2d58f229eff03fc0964f7d825203aa7bdc487092a158a7bcc6eb0ded3dde32b86a09eeb024c0544f739e7e0ca27b8c1370272009a7b7c0f502353db62a58ec69ed738bc32f4f6982763afa7b3c1c708e93d961cd84b30ac53d8e2f585f30ba13d8631c87169ebf15e43024f5d8a260e7a2a8c5510c093d6e28982189eb3132c7abc6290ccd3d5601780829e4f0b2c7934f53812202a27a8c5fb04413d3e3058f029e9b138410446d788d21b5a7a5c0e501c6009a7a4c6e507dd3d1e2d5813d1e453b2e76585309e8b071c7a1c4751df6046a7a0c64d0c7d3cfe33786b09e7b02b479dce3108e93ce674d8e8b0c753cde08382789e6b02641d04f338b6610d2097c12f02b13cc6198856f01f20fba783c50d1e0d3cbe0488f2d86023c4c05446598cb21d02150ce8b0d1e0a8410c4f2b848209ca794c0ff04f13c9e30683009e4b04f42194f2386e210ca790c4ab1e3f39cc78ece7709f53c6e1b88f19828e16cc2194f178bf6101278ac61706010a862ee82a09e27190c3504f1183923c3e30c83011e1b1a8437e84749e1718641804f098dfa19fa783c093073d056e0ad8e891e053bae286833107411c9635187249d973a6423a46518ca21a82760c1330b3e3aae1df84229d331bf43914e918d9218ea734c59f0845398e38386f69cab3a747804e338c621bd2713c047009206d270dce331e01355e0cc870493f7024c05547498c16112478147478196155c1244745801a0064077474383ba3b2a39dc03d1cd11ce618d89fa8e67117c72a472d802e398a389c30f0e251c9e2b58eea88e31844238472188c2355a38fc2f11d811c661758e988dff0c3c755462f89ae3a420f2c1d303c908de01b862e83b3076411b41df83a6077a181c2eb06050866178821883fb075c0fe41fb83ae07ea1b7c31306dd1bce0e28a20866f0c4419b41f383aa07ca0f7c1d503dd07c60ea81f084370bc410d421785e2085a1b5c31306d5079e0e981e6847f076411f423d83b208f211cc1d904711b3e1758e1a85ff0bac17f42fd85d60bf2352c3191c4d0c9e187832686470c3c191432b861e0caa1e4c31507910ce61888338878b0c541e243cd862a0f321e3c315078d0e7e232839e8cb71a9432d46a38d4a1a8a0ccc6ff0331195e37f86568d2f1bfc36746438dfe190a328c6ff0ca1002e34b800a8cdf1a5c33746398d2e18e2316c6f30c5918de37986368db31bcc36c470f8e421c7a366c7210d9919f6390867c8dbf1cb436f46878e5a1a1a372c72d0dc91aee39686ba8e0f1cec39c46eb8e761baa36ec73b0db91a4639d86908e071d1438146318e8a18c2374c7450dd11b863a286e08d931d14364468f8e8a1a3a344c7450d111bc638c86f08d2b1c6434a468d8e321a32377c7270ddd1b0639386c08c6b1c9c31a44838e66120a312c7330c491b4639986d08bcf1d1c2f347058e92179a381c7430bcd136638784d889071c0c24146638e0e120a330c7050905066633081988cbf197c0cc465b8cc60662318c65b0331002e318800a8c5b18b400546258c4a002a782c3a306f10a7e176829e85430bb4150442388c2108a1f6c46307d90fae23183ea87df118c1f743a188ca0e821b4c31306d10db6189836c86cf0c4c1b343cb862a0f2a781c45f08e111b622f846c88df117c2374ef583b63bd2778c1c91de1354e17a8d52865b0c5c19640f188ce03c2761c2f31d853b1617a8ec49da30c747684f01838e11ca73fc6191cfd3ab626b8eac9d1f155c7474e73895639ca73ec2ed1cf938ae22b8e2a84430be411043b188d60ec2103c1db040d082e0ed820a8413076c104442d88ce10b21bcc31b06f109d617b827484f30bdc13c43d3863a) (ReplayFast.packedGroup 6 0x19c4340823b08fe15140f98c17008601144f08c0a841f1a0433241ef841e19940f3847b08ee08ec33981ee841f19c4340904c83ef3fac5cf802904ca2efa088c11105c63fac0148035095a191c54d8a8b04ae02c40fb8a99153e09940f386650ce21a0411d847f0a7e15140f98ab7008601145568abd05ea0be41ab83f1068e391c247801d041d07de058825703ee0dbe01482f505ee0be44f189ed070e271a0fbc0b104ae12b401a83e107c62adc5618abd0a962a7c014826503ce199433886811c8a08ec0ec848108fe07bc0f981f700860114556835707e20d0c1e9839d083a10941b78ab28c8f0bd417982990c8e2b7c1f19057175d191e14c8647150e0f8c5874a878532191c7fc8c808c8f191c5438ff916112a1e01484b7095a00d417c82f307ba2bf45818ae104ca093c0f386650ce207cc021804515e627861ab83f10686277e1da82288c8f12b401a825701620f8c0f386650cda19c43238b1b029605dc06d8c71021e00a425b8bdd04ca07cc01b8043008a30e41ab805c870f07dc1c34705895a198e01a903e870f12b401a830f03aa07a47ac41eb817207aa174c4ad006a387a14cc4ad006a41020f5c545079504461718feb13be2e6c5f68ae7154600d4256825703ce19b435781eb18121bfc0888fef16fd044657381eb181200d42568b9b04ae079c334867509a213ec2da84d1006a12b412b81e70cd219d4335868d0cca3914721866f061e2a1c01481d505d20bdc17985610b0a0e1c6028bb917e612dc13280670c5e3ab4725866313c20a3c10a829905360dac306854103820444806870483d700d42568b9b15ce095c0f38665061e406c5bf81eb07c20f8c5fc8b69180108d6257856483d700a40ea82f505ee0be44f189ed138e08d40f5438787c60e1c60049df85c63fac0d081a915b62a6c0bc82530052277c82dc265153d415617a82f31ffb252c4a682bd11a92b6e1718feb15b63fac5cf825305ea3fbc7fe8b80971309941474adb85ea2e2482a8adf04a627b414a8adaa0ab097c4a94b8997122b7c1f18391175d413e26884fa971300a417b8253209e2b6c1f083e3171209944a44b89971212b401a82f505e641545f384cf03ce19a433a84fb1296416615f894c9713406c5c48b8f16d312bc5b45055a0aa40545e55055971e0e1c5c34adb9fde2b6a827c25305ea3ff614a894a8e631a8c39842e39fd62cbc1718b26969316142654961883e2822171ca91209e25845a482f505e60b8c56883e31ff90b8e17a82f302e20b8a4b0cb230052099417a82f716563fbc58f829512c12d265918b491656093401482651c6b0bdc4a44b49a0aa2cf417a82f31c6a2d2482bc17705b938d61f18ad1007a38d282ac3dd0b9e2d22829c2f505e60b8a828c4872051277e17a82f705e6277c4f082bd11e538d60b88e34a09f2c8c548904f15a2414417a82f3049a3d7459550518052099417b89e2a09f2c8c014826505ee09444f1504d83de11fc11d4ffd9ffa2d22825c67103e1412601a825d207f40fc0f3504785ea0bdc7cf41eb83d607e424150458022006402e504387c20caa820ce1f207f19b4357832aa0370bd417c84e1203540f620f836c9cef39dc27b5017a02e1c5a81dc4431c953156032836a972713442678b93202a315281cca99202a2aca81bc4b5099140d631b8b76a067152c72350098b6e4022818c281103130460318065170240546084c27984e129c2528b2e984f309c2568b4ca05f18a4263502d807204a4815c35f00b913f627e8116a03f00d480f81e6a05312542af5027973e40961278bbe96c717345b15023801a006407650218b9a159280fc6670c522a527b9cf7303cd407617a82f71fd22e7a80dc06d041d4066031807ea02f19bc70f501585ea0be4809c4eb00f2083a808c4d10905403e26b836a9eb3189433281e683cb129c7ac81e4a01b119404c8198a01718b433650098956079c73b8e4a9eef3ddc0ac500780ca19b431b8082866f12d419b500587e2400e0258346a003019c26b836c9fff01940414ffd82ee0b8a7fdc4b306b60cb27fcc17705ea0bcc7fbc5cf05c53fd62a5855c9fe7032c2ab824a9fe316d41714fef85ea0be444b4f6b85ea0be47a64f5d82e20b725bcc2bd12952c6e17a82f305b900a60148b1a96ef018c0414b5d852a2d662688eb680533fac5ac8029049e2d725b9c5cd0ac12dbe0b98e1c96d3152c2e5856496c70bd417982de912f01b410340298052225c5b18b6180b62b5e259832c950700c406f864503cd225e014810f035e0684256803503ce19b433386470c52225c56b812d1eba016c02880df07c60f845bb8b6f0a962a0c2c2840d07a62de454a8b69068e12142298564952b0d3425a8eb89507225c56b8035095a079c33686470052043c7ae80df07c62ddc06d8ea916c205441c88a9491330be41798228912f00a40948b728b470fc4763435d8a8a02e41e44113818203b2014c2f705e62d7445280290b0a3fac5ac85f10bfe2de42cb84a703ca199433686670d02191c3148fef02262b5a133c4b3042f0d7419641139eba0bdc17988a50b0a2a0c17a82e905f2044c44d88971132223c3f880db04ce02440e280ab02623daa089c2f505d20bdc17c81110226085c14089df138608ec419847f0b46150404880ab098e18ec28786170e05085e17a82e905f20bcc4e289eb106a))) (q (ReplayFast.packedGroup 6 0x24c0e382b90b72159439f854d150a06620a7c09509a6119c534807b073613bc0a5814f089224842818a6b0787185476543c19d3214c204acb9b1892314c60a84a5005e0f7419586a70da22d4462f84af012a07ac5d3854d0aca17345ca815717ed02566298b9b18920f7462f802f094a0cac353831508d211ac2108b3b14ca296c3ea83c1078602546278b09186212d419a84830c4a1444031839f0d2e1362584c46908d62c2259dcc53095e10ec21e8b951676283c2b2854d174e093c5e74b9580f6068c0d585cd02fe23825a8c07b09de0e6a589c4b300820d6c3414acd88ce2b32586cb9b00f6068c0d58b0d15f605ec580841f08ce268c4728acd888e26ca552c02d1c3d29be20f81ea9197129c73046498a76141a097cb77025e1bfa04bcc7906be025c0878469082631e2315cedb0b1d0f5677e8f02842f399437f4097812e2d4206fc4cf0daa18ac36086ad06da000437f409781be2c4c10b8c2b119632145378c6907ba0f5462c841f012e12a426780350dfe1a9c3558e450da219d41b681eb00ce2ed45ca854d017e09241518e41180d037e10b8c2b119632145378c6907ba025c01980b30dfe1ac432480df16a209745f24a6f9196321404b8217185611a4233831d1d1e2ed45b98b1300660f8c05886ff0d62192406f825716a1232e04b83d518b2085c61584cf1196119c1c88acd00ca00bc537845b02962fe45528b1316e631a41df8e5106d92fe62338a6f08b6052c10b8c2b07222b3401783d518b2019404b86ff177f1ac431c808294df0e4456685b5042e30ac01783d518b2019404b84a9099e232c5cd84fb18d21c4438a8e450d5e0db41df86fe842f12cc10b8c788c4f11a42358a6e812f025c5668393191d025e64783d518b2025c1c78c85173631a43138b13025231e2537c04b06a20d0a313c07b034606ac23380cf02a605ec20f83df12350f5623484670c4e31a42358a6f06f200741ea447788ee1ac2537c62718d2125476446278c4e0e04566492188ce2484537843d14e92c6e0ba85cf08ce116a313c37f16a2189c1be8c07191e01ec2fb85ef034606ac64285d102fe16dc0ab88ec8c4f00b41bf8c8f095629145ca80630c4e052c35e80828c4f29143138b94948b119c2358a1180f213ac1bc4627948a2c4c1bf8c8f14220c54233862707ba2c6c64246279d5e189c35882930cde39cc5f2824f176a2ee605f8baf8a9a0922522ca4506fe323a522ca45142200ac059831507c203747574b1b8b9e116a522c15306fa32123b0c5b508b50cce00b808a812f31e423484130666316404b835318810cce1be8a44812f232c5cd8c69163630ac04b8acd08d231e4209834b148a0ccc1c78c8e8667019401783150952133c19386a70d5e39142d1836d06660efc1e087610cc12c6e1c48a44812f0e445224095812a025c3124afd85460b7a53dc46908ce2da253cc0bf01d9299e2a68564948b3214442c467110e221421c8880924702647ad48cd8a060eea465cbe508d2119c57e8b1b190a232c4668a7712462dcc634841f07ba3164508c37b1855248e0d881a3162604b41f182671855233664285f70bde11a42338a7b0872111c5338923119a0e341c98c2b0ba22a940b88b12919b11a4642843908ce111c4918a7b14ce068c0d5817b02fe2dcc07282db18d2284452283dd051230ac63c8a790966103c34148cb88d2119c465843911992c6e1c48c2b15fa2a945898be508d2119c5d7845b0b9e2c6a5d7c46902ea2c6e6038b5104b22552584c35715cd2bf623489a0956306f454e8f0294f711a4233843b088a298a533c46908ce299c21c8a7a81bb3a9c06e4aa587c22e6c6344a9d9d3214ca386c34b077503865608acd1562129458d8aa50e1a2a3c0198baf06521aa43148afd0b0a00cc5d783290d62192425785610ac6172c2a5854d158e2aec54e815501660954070470d959a2c240948ab1094a11a420a858515fa1c34357832696e711a42338b72975f0f8455d8b9b8a963b225b9c0c107a92da618e8e8e96372c2455884a5064e1aa43148afd0b0a2dca584c03515252ac6234846b06960d345738ab095fb1294234846b152a2ac454b84b709962bce1a58ae780960d0a2dec60b0b792b7e21d891a95b716cc0a382b49587150c2d0823c88e3117c22284711db6162a55bc6210b2d2ace7c484c8818b031472341f1808a07c2556c06520791af631b86bc95470a8c75e46858db21a1254dc5ab08592a662538e1e95173d5c70f4a87873a168a03fc06500fd278620d89610c4218124b0c41b0aea104a339c2930495191e15182488b47019423fc4cf06d511de32480de870f16047ea436f80ca133c71f836a841f02e4129823d041e079a002ca9b000a093c54f4005800a2a8c11c8ac3095a00d4014838720720dbc55b854b157a168c54f8aad04ca12e402281e703e638e4333436f87ba02e41b74387958617e40d4836108663cb455b83dd12c108e617a82f302ea3fda002c035095a079c3328e430d0208e481c8e450ce200a454f826508ee08ec240847f0a7e15140f98ab7000a0e1a23bc0290012001c05c81f3156e11f42a583879da210741b6423980520a5482d823885c7152c2128ed0847308e40ec8481001207f20fbc4ad006a079a088c2e31fd604445cf8aed0062095c0588c1d03ee0e1c3328c2703cd0e1e01482f905e6) (q (ReplayFast.packedGroup 6 0x21606b88e081030214000808098573b6c23a4c278e561c724bdcc2705920aec4bd4c2792e20b0c4c64c1d802e017260bc0c3048d302e025834495672acc193420f8a8a083a062cb9b0189301e0e18e328e7306fc79e44e389c61ce2389c4a90e2500167f5800488a30f742284b1388722c4a324c0630c913006019904288e3181c2384bf98c163e825fbc1bf1edd2fc60e28f2e8dab06f436a4a8580622a12566c4af15992bce2528af297d700bc1954be58952392a5e7c1c51ea52efe0e38ed4976f110476044d3895a134a5dac4551f952e9e0dd8f269747114c7914b9d861e3aba317c1d70c5d1b3e30c86ce972f119c7154b9585be0b9c09d82b68cc712b41f186629723018c26881fa971705d40774b89817603ba5bec5811f392dd61278b8896e315b41374b6d9e063e9c1d04b6b809e0d0a5b3c1a5033a05ea5afc4e306f12d6e25d834494df01340da4005800a2a9a45ac55104911bbe0e081168dab10f47814451883e29bc22886ef0da9226e5ad889b13e2034c45a489b81b2035444d4b5b90ce23d406b890a96a30efc2208d248a3b147424f4b3b812614341d04b1d80da083258cc1cd06152c4e3908f7908dd2c360de8158960f071c7ef4afb8c220322579c34d1df12b760598a82952f05c47694a958a8a1d82542c25d03cd296612e825f1775056e308815a81c300d47308328816f2a541888a6d036217f405b800708422a5c58e8b7303a6129c5b88a8504f238945ad8545160e2d9c57980e103ce2df43328a5909052a160d885fd16be09e41278a84816f2a5456e8afb160e2d9c252834d016e3b5c58e825d16bd02de56e8a95160e2d9c1a68af3094a0ca4354862916ea043c05b8ecc960f099c5ba4afb88d2119c05980b116e22da45ad4af3806a2c7256ecadd15e62bec12e8bc317360f845ea4afb97362bcc2538a9508d22c1c1f08c65203e161457d4b0795e600c42538add1842079c5868585160d2c363338629094e29b423584cb098e0d2c29483ba960f11a457dc41515ef016c2084af395e62e6c5a04af395ba0f845994add8712099c56e46b98d7219b256ecb9b18ea0f7c6324ad997360f7c1338c6494b313342678a5916d92a5654a8b6a959b17342834aad82e23e4254ac35511952a3e0b880ea950b38945ad4a6d896e29b45ba4a7388d2104a536c4b7096a2c245b54a6b806a3dca531c06d0415247e2579020919711a42358ae68d571aac127825917391aae5dd825317310386003839301c110860038a8f08420e4c58c44d3806a0c9a210c007151e025c21084d30d5612cc5784421923e025c56a84a7084212cc578803511960c9a52cc46708d601bc1bc491f899e134457d8a4515b91aae1a584d315e200fc34144218d562b540038a8f012e10841c68af08843074c2538421062a00d419386a7090614fc35486291d7216142b1445d88ba0c8a3eac34d18411f3e0e38e1a8ec3075c25190108e1b091c15b46db850e045c32882fe8d5b317c20f8c6e81c303841c58aaa8c93055c04140078c92001c56a46ab97362c02324c0070ec11446221844914d111767c48eb8800f11740038511163116e600e80e68a230f2c63f44d389a60d3457b40078a2200b404b84a7000e052c2dc40078a2200b404b84a7000e16e635e8b76800f001c28884d100c600b404b84a70b72192470f45b989a200b4253846b0d5613dc27d85290b720dec6128e1f0cda1abc38683268d5700b425390168b73119c2218fd7136514460038a4508ba2b74522809706fa0dec5c88b97005a129c5c185110cda1abc19583dd16e62e2a288c02d0d5911761bf8006801739142d14007801611742888007012e128c2dc86ab00ca133c32486db0ec30f2c5a3464988ce19b433486370c911b6e04b80070b721ab62518e1e8d570f2c62746498cea020c27d863982961d82003c007005a2d5a003c097000e199454c8b56800f19c43408007012e06c42fe8beb04f22df471284b703e609945db400796e631bc0d885fd000e2fac5ab827916fa38945db824f0a8a099411d45b9871200b42dc44c9896e13222dcc02f166514461c7800a89b3138410644d5839218641818e811de111760058afb08ba0e24578802f012e12941a68327071e2c6403286ab0cea119c26a814b08b616d472544d595e200bc04b84a5069a2efc19344d388d211ac579445d95ee2c245834421896e2b6204ac09514e610f448f40b78b0a2a5205ac0931f7502562338a6c8017025c5868b1300160f2c63a400b812a019400580b7016a0f7461083cb88d204a40a7c35f082502d65cd8469183612940178acd016902de0328b9b08d2107c2208c1b094a00bc05ac08318ca18e43588327069604a4209400b80f60e6c04a80651736002c20f8c1b094a00bc19586b10c72020c0a5815708862fec2e6892080fb1384283400b80f60e6c257809500ca2e6c0058c1b094a00bc19586a70d5a3914378836d099a053c22885b50c91002e03d839b012a068c0d5846700fa002c0bf8bf102ae246a005c46708d2298c3e7846b14b212bc03283130b9a2ccc2b2802d092215345d18a6f01721b6c0058043066a3a4c607407d88d6119c52c8a6900f60e6c25784ef012a01940d181ab08ba1294017832b0d4e1ac43568e450da218e43788aad14de120426a83cb016a02dc0a7891b08a201f40bf85b50c16) (ReplayFast.packedGroup 6 0xada5edc60b088a16847cc846c97af2f6c5eb81b495bb186456e45718ae615c424f4bf7838a0a047c18bf69e270714789508380fe393c2d14f139e2602aa840c5771e5141fe0df811aa0fb194483750718c2a3d9a2c4c60f1ece1be437d872b0e1e1624299c5e10a653ba62ba84048213121424481091dd20f6400c83449d1b0c6402580571d193db625e86049ea33db45cb4ebb81ca038c17c809f036a04e47a54725838a1c922c6c4c50b1a1a5a613cf5104ed013602683428e3b2d9c09646e1838a0c0233dc4c50a1e309c370421b8a1e14c433d821a8d2f183c83843ef8a1a183c26285330e3a1c8c37283ee8c8b131475d40db8062079c32280da87df1a5c1f75029895e40a4283507b8a960f4a839c98112a60aec4ba5059929e25f4164899a8aab024c2aa47918f221e4c0134ebba0f614ca613cc270a651a2e4a5905912bd09be34e86990d161a3c75d826ea017183c8394f0d8c262b760e48f0c816f02dc04b4ab1895a0f8456e41dfa016077a518c615156124164828a30921b111c21c890ca0f7309c2c4472788721c9a6b5c4ad1ad53cd62898f34a0f312ac5524f258b563c9283ac5811c992ed62d88bb49f870b647e14d258096349277dd0751d992d6e1d48b5a855b070c77d414980ea0ab40638148a0ef012c5ad4ec99482242c21e8a3e896312c419643af89760ebc60543c18c2a0f04764501b89760ea42934a35a036261a392cf150e4a28d2807c067201d3b5e05983e11dad3cfe0fb8f3f09a535ae25484a51ad5380e25384ab095a380a0f5c0df03d5215e20d84110202101a2abc55710ad41d630a8a9c89fb0a1427e50739d9a131454e5071898a14ca586c133087a2c32837c617060538fe2568e3ea0db1864786cf0d1cfd406e47382bd12ed3a666a9901b1d8928d630b8530920b28d415f82cb120928d651a82bd125930ae25d8e9895f718446158afa96e32dc475dc18d053d398e7318ebaa0d71d1c1c35069808a07ca19dc33b080d1cc61df8d2281931cc40644e1b99f2362c12b8d3e939b072423a485781960f62400c9cd1002215c14587f490030a1c1448800939b257441a828d0fe1270e14482831385211e13d89cc906720cc70d88569067211c14482831065211e423895c9cbb011472e5067806e0172832c60b16d93c8e2db82d08d771aec7915037869a40da64dccd9005a326a6e3cdc71ba60d346df50638836078a830c0350062346a518c90f14620b1452640e9818203a282fc54d048d38e671c8d66a0bb10f42238a4ea0b71104524505789760d02760c4b71af5397e0358069036900fe01f808a8c07180c3008fd71eb2397a1f7c56b06623b041f7504d89ca082a825c0750369410e43880d91141410607982768e6710f409987328b1b309c2c64fd789ca0822365c0f70ad60a2c7eb46bb81a6035c480434f837e0d3a1f5c27d12c50f5630583d4869f0cc407b8f350d96193435d86e5022a0d3c1f083eaa07f0cc423a8fa71e693d5e2228f569cc30a24730503d812224e281cc491092a149a27ec0f50ada13f280fc28712b92de680f8b7911a940861638768a03f0b1c15d88d8a037050c1054e2b8c16034c2248e2a8cb3112c32c501786a6101a808c13105823a921eac1c301ae11141ea500d838611c27fcc4db0a0d3fde0ee82749c5706dc78186f90dee19343298e2b022d179e2318bb70b3e1bac2f3451d8a4214727f2c44701aa11bc77dcefb02293f7e140896e9fb70b3446d4fd781ae13f27eac45b0735313e07a81c304fa313a7e5c03d01d13e862f685fb1f3b103c2cb410988060ffc084834492cb25f414089649f1b0c7418c83fe8f4f1e943d3849e8b23021443b888101b2217a2c6c5910baa16327c4c13d02f53e1605281b49ee7114c2194f5b81b20f92774c4051dd20ffa7acc07104150e8604c80f9074119662dd865902b10e86198856f07413d5e16486ce9ea73d4c146828910ed3d4e43d828b1299057606a815c9e4b115c79244fd89fa162a7a4c61108e93d0e37c86df07c93a26744846e9e7b034c1668faf08921be437b864d0ca604540c68b0c8b7b3e142de4f278c223c9a797c0f907d93c9e2248faf059a3f6a042cf27010a2352793c0d301aa254a772cee51e053c8e47980d513c53bf616b82489df3182c2228f0287433d241d04ef1877e0fb2774c10507b13b6e68d8d21069a34a276ac433085a050472346ef8ca21bba766c61508e93b2e07a81169d9318542364ec183260e82757c03506553a9e05d810c9d330cec2934e938c323d0a747c28705022522730c2c70d9d397625c83389ca3051c09f83d89c9b042c13c4e4ba0961992720c2d90ba138fe01a818683e312e40f84e399a52095c6d342a5818e0a920c3ce6109a5061601686bd2031020601686bd0101057e72e836c82bb05740c2815e823b00c470f4119823a061c08c4e33826203647744e2b831a056270dc84504fe20d2637c06b18dd349602484068c5718443154c8f828e0ada642c56d1c9a2fda152c2a50491320607a8f8c98ff035c42646078c0e162a63cc61118eb070c23a4333801a0cca62ccc5912da09ec4c54c6f82ce022a634c22d12ed30760078c1c98bf0aa41064c5984fe0a244b14c4f81a63f92624c0d7022d31060e48c408d9f3bc474086ce9883186478686ce98730d7c1dd4c31803a022a315c62b08e9)))) (q (q (ReplayFast.packedGroup 6 0x121c24a856483d707f463d8b4303d62ff41078abd095607b417a82f305ba0b7c0b885b5160600c478e8e1e841f0bcc17c8b4303fa31ec10782f503d62ff40f684ab0cd219d41148529047213d2107cb4303fa41e463d41fd83d62d8c5fe41ed85ea0be426884cf171a404c62541eb83d6077c0d081a9057207f40f6817d072e05e20f6d05503fa2c0c12a81ec83fb2d0c17a82f71f3e2ea40f581df03fa31c41ca8397070631ec55e8c4b095600b461e41fd83d6077c25982f505ee3e7c5d48253057217e40d081a9086e083c2b281fd0a9616dc630843118f60e641c28abd02fe312c0ab841f11f5083e0f581df05ea0bdc7cf8ba904a60ae42fc85f1034206a42e8839902fe41520fec4370aca283c50b854b087210c450a41ed9fd62ea20f5c1eb18f62d8c5a18feb175200d425681eb18f62ff4168822f03da094c0f386650d02390c031829503fa083c756848118c2312c11e854b084a02bc1ec42d185a22d0c7f58ba917fa07ac63d84af006a12b417c8abd1f8e2e3414a820f18c20b862a5856485a32d0c7f58ba917fa094c01a84ad03d631ec18f82f90b6a172c1178abd02223f1c0f38b8d0cd60a5434a820f05a231840a580c11c3908be6388b431fd62ea41298035095a17e40d481e70e0a198c3368c61160618dc7968649086640545c641ed9ed62e320f5c2f505ee07ac7f48ba883d72d0c0f58e430cca12a401a822f03cd07ae5a181ed00f607ac5c684a9063e00d4088822f03ce19ac34a82e1029605c40b98bfd18e20a5479142e183d62e342548035045e079c334867503da01ec18f8111209e16d48298bfd052a16dc1078ead18e231841718c4a845f07b403d831f022207ac5c6803509520bd4179825317fa05c417085b52136387a0f6c1eb171a1344254830f00522af40178063168608bc0a58b770c6618dc721866d16b22e440f681e6845f07ac5c68abd16862d745fe8063005e1344254830f00520bd417987111c862d645c881ed1fe23c7a0f6c1d5046208bc24181ed0c491c4617a82f30e223fc48274b5d96ba094c72186651ce508e62da82de83d707ac0178fef157907ae0f58bfd05f20bd48098c4b095208e47f78abd168630f603284cf04a639cc78f86650cda391431b836d010610741628f2d041e318211cc1eb17fa0be417a901318962c0c12a8fef09522af40328151010618dc33681e7168507ae17c82f5202613bc18f8fef03d6414c2e7839a83d70be417a90131fde07ac0d081a905e605ec2e782de83d7312c2fc81a9047210cc6388f2d18c2107c1ee81ea8b1f08b46c5455188d23d7a125c551049506261ee84ad17d502b601c9092814f029c0c480ac8a67183c34e869f0e561c3c299858e984b0bbc07a865a8dbb3c0c1f386dd0ded30461c985d097db024c7c98b3a976316b47514491890a12442b246078586181a5cfc62316312e060e682db1d852dc6103807120952d2e2bb8596953b143c30a8a9d20e12cbe21383d295db155c1c34119823207047c14a9181724242002c00515212a9e75381b4929712b42538dc28f0336fc6e683e11a0519460ed8220846715dc13b41e99c86199483c41df965e19444a58c11005a07a4576901d00520bdc12b8aa703be25220f4cb2f129600b4608865100520bd417b8f9f173e2a9c0ef90251291077e0ea8233045a07a43c081de954f0bdc17c892f045a24c24a5c65105ea0bcc5538feb02223fbc5cf8b81052a3d745f646518ca22bb459782f51296095c80e4651965e0bd417b8f9f204e252a08bc651022d2b1e2558e7720f129ee05d8039171203b40b28e58919734ac70083e11c251ca60e081c50ff90e8628983a08c5b075c03186248c4f2d2c313862d071a3092316c4ad006a025c70f866d0d5e0c9c1a5834d119630f2313cb71184a189c1bd8c528c4f2dc46128627095629ea313cac700ca2dc4612802d03a6387c3368627187a0c4400387290c5a011405b4b71958e00b42568e1f0cda1abc1958b9b18ce0f840034a7b87163222394c0b301622ec453d8c668b7b182c2de46899c96387a303c27f045a15b42d086890e52181a344c6890d1e2dc2859c449037a3e6a740d0711d0241ba7c7c4411f1d3cce16b8ec48bab15d41ff45d38baa174c1df83ed08461b8e37586e28a470be42918604828b0514799406f806e01ba574cc0317de0f8c57444df8b5e137c21950b181a6282a1bbc5af093e0ddc21950ad828e16c41eb90aca15f051c856c5b3056542ae0e7830aa15331b41f08c2c89bf0c6c25784de9e6705040134c85850a32122d8c1471e6516be2d785b1093d010602086828b73003c2dc50a788ca117c52d400188ca118400044df89be127a852c3f1185d14d629a8604a00b0d5c80250a38a52131a850c66f20f1427e230845f08aa295a84ec0390252017284dc4d11e39000635b86b30d821a9c1b48001064d425e2328461212d01be0378026a13301ac72c906686cf119423084cf06cd0cde2328463066d425e0328368889b054c226509588c2118c05983c68ddb0da472286eca127030401350918a8a08ea382c3dd0e09423e267836ca11b10347744cc58ab2156c28e4cc185ee15dc3024cbf997e33041a68cc4a11715f42024fb385563eca844c5510489153e2a9854f0c09421e2bc86050aa6101a842c5490a8e1812064c1c50c2603241814f998b5a) (q (ReplayFast.packedGroup 6 0xc6663d87530f560c643ad831709aa10dc3a64319862e071483683630aee0c6418e838707720c5c1b186cf16ba18347894753a1020d8a1aec56f0fcd0c5e18b835c863708943da43178ea21d4c3d582250a061d540e28317063632247878b750736116414a4b758eaa3f7437d8e2f00f62f3c3be47538a521d5417d875306962dd411447558eaa1d4263dce010f551d5670087550936122c24b84930efa1eac0488d6b0f4d1f1e3728f308ea71e4c02d87530ebd1ece3e383628ea71d4c1b1849b004a31ec3d94d2981263ee2348c6911cf931ee12483248f73188c31082288f6734a43c346f39c621bca3a9cc7b050e1d4c3dc8c7b050e07043d982250f7e185c0558e2f1abd1ece63d82870f6634e46b08d5f8df6357a6b0ce2f0de5357e7b387bc9a7318643de47b998f60a1c69c8d5b1abe024c3dc4d5f98f60a1c3a94d398ea602443d94d318aee09e2694c27d0f05348616a8b1898f70d74010c78f05ae187c3aa85ad0042125c185819b04160ad2064c28901912e2e0e7867a96eb356c1dd418d87da06347344b638ada2d8a5b7c38708212d8e142900c8fcf0efc79747dd8dea11b233dc2d71d85183e307867a8fa7143c80547cd8a2640fa367c09301221b3a3e5c2c51dd91e8e77e8ec28c1b186430687e68edb072c0bc8769834a04b23a5c60d1e250cc61988f348d9f1f346ad87b48cf30b5c107455d82662d8a26bcf770dc10dae2cf860d0b750d8e24d848b0ac50c962bb827483af04ec157401b83ae006c18b83191b8d006e192801503ae0d2c00d805c864b0d8c18c81d70cf200d4256836b064a387c336866b0d5e1a34256810f0936122c18c831d0aba161484084d7069a381c6bd8c0116ea34847128d9e89af12b47088d7d18022dd46948e251b4d0dae18c831b06d50c9626b85b506c6075c18c83250d9e2f9438b866f0cf209640fb46cf863238341a68e18864b172c19246799aba0d346b344d786c60c940eb83190b9e107e6f0834d1bdd0d96231846107990d8e18b832506c6346c6aa878304ba36fa1b1c49b004a122c00a856508b203ba192c1d7062e0c6c18e832506ca37e46fd8d55083e0d8c18b84d7094e37fa26bc31d062e37ec1a5801b002a01741ef8d1b0cf2366426b8e288cf3122c7e090811c49135e18b83191bee093c0f086650ce235e402284b903e6098c1328e251b310d960eb832506320c741b283dd1c0e0d347084365863a0d9414c8d6086cb075c18c831b06ca0dae702834d1c1d0d96192841f06c71f4c3e58c7b0eda1f72192c1d7062e0c64186cdfd1c120d3470a4295a0421e0a0ebc30d0572075c24d80250916125c249831b064a0d7416c82db1e4a116412487830f4e1e8c3c78295049e1b3c21c879a86bb126c2458564864b126c2458565061a008418b831b0b9a173c7db839a861b0c34192831d1bce0c5c6ed8025002a03bc68983e10f350c9618e8de7062e376c24d848b0aca11646f683dd0f350c363c181d704b238fc18b8dbe852b0c6c18e8da51b46107c6d041d78042125c18d831d1abe35840eb8d31052a35343c1820b041a1d542d882c9058e1e8c3d88769083e11646b24295862e35540108b6f052a075c69883191aba0c746b0831b1abe0c5c6aa8021092e0c343a5820b041a356c2d882a30f2e1e8c69c836506c60c9219ac52906470e741dd4295804a0c5c00a831d1d9e2c0c07781751ac9075e18c8d5d063a358418d8d5f062e355424d8025061a075c03384d7064619e47568293049234e414a8d4d1ad20c947678d6517162c0a192c0b9064a1a9c72286d10c4a0dac19a835c9ad30c5c6aa802116df00bc0198ca5155a3362191c31b1abe135c033831d1ac20c5c6aa80250d5e1b141b6841f1aca35a41938323005e2c0c5b78ca49ad312a41c78d689717009400a8b8a8f23009400d8021002a1e42709c577156d380e25c90689c03089c3c74dcd838e02a25dbc1c71f7e3c0a3acc449037a182c5db8f791e051d5e2098961080d1d363ab844708721d3463d87588eab088c3aa47cb86360c7454d47758a1a0f0a3b6c76d089611243ec476d8eda11143ba47c9820210023e3c4090aea3e323aac2250ea9196606c86588eab1d543e58d5b0f8e024c3e48d6b838e02ac71786fb20e1356e2928d5a8baf0cc42eb8f309ab70c6418d80a3076135660d2819d02f9322624d848b092e124c3d34c7b827a3e5a638c0a31c91319e5d78747018e03c2630c55307a5314e0e58fce9897072c7c443838c0a10ac1c14c3d81fe2ff613c8ba9897a16048014b8d9cb205ea5b1c1bd087a3b925aec61b0826165a5a5c4bd0aea400a26ec51920ed136e26d84dd0c092d0e72f8f8481c312b407042e1895e0b824fcc4450b7923ee30d85968e231c4447d828104fa27e2581cd551ac20f8466c4abd820a18ca535c54b07b1287e038807309d9285e2fd85ed0b2d28567018d6b1ab6128c6ac4a0f8ab2156c24f49e78c462d2a47dc8a304f622ea456c1cb1d7604b2388c9e7115a0a1c50f47058416081c27482b28c9305c47e546338aea100a2fcc4a5096e2aca27ac4ad14d512063a38e66886704042ba840d080510960498eeb07333e9c8384397838e3d221cac12b18390e1603c84eb04150e0e2a783d885c712cc2b242d1877e17747c74239888e1352117c4fb1c7a3ab2107c623215507f68358e6683db) (ReplayFast.packedGroup 6 0x774011801f00260bcc16d808b0f3203bc1cd83a506e20c6c1ec869d19ae349c12b825d1b211df62ba85968ef30ecc3a7477381221d4a385d0011c8a1c2a3a7c74f0ed61e943ca81c70c2a34a23b5c76b044e1ea23b7c2b91e211dae3d2801b05721d96788878c8ec7013c537475f828e16cc7f183d705651d7638f817a81430284013475b8b9e152c7288ec48ea7071c72a474d970208a23a1c3ff16fa15e4123473b8db21c52396c4bb1ed9125e24b835c802b00544564729802a283a056c0150159137e00a84de80df00540374377802a0dda2d7c0150b5d051600a81448e3f00547b84571802a15c238dc0151d751b5600a8f368d430054662451d802a147234dc0151e95147e00a851e8cff00547c34651802a3b7a301c0150e85163e00a8e94830700540c1455f802a3a1a083c015020d03f600a80fc8a6300547164027802a009a24fc015093d140e011801301d90c0e22285ba838b0714181439583923a0210ac21f04290dae30c89cc857f154c59742a18b563dca14dc35f072909b62538a8484d70724394409f802a084424d809e84d306dc7f2421b837a3cf210ac4e50c05084e1668e2a83af152c06241999fde1cb200dc21303ae08540cc801b09360bc40ee84590a06086c3d28f6308c204d43a78091038e09a403d826d0f2a144c7ba8fbd0c7603cc745868f04ee1c7c73e826b0f0909b61da821284d3006c0cc82130c3a140c742801f093209a41da837884d3084c00d85030772066400d8459091a004c341839a842b075c10a82bb0efd086e00d861d0332140c74287a0842b1e3411382138332006c5c082be83f30a3456e419986d61e9422f8767037a07740ed801b1aa61e2409882a109360bc40fc8d2f1a6a085410981990f52185413687850ea6086a0ccc1dd03b6006c6a987891a6a0a6c24d8d2f0426085413487850abe117c24d82f103ba186478586a10d3206643ae870284d3126c109821508be0bc42c7421b83ba117c24d82f10f1a3c2c350819901e609ca0fcc7a50ece06f40ee81db0036354c3c481310542126c0fc801f0026022c10d852904d214c46568503158e365a298c49b042a1d3c048845f05e20a6c29887850b1f09b430c855f844e1e32298c45f09360bc40ee8e670f3a089c3c686191e161cec34c875b0f5909a62948013003e022c00d8ca90a062b1c6bb421b89361d3c04887a508be06f40ee81db0036354c3c4813103f216d410887a9045218543a987850abe09a410d8d6d095608b478f42698ea61e1400d861f0c2a126c287809108be07740ed8d530f120bc4136853104d2362a298c61508be18c40cc86f50e361a4c7808531053e10dc27785990ba1157e24d809105e207746548cad04d63ef21b5c1dd03b6006c6a9874c85430a8400d849b044e1d3c3b387a50f523a6c28786150cfe3a2c37e871b1e021b5429884370f4213bc2d58ea285431e940eb81dd03b6006c6a9849b0f1a1d9c3a786510262024478582a10d310afe24d82110451075e0ee81db0036354c3c440e788863ec200dc77f01ce1e343d782bf03ae1d9c5d3869b0e0e07742af832506d61e143d0858f00361e220ebc1d70f12039c3d782bf0f1a07743bf855f0b1e0c943c2458f84f6163a0ebc1dd03b6075a15fc78d03ba076c15f82cb055e04ec3b3455f893a12342af42bf857e1e323aec56920811d6e2b587028eab00bc5bb473b83ba0c92073c0e70ea61e12073c77f093a0774011848d03b6004c2af8623041e2c6418580e703360abc39d8e1b04fa1d723a9c1dd04ea09cc2f5819d06151d460e78ec28937126c3d2474d8efe1e2416087668e771dfc3d782c30f111c66080908c8de733741288d3c89371bcc38c874f03923b3437d8779093638bc4fd47198ef2088c3c646f38ef208943d4449b89361e52136c29b04d609b46ab46e39f320b72367c0931e251a7636787e30d3a1dca367c6cf0ede10e43b546cf887a111c3e842bf857e1e2234ec4410fad19463b382bd0f1118360e2906e899706b4110449b8146149432844978dc61c821b5c44306d5006e0a3801a8927123424e85648917184c78943638de63f72194c2b3055e0c762748a628637164c2ca8604863340b472d8049008e1cea18bc3e307c2373a14ac4b7094e132a0ddc573097d037601980b301ba0ca208bc4410896111c5404025837a06ec0dc8852803707740ed85b3056d00563c1849b0916125c24987a700360d8c01287b3081e005430a83170f3e1e6c3af80f701ae3f9a012c793002a14a41a583bb1ab600543be8751004302446b5401598f6005418c831700421edc07a8e930f79008618c8787002a070424d8319004a091c18b87550c9a1a7438c8117002a07043aa864d0d3a0c5c17e401598f6005418c8363063a1d7c219875300421e6c18d8619039211d414a86f90f6e1f1c3dd431b802a0c643e087df07420c6a14ac49b06320094123831718823d5c08bc29505761ec47e1878a80430ed43cb40158f22006c1b1840f0f660c6418b849b004a005412380ed022e1f0c3f087db0fca1d943df80f901ae18341ea87e9004233a411687c4822f0d8c20787b306320c5c113878f0e9a1f043ef87630e521f643de80f90d9e035c08b4755862e3dba3a9c7e50e9b0c5c56e46ef9e1211ba367c3170936122c24b84931cfe1e9a306c3170fb61f9406b86ef1cfd))) (q (q (ReplayFast.packedGroup 6 0x1f6e12b8d948fb335046a4834d1a85189e0e586268faf359c6aa834d1ab9043600e810c87fb0aa416e404f809e0ff23ead07508311f460e581788f8f048409380b68f8b01b419482068f8701ac04547c1834e067c0be47bf84ba2a0a3dec10d016d1eee0e586d68f6f00dc8338fb701fa18923dac5c508411ece2528ab28f63048c09580b68f5f2adc25785708f5b1c7c05b47ab817e009a3d4c7a90f561fc406c87ea8f57035406b88068f531fe441c80d310191e9e4f490188f4303f4735479f90f221d443e887f0742220a3cecc5912922534141895c8f3714c42034799828a10c23cbc1a9034205ea3c9c7931d791af601686bd005a01fa3cac4cf158d057e267815e8f273f8c50844e789ce0de23c8c5b708f108be268822e8f1f26c44cd899f128e0e844b7478d8e8e3c645b4478b84ae09746c74789828604fc01343fd87fa3e023c3c2f701fe02da3c2c577081e23ea3c1c09d07751d8e2568eae8e9f027c110472d803a03b238ec161016d1c6e03a80b68d5b168416290b28d57073409d82d502f11aa6257823503da151c2a485350a0d1a762ba84090b2d001e00387628d23001c3964535800e14d218cc00706310c6e003831a8cff001c8444647800e2d0a313c0071719136e00384da8707001c1c14625800e314a00ac007002918160038aa68bfb001c5b8424b800e092a291c0070a4517be00390988b1f001c53d454f800e421a23bc007116911ae003871a88d3001c72f4467800e153a210c00721090f2e0038cc085ff001c5c44285800e39620dac00713c106ce0038fc88363001c7e741ab800e19fa0d1c0071c4d0666003858e825f001c0cc40bb800e02ea08bc0070c0902de00381b48167072c38e4097870a3c62003c1a3016e11ac234800706962b9c08b812f0842025c019834d0826043c5cd8c3307c202cc23b82fe83470f2c05bc0070696045c18f846b08d22b9c61b87d5012d02562a68646800f045c09781b30362068c0d584670bde0d5461b809714da12945cd8c65000e3b5c1f08af30d4e1aa43388629016e2f5c75c82851c05001e04a8627000e0e4456045ef86be119e2f7846908222d1c23381168bdf18942c281170bde17f404b859714da1294094842100663e2a312c5ef0bfa29cc2cb43498972120a08bc349022e1a445554117869230841a48117000e00ac312411780ca018c08b462597360d2460d80b31612303c05b80451786025c0ea83150c4a19941368b328d2302541c8862688cf04bc79f423d8a8a08f21a4c0950712189a17fc4a5180104be09784671732025431381b108d217f4235854d012e09e4712824700320bfc59485cf14ce1214259834917862f2427ac34d1c7d119e097846704a62ca2233c467025e095c5944467825e119c27a8ae48c0300347ca44f5812a2c6c3134467977604be2fe81b104f213d417f80950c4e173c5cd846708b610840a5817704ba09445498b41164a00ac2a68565046a09142598b5705462ccc59083e1025d13d62fe81b104f213d22fbc03901dd13d604a86271c4a2c6c3558b25049a2cb217fc2ff14b22b9412c8aea85ff2ca456a825b165909be2569048839309f450e4117982a29145c140dd894a00cc1954095812a13d409485fd036209e434884f501ba025417f811708ce072434e84370c0217dc2f7846908422c2402d84bf08221ca42ac850104de174412e825104f63b2416b824516491a4617f81c908ce14464808a29087a28aa27ac0dd0bfa06c413c82ff0392221413780eb04fa1aec21040dd812a025c5368ffb05fe11a45e184a501ba105420985850696117206ec10f012e3fec5e184a5061e2e6c5ea8095016e075417f81c9161204a45e48421069a2bcc022803301660374353862502a6017c7db8aa0812b3fec2fe81b104f2025c17f81b308d2068c0d5846b18422f5c04a8885025a014402d8e2506862eb45a38c37049e0d3427a40958d22025417f85108d2317bc2fe8596812b0bfc0e480948a230a2c13742ff8a220bfc1ef800704ce0e34560451185fe0f741ef81c915e23df461042ff9736072417f8c1b07c62c047be8c6485ff2e6c56c838d0d21045e0e4811705fe248208bc467022e144421c843f1259144623381171252111449342ff8392119c17f8adf12390bfe233851084df07242338a0b141210f447c41e5806207920e4c2ff039209bc21b81a3035605ec3a78b9b16020f8c1c68c1a85ff09bc17f80cf02e22dcc3a78691800e2aea137c1c905fe119c222843904de26dc16d898484df1dbc17f41c988ce268c35689ab05fe0ae416d898108d226844a989a50c320b644ba85a5039209bc4b381b10bfa09dc11586908d5b10ec4d242ff88ce0bfc35687790eff26ac21d89a28ef3111421c89b68d5b1ab43a7c46908ce26b44d983bf13491ab617f8437034606ac0be8b7302fe2fec3a7838107261ab42db89bc8e9f119c4d942ff886e068c0d5817f0bee17bc608426f8ade09ec116826f05fd1d0e11282068c93112c2dd45898c163d1229cc56f1e5d14d629c8534893b14042828570893302fc32443c981660f841e441058e860414200401380261dfa249c4450ea5123684d907881cf04cc073401380260ed43a74013891a12740098562804713142c440138932006c566849b04221234009877909261a0c114801b0b86173c3a7846b093a) (ReplayFast.packedGroup 6 0x6dc60d4d6d843a0aa245cc26b0fc622e26a4c60b08e92a2e47389bd058a25da082cb7d0209125e4c18963130a125c4b847e3838e1f8a291c57f0a4529761ef8dbc8a43117c231846514b90f466a489f6828305041e8416d8a4205b2101c2f31515026e04d82028f5707743d547b780261eda246c4ab0919137e25784de9ad333e40ab81551929359e49a8add1281358638f817e9abf088411444cb899609e25d6cbad022d33e667c8db302a632c26aec8e7058e261a6adc8db11ce23a41ca88029aaf31c41144d1b89c23a647a64c1583863052063c247048a031c75f45ff9a3625722f5c5eb0bfd35260e388349a3730cc146888e98c30a940bd441f883e376a5adc16b02c6068a22ec4a508b92956025835516b512ee25d90028b1f163c0bc448b8122122a43fc1bd08e9162e308858a88cf1d1417f887f01dd0fe623383f881c333640708d1a887710ec52a416582ca1802527cde91bb902864f88a2f0582242a04ec09d01411c3626d901b022d092e386824a82db0cfc4f4416582da059405b472d801e1cb21fcced1084e0fe45274adb8b563182527c4671d8d10ee21d8a4e8aa72b6c2ab82b1055e154c7284d43827a10ba69ece3f19d517fe2f985fb0bfe154264fcd4f19a2054c64f4c33938a276c145889092db30cc13e828b12d9280682c8a6e93df280478889ee94f729ec5374d3988b205ea697c9351e6a25fa694ce31072d33a6819843499bb18642ae4cc59fe616cc2ab4cc3930e26ec141896899830bd444185b0995b259c4d4828313011c6e038871a9863004461844698112021c07e4121824211a47c84ca9899634c21f9c3f3070522ae78888aa994f0064052870c994b170c18d4ca38026324628a85170e51323e07a8588991305f41c88178867b0cf419f841298f722347ef898c98cb3a7463a4c4998921fb262fc98d15ba26f2629c9fb207a02aa624d031103925964b2887c98830e141cd4c37a0ea104a619c879111609fc43b4c21903a2b744134c1b83721ff260ac1c7037a1faa608c4ab1cee079a607cdbf1c7e3512600c5c3101b203408b404f809e0ec25fdc4d1158d2dae18382ab022d080e10182208fbf1f7c13c4341a0ea0d045b584bd04f12f5e2928bd697b709d4027827297af028c1104583822e1a442c14bd5833a3b0a5e7c7df04e916e62dc8f9097932e042b04bc3970203aa5ddc48904692eb610f904c973738bc5104b998aea2ada5c6c50f07852e26386824896e72dcc5284b839706346a5aec57716b92e0e6aa82571b312dd668d8d2307ba349a5aec51f16b9122624a848896e7135451b4b7187be37625b4c60b0169289e07a8a2696bb06ec0cc46038e1a180a0f2cd1b1af207946ff4b578c2a182453a4b47964a079a5a1c5c50b7e201a58dc1a516352d060b78167016d22b62fd88ac9667092481c84768a6314c480b84028e1b030c38645f18bfe17c42cb4b2f9a0e352412b8d92965b12bc26d85bf0a0d2a9e2e085ab09ce0e6a4f0d05f0a9a031c06189e10489230646089ff01a6244a545c61f154d1e9e2738b5f0795129e26887a6852b0a542538a8a8a9f3c5c2a748ef92121b344774b25806a2c9253dca7b12f9201e17b88069653330c0a88d2693f300bc4fc4b25805a00c464c4a93952621ea555c61b1555122624485069643326c0158ca4963706740bc464988963d6a289c2cd0c910c661af8318869f144c1a743038c160c0a584c1c3189117be03485ee88d7072c2354b0182063caa578c6111db12bae1ad84b09447016402a8013004d1b6e0e58e8c89af06e426b4659859a19622f7c0170bdd07060e086da85870b0c5ed41e5896e07924fec71f1f6d249e00989268dab3fdc36a49e58516290a464c289050e23220e4c1c911572794450827b11552796140828713c922fe45f8a2304fa27f2386c0c7016d050e00e81430e192b962988402924f19444934adf92fa2664144894e95b315d447d4ad59ea6222c80f898a9583221c4dd828d130d25ee1a68dd68aa3154408b42cb92be0b2c4a6468b92f61a2a539ca731fb6263255dc61d0ba12ace4ca8add12f92aae2b885bf022d0b2e16588d4954f16ac08b4aa195ba26ea549cadd110d2a062fa85d094f7266c16588dc94e70b2416388ec8dc71b8c1734a6f92fa3c444ca4a6d92b22b744a64a679882265252cc94112d226b41d0899c94a71a44003443f887e26ca522c01b02fe060401c871e943b24347644005800a0442507c35703751ef60d187bc8a9f153c845849e847f02e411f49f9806632424f4c57d097d0f461e880f093c30bd405b49cd80361ca24dbc2670b2d12162428ef6936303f401380bb025913a62748208821b081c08685fc934704042c1499f886e3b8a4b7c1bf102124a603a8c5e87f30fe408b492789da127a490c075041906be2ff81af080922b62f988ac916b1ec460e42ab89d20aaa456c4ed0fbd22162d98c8e821b005c08642ab85560822441c4671c8d001e003834690ff0074052480d8842158c2428582900f1f7c08b42778be60a9c13b47db9a961f6c68447f98c360f2a3f4c7e91941041673c8104839327dc0e488b88aa315442be849e8fd3328c1a68ca68fcf070c4fc47e59226294c528815b149d1f8e0e187f48fc3119c06243458d220d123efc57f0af6127a154c21109360be40ff82a901fa02da156c2ad18e9)) (q (ReplayFast.packedGroup 6 0x3ad4758814280e3072c17a813b01c606ac0ba806d00e2189a0d5c013035505d60d8813b02ea420475a8e250565175e4f082b6836304ec17a80130bae1d9c2eb83b5039604ec64482d50452175c20789f7081a04ec17a81cb002614940518c710f8e06c4003846911da1f422ebc1290c4a0e4409d87d10572103c1dd86211a420894206840f210229bc52c8f1116f220744c185d712fd189620783bb0276072c009817b010e11a43128225165127de09d81cb07020df4094817a93eb01ec053476781c603943b349f384563bca4f5ca1715550bae17782eb12c5279601682948a2f25744ac851712a923b665284908137127c28f809a8beb17d45078eb4824305cc09085b88c7339cc33686370cca391401684cf00ca0db47908083083a18e2475c19f035a04b2474c01d001e07fc3a7435182a20712093c04b06a20172074c039025203a2090c1270241239e0718c308cef205c3f6827d103118d683c8ac70cce11f481742c580c619dc31a867516b2020c162904e80ef01dc45a48e5806e31bc5568069050a3072471c551068d23864a4895f12b2205c647887691bf045c18d8f7b030523760328be51ec23d52464c353083517fe2ff8c3305120a1c44a428d91020a3446489e4851b257414689f091b702a46e688b891b32dd407048d78a1e3bea1e8c9f713d60f444fa8b1313e5235620a81e28193264440f897d01922662469c5ad1c8122f6630818090bf20d463f87f49007257452180d711791fe628f82288ecf02743e34729841a081c24784e505f20662390c341070d1b8601690071549145e43b81c315f6161456a8877044624bc63c86fb1c5e145c40b404f835a013a315c157038910ee5b9843b14a1162608f846a8a2b060431581c4884b39e47f18fac860704cc755429d9712092400e8b2884ef088c43a42038d923c1a0e2c8e7040616240e28dd684070714474822711b60dac37a86e915ba080c475872111aa09ec46b4203838a23a411388db04ee2b720e2c1c511d614a410188db1ab609de14488d48407088c40181c71d9a1bec7178514838b200c0e38ecd0e021a8c37a86e90a5209dc46b81c511b6356c13d88d4838b071442f8803038e3b3437a868f0dd21c04351827711ae0bbc745861508be109410782b906060b5c46a88d91f4a239410185690aea238c07c822311a6143c74d80910e060a7431843039006071c76686f50dd21c04351827711ae1bdc38386f90dca23b4394857511c614e41de86e1038a217c10782b90d92200c181859f11ca16c41b083711e0e237a394c8ed038a217c10782b90c460bcc40181c71d9a1bdc3838425022e1664181c30311c11b860e2885f05ca083a13bc615038a217c21280ff0e421b841078623079609dc17246e18dc2200a390c1c510be3bcc21287f90b5a16ac47088d911ca155c21c87210866238a370c8db05961b822c4c2cb1541146e305851b0b11190637d81930c810716473872911b60dac38086a30c32200c6ec81c48e53089c40188e7038623a483886fb1c5e088c28a45ed81ea09f4584451b83263eea28ccc010ac1145651088d2884b239c28a88e90a32237c401842516d223aa28ac42511d61ca446e85090d2e1c8c37e880320e2239a212c8e70ece146c21288e9192234a2212c51510be200c39488dd0bda17ec3b38d9f0b2e103435088e3084a237a6cfc51b1a53367c470451b8a2a217c401872911ba146c4748a17081a238c21288df0a4a1dcc469451b8a36328c476451b8a2a217c401851911be024c28d88d3038e1ca446e85090c1641943e6832f0e32238a394c8e71a521ca446f8b69100534a647585ed0bf63e7442f85158a2a239a394c39d0a32239c3948d2910051ca640188eb11d21ca47d0885e9a53239c46f852511a602440e38e9d072d2da60e38d2913f514566ee88e90a32145440188df16d223b26eec7291005376614388d48e53185483886fb1c5e145c4698525016a237a28bc1c31441145647387670a2a145c6ec872911d537660fc822711b5375e11388e8975b3ecc5d649f9964a27e23cdc5750f35373e6df82991a8935de4bf897d126a35dc4b14d919c523742540c5ed150135f622c8180997314ec44c4b799262258c1b188189653011c05249e987e227a225cc4b91d82382a202c33f080903360d380cc9353106c80b8414855f1c14157868a8b1b143c2c6490d934e13144d4462b8c563f64594462b9a2632e40a98dec8bc3178431542ab921a364210ac2ab042a045a550c8e71e22236a04bc097110925c6550898a87eb2de44b88ffc818b0fd406244b9896a12e46be4da589563c7483c4da391f615921a3c691068d281e032908e938f281c4f189c70742280a576caed1ccd3686163895282b725744ac895702b623526cfcd9f088e111447645838b7e17142c14b7187c62dc26cfc9bd0896239a020c4b3008136667fe895312b22354777894c9b2f370418b8d04886b16cc21a4d958b563b52483c9a51e2226023d2c907122d1d963b287a4920f3c444834d93937213144dd44359fc60df421a4d91a0b6243a539c5eb080d0b2e53982ca9b1f2374163897c9af7346c03e497192e20b0446d4d7984422f5c82b4b2d8be617a45964d778742260a3f1c94f12a225544a483a1125d14ce262853284d709ac3f148b984d622e40df8852819b06b4066809c9837) (ReplayFast.packedGroup 6 0x747bd856302820de2258c90d131d12160028b33003a329a23cc98f13222d444c9443f837e02aa063c0c71aa50836002855b0c36004c47d840f081a10fc08b8199194a16b42d481bb041e08a4026820d1242159c45a443f91f6103c00986a107750f2601c8e3686a3173417cc0050d510bde17382f580e20b7a179c35f0f41099610f8d7a849b06dc765423ba01613142f0420b84562212102c0050e3626c20f7c00503961eb20f5c95312b2111c21c81c5172e255a0ebc00507e2075a0c3ccd10016342c0f38d19071a0dec1c48c971a1e057c68a400b8016334401a81e71a3212a40c3400b9a2e0d2c66881e71a3212a41a68d0d1a2607ac67384d105d219a433a8e6f09f614a42da800b10b2124480241eb869a34341a58d1303d614a40058d1507760014025834b03ce346400d83a30756343c0af81ee83d700141a68d0d1a26012c1a581e71a32006c0f583a30756343c2678ac703df325c01b806d20ce27f43d841eb800a295402581e71a32006c6058ae7091e27a40f58d0f099e2b1c64b8ef500da419c36d8fb683d70df43c9400b83ce34641c883bb192e0e741be90791a1e002c33241e799a2079c1a58aeb1c7e342a0f3c4b10a76342c6688e3f1a16334468b834d1a2634341c78a551a2a0a640028b2d063612bc00d83dd2052344428087b507e210fa0efcd8f129d0766002820a83630964126825b199906a60df907d20fd06866ed8e3f1a99061602880570f1100161028ad7000905e62b6858a82ab04a40d041118582212207ec05100ae009a014c4ad005e387c33686af173a19a433a86370cca390c0c287cb0ea9001600280290222079c5644029800a2d3401480fd161e411c5d98be104ca093c71a40fd9972077c017800501fa2d3454482b90052322c0d88feb1766095c05881f71822198c79086650c121a045618be11d66099439b81ef0476076428785410dcd00160028155000a2c9c0ef8cb917ce38fc83c829906960d3433281eb178a3914025902d15c20f841f18bd117ba0fc41be8ae7150e2f2a002ccb9000a05e402d81df113206a40178529021e00a42fc81eb069a04a417a8b15188609745588c6b07e20bca17ac029005e17e41a684a505ea0be483c8ac70c6a2fec33484cd099e161433a8209170e11e45c281270b6a12120d4c02f0a5200a42fc81eb069a22e459a8ad11fd62c8c132825103520bce1da8ae683530fa41f88b3d1522151434283c882f30bdc17988a5000a01ec2f880fd02f20686811902c82f30bd417982dd05be173c3cb41558222079c54f40fd997200140ef88db094a0bd417c802f01fa30245958a990cd219d444c85291cde39c45bf901317e503f60ef802f00f6236c25280fd16a62a64333862902f20d2c1a681eb18860554025909d119505e671f81de82ab077c46d802905e62f9c0f584b7094a06a417b835f113214a426386270b0a310c452804b06fa04a43e88155038903f603d88db03be0bd40d082f901fa133426884cf04122e1c58f8e3f069a2e14025837d148a18ac5c740fd83be00bc03d88db094a06840d480fd0e2a1c5c357866f064e2a6445c817906a22b4207ec1df11b6129417a82f301fa13ea46dcc8b036230145a682f505e6001407e8da491972d4c62d8b1502a21b8245cc34d03d62cd4025902c800b00140f381108f9706e47378b9116b21d54827844b0c121f2c32a8e828fa342743e8807b0221220e1f8903290b3345468883dd053105560aa8d19193a055c69647c7895208ba0aac7c702aa054466447c7997a054c6f9475d81ee289a1a4c311069113a67eb875c809f0e142fe84e91fae013c08b47b9893e157c26d85d08b1317342c4409b87c6037200fc01f0135057e255815e8243079c09047b3895239c2313c4a5206d0c0e22083028633079c18c45ef83ce17ba171c4450c4d049e1aa82e2807700ec093404f8bf6013a2bec2d7176110162be84048ef30c7c4fc426b84d622e23b6c1bd18351c762708ef4807b00f4045858f82d2079c38e417f8b1e05fa301c2f90c051d9e17b8b5c87e70fcc441475d85e62daa2a7c5bf154d06be0d7854e8d1b12bc5a1462783863d3a105c71b041518963208fd08bd7006c0e58d608baf35a467c8cb702a2341220cc5eb0ae210622c4cf6b0f6a153410f8d1a8b0714142af855088a3072c3ae4443838e3cec46d443f9686160a1d0c4af0a0d0b8e1d18c0a82bf019483c815f099e1b842218da4855306040e240c58a960312026cbd7009a35e2148cdb31b5e36a46c584511b590a3e7b18a810331079e0f38205877222620f3c03d03d604a482280ec83632e4c64541758ef210fc4de40fd8b6a1a2a038c057039601c40d8812d1efe3ad40d6817505661db416c8b6705ea285c2c4862108420b8c55b8573086e0a8c15c85290d5603ec0808013021e161407e82a900f208143d790331982016c801804f0876079c1478a511dc628da147c7d7138e097476d41e7942a175c4f787d7164a079c335868d05220a3c77189c914260e84502443b9b8e1e0421d45d7942a232c71c84b917062c0c8308635197e1eca2c4c05700e2072c0d8812d1efe3ad40d6817505661db435582a904510ace009846882eb04ec2eb414390b23b8c426407181c606c409d82f50396004c0d580170b1201c42bb87b90b2d01c617a813b039606c407181ab00e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc5768a2c85c308d419c831f162e42a41e78c7d110631140e0c34d1919065622f846508c2297c09e823505c20df40bd81cd147a312c4618181057206542ec830103822812180c45f08ca296c2308a5f046a312c46180d714090b86230845f08ca297c09e8339063e3c9422a85d5085d08d621883ff019e0ce418f85df0322062c2ec845f046a152c76384c30a920ecc009830f05c20e6c21b830905723bfc754871907520fe431183770b761cfc3a086570d460564180890e86ef06442ec845f125a217426b8a4c86130ffc19c831f05c20e6c21882350a963b1c2a483b300260c3c261830906ee42bc27e81c486ef38945be8561081a03aa184c431046a0ffc19c831f0a963b1c2a483b300260c3c2618309215e389407590810ac10c26218823507fe0ce418f82e1073610a42a483ab0a963b1c1fd80b707520fe41d98013061e130c22f84fd06ee0c244824377857e0ce401788e317e90b8611a84c305c10c3e060854b08aa04f4187839b095e113c26f8e231c420cfc1bb4549898608d41ff8339063e119422f8a610a921756170839a8a93117c2328a5b0862177c0c8818b0bb2115448c86591409130e11a854b1d8e10c41ff8339063e119422f85ab08a60e6c257844f0b8a140400d85510a3a2672187c68501ca027211ac3ff08620ce418f830f153610b41cd854904690c3e21883ff0b620afc19c802f08ca117c1c7845308aa13f448e88b90ee2246449683b51256238c19c832108620ffc2d88bb9061e311c62e8ba5064e151427886d90cc2130c62b44fd8862114c21b80cf0bbe06440c585d908be13f40ac86570e7e16ec4de44fd8862115422f8453151510c6230845f0862233c067818b032a065c274885a8863118422f846514be118c53b8f2d0bca178c2ec843314fe10c42058a57076a191453e443188be11842318a771e5a0ffc15f8e571c4a31346318bab212e1cd419343ff88be0ffc232899c87ff128c230845f07460ffc1b88f2d070e28b21ffc3ff06e23cb21ffc3a306fa128c06783ff06e20e8c25180cf08c2062c0ca819708be0ecc42d8431080e040427488ce886304a44b043ff88c2062c2ec845f07fe175420087c90be606942188a7f09fa233a251c46108c6117c290837114ed113e2a5891e880b0afc19c802f069a236a19ccffb06710d96626888518f90ce6614844f185a0afc19c866b08090ce6378844f185a0afc1b28c0d1662128c016833916c90d961b2844f983e239461182bf095e0dfc60990970d8614ec378844f11db1b9c7fc831b2051113e230845f0b6a1734227815717dd101683c8b3086cb239461182bf185a0d945f78405024e23b42e185c90cfd101615f8405185923b624881268f2f12bc2e285010b7e1e5a472c8e5071e30b2472c2bf06fa1016609888516610dde1bb851d091e10141d88a73083610ac18d48e3a12e393c7ff48b988ca117c45c83b3123122e622f89168d83117c4ca436588c2117c0ab85b7089d0c9e2a280b906c90afe55f82bf02aa2a3215fcacb057e2b141938aaf1ff62aa41f188b88d6f1adc3608366864f2afc15f8ac508c6117c7fd8aa907c6037435386d1212a2ae41f88a64857f0afc1c48aa8857f238c1f0803315722afc56584a5071e0df45678ab506ce3914353832706960d345578a5507e20afc18d841091730d3445c8af291c70e24554803306fa2ad41c78217159d237e1b38c128b1f0124023858e842f085c1b346ed88ca118c72e444d80ca119423086ed0899236e45c86b8866f0cdc614444d88c2117c22648cba12e39945f548b99cea0cda45ac34d066d227e1d9846508be267244cc02f0d7312a4193407780e601da19cc4b508ca118c0228e1f0d720ce2442c4650b46428436344e9887e3d0408a4495841213a42fe848f092a03fc4d148598f822032424c13b05aa05f23c5c7811606093c3c58cf0906b004c072811f03dd2036009805700a207ba3f0c0130756012c0f741119016044441a411b837e1be437d864d1c5e046c0c9843e8fa3231c858891c8f731ee4454827b113d1ee6143828113c512fe7b184bf0f710a7e73e829f0262246a012c02503891f2e794805c8aab20e450689f10aaa280a2c1c0d3030d001600285828f7300143dc404f800a013a062c005018906ae00281aa8f7b001445a47bb800a27aa147c005051d1ed600288e48f6300145ad4077800a01da38dc0050e35146600285188f5b001446f4797800a238a14ec00505391e4e0028bac842b001410a4347800a0d1a39bc00510190436002810c82ff00140bf4165800a05921fcc00507f1119e00284668497001412543f3800a0fca386c0050e191c560028ca48dcf001459646db800a2d022a8c0050aa11b5e00287bc8d5300145294007800a001a348c0050f610d1600283448d0b00143dd467f800a1a4229ac0050a690c6e002831a8c8f001433f4635800a191a26dc00509b50e0e00283828c0b001430245fd800a17f223bc00508ed1086002842085ff001417f462b800a1b5a142c005050906d600281b4836700140d941a3800a068a0ccc005033102ee00280ba822f001408b40b7800a02da313c0050fc117e6213839a8be301b42b081ed163a01c47db45e1912e31022d4c24f04ba33d4675834d19d9159e127825d19e90fbe4ae894f12b625441f78954898f2664145887c8283) (q (ReplayFast.packedGroup 6 0x22ac0e48497087226120f5c5750a0618142b881ad09da08742fe4171802e00640d5416f929a25640f58ee282cf0afc0b985c305b20b6c15c85590ab6186c2c2807b02e205bc0b38235042209b424d8191079615c42ba857300123fa401b81a3003e1e8402e8bb520f60e341a583b306aa0b842aa878111560f42170c78b097238e422e8b82857f05cc2e185590ab60c6c651828f8e9a09b6108849b0a3d05ce30d817308b2234a0b9c1731afa05cc00d85590ab6186c10b826d01ca0a3c2e081170a3e19443a6428f80a217aa136c21702e62e0430d801b0ab61cb4394845915021744710826d00820ee46af426d8a9e08844ef421788b23d8a0b9c01b0ab6186c10b81731ec6174414780090bea083406f4217842e116454087c1044208d6004874c842f006c2ad8b1d091e116414741f79ab22162000c0011849079e000865c83af000432f41c1800218c20ddc0010cb5069e0008702832317242e1811682f7072c0bd8b67034e20320a8c0491f55048607281ee81bf408c7d54009801217042e180130ab6157c75a85590ca20c641af806b1f6e35643e0880d032a06ea004c53b0c42156c00985590ca2045c2b8800901bb0e04276803380da3eda004c6210026194408b85730a7600241c08926801314ec310806d0722234c3a14003827a33a2000c00300020544230800917b22f1c0eb804b070206545ef902d179a04ac571839303160f8c5f48bd301be4252004c003032212940008151001230d45a2835500661b1c33781f7150a096458287b517fd00ce0a88381189a0d9c09040098322000c0008151001200cc18c8af480670644000800300122cdc0a8826d0cda1abc01983e3072230ea019c00301ba0642004c15106be01ac009803703ae012c1c08195205a009c087812b072602bc0c58009006607046b18b39042e2d52004c151002600dc5858ad315fe0f74004418b86be062a0e0c4a504da09743328a831c8a0f8c6288367190d0646001800102a231dc61f8b4f06a6075c0258037095a320c816805d002601ac588810f004e0f8c5f180af0f7d000e000800304ce3034598804b032240b43638aef178219bc1368c28832b0d540259066801300040a8846508c2118c1c087630d4e391436883c7001202bc1b48027009630ba090c39318f9000e0908c1e800300040a88195072604840014195846a04840ca8c130d6e079a0cac001046a0d3462b8367032a1afa001c1c11859000600181210002306411a8c4705c20afc59f42e182a20e4c63642bf86ce39942694235870205420c8c15107260e0446f8c2c80030004090815107260e046168c1306ce1afc35a833680d701a403587bc800300042a58191094a12d445a86b30e122d242b1419183221acc35384d3169d0006250819102a21acc00086a709a60e0459c419786be1a4420d4121871a0542001c151071a000c0cb812115dd065e0cb8003046a42520cbc00302a204840cb83df0722308a0ebc39102a104860018c1f077a0cbc0a8812103ae0c9c11ac6d30d6a079e3768b6483af1184231845f174238945dc83871fc629da0cbc151071a2bba001c15100060f740cb839118e5065e00183dd07c205440aa83911615000e00186a70d660642001c46108c6065c1e383c5000611ec19541978da6065635a8191916a1bb45bd418b87e22b9c1d581d682a3117c23089b308be26940f3838f06fa08d415f8191031605440f3845308c6117c06a80d90ac2284c21988a0831705440f3837d032a0afc19c802f08be247418488e307c2311a0a8c1e7071e0df40ca846308be0ef40a88925117224741708377061d05460f38453071e0df421b82bf067200bc2f285df0bb2117c0c590a714ea0ed45388299032e05442dd873d0e1e2ce410b88cb094a14ba0cbc235057e0ce40178af9042e2c5a0c5c1e7071e0df411a82bf0316064657c8b17110a2b4a0c5c46508be267419c80d9057e05441c183210322079c1c7837d086e062c2138429046a0ce418f82bf168e0d943328e45212e317462b8405185e0eac1d483f10d220c6c20b418b857e0ce401785df08ca062c0cb85d916722d54841836f1ca616ea1c1c6c10323079c2298195046a0ce42ef84650322062c2ec845f06960ecc45c8a5b14c2196479f8b4508be119452d85210816230c06a8ad283cf079c232845f076a2672180c4af0b8a140433f849e83cf065419c831f08c6117c180889f07760dc41cd84af038a26b43738383085a079c2a585cd1f6a141c2ba862309b5079e11a8339063e0afc5fa81e715d211346014383846a0afc0a8815716150c060ca8339063e1794232845f133a26e44c388271e360dc451a839b09de1c920cac235032a0ed4180838f03020e0c5da8acc8707118422f89b2860306541d9814b06720c7c230846308be0c041be8455213e29dc534830907c20c3c1bb8c8d21520d341f88c4486ef0afc19c802f11c6315c623840521490c3e15f8339005e238c6264309846a0afc19c802f11c62be2180c195076a0ecc11a8339063e11842ec845f16ce0e6c1d383a306e2128c52b8a7d10b60c047748b7d14fe28b42628c85101a233a180c461032a117c1b883b514fa0ecc52b84a307460e9c1d2823516ce17942f185d9060204dc184864514fd0c262ba85950706101a180c46108be216c11a85d902f61a140e688cf1492) (ReplayFast.packedGroup 6 0x34c40da90451dd23ad40018fcd07b61a2c21d841f12c90066310853b00da00cc1128b290bc20c743db813b07960064097905f0e0907ae7188d4883c701ac0918fb7076a07761128b29101906d629b80870112004c03d841b082625840da81910f36002418e86d501e2089c01e8cc50aa61a2c0c381dd1c3623820eec26b039222ac42f80a71c5e1bec6a488be83230ee41da819515ce10345a58ab68303011c1d8403d983a05447d580470079041639d84f6820720cc794880081e3307401b906701db31bc11b81a281970e9c59440c9898e253a05fce9f072d02562ab875a80df194c0f3404d81a60b1c0c3403f9b42260200fc04d0a9a007c16b830504460ecc14e401f8a9a013404a801f0ac641d402d8ad511a9007e2e785c90b9a025401f804d00de170c00f854d048e00742128e79182e02fc39b835508010256037804d007e059c04a8e790b9e38941a5805b0b22236204ac55b00de025201fc5cd007d02562a680c90ac501362a6804d0ab6025403780c98aee368a04ac04d0ab6173c2e185cd0a9a091c00886830b9200640378e79182e18cc1a38e2502ce007c0e280cb0191013603785cf0b9217342a6804d048e109400e85631ef612cc00f839b1e0a138c0828518809b01bc2a682a50b9e173404a804d032209c47e084b307ae03c4052801f17fa0f241eb80cb038a263c4a780d908f1032e65f830d1db6054c0e240c9931e26542238dfd1c7e3592026c5cd007e007c052809500de153415285cf07ae03c40268249003a02fe271839a809b17ec15182d70a6e08a47948525009a03ac1f785911db6032204ac581032201bc5be8e570e8e173c2a680cb07b20ebc78c406f8b9a00fc00f80bf0a9a0a942e7806f0736003c00880951dfa03b484081810322160481980f10206065e5eb89de81db17342a6806f0022003c2e7801f007e0e6c05f82a503ba0d7c83a903301e203b420b41818bf63ca205fc54d048e00442e6806f807e007c2a682a50b9e0e6c03784870ab602fc1238425003a0de41d38196817f01bc2ad803f003e173c1cd854d054a02fc5d183b30746155c5b740bf80de121c01f801f0b9e0e6c2a682a50b9202fc120818103220fcc13880f106f201cc14d80b683030d7c0c040bf8b9e17242a6824918ce02fa0c0c537077501be03781811f8215dc8408c1d0da9060601f801f0b9e0e6c2a685c90b8607740c0406f8b9e007c01f839b0a9a17242e181dd00de06061238425003a138c3d6406f807e007c2e7835307720ecc1cd854d0ac6153415285cf0b920774204876707ae03c405f8efd045100fe2a6803f049200447f685c90a9a00fc12285c3096601bc1e5856280df01bc2a6803f0492004412284b30b9202940ee851f0a3a1214341856313ce1e140e841419a8a37446ea8cb502be372a037c54d007e09240088140807f00fc008806f028312cc1dc868280df0a8c25985c303ba01bc0c8818306f613b2037c54d05ae12cc0ee87f8807f0b5c259854d03ba00fc3fc854d048e0a8c25981dd03220dec456403f8a9a091c25985c90b86077432883cb1ef6201a00fc5c90b8602942a6814105ae30c4123815b0452148c03784b3003e00fa037c54d014a050461882470b92170c16b815b0452148c19985cf057207747db806f006e41d400f88e90f1a156c2fd8e1d1e521f2c1af88d515820a34788889b16e9056e0ad85370321056e0528141066630c40ee854d048e002416b82a300f6173c15c85810afe1a941c6838107723c64456878d1f6e1ed403581e303021f5c76d825d02b506063f289ef0f4a03645ba41418a9a0294618824881db17242e183cb0d421e9a05fc01d06f21e9c2438140814b02941c080bf05b202942a68249003a173c633816701da040e7bd837881db02fc16d82d9177215342e788bd033e319c124801d014a138c75e82210452004400c81dd08a20edc82240a58a9a02fc16c82450492040c13c80bf05b21534124801d048a040c0c086db03d6004400c87471772173c16d816703ba160445684b301da277c05240ed811a01ec15c80a3044a0eec1af82f311aa2004560828d1e22110c770858701d907ae10e8206830302fc2a685cf02ce3d9205fc54d017e0924122845902063d8c13c41218b5a116455d40ed90062dd452140bf82763da4090848702ce15340ee8b81030202fc07681ff03d6091c73c88a50022411446a82170a6107ae5808a2315aa418a076cf6914c635f205fc0bf007203b20c0c1cb1dea1e1c4f0412182ce3f02029c5cd0b7e17140b881170a6a12bc090826d0a9615340294121963208a2029cb970b7e17140b881170b9a12bc29a82651f86172c1c981811c42388c02981670b6a052c2928c270e5a2d7c11188a5071626a41488d9120e5014e1c985bf0b8a05c408b85350e9a14942e685cb0036388471181810242014c46641718a8e12bc2b181678ab6059c2df85cd003605c427f85710a6905c630d81670b7e05c42e6801b02e7127408b41718ab2156c147416b802619420b3c55b0ab2059c2fd82bf1b45059e0b381730b9e05ac0b7cffb073505ae15f81730b86156c0c8861b02d60b641e58fe90aea0b6c15c87650ae2241c1bd837520f61e2c0b7416b8aea186c1e582d905b60ae40b581631ea205c407181ab002615c450f828482e305c42ba81eb06f63eac1a58c0f120e))) (q (ReplayFast.packedGroup 6 0x26fc145895a801326240048add13710a8e41489b9043e0a8c56e851b13122e044e042a3854626e44cb821f021e06d44e080b512b50a8e34e861b0c462704134c98900320b244ad421f92b6087c13e907512d5087e087814083a3262414d895a83570614055808d016d05f6182822882f7088c49d4163813a072c0be40e584d2064c3a940e38606176c0e840b3813a05ea04fc0b3013b02745c08561013a083c0b1822701c6072c02d81ab0f060a1204ec0e3013a039404f821e813b0274094807102ce1a2c16f8229156e016c56b8b4b083e29ba14ec2c91e2102762b080e301ca072c009812900b601440a8869b106a11ac38d8073011a02747b48f25053a01244198cad19860a8c1b181c7015638bc37d839708de10e4525429d80a2016c3e58edd0af60a720ddc1bb0e010a6e16381c483ab0b0414d40e7859a039a090c5730b2d01b60ea8348801f003c03640ed85b20482052c77901d9014e02980a485c33fec5b88a4e855f0ae415740058a0200120a3c147086903160d680c4857f16a43eb42a9905609fc40c41a98e96064c0d4406d803a01b43a742a780fa097c6db400b84ba09640054087810e1e840e5816111ce06aa00dc03700662a5c2c7801a854b289451b827b13fd0a8e15189c3108e2572151c9cb138a09fc4ed41738c3605ca0a8c11f02a1087e077811f1019086e02e8285106a02f407742138ef203b41338c9b00622c82076cb25194200ac66940178aee1b52006c017001a03b208dc4af11d902d630581c3016a086c109811b038a088c113821f10521314152421b816a086c0e2828b05460a9641586231a42206c1618822854702d43058f670e72086c37a86fb00f607143478e2f087e063c0c98091055a033c128825b0d563f841118932816b182c2da810f054632047b38739023602d410d86fb00f62b54143897f038a38bc4b1843f0aee064c04882ad126a033c292827909962c6c57e832485470a8c143881c854720747ab88228237046c7b3429b82623e8a05dc15f1aa1009e0c38c9f04ba33e200dc01b1da601b40b081690f56009c3e2821d01750a460c38e1b04ba094469a418180960602147c20f0ea21582146c54d003e15920ebc1d70cfa08620cfc505002617142e683b306fe0a34147851d0762067c185428f8726173402985cb0ab2151c2a588570ea203ac28a428d86fe355a103c5bf040d09c607f8c16825f073c09788eb13c1092600e88e9049105960b288c084cb03ac44d807c82831644075807c809f187c16b804e809335cc6a2828d1baa12ac6e98271028236fc13282e90a5214f433486670cea18a43d984c91b96371c1be83a300960e046e88345196a0a647148049085628446c34141851a0502132c2711a8a0a346ea8dbf006a0ba4332866d1c8a1abc1328cb50d72371c1dd839d07460a3a132cd451b7e0ba433486750cca3914138828d1baa0e046e58be5181e16d46e381950be209946c3427186b609c2147c5a31b950a361c9838f196a2bac1bf8dcb1ba636fc2528dd11a8a373c3708d9102ae113c6d842718696303a132c323201d05061c4837b071a0502123c4ab1b8908de6cb831714b908d64978959102e2a744ad421f902a209c46b8828842f045c153847683ff00c412f900883231b9c2e28421060105d60ba877f1349062e04880ab1d221b32093c4ab0dc101f6093807d1a11049e0c58c950722049a0c5c4ef03fd049e10b8cfd043e33ec0c8818b024e340a0c5c07d1a1234140c58c95199e057c67f4127999e049c14c4217843e085c67d421f831632546678d05071634240af837b19fd064610f819119f508862eb82a883170e3467d8d0504420f746808d03042e33f40ca812b0315085e683834d042d08861c68cfb0532333a103c5c5022d01f6575838f07260dfc67f8ccf192a01946828cfb095a0ba414c86e10cca199c1ee85d7088239143148d01095e1734800836d1fea339423e8d070b0a428c03e41ff83fe33ec103821f8696085e71f8cce840f341c0ff8cfb005e34246678a990cd219d43328e451c7e0d3467e8d030532049c67f87b3066a168a093ca5500960df41d181271a0a0d0c4f483dd1a0107fe684837b071233fc682815f199d078e0e6884883230d64681416582ca064443441dd806e40aa0edc27b10f1074607b8ef0836b059c5c08ad482e305c47b141838b82171c08b413f83361da2034c039151e2ab46378069050901d609f853b09c20e847e280750a7608a427082090c3e060c799413f827e14ec27084af036a141a09fc21f0a761c7411184af06fe138428381db11d2288c02d805900aa04fc58085ad0e3a173402985891d8a074430141db89c212bc28381db09b2248400e81dd00b61b9c2e280530d1a15440e886d683bb136400b81db119a1e5c63841b5843e0dfc0ed88cd18e2012c3cb41838b5a14ec27081db036a08a410f8117095e060a0dac2a30616067427081db095e1f7c1118fc5003a417a0c8c0d501b222720b2c0d501ae23da097c1cf1efd012601784a90cda19a431b86af0cea1d5437f844b209d011e09480470092059200cc9b91e222622004c28712b5000e1138191071a0ed41dc80090006006409782cb05ce107c53d412f8026021c23481dc80330ee40f14003871a08940c88391076a0ee429b80190c4210840048381007a30740788fb71ab2) (q (ReplayFast.packedGroup 6 0xbd419089870c2626ea17ac2f518a62074786882a85eb18ec71786c90d3e39fc6974103876a302c25e80bf044e040c17a8cc282c70c74028801300ae1c7c1da8323044a058a191c31d00a20274009805708a2116438f81cb1912089c16f80711d510c761dc803a85eb08940e3831d16f20e5c14186fb173624d216cc35f00910a460b382f48503073c24a41eb803e15820b1c1cb002611a431a40bf80762d2c1da8ab7081a2b9a01dc03b044a089c0b180bf0091058e01d841a817f09ac56085ff100202fc18e403b800618841128227183a0a0414884dd0076058c4ef854f068207ac62f8a931842359c048874b055f146c4c341eb84d6312463d81c903d6314a140c225044e2e6470989df00921e7c1408d7685230a44209428183920a045bc4291a08a15d483a829105b234943ab8fab064606b40ce81a5044e09ac1129045183a14ec2cc89df0a9e0abc273839b086e116c58d82b9064e01f448383271526035c536432783923e6c63d42afa0be16cc15782df02fe0c0a16cc53b14d60b64191c53706350b8617081868643261c41386cf133900f601e809d0bde3eda18ec98b105626ec1b18944852318844db41d785e2075a0b1c357022e0fdc0b14255882a01220d8c291036201f412f82551a650c662088048862f168c19a8e70861f41d41eb8fa91c8d05960b28186861326a420141bf81d601f40df87d0860716440c342f3859604ec34542e9931a0a1c44642d9885617e211ecb8d0eea274205cc0b904790b262d78798831b063453c42ad9e0e3e9c780423b92e22acc11d898720de14cc4b842a3888a3d0c171426992f63722123c6f31a9508de12e824f19ed087e028811f024a00e409482290776081600980a3040a2f5a05ec561000f0274107821f1ff600e407780c102522af405e812500b6001a10fc09d024a4204712803901de02f40608129157a083c76283f51ff6186c02d8eb503421aa420f400785961244003841f034108360f687af177507e61b983b083a3074447a8863050223ca0e8c1d110ce09ec43241d1850e09f447f41bfa086035406b88fc837702744738e1c835708dc03e417b895a091a0a7c1ab037622040828823037e16440bd88810122053c3ae84e8829f053c4f341bf837606ac0758881037e247450580d300fa09f483a8a2a837f088c49d8823004200220ddc823134a00240b38b57035622040df82231276024463241ab8012004c0d58071013a2e045ab8823135625d44d285a1038e088c49d850f012201440dd8e6d00ae11a43a9843708a106ee840896705de10346a489a10dea15bc0d341ab838a07440049081044624ec17889ab035619e44d28615037a259c41189a112ea024407c8f67026206ea0e8c9a50012088c49d84490ee6208a0e1c0eb022906ae2068ad88327071c63a86410559063e3778922831b027471b41818f120ad20b8c937132a21f440f899b0122070c74e8d4882c7012c1a3413d8b6a158208ac2cd0b0504163b68c1512dd0406145804881ef02742fb40d187020ec2023c047213902164a6895d1e1a2562037d0451f561ec47e9405d80ba06041dd4019914a0122004c9a71372002430880191112070c06889af0d96256a004c0d1135e006444489b901ee26fc0048101038a04144e0806f12f20b5c042843708a6269c4da81330ba63b6437c86f50dca1ba40714085838a006444480d1135e15644d3808501d61d7c1e98b51136901be4ad89bf0202071409882ed001203444d78019111226e40e180f70582088c4148943134e0244223806f1d4904164df8101038a26e44ad80d1135e00644448faf0df219340e180f701a60452080c0090c46040469089788203006444489b9020a270408085a117f2269a082cb810011040600482b9173d002600c8009111100664d3882901a226bc3b58101038a02740e589b9038e04144c4801906d60ae437c86fb0dca38bc09e89c103ee115c4da8b1306ba25e44b580ff035504f61348105934e04040e289b9020a0b5416d895b12f20b0c4e0410581a226bc4d38101038a26e4414820f137e15ac1cb86f90dea1b94374810508aa26d409e8459138104f61df84450319041610789bf137202744d380d1135e078c0b18979027a1c9c4da41018202270441481b9134e26e4223846f0dee194c08281cf12b6404433d8978820b052c0e88018820320a40dc89b91f5e1be437d86e51c5e04144df8101032602aa082cfaf0e021a8c5d389890df638bc37b8653134e112c41481b9041e0ae44ad8ea5031e02aa080c0d1135e269c4dc8759136a15ac1f686ad077a051c4bc40d19372269c08081c5088e03444c484d5020a26fc144895a820b07e4444908112d609ec4ad40d1820a03440fc888902e208344df417181a207e4444895b088e20a40e38af10dee194c8088b8b12f104162b485810aea25ac4df8af10df21cac4ad827f0b150406068845901a204045c081f9111203444c48f29041a25ac4df828315b90406068817105720b6c00c40d19382034422289a681a3269c4e08101038a20a41f4895b0c16071c23a86f70e0e194c37c86df059a144c06c864901a216f42ae859b0b3a1b741e684a9020904060fc88891052071c08089a71df21bec71780ab011a20320fcc9b9054626fc0fc89890386087c5c089c10592269c5b1847112d615a472642c98546) (ReplayFast.packedGroup 6 0x5cc074827b0a2105ce012817314823a240ea417384f628ac5148cdd1201050e013804d06360122009c039002501362ad855902d205cc013861b009a10dc2e889a50ede15642ad816b0012269430a804d086e053c0b48167109a287451d83991e0e2cec1b0832f1b2a1c6444d8193110101360a785590ab609b40b58009127601344d28773028501364a9814f02ce013414d890a81433a84781404d8ab2156c0b58953058e077a013c0271416053c01389f102ce23e42d689ed057a16ac5048839087a2efa013c5ad029e059c013821b0141009e0a78167004a013434786990d26195c2d585ad0b86009c0c380eb17723bcc0ea8f0b05fa09ec51541d5948228fc586890a804f053c0b38025009a1a3c34c86930dfa16ac0138009134a3c544268a1d1e01009e0a789810006059c2e1804d0d1e1a6406785c11e16009c48e404d8b5616b42e1814f02ce0754026414f844e053a0eac5ad0b86059c12381d501d60aaa0eac167048e16ac2d685c30b3217cc10d80eb030e099414f81d504561aec45442659162034c481422b845609d2123c5ab0b5a16640b3820d014228bc51f81d51cfa27cc50d404d948229a45198a35123a3e9473e8a2b04563bcc075804d118d086e15d82c7120507560ea8fa5123508360b382fb07ea3c4205fc05b017d022606b82a2810f02240434209856600ca0dfc09d037d07e614681ec819715cc13c407380e6032a082c10f020903160ce80c4835f001416d861f1d09067e01c821a832306f40dc8826800b06bc29d817305f2064430f819f067e0ea4002419185f205cc4ef837f18e2149429d8190835f0be40b9826500ba06bc20841e58826083c20841df829e26020d7c3b302e5065e1df884e82e7017429d8c3880eb35545c181e480bb0d4402e82f9003214ec37384af00ea187c28087511d8608240ce822302e606c428b81af1856077a0b9c0190ea22f0a00cc4af00ea0be402e85010412016c0fc801880eb14ec03a86e7142e05cc1064075895e3f0202ec05d0a7601d4244891e80eb173402ec05d071e091c1c9807517020a3c28a86011f550176123805d071e0e4c28a405d807214ec1bf84af1ff214ec02e828f00eb14ec1dd8075032d091e08d853b077601d40cb82470b9a1d42123c0750a760eec0cb861f17ae140428282470b7e1c340cf411b8a76046a132c53b0ab216fc132819e8307164c2ad85590772060c1368228859314ec2948dc51b0a35045fd8cb28017002c1648d4704b6353a164c25f04ba36ca005cd1d19b6002c03e426f950209ba155c89b0142061a146c1671ef5004e00982c8841b004c10640fd802603f2043c013010d05ce00981728323004c0c8426f802612fa132c013060107be00981ee830b004c0c2400580260012123c013083108de00987888413004c3dd40cd802603320fcc013179d06be00981ae83ef004c57241df802615420dfc0130f4100560098014815b004c0564145802605120d1c0130ae1066600986a082d3004c28e415b80260662083c013020d044e6958cc702a6385a084c26509aa06fa07bc7db046e091a060c0130ae22d2c0fc4097818200e407b81128117025c004406b8452078c44b400387220ee41da853702b6000c05f8194800714ec55d85ab0c3a169c7b182270006004c01b803b02c612fc0458f2900d61e74084831882b70e341da81630b8614ec0ad861d06660d1415c8227012e000c11280f11f6e3b7403581c5120e040c223830c81db189463c4097844a025c0b482fb15be03b415c8a6681db05a407681df00f6025c0b4881f1332068c49b41df812e05a417d8adf0a7614a40fb80ed196234fc6db8bfb1b0503b64a782fb0a7641640ef82bb01da25ca0fbc38503ee05a417d81df012e2b7c29d8529196234fc6db87951b5907de04b81f71ef608220fbc14b070a025c0b482fb15be14ec0769059196234fc6db81271b59068e3098bf08313398c7a74097812e089c500416581d6059204bc09702d3089c4be4097844e059c04b8189122e244c48a843902d23b8a0c4c22702ce025c0b4899520ba3b8a0b4c16703bd025e29d82250b56114c2ad8abb051a025c16e41618c4610343be415f870a1b8a029c0531f8505663dc8881143609f44f840e985563b2205dc09d03ed011e0358fb6805300a46da402f89521ac4363871711320d2c18b4029808e32ec05d802f1bbe00a40c38d5104ba198c6f8837d0c723792023c3911be200a40c3802f008e377a05dcdf50052061c0178ddf071e37c4023c3e302bd00be017838b1be900be1c683891be232ec1bd80bb1bc900a6014802f19763fec6ef8d51095a2a9433686af1bde011c0748df1031237aa017cffb1bbe05641a5803c80533fec6ef809d005205a40b08195034640b420f815880533fec6ef8d51095a32ec017814b005201d45528d89206a19b20afc26f1aa1011e1af804682b338fc6a840299976033c6a88df502b200a40af8d888053033c014837b1bbd057e00d8cbb1aa237d46ba90790cca19c40678159070a3af410881f11bc60e8c1be8a111fc642bc2a5830f1c49056683c86690cea19b431b86651c8a12ac0168de502be0194267807f1ffe168c73884fb211e06e4099850d02b2195471d4181802600dc27c81808207209c66189871282122c4dd40bf987a02fc197822702c60ed40818025044a)))) (q (q (ReplayFast.packedGroup 6 0x120c3b084cd1b0a3bd44948385050a35c4108806f03e20d546dc4061800a01846e2400d9ff636346a0894b1b760194659800d1b0a019c70f803100fa078412980691b51019e0338ffb196600146e28d41129619943348e4500ea19d41c881c51b8201de81d908e80eb3fec6e180051b8a058c004852b0a5a012c26783131a82252c0e98bbd1c86120c75685430a8208c40d3863b014e205a006cd8d000a37146a0894b003600cc1c8807d02963704058825703fe036c6d4810f001a077402440659ff600146e28dbb099e0c4c6c68d411296370c0e98bbd005a019403086650cda19a472286370cea168c503808300fe39c427d80930b3e06e4055852d0a562fb431d81a7096a15042414061a0f2350202ec37d1b81012e25b8d70807f36a46e28dc10b6e35046dd81ff045e01f41498bb880573fec0028dc50b6e3504016894b1b862a94040866d0cd619a431b86950cea020c3c880610a5a3c4c16982cf04be094c149807d17723632013c15300562dda00cd003097a165a009c08d1ad5000e20483ba8003000400c859304ce009c18d82070026000c1da835f0a9e01dc1cd40138ab600642c9802702b61c541af803f002605b40f240138032059c7be8027063616ac2d687150002004c30d804b081a2b6c840864703620f441068a3505c1012e01f8019004e156c2c9815b0e2a081c00085590c360cf4137403f98720062013c0190ab2156c0b4816b1871006650b805d0ab2156c6d181a31d6a059c06e8ffb0ab2156c6d185770032000402e8f63003e068c2668ad91d6a004c0b3861b0b0a16d4013834b00b603ac109803f05ae088c182810d09da01cc2c8862716e900fe075805d00920744089871300e9009e2ad85591b46068c02e800107760dcc0b74019800201742ac855b1b463d8c00f8167044e000c11282dd077200ec0b7818502bd00062ac855b0c36173c2e08001004e05ac08b831b0aea3fec00c81a0804f00042e78167004e00fc20780eb060500fe01380011ff60d2c2e781a0804f00042e085cf0ab6059c30d83890776066408b831b0aea00640b2800711d6030200cc0190096107a000c0010ab2156c013816b02d23e841dd400181aa00fc0138099000203a40b38105086e038c0798001004e00fc07480990582038c00980d70b9e02a406380cb12d1031e13e824c815302441788167020a009c28485cf0c96193c7458e2f043202a40fa814d018e032c0e080f51431038e0b381050ab2156c1368941002615642ad826d0b9e10dc23786f90c9a17b449880cb97aa34c204cc00101d2059c082803f0026035c2ac855b004e05ac1368169086e16d404c82c70582032c23786f90dea193437286df0d921ba42f683e5077a03cc4ec89cf139627441568b3b06c20cbc2d8838713aa038c4e940f3812211bc37d8e2f087d032e01f85b502ce004c21b80270ab615640b4826d02d603a40008099058e275c51a8a3d01ae03ac2298095021207240658a471cae102439040cb88a6292400983bf069e348c0c18a388133041406b8099121e24ac14386170231026606b846f0df21bd437d86df0d9238bc1f380cb1212244411e88ef11ba3dd2000c0e9007e15642ad802702d609b40b48509086e004c0b380010132202c40880cb850e135204cc10501ae0b1c4298855022220c4425861508de313c04c86f90dea21145b686df0d920cbc1f2839f077a0d842d88387032e2142000c5590ab6009c0b4882101d2059c082803f0ab2156c013816b04da142421b80cb10360bb41608813100a2044079846f0132185414b870116da301c000832f101e07f440440cb804e173c06384e501962732079c105100a063c40840cb82ce05047618677033a032a063c5c10b9e156406382b11d7e09040cd87a281d300fc2ac855b004e05ac13681690a1210dc00981670b6a03a43d487eb0fde1fdc3ff82c101321ff43b6846f0c2a0f0c37a86dd1d161b2449187c7073d03a62ac855b004e05ac136843702ce03a443888730ee62182074c5590ab6009c0b5826d02d203a4461889300422312074c1b90ab2156c013816b086e024c07488d11d3a11ba074c5590ab6009c1368875086e1dcc443403f8ab2156c013816b04da10dc01f87f11146223c3b988a0807f00fc06ac167038900fe2ac855b004e05ac13681690a1217ec21b801301aa06dc01f8841106e20bc1788099107e11bc30a86f90dea2db437286df0dd20cbc1f283bd08a620f439980e301e6101c41d403f8ab2156c013816b0012004c21b80e512b1009e2e0831b0092114c0b385cf004e083c075861b0b82045c2ba831b007e013612d825919b100fe83d81670b9e083c00980eb12ae16443988954804f170430d81170b9e00fc2ad81a3079615640638201004e170430d81170aea0f2c4ef822907721f8a01fc16707e9009e0b3829b0ab6170430d8117034615d41e585cf002615640b383f5018e07d42758201215a071449a82eb103a00944b18983130a024407c813303ce075c37582d08027059c0a7895300260a6c01f890a8027004c2e780270c36013408b814f06360f2c2ba8049071203a200cc34b003103a60ac805b00a20a9400cc347083d004e2ad80270c36013408b814f063600642ba85730796254c2ac81670ba20ae400f814302b2004c02d8051054a0d1c19682be8027033c76387450026) (q (ReplayFast.packedGroup 6 0x2f5c01f40478362005201dc371007d00d601d8b81008e00c42b0814f03f22c742b08585092205dc00a838d00a61d1c062823300de01fc040824f19ea33ac66f8035052a40142d44081871a01fc08d80f7142a33346658175083a0e0466a870b088a31a44b4407f84a209741f18d3680df01bc128825d1a7501be679824f19b5014e2b08177002a0e3466b825d049e014c68e8cf31c7e3fa41a5908101e1014e0bb81750702350a023c1bb151e16e401dcb9f179100ce1af8046806300c416a8c31066600ec0298eb500de00cc15b89e720bd01be01b823680a700c4029835f01e1014e01d803105aa4204029840f008d014e61880371d6a1f0c27c905f056d00c60298223027634842f482b514c62e7c018905080a7088c618803b0c460c2c0cd819d065234c482f403b8ac200c602985ad05ae0ccc0c0401d91020054008c5850022007412a81b50ac100762c88080802301c42c2803100221fac01d90710df21bd439586c900de21942c0810b070e395c197841b16760cec43540118062161404580111cce161404080cf012e00c40da8add003a15a42b68309114e06940ce82db191100760da86110b161cbc37e8085087211b2008c07f048a090c2bc8011003a030c4d481f68117014c04b4031812e02540298097012a0ef43a38b810062022c04c841d0109022e04590710df21cac0378e67114d00c60da803109aa10e404240998c221fcc3fd81350872169421186e90fb9025604b808100e21fac01d907101161be444d872b00de219424080050afa114c04a40978b0a1582049c1e307221aaa040c58501021582045c28907290206038808108720714042cb81036a2b743fa8031116e0e5c7928f470dea0d8410188b281031614038861108da1be436f83e5077a1cac0378081036a13540428b81114d02160da858500fe0952040c3bd01d6219403f841510da349c1df845310dd01fe72b88c9070d01c62238611037a398443d87ed014209da037c27f02f1019617d804280bf13c404086150cc21b1402f8749176e023c23f405f9e021bec71781c713f6315200ac953011624bc40b805f12b2005415c8bbf00fd0056045892f00fe256402f8009102e3c0438086a30df638bc045892f00ca071417d8bbf0c1a00544ae800100e20bcc43b8e8f0aee09e40ce81ad13ea05fa00ac5851ea61e7402880ff20ea2bdc00a405f92b210e42228065038a257c4ab806f035e3d1c0b380850f3a41d402f408b92b20024010881680cb01944ac844700121dcc40b4065925e022c111894d00ca25744ac81bd0012111c23987010d46052c0498027177d024e4a68ba71085022e032800112b90206260850b14610196032808112b2111c0a589490b0a022c1118ad51b323ca458085fb11d203f2032c959037a002422384730e021a8c40b860d129a088c16c8064810302044ac84470446022e40b895900121dcc497408181022562032c009129e13140324081929a0a0c11c4071800201c4345899f017501be0378f2480ff088c4a64079a0661e2a03bc2ef0ade179a022c3ad008901d606c8ee680e708dc15b406f870201bc09b8139144501be037809d039634e2037c1b505b101b600e81bf186101ae1088042804b007c76e4003804a000a033c025043d0026012800880cb009411a4063804a1d32030c0250961017e01283ee80bb00946c9404b804a1c42022c0250a4d010e0128228807f00941dd403b804a21ca018c025117500b60838272805708745ca40258a5200941dc808a804b0ed411282270696058c01d805700a202fc01281c5005a25fc49a881d130e062c629802b06c238bc4c286fb028a3ebc150898c805b0d2c0168c530c7638bc36486fb0d3e2e9c01880010e3242043c74031806226744a08103066241d44d640318c3221fa016c8151042209c30c87cd104a41d438c882b10663c32015c81d038e27ec40e8e2f0df62c1c4c683970002262a013c0010595006e03e831f009206ac1f1888304d100367fd8d411b86252c0028dc5001a009c6dd802b1966012c6b8801b00fa010c018811d0422199401686891c8601143178db91b0a065410e82091019006e01e801b00b6361424c8391007d010e4a5807d023a1994722802d02c608a40e683911b8201ac0f181ff1b0a36a48078307073a1212016c6690cea19947228391038a3edc6e0805f00ed00ae0138ffb000a37146dd84cf001a35044a58dc3154a049c56386bd1ae219940dc84b70ce239142d18bed13f6010c79c81f0804f00347fd80051b8a35044a58dc3070232cc01680271b0a13440158073154a35c416486650cd212dc1148e43058a010c75b8da91b720a4c183817d14aa0d541d183410495010e188802d154a35c4332804500da390c338862d03e614fc75b80af04c619ca015c0051b8a13441c08cb300c6350410881e903f5009e7fd8381196600345518da906fa37040ab802a801b3fec0068381196636340028dc51a82252c6e180610cca19b4032804b0c6e19c41c08cb3008601f40338d85004e0172033c3851ae208440f88db906aa0e8c11283ba80871a041c08cb3008608441c28d8500ce0c5454a4067812e36f2021c02d1d2e361475e80791ae20a4c34480b9008602b46de4065870232cc03086650ce2370c0258d8d000a37146a0894b03a6094c12b8da900fa025c6de83150a8a) (ReplayFast.packedGroup 6 0x33401f4039807611541cd40119952004200ec211003900de10880448007000c3f44033840a0042017c249002100b610881d880572f5c008402980061f5a00fc0030fb1006e0018260802f000c665400f800634ca006c0a30021002e16580079a9a000e00182d9002a001c12c8ffb06be0d2c0d0400780060d6c001805b001a01a401c8007002a000c16c800f044600741458017002a0b64127800a802f00e40c6400f802a22bc0c6872d0059003600182d9002a001c12e824f06be07ac678400780060d7c0038069142e000475a858505b200344f38e25002a093c001800b869638fc005400d80aa00e402182e705be23a451187ab005606ca003c00300b6000c1af8a17002a0b6412e824f04b20d2c02c8007001a00c44f38fe91a79003603d80150086003c00b826b1892012c0538e2f0d3e3c5404a40078006161400a82d904ba0d2c003400b9b3632bc4f28d6e800f38fc64c8d1f13ca3382001cad7000600f400a800700de011c03e800d0a9a097c01484f51b56065461e803f075609c482f880d1861001e001803d001603c401b806d11d631bc00a8007039e04bc3158b8300f20a62003c003001603c401e800700a5002e003800300662f2407880850065001e001803d000a0054003806f00fa00340bd825f023a00a433686af01360e440054007800600f407880070002021c17b4007800600dc63780f1007a00cc0448391052200d40a7807d001a0f8c1348e3e8007000c0208003007205440aa80df024a0144003828f0086081401f4007800e000c06f8067044600140aa8125013a00e400a800901de0bfc0c684670ac23ea4046804f0b6a012415480ab049e35ac71f805d1b4d001e001815102aa3ad469880df0002389404e800705ca0bdc01c80510446067c03981ed1eb1000e56b80a5000a005450a800300de088403e800d054e387c12f802e8007005400f801b010604bc475813f039e18ac09680fb00f2000c030808e8107007c00d800300a7012400a825d0f3a2b7c61e8eda803f006c00180a51d5204ac02980b3000a285400a8e1f038a19a433a801f00fa003406c8298803f088c0028a15002a093c12e85610b6a2e2c00f828101ee413c67140538086015c05982dd05ce35b40c2801f1f31006e0018053060e006c0249045002a032412e896d1db641d45d484bb042e2f6a00dc003208a005400d87d512d9014e8228ad5003700347548e3f00360a62001c005002a000c037822100fa00340bd82a704be0474017ccb10cde00bc1be8dac8007000c0298083010f188c00a812f0b2e0124043824f04ba34f2041c00300a6088c0a785930246000431181cf0012004410a8083103e266c4ca80910925020e0b080010922400c0e780a5000a285470f866d0c6e420400a803f010616a404940839fd239e44f086ab0141014e001800105ed000e00a904500a6188c00189e70b2e012482f8575010e097403c80e08007014c1118623000202940028a151c3e19b431b866f183a411400a859302e21e4c209907520be03dc049824f04ba16a40018ceb19260e8c0178cee80a700040528005142a387c33686370572010c0298afd064a020a055c015001a093c6578d9d091a3602037c25900dd024e00a800d00fa0a6412b80d919561d546bf408f8ace2cba011c02313150226206869107562b9a041c0090132241c0e48c7b18923c442228d6b0f9e21ec04780ab010501d61118010803b016c03a801d0002222a00ec01d110d01d6008807180b600243f68887111a1dcc222888080cb11243b9405f813a024a008c0430022017c16b8947128201d4032805f0022058449e908112620b540e28faf0df21b9429c83bd1276051c057406590ea017c008801505aa0a4c15c8941020a02c449d834b021e182c00a844501ae0b8c04487e701d601f437c86f71f361b7413e86870ca6166c032815d0389019644c8e3f0d4e0984340823e802325040388011015a019402185770c462e7c2cb801502aa21d408a81c480cb02b44a08071002200540328b9f038a070c43a40b1816a24da032c94100e2005405680651122272c13e80f507aa24ea057c93d0eb224fa056c94100e20044107804280e3010c0388075815a250202fc93300be01d44a080b1128d01d643a8b810ea2071400a82b912820024098861500ea24ea02fc941021e017c05c80718002251a02fc05f00e202ba05cc933128202c600a82c3127502be00889dc80e301c42ff80ad80be2512038c0ad00ca276c0388b8111e101c644a8071002902b602f804280c70054069828b00c5017e02f8011128d017e02f80148157111c072405f80be0a2c5c081c500e3034c031c04902aa01f202fc05f00c6071202fc05f0ea22e2c15c893b1c6624ca02fc0711275004640a89450022010a009c0ff1019004602f80110012004c04e8093126624c43038014802703fc009880c8023071c00a8011051603b2008c0111275017e0e28015001225140e38449059a06242ee900b126e166c79384f30ef61ddc02f82ad076624e2054cad5009102860028147074e3f5204fc1c9053a025204cc00918422a4c62f81a9055d025e004826b15aa08ea04ac3eb10f5022e00f8afc810f164c5a582bf1b8d021602b8043007e149405180d105661f82040c05100ae1a4409481450292011a03fc087013d01be12e818680a7))) (q (q (ReplayFast.packedGroup 4 0x2d840048075005226543b98065086e01fc0e240058016003c5b081612102053c2c9800b0b6a12440f683070012182403a90030a1e02446b58995135a25a400f800500be06140e2869100ee00dc73d89b2800b002c02b812302aa0014172880d006a00e401d400f80160c1c0048075001e04842cb8575200600447fd8028802300844ca400f8016164c03a8091060e0ae40048015183a35ac443843f001e1e4c31f863d05aa1a1c32981c501ce034c4d9820b0035003e4439045002a00445d7896912ee09f4116800e802341145d78324801b0084004400b8022016c006806b0022015c028802b001a009c00a801111d6004c00680270012005400580071b1e0a6c6ae80231039002e005800d004e00540088049004a3162005c01100a2015c006806b001600ae08f8125006600fa005c00d004e005400888eb0016004e0098c590091002e173800a804f0044000908105ee02f4003804711d6009c0e589e0801b01ac008805b00ae01440958123007e00ac00680b703de0ff40404011808202a400a8041142e0044017804305b100be03583251a6215340178059020d00460208049142e01ac00a8043064a34c4008808b02a200f2020c35f012e0d7c0204043812a3a3c0ed4041802a000404c82e9186e027a01ec049009a001a01dcfe920f6) (ReplayFast.packedGroup 3 0x6000882c80070d7c00585b5002a055400480750a1e0014413881f016a1fb40e7816116c2053c22282c3092207b41e0881b200600c402f81230426000c0e2802d094e036400b40058016001c0078075003a0014006800b137626f40318b810389003e005800700ea002400280210016002428789bb137a265434b8b810e46071432181911441001e0058075000a002401080011379001609e800b002a00145cf81c5059a001c0058075000a2e7c0e2820f001200540aa8021022a221a002c5b50ac2002c00285b5001e279c005807500e20244004801505b209f46b58968801f0d7c002c00b000a0c1c00781610032)) (q (ReplayFast.packedGroup 2 0x1c000c00b000601d4002800d00120002006c00b003a043c4f386770091002600580030c4604840028827002a207c05a87ed02c22d8480180288007002c03a8005104e0024001882b001a20b45c081c50322018c3e9801d103d0036001813c800f20ac03a8009103e163430782a920ea2092001c0050006) (ReplayFast.packedGroup 0 0x2c002801500ea000c000882b020200740058015000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23295 : (runProg 6 (evenMask 217) (s23295,get4 s23295 0) p23295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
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
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h68 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23295 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4749 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1064,(R (R Z5547 u90 90) u112 112),Z1064,Z1064⟩,⟨Z2237,Z6518,Z2237,Z2237⟩,⟨(R u127 Z3260 127),(R Z7761 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4945 u22 22) u86 86) u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1400,(R Z5865 u112 112),Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R Z6690 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3553⟩,⟨⟨(R u79 Z545 79),(R Z5120 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1630 u24 24),Z6148,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2787 102),(R Z7112 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3764⟩,⟨⟨Z722,(R (R (R Z5366 u22 22) u86 86) u106 106),Z722,Z722⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6310,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3063 127),Z7413,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4259 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4791 u22 22) u72 72) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1181 u83 83),Z5606,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2301,(R Z6552 u44 44),Z2301,Z2301⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4975 u90 90) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,(R Z6056 u92 92),Z1471,Z1471⟩,⟨Z2541,(R Z6907 u82 82),Z2541,Z2541⟩,Z3618⟩,⟨⟨Z595,(R Z5177 u106 106),Z595,Z595⟩,⟨Z1726,(R Z6176 u82 82),Z1726,Z1726⟩,⟨(R u127 Z2849 127),(R Z7140 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2002 u40 40),Z6411,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3128 63),(R Z7607 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4823 u72 72) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1273,(R (R Z5734 u106 106) u112 112),Z1273,Z1273⟩,⟨Z2355,(R Z6592 u116 116),Z2355,Z2355⟩,Z3395⟩,⟨⟨(R u65 Z441 65),(R Z5014 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1506,(R Z6084 u44 44),Z1506,Z1506⟩,⟨Z2652,(R Z7004 u44 44),Z2652,Z2652⟩,Z3665⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,(R Z6212 u82 82),Z1812,Z1812⟩,⟨(R u49 Z2927 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3879⟩,⟨⟨(R u15 Z764 15),(R (R Z5416 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2095,(R Z6455 u92 92),Z2095,Z2095⟩,⟨(R u122 Z3209 122),(R Z7648 u92 92),(R u122 Z3209 122),(R u122 Z3209 122)⟩,(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4906,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1313 u58 58),(R Z5834 u112 112),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6654 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3465⟩,⟨⟨Z484,(R (R (R Z5081 u22 22) u86 86) u106 106),Z484,Z484⟩,⟨(R Z1549 u90 90),(R Z6122 u92 92),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2733 113),(R Z7058 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3716⟩,⟨⟨Z702,(R (R Z5340 u22 22) u86 86),Z702,Z702⟩,⟨Z1871,(R Z6250 u83 83),Z1871,Z1871⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),(R (R Z7278 u44 44) u82 82),(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩,(R Z4093 u106 106)⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z5510 u90 90),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2145,(R (R Z6482 u92 92) u116 116),Z2145,Z2145⟩,⟨(R u63 Z3241 63),(R Z7700 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4755 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1071 u86 86),(R (R Z5567 u90 90) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2276,Z6526,Z2276,Z2276⟩,⟨(R u63 Z3266 63),(R Z7787 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4949 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1407,(R Z5943 u116 116),Z1407,Z1407⟩,⟨(R u113 Z2527 113),Z6696,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3572⟩,⟨⟨(R u79 Z556 79),Z5140,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1652 88),Z6154,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2806,(R Z7116 u92 92),Z2806,Z2806⟩,Z3793⟩,⟨⟨(R u15 Z728 15),(R (R Z5370 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6326,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z7441 u116 116),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4796 u22 22) u72 72) u86 86),Z35,Z35⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z5633 u106 106),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2328,(R Z6559 u116 116),Z2328,Z2328⟩,Z3320⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4984 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1481,Z6063,Z1481,Z1481⟩,⟨(R u49 Z2547 49),(R Z6921 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3633⟩,⟨⟨(R u68 Z606 68),Z5186,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1736,(R (R Z6188 u82 82) u92 92),Z1736,Z1736⟩,⟨Z2859,(R (R Z7164 u44 44) u116 116),Z2859,Z2859⟩,Z3858⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2009 104),(R Z6430 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3152 127),(R Z7633 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4838 u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1286 u90 90),(R Z5743 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2364,Z6608,Z2364,Z2364⟩,Z3420⟩,⟨⟨(R u65 Z450 65),(R Z5040 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,(R Z6090 u116 116),Z1513,Z1513⟩,⟨(R Z2670 u20 20),Z7032,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3680⟩,⟨⟨Z669,(R (R (R Z5327 u22 22) u86 86) u90 90),Z669,Z669⟩,⟨Z1817,(R Z6218 u82 82),Z1817,Z1817⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3885⟩,⟨⟨(R u15 Z768 15),(R (R Z5427 u90 90) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2107,(R Z6460 u92 92),Z2107,Z2107⟩,⟨(R u122 Z3216 122),(R Z7656 u92 92),(R u122 Z3216 122),(R u122 Z3216 122)⟩,(R Z4540 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4911,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R (R Z5843 u106 106) u112 112),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3491⟩,⟨⟨(R Z507 u106 106),(R (R Z5085 u22 22) u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1553,Z6127,Z1553,Z1553⟩,⟨(R u113 Z2744 113),(R Z7095 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3733⟩,⟨⟨Z708,(R (R (R Z5348 u22 22) u86 86) u112 112),Z708,Z708⟩,⟨(R Z1893 u38 38),(R Z6258 u83 83),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,(R (R Z7285 u44 44) u82 82),Z3018,Z3018⟩,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨Z934,(R Z5519 u90 90),Z934,Z934⟩,⟨Z2189,(R Z6487 u92 92),Z2189,Z2189⟩,⟨(R u127 Z3248 127),Z7719,(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4764 u72 72) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5572 u90 90),Z1129,Z1129⟩,⟨(R (R Z2289 u106 106) u112 112),Z6538,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3270 63),(R (R Z7834 u44 44) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4955,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1420 u20 20),(R Z6034 u82 82),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2531 113),(R Z6884 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3591⟩,⟨⟨Z568,Z5145,Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6159 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2820 63),Z7122,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3810⟩,⟨⟨(R u15 Z734 15),(R (R Z5376 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6336,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z7574 u92 92),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩,(R (R Z4274 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4802 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1242,(R Z5659 u112 112),Z1242,Z1242⟩,⟨Z2344,Z6572,Z2344,Z2344⟩,Z3327⟩,⟨⟨(R u1 Z414 1),(R Z4995 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,Z6068,Z1495,Z1495⟩,⟨(R u113 Z2573 113),(R Z6971 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3641⟩,⟨⟨(R u15 Z621 15),(R (R Z5314 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,(R Z6195 u82 82),Z1770,Z1770⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7197 u44 44) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3864⟩,⟨⟨(R u79 Z753 79),(R (R Z5407 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,Z6436,Z2029,Z2029⟩,⟨(R u127 Z3164 127),(R (R Z7638 u44 44) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z4854 u72 72),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1291,(R (R Z5770 u106 106) u112 112),Z1291,Z1291⟩,⟨(R Z2373 u38 38),Z6615,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3437⟩,⟨⟨Z465,(R Z5051 u112 112),Z465,Z465⟩,⟨(R Z1525 u22 22),(R Z6102 u82 82),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2707 49),(R Z7042 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨Z688,(R (R (R Z5332 u22 22) u86 86) u90 90),Z688,Z688⟩,⟨(R u68 Z1848 68),(R (R Z6224 u82 82) u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2953 113),(R (R Z7245 u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R (R Z3988 u22 22) u72 72) u86 86)⟩,⟨⟨(R (R Z810 u72 72) u112 112),Z5456,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z2128,(R Z6470 u92 92),Z2128,Z2128⟩,⟨Z3227,(R (R Z7678 u44 44) u92 92),Z3227,Z3227⟩,(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4917 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R Z5847 u106 106) u112 112),Z1383,Z1383⟩,⟨(R Z2477 u44 44),(R Z6674 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3498⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z5100,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6132,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2755,(R Z7102 u44 44),Z2755,Z2755⟩,Z3746⟩,⟨⟨Z714,(R (R Z5352 u22 22) u86 86),Z714,Z714⟩,⟨(R u102 Z1899 102),(R Z6272 u83 83),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3045 127),(R (R Z7333 u83 83) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4173 u112 112)⟩,⟨⟨(R Z940 u20 20),(R (R Z5535 u90 90) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2217,Z6496,Z2217,Z2217⟩,⟨(R u127 Z3252 127),(R Z7727 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4737 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R Z5594 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2293 u112 112),Z6547,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u63 Z3274 63),(R (R Z7846 u44 44) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4967 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1464,Z6042,Z1464,Z1464⟩,⟨(R u113 Z2536 113),Z6891,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z5168 u112 112),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2840 127),Z7126,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩,⟨⟨(R u15 Z741 15),(R (R Z5380 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1969 102),(R Z6404 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3124,(R Z7592 u44 44),Z3124,Z3124⟩,(R (R (R Z4286 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1257,(R Z5713 u112 112),Z1257,Z1257⟩,⟨Z2349,Z6586,Z2349,Z2349⟩,Z3380⟩,⟨⟨(R u1 Z426 1),(R Z5008 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,Z6079,Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R Z6987 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3649⟩,⟨⟨(R u79 Z646 79),(R (R Z5319 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1791,(R Z6203 u82 82),Z1791,Z1791⟩,⟨(R u88 Z2900 88),(R (R Z7222 u44 44) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3874⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6450 u92 92),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z3199 u58 58),(R Z7643 u92 92),(R Z3199 u58 58),(R Z3199 u58 58)⟩,(R Z4392 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1299,(R Z5818 u106 106),Z1299,Z1299⟩,⟨(R u102 Z2394 102),(R Z6620 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3458⟩,⟨⟨Z478,(R (R Z5076 u22 22) u86 86),Z478,Z478⟩,⟨Z1536,(R Z6108 u83 83),Z1536,Z1536⟩,⟨Z2724,(R (R Z7048 u44 44) u82 82),Z2724,Z2724⟩,Z3704⟩,⟨⟨Z694,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z694,Z694⟩,⟨(R u104 Z1855 104),(R Z6242 u83 83),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u122 Z2992 122),(R (R Z7254 u82 82) u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5461,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u106 106),(R (R Z6475 u44 44) u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3235 63),Z7691,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4939 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5855,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2510 49),(R (R Z6680 u44 44) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3524⟩,⟨⟨(R u15 Z531 15),(R (R Z5108 u90 90) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6139,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7107 u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3760⟩,⟨⟨Z718,(R (R Z5360 u22 22) u86 86),Z718,Z718⟩,⟨Z1923,(R (R Z6282 u83 83) u116 116),Z1923,Z1923⟩,⟨(R u127 Z3056 127),(R (R Z7357 u44 44) u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4254 u22 22) u86 86)⟩,⟨⟨Z1038,(R Z5539 u90 90),Z1038,Z1038⟩,⟨Z2229,Z6510,Z2229,Z2229⟩,⟨(R u127 Z3256 127),(R Z7743 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4744 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1065,(R (R Z5559 u90 90) u106 106),Z1065,Z1065⟩,⟨Z2238,Z6519,Z2238,Z2238⟩,⟨(R u127 Z3261 127),(R Z7766 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4946 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1401,(R Z5891 u83 83),Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R Z6691 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3555⟩,⟨⟨(R u79 Z550 79),(R Z5131 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R Z6150 u44 44),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u102 Z2793 102),(R (R Z7113 u44 44) u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3765⟩,⟨⟨Z723,(R (R Z5367 u22 22) u86 86),Z723,Z723⟩,⟨(R u102 Z1955 102),Z6312,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3068,(R Z7423 u92 92),Z3068,Z3068⟩,(R (R (R Z4260 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5607,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2318,Z6555,Z2318,Z2318⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z346 79),(R Z4976 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1478,Z6058,Z1478,Z1478⟩,⟨(R u49 Z2542 49),(R Z6908 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3619⟩,⟨⟨(R u68 Z600 68),Z5178,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R Z1733 u38 38),(R Z6182 u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u127 Z2850 127),(R Z7158 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3831⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2004 104),Z6412,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3137 63),(R Z7618 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z4825 u72 72) u90 90),Z88,Z88⟩,⟨(R Z1282 u90 90),(R Z5736 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2358,Z6594,Z2358,Z2358⟩,Z3397⟩,⟨⟨(R u65 Z446 65),(R Z5032 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1507,Z6086,Z1507,Z1507⟩,⟨Z2653,(R Z7027 u44 44),Z2653,Z2653⟩,Z3666⟩,⟨⟨(R u79 Z658 79),(R (R Z5324 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,(R (R Z6214 u44 44) u82 82),Z1813,Z1813⟩,⟨(R u49 Z2930 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3880⟩,⟨⟨(R u15 Z765 15),(R Z5418 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2096,(R Z6456 u92 92),Z2096,Z2096⟩,⟨(R u122 Z3210 122),(R (R Z7649 u92 92) u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4907 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R Z5838 u106 106),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6655 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3467⟩,⟨⟨Z486,(R (R Z5082 u22 22) u86 86),Z486,Z486⟩,⟨(R Z1550 u86 86),(R Z6123 u92 92),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2738 113),Z7069,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3718⟩,⟨⟨Z703,(R (R Z5341 u22 22) u86 86),Z703,Z703⟩,⟨Z1885,(R Z6254 u83 83),Z1885,Z1885⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),(R Z7279 u82 82),(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩,(R Z4108 u112 112)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5514 u90 90) u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2154,(R (R Z6483 u92 92) u116 116),Z2154,Z2154⟩,⟨(R u63 Z3242 63),(R Z7702 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4694 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4757 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5568 u90 90) u106 106) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2277,Z6534,Z2277,Z2277⟩,⟨(R u63 Z3267 63),(R (R Z7788 u44 44) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4950 u22 22) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1410,Z6030,Z1410,Z1410⟩,⟨(R u113 Z2528 113),(R Z6702 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3575⟩,⟨⟨(R u79 Z557 79),(R Z5141 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u92 92),Z6155,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u63 Z2811 63),Z7118,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3794⟩,⟨⟨(R u15 Z730 15),(R (R Z5371 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6328,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z7567 u92 92),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩,(R (R Z4268 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R (R Z5634 u106 106) u112 112),Z1235,Z1235⟩,⟨Z2338,(R Z6560 u116 116),Z2338,Z2338⟩,Z3324⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4987 u112 112),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1482,Z6064,Z1482,Z1482⟩,⟨(R u49 Z2548 49),(R Z6959 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3635⟩,⟨⟨(R u68 Z609 68),(R Z5187 u112 112),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨(R Z1737 u38 38),(R Z6190 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2860,(R Z7165 u44 44),Z2860,Z2860⟩,Z3860⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2010 104),(R Z6431 u44 44),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3153 127),(R Z7634 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4851 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1287,Z5745,Z1287,Z1287⟩,⟨Z2367,(R Z6610 u44 44),Z2367,Z2367⟩,Z3432⟩,⟨⟨(R u65 Z452 65),Z5042,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1516,(R Z6091 u116 116),Z1516,Z1516⟩,⟨(R Z2671 u20 20),(R Z7038 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3683⟩,⟨⟨Z671,(R (R (R Z5328 u22 22) u86 86) u90 90),Z671,Z671⟩,⟨Z1818,(R Z6220 u82 82),Z1818,Z1818⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7236 u82 82) u92 92),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R Z3910 u22 22) u86 86)⟩,⟨⟨(R u79 Z785 79),Z5432,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2108,(R Z6462 u92 92),Z2108,Z2108⟩,⟨(R u122 Z3220 122),(R (R Z7662 u44 44) u92 92),(R u122 Z3220 122),(R u122 Z3220 122)⟩,Z4544⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4913,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1355,(R Z5844 u106 106),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6666,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3493⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5086 u22 22) u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6128,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z7097,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩,⟨⟨Z709,(R (R Z5349 u22 22) u86 86),Z709,Z709⟩,⟨(R Z1894 u38 38),(R Z6260 u83 83),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3024 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4162 u106 106)⟩,⟨⟨Z935,(R Z5521 u90 90),Z935,Z935⟩,⟨(R Z2211 u44 44),(R Z6488 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7720 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4733 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4765 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R Z5573 u90 90) u112 112),Z1141,Z1141⟩,⟨(R (R Z2290 u106 106) u112 112),Z6539,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u63 Z3271 63),(R Z7835 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4958,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,(R Z6036 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6888,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3595⟩,⟨⟨Z577,(R Z5150 u106 106),Z577,Z577⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6160 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7123 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨(R u15 Z735 15),(R (R Z5377 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6338 u116 116),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u122 Z3100 122),(R (R Z7575 u92 92) u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩,(R (R Z4276 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4813 u72 72) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1247,(R (R Z5689 u106 106) u112 112),Z1247,Z1247⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,Z3372⟩,⟨⟨(R u1 Z415 1),Z5004,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,Z6070,Z1496,Z1496⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6972 u92 92),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3642⟩,⟨⟨(R u15 Z622 15),(R (R Z5315 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,(R Z6196 u82 82),Z1782,Z1782⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7215 u82 82) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3866⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6438 u116 116),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3166 127),(R Z7639 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4316 u90 90)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4855 u72 72) u112 112),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1293,(R Z5772 u106 106),Z1293,Z1293⟩,⟨(R u102 Z2382 102),Z6616,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3452⟩,⟨⟨Z471,(R (R Z5073 u22 22) u86 86),Z471,Z471⟩,⟨(R Z1526 u22 22),(R Z6103 u82 82),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2712 49),(R Z7043 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3699⟩,⟨⟨Z689,(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),Z689,Z689⟩,⟨(R u104 Z1849 104),(R Z6226 u82 82),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2955 113),(R Z7251 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5458,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2130 u106 106),(R Z6471 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3232 63),(R (R (R Z7679 u44 44) u92 92) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4918,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5848 u106 106) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2478 u40 40),(R Z6675 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3500⟩,⟨⟨Z512,(R Z5102 u90 90),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6134,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2764,Z7103,Z2764,Z2764⟩,Z3756⟩,⟨⟨Z715,(R (R Z5353 u22 22) u86 86),Z715,Z715⟩,⟨(R u102 Z1900 102),(R (R Z6274 u44 44) u83 83),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3049 127),(R (R (R Z7338 u44 44) u83 83) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4174 u112 112)⟩,⟨⟨(R Z941 u20 20),(R Z5536 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2218,Z6502,Z2218,Z2218⟩,⟨(R u127 Z3253 127),Z7728,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4739 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),(R Z5601 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6548,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z340 79),(R Z4968 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1465,Z6050,Z1465,Z1465⟩,⟨(R u113 Z2537 113),(R Z6896 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z5173 u106 106),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6170 u82 82) u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),(R Z7132 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3826⟩,⟨⟨(R u79 Z742 79),(R (R Z5381 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1975 102),Z6406,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3125 63),(R Z7594 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R (R Z4288 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4820 u72 72) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1259,(R Z5725 u106 106),Z1259,Z1259⟩,⟨Z2351,Z6587,Z2351,Z2351⟩,Z3392⟩,⟨⟨(R u65 Z434 65),Z5009,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1501,Z6080,Z1501,Z1501⟩,⟨(R u113 Z2632 113),(R Z6989 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3654⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,(R Z6204 u82 82),Z1796,Z1796⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7223 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3875⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5413 u22 22) u86 86) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u112 112),(R Z6452 u92 92),(R (R u104 (R Z2081 u72 72) 104) u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112)⟩,⟨(R Z3200 u58 58),(R Z7644 u92 92),(R Z3200 u58 58),(R Z3200 u58 58)⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4894 u72 72) u112 112),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1300,(R (R Z5819 u106 106) u112 112),Z1300,Z1300⟩,⟨(R (R Z2397 u106 106) u112 112),Z6622,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3460⟩,⟨⟨Z480,(R (R Z5077 u22 22) u86 86),Z480,Z480⟩,⟨Z1542,Z6110,Z1542,Z1542⟩,⟨(R u113 Z2727 113),(R Z7049 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3706⟩,⟨⟨Z695,(R (R (R Z5337 u22 22) u86 86) u90 90),Z695,Z695⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6244 u83 83),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u122 Z3002 122),(R Z7255 u82 82),(R u122 Z3002 122),(R u122 Z3002 122)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5462,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2135,(R (R Z6476 u44 44) u92 92),Z2135,Z2135⟩,⟨(R u63 Z3237 63),(R Z7692 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4664 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z4941 u22 22) u86 86),Z247,Z247⟩,⟨Z1395,Z5856,Z1395,Z1395⟩,⟨(R u49 Z2511 49),(R Z6682 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3536⟩,⟨⟨(R u79 Z539 79),(R Z5110 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1606,Z6140,Z1606,Z1606⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7108 u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3761⟩,⟨⟨Z719,(R (R Z5362 u22 22) u86 86),Z719,Z719⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6283 u83 83) u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z3057 127),(R (R Z7365 u44 44) u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4255 u22 22) u86 86)⟩,⟨⟨(R Z1046 u22 22),(R Z5540 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R Z7754 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4746 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4753 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1069,(R (R Z5562 u90 90) u112 112),Z1069,Z1069⟩,⟨Z2240,(R Z6522 u116 116),Z2240,Z2240⟩,⟨(R u127 Z3263 127),(R Z7771 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4947 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1404,Z5902,Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R Z6692 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3560⟩,⟨⟨(R u79 Z551 79),(R Z5134 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1646 88),(R Z6151 u44 44),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u102 Z2796 102),(R Z7114 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3773⟩,⟨⟨(R u15 Z726 15),(R (R Z5368 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1956 102),Z6314,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3071,(R Z7424 u92 92),Z3071,Z3071⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5610 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2326,Z6556,Z2326,Z2326⟩,Z3317⟩,⟨⟨(R Z349 u72 72),(R Z4977 u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1479,Z6060,Z1479,Z1479⟩,⟨(R u49 Z2544 49),(R (R Z6912 u44 44) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩,⟨⟨(R u68 Z602 68),(R Z5179 u112 112),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1734 u38 38),(R Z6184 u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u127 Z2852 127),Z7159,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3832⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2006 104),Z6419,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3140 63),(R Z7623 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4827 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1283 u90 90),Z5738,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2360,Z6595,Z2360,Z2360⟩,Z3417⟩,⟨⟨(R u65 Z447 65),Z5033,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,Z6087,Z1510,Z1510⟩,⟨Z2664,(R (R Z7028 u44 44) u116 116),Z2664,Z2664⟩,Z3668⟩,⟨⟨(R u79 Z659 79),(R (R Z5325 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,(R (R Z6215 u44 44) u82 82),Z1814,Z1814⟩,⟨(R u49 Z2932 49),(R (R (R Z7233 u44 44) u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3881⟩,⟨⟨(R u15 Z766 15),(R Z5420 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,(R Z6458 u92 92),Z2104,Z2104⟩,⟨(R u122 Z3214 122),(R Z7650 u92 92),(R u122 Z3214 122),(R u122 Z3214 122)⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4908,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R (R Z5839 u106 106) u112 112),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6656 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3488⟩,⟨⟨Z496,(R (R Z5083 u22 22) u86 86),Z496,Z496⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6124 u92 92),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2739 113),(R Z7070 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩,⟨⟨Z704,(R (R Z5342 u22 22) u86 86),Z704,Z704⟩,⟨Z1886,(R Z6255 u83 83),Z1886,Z1886⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),(R (R Z7283 u44 44) u82 82),(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩,Z4112⟩,⟨⟨(R Z888 u20 20),(R (R Z5517 u90 90) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z6484 u92 92) u116 116),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3244 63),(R Z7709 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4712 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4761 u72 72) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),(R (R Z5569 u90 90) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2278,Z6535,Z2278,Z2278⟩,⟨(R u63 Z3268 63),(R Z7789 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z300,(R (R Z4951 u22 22) u86 86),Z300,Z300⟩,⟨Z1413,Z6031,Z1413,Z1413⟩,⟨(R u113 Z2529 113),(R Z6703 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3585⟩,⟨⟨Z562,Z5143,Z562,Z562⟩,⟨Z1659,Z6156,Z1659,Z1659⟩,⟨(R u63 Z2814 63),Z7119,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩,⟨⟨(R u15 Z731 15),(R (R Z5372 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6330 u44 44),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7568 u92 92),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1236,(R Z5643 u112 112),Z1236,Z1236⟩,⟨Z2342,Z6563,Z2342,Z2342⟩,Z3325⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4988,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1490,Z6066,Z1490,Z1490⟩,⟨(R u49 Z2551 49),Z6960,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3637⟩,⟨⟨(R Z614 u92 92),(R Z5189 u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1762 u106 106),(R Z6192 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2870,Z7168,Z2870,Z2870⟩,Z3861⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2013 104),(R Z6432 u44 44),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3154 127),(R Z7635 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4852 u72 72) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1289,(R Z5749 u112 112),Z1289,Z1289⟩,⟨(R Z2370 u38 38),(R Z6611 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3434⟩,⟨⟨Z455,(R Z5043 u112 112),Z455,Z455⟩,⟨Z1519,(R Z6092 u116 116),Z1519,Z1519⟩,⟨Z2700,(R Z7040 u82 82),Z2700,Z2700⟩,Z3684⟩,⟨⟨Z679,(R (R (R Z5329 u22 22) u86 86) u90 90),Z679,Z679⟩,⟨Z1821,(R (R Z6222 u82 82) u116 116),Z1821,Z1821⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7243 u44 44) u82 82),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u79 Z787 79),Z5441,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2109,(R Z6463 u92 92),Z2109,Z2109⟩,⟨(R u122 Z3221 122),(R (R Z7673 u44 44) u92 92),(R u122 Z3221 122),(R u122 Z3221 122)⟩,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4915,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R Z5845 u106 106),Z1356,Z1356⟩,⟨(R (R Z2475 u40 40) u44 44),Z6667,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3495⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5087 u22 22) u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6130,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,Z7098,Z2750,Z2750⟩,Z3742⟩,⟨⟨Z710,(R (R Z5350 u22 22) u86 86),Z710,Z710⟩,⟨(R Z1896 u38 38),(R Z6264 u83 83),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3025 63),(R Z7321 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4164 u106 106)⟩,⟨⟨Z936,(R (R Z5525 u90 90) u106 106),Z936,Z936⟩,⟨(R Z2212 u44 44),Z6494,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7723 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R (R Z4735 u22 22) u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4784 u22 22) u72 72) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,(R Z5580 u90 90),Z1142,Z1142⟩,⟨(R (R Z2291 u106 106) u112 112),Z6540,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3272 63),(R (R Z7843 u44 44) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4964,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1452,(R Z6038 u83 83),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R Z6889 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3602⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5152,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6162,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),Z7124,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3816⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5378 u22 22) u86 86) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1967 102),(R Z6340 u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u122 Z3109 122),(R Z7576 u92 92),(R u122 Z3109 122),(R u122 Z3109 122)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4815 u72 72) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1248,(R Z5704 u112 112),Z1248,Z1248⟩,⟨Z2347,(R Z6583 u44 44),Z2347,Z2347⟩,Z3375⟩,⟨⟨(R u1 Z421 1),(R Z5005 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1497,Z6071,Z1497,Z1497⟩,⟨(R u49 Z2597 49),(R (R Z6977 u44 44) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3644⟩,⟨⟨(R u15 Z634 15),(R (R Z5316 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z6198 u82 82),Z1783,Z1783⟩,⟨(R u88 Z2889 88),(R Z7216 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3868⟩,⟨⟨(R u79 Z757 79),(R (R Z5409 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6440 u116 116),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3177,(R (R Z7640 u92 92) u116 116),Z3177,Z3177⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4856 u72 72),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1294,(R Z5773 u106 106),Z1294,Z1294⟩,⟨(R u102 Z2383 102),(R Z6618 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3455⟩,⟨⟨Z472,(R (R (R Z5074 u22 22) u86 86) u90 90),Z472,Z472⟩,⟨Z1529,(R Z6104 u82 82),Z1529,Z1529⟩,⟨(R u49 Z2717 49),(R Z7045 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3701⟩,⟨⟨Z690,(R (R (R Z5334 u22 22) u86 86) u90 90),Z690,Z690⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6227 u82 82),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u113 Z2956 113),(R (R Z7252 u44 44) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5459,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2131 u106 106),(R Z6472 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3233 63),(R (R Z7680 u44 44) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4657 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4937 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5849 u106 106) u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6676 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3517⟩,⟨⟨(R u15 Z518 15),(R Z5104 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2775 u22 22),(R Z7104 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3758⟩,⟨⟨Z716,(R (R (R Z5356 u22 22) u86 86) u106 106),Z716,Z716⟩,⟨(R u102 Z1905 102),(R (R Z6276 u44 44) u83 83),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3050 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4176 u112 112)⟩,⟨⟨Z1023,(R Z5537 u90 90),Z1023,Z1023⟩,⟨Z2219,Z6503,Z2219,Z2219⟩,⟨(R u127 Z3254 127),(R Z7730 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4740 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R Z5604 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2295,(R Z6550 u44 44),Z2295,Z2295⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z341 79),(R Z4969 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1467,Z6052,Z1467,Z1467⟩,⟨(R u113 Z2538 113),Z6899,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3616⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z5174 u106 106) u112 112),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6172 u82 82) u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),Z7133,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3828⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z6408,Z1977,Z1977⟩,⟨(R u63 Z3126 63),Z7595,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4821 u72 72) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1260,(R Z5728 u112 112),Z1260,Z1260⟩,⟨Z2352,Z6588,Z2352,Z2352⟩,Z3393⟩,⟨⟨(R u65 Z437 65),Z5010,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1503,(R Z6082 u44 44),Z1503,Z1503⟩,⟨(R u113 Z2634 113),Z6990,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3661⟩,⟨⟨(R u79 Z648 79),(R (R Z5321 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1797,(R Z6210 u82 82),Z1797,Z1797⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7225 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3877⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R Z6453 u92 92),Z2083,Z2083⟩,⟨(R Z3203 u58 58),(R Z7646 u92 92),(R Z3203 u58 58),(R Z3203 u58 58)⟩,(R (R Z4408 u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R (R Z4900 u72 72) u112 112),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1302,(R Z5824 u112 112),Z1302,Z1302⟩,⟨Z2401,Z6623,Z2401,Z2401⟩,Z3462⟩,⟨⟨Z481,(R (R Z5078 u22 22) u86 86),Z481,Z481⟩,⟨(R (R Z1547 u86 86) u90 90),Z6112,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2731 113),(R Z7051 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3708⟩,⟨⟨Z696,(R (R (R Z5338 u22 22) u86 86) u90 90),Z696,Z696⟩,⟨(R u68 Z1859 68),(R (R Z6246 u83 83) u92 92),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R (R Z7260 u44 44) u82 82),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,(R (R Z4058 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5508,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2141,(R Z6478 u92 92),Z2141,Z2141⟩,⟨(R u63 Z3238 63),Z7693,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4942 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1397,(R Z5863 u112 112),Z1397,Z1397⟩,⟨(R u49 Z2514 49),(R Z6683 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3540⟩,⟨⟨(R u79 Z543 79),(R (R Z5111 u90 90) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1627 u24 24),Z6146,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7109 u92 92),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3762⟩,⟨⟨Z720,(R (R Z5363 u22 22) u86 86),Z720,Z720⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6288 u83 83),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3061 127),(R (R (R Z7389 u44 44) u83 83) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4256 u22 22) u86 86)⟩,⟨⟨(R Z1048 u22 22),(R Z5541 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2235,(R Z6514 u44 44),Z2235,Z2235⟩,⟨(R u127 Z3258 127),(R Z7759 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4747 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4754 u72 72) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),(R (R Z5566 u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2241,(R Z6524 u116 116),Z2241,Z2241⟩,⟨(R u63 Z3265 63),(R Z7782 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1406,Z5911,Z1406,Z1406⟩,⟨(R u113 Z2526 113),Z6695,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3566⟩,⟨⟨(R u79 Z555 79),Z5138,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1647 88),(R Z6152 u44 44),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2801 u86 86),(R (R Z7115 u92 92) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3774⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1959 102),Z6318,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3089,(R (R Z7429 u44 44) u92 92),Z3089,Z3089⟩,(R (R Z4264 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5632 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2327,(R Z6558 u116 116),Z2327,Z2327⟩,Z3318⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4980,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1480,Z6062,Z1480,Z1480⟩,⟨(R u49 Z2545 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3632⟩,⟨⟨Z604,(R Z5183 u112 112),Z604,Z604⟩,⟨(R Z1735 u38 38),(R (R Z6186 u82 82) u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2855,(R Z7163 u44 44),Z2855,Z2855⟩,Z3854⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2007 104),Z6420,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3151 127),(R (R Z7624 u44 44) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4836 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1285 u90 90),(R Z5739 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2361,Z6607,Z2361,Z2361⟩,Z3418⟩,⟨⟨(R u65 Z449 65),(R (R Z5038 u106 106) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1512,Z6088,Z1512,Z1512⟩,⟨(R Z2669 u20 20),(R Z7029 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3670⟩,⟨⟨(R u79 Z660 79),(R (R Z5326 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,(R (R Z6216 u44 44) u82 82),Z1815,Z1815⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z7234 u82 82) u92 92),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3882⟩,⟨⟨(R u15 Z767 15),(R (R Z5424 u90 90) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2105,(R Z6459 u92 92),Z2105,Z2105⟩,⟨(R u122 Z3215 122),(R (R Z7655 u44 44) u92 92),(R u122 Z3215 122),(R u122 Z3215 122)⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4910,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1344,(R Z5842 u106 106),Z1344,Z1344⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6660,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3489⟩,⟨⟨(R Z506 u90 90),(R (R (R Z5084 u22 22) u86 86) u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6126,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2743 113),Z7071,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3721⟩,⟨⟨Z705,(R (R (R Z5345 u22 22) u86 86) u106 106),Z705,Z705⟩,⟨(R Z1892 u38 38),(R Z6256 u83 83),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R Z889 u22 22),(R Z5518 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6486 u92 92),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u63 Z3247 63),(R Z7718 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4720 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4762 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,(R (R Z5571 u90 90) u106 106),Z1075,Z1075⟩,⟨Z2288,Z6536,Z2288,Z2288⟩,⟨(R u63 Z3269 63),(R (R Z7809 u44 44) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4952 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1418 u20 20),Z6032,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2530 113),(R Z6704 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3589⟩,⟨⟨Z565,(R Z5144 u112 112),Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6158 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),Z7120,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3808⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6334,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z3096 u44 44),(R (R Z7573 u44 44) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4272 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4799 u72 72) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1241,(R Z5656 u106 106),Z1241,Z1241⟩,⟨Z2343,Z6571,Z2343,Z2343⟩,Z3326⟩,⟨⟨Z406,Z4989,Z406,Z406⟩,⟨Z1494,Z6067,Z1494,Z1494⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6961,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3639⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1765,(R Z6194 u82 82),Z1765,Z1765⟩,⟨(R Z2880 u40 40),(R (R Z7177 u82 82) u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3863⟩,⟨⟨(R u79 Z752 79),(R (R Z5405 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2015,Z6434,Z2015,Z2015⟩,⟨(R u127 Z3162 127),(R Z7637 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4853 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1290,(R Z5769 u106 106),Z1290,Z1290⟩,⟨(R Z2372 u38 38),(R Z6612 u44 44),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3436⟩,⟨⟨Z459,(R Z5047 u112 112),Z459,Z459⟩,⟨(R Z1524 u22 22),Z6095,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2706 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨Z686,(R (R (R Z5330 u22 22) u86 86) u90 90),Z686,Z686⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R Z6223 u82 82) u116 116),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R u113 Z2952 113),(R Z7244 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R (R Z3986 u22 22) u72 72) u86 86)⟩,⟨⟨(R u79 Z790 79),Z5443,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2122,(R Z6464 u92 92),Z2122,Z2122⟩,⟨(R u122 Z3222 122),(R Z7674 u92 92),(R u122 Z3222 122),(R u122 Z3222 122)⟩,(R Z4653 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4916,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,(R Z5846 u106 106),Z1364,Z1364⟩,⟨(R (R Z2476 u40 40) u44 44),Z6668,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3496⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5091,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6131,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z7099,Z2753,Z2753⟩,Z3745⟩,⟨⟨Z711,(R (R Z5351 u22 22) u86 86),Z711,Z711⟩,⟨Z1897,(R Z6270 u83 83),Z1897,Z1897⟩,⟨(R u63 Z3037 63),(R Z7322 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4170⟩,⟨⟨(R Z939 u20 20),(R Z5532 u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2214 u44 44),Z6495,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z7724 u44 44) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4736 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4785 u22 22) u72 72) u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1150 u24 24),(R (R Z5583 u90 90) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2292 u106 106),Z6546,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3273 63),(R Z7844 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4966 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1455,(R Z6040 u83 83),Z1455,Z1455⟩,⟨(R u113 Z2535 113),Z6890,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨(R Z588 u44 44),(R Z5153 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6163,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2837 127),(R Z7125 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3817⟩,⟨⟨(R u15 Z739 15),(R (R Z5379 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1968 102),Z6344,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3122 u92 92) u116 116),Z7586,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4818 u72 72) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1256,(R Z5710 u106 106),Z1256,Z1256⟩,⟨Z2348,(R Z6584 u44 44),Z2348,Z2348⟩,Z3378⟩,⟨⟨(R u1 Z424 1),Z5007,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1499,Z6078,Z1499,Z1499⟩,⟨(R u49 Z2598 49),(R Z6978 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3645⟩,⟨⟨(R u79 Z645 79),(R (R Z5317 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,(R Z6199 u82 82),Z1786,Z1786⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7217 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3873⟩,⟨⟨(R u15 Z759 15),(R (R Z5411 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2062 104),Z6444,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3197,(R Z7641 u92 92),Z3197,Z3197⟩,(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4857 u72 72),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1296,(R Z5779 u112 112),Z1296,Z1296⟩,⟨Z2384,(R Z6619 u116 116),Z2384,Z2384⟩,Z3456⟩,⟨⟨Z475,(R (R Z5075 u22 22) u86 86),Z475,Z475⟩,⟨Z1530,(R Z6106 u83 83),Z1530,Z1530⟩,⟨(R u49 Z2719 49),(R Z7047 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩,⟨⟨Z691,(R (R (R Z5335 u22 22) u86 86) u90 90),Z691,Z691⟩,⟨(R u68 Z1853 68),(R Z6228 u82 82),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2958 113),(R Z7253 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5460 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u106 106),(R (R Z6474 u44 44) u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3234 63),(R (R Z7682 u92 92) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4658 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1390 u92 92),(R Z5853 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2509 49),(R (R Z6679 u44 44) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3521⟩,⟨⟨(R u15 Z519 15),(R Z5105 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7105,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3759⟩,⟨⟨Z717,(R (R (R Z5359 u22 22) u86 86) u112 112),Z717,Z717⟩,⟨Z1911,(R Z6278 u83 83),Z1911,Z1911⟩,⟨(R u127 Z3051 127),(R Z7351 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4253 u22 22) u86 86)⟩,⟨⟨Z1037,(R (R Z5538 u90 90) u112 112),Z1037,Z1037⟩,⟨Z2223,Z6504,Z2223,Z2223⟩,⟨(R u127 Z3255 127),(R Z7736 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4743 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4789 u22 22) u72 72) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),Z5605,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2300,(R Z6551 u44 44),Z2300,Z2300⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z4972 u90 90) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,(R Z6054 u92 92),Z1470,Z1470⟩,⟨(R u113 Z2540 113),(R Z6906 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3617⟩,⟨⟨(R u68 Z593 68),(R Z5176 u106 106),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1712,(R Z6174 u82 82),Z1712,Z1712⟩,⟨(R u127 Z2847 127),(R Z7134 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3829⟩,⟨⟨(R u79 Z744 79),(R (R Z5396 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2001 u40 40),Z6410,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3127 63),(R Z7600 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4822 u72 72) u90 90) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1261,(R Z5733 u106 106),Z1261,Z1261⟩,⟨Z2354,(R Z6591 u116 116),Z2354,Z2354⟩,Z3394⟩,⟨⟨(R u65 Z440 65),Z5011,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1504,(R Z6083 u44 44),Z1504,Z1504⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6996 u44 44),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3663⟩,⟨⟨(R u79 Z656 79),(R (R Z5322 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R Z6211 u82 82),Z1808,Z1808⟩,⟨Z2912,(R (R Z7227 u82 82) u92 92),Z2912,Z2912⟩,Z3878⟩,⟨⟨(R u15 Z763 15),(R (R Z5415 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2084,(R Z6454 u92 92),Z2084,Z2084⟩,⟨(R u122 Z3208 122),(R (R Z7647 u44 44) u92 92),(R u122 Z3208 122),(R u122 Z3208 122)⟩,(R Z4412 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4905 u22 22) u86 86),Z194,Z194⟩,⟨Z1305,(R Z5828 u112 112),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6624,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3464⟩,⟨⟨Z483,(R (R Z5080 u22 22) u86 86),Z483,Z483⟩,⟨(R (R Z1548 u86 86) u90 90),Z6118,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2732 113),(R Z7055 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3710⟩,⟨⟨Z697,(R (R (R Z5339 u22 22) u86 86) u90 90),Z697,Z697⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z6248 u83 83) u92 92),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R (R Z7267 u44 44) u82 82),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩,(R (R Z4060 u22 22) u86 86)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5509 u90 90),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2143,(R Z6479 u92 92),Z2143,Z2143⟩,⟨(R u63 Z3239 63),(R Z7694 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4944 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1398,(R Z5864 u112 112),Z1398,Z1398⟩,⟨(R u49 Z2515 49),(R Z6684 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3542⟩,⟨⟨(R u79 Z544 79),Z5116,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1629,Z6147,Z1629,Z1629⟩,⟨Z2781,(R Z7110 u92 92),Z2781,Z2781⟩,Z3763⟩,⟨⟨Z721,(R (R Z5365 u22 22) u86 86),Z721,Z721⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6306,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3062 127),(R Z7411 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩,⟨⟨Z1063,(R (R Z5544 u90 90) u106 106),Z1063,Z1063⟩,⟨Z2236,(R Z6515 u44 44),Z2236,Z2236⟩,⟨(R u127 Z3259 127),(R (R Z7760 u44 44) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4748 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23295 ok23295)
