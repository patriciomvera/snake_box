import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s25918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552344088) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 1080977167783411736) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510206993) (lf 9298140911126400680014) (lf 6510206993) (lf 6510206993)) (node (lf 16846119099) (lf 801715507710803976) (lf 16846119099) (lf 16846119099))) (node (node (lf 9740061023700435124228) (lf 864791194952532022) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089973376620322978) (lf 85768350122012) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1567320846489067548) (lf 882786897200971796) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3285391) (lf 1044916484390223892) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 79167521751056) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 138546787303464) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274567) (lf 909820589593149482) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 891802893421166628) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614215221262) (lf 1134986279256768528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 7584194665) (lf 1004423676739420234) (lf 7584194665) (lf 7584194665)) (node (lf 3309933) (lf 9002893911361545863218) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1335431) (lf 1080971123422527516) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622626) (lf 864776894657396764) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1089990970752647314) (lf 1135026961187078234) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153060609606975708) (lf 1098953083654209544) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13624270987) (lf 112163072270400) (lf 13624270987) (lf 13624270987)) (node (lf 7852236857) (lf 105557411594280) (lf 7852236857) (lf 7852236857)) (node (lf 778319) (lf 1004393987374891044) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 6789149506826970382372) (lf 3375385) (lf 3375385))) (node (node (lf 12282159239) (lf 6862891436130552741904) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 864793387331960876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 122607492759602) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195211) (lf 7231952430489609371686) (lf 3195211) (lf 3195211))) (node (node (lf 6509830173) (lf 85769960259608) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 9298086856935755857978) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880243) (lf 1044957723861254236) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 8560280143281303289912) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 138549404860456) (lf 10000343173) (lf 10000343173)) (node (lf 1351139265865949220) (lf 1080949679992438812) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 16443285653) (lf 1004392885984198664) (lf 16443285653) (lf 16443285653)) (node (lf 2105583) (lf 7748371182666264117268) (lf 2105583) (lf 2105583))) (node (node (lf 112160656195716) (lf 13690994723) (lf 112160656195716) (lf 112160656195716)) (node (lf 101717107957927) (lf 100063611633704) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 1004418176631062564) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8560054952304818077732) (lf 3195173) (lf 3195173))) (node (node (lf 14698127515) (lf 864770297587662864) (lf 14698127515) (lf 14698127515)) (node (lf 8389140541) (lf 13691191340) (lf 8389140541) (lf 8389140541)) (node (lf 16846250155) (lf 120952655151164) (lf 16846250155) (lf 16846250155)) (node (lf 3473751) (lf 1044926380263669798) (lf 3473751) (lf 3473751))) (node (node (lf 1368227) (lf 113254932512792) (lf 1368227) (lf 1368227)) (node (lf 127556637982856) (lf 9298086860234290741312) (lf 127556637982856) (lf 127556637982856)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543)) (node (lf 138551552344099) (lf 1044956066809086012) (lf 138551552344099) (lf 138551552344099)))) (node (node (node (lf 9597689991) (lf 13087014956) (lf 9597689991) (lf 9597689991)) (node (lf 16174669969) (lf 918839887569354780) (lf 16174669969) (lf 16174669969)) (node (lf 138003407855771) (lf 1098953083654496264) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067553) (lf 9002776801278559600660) (lf 8658067553) (lf 8658067553))) (node (node (lf 1224996691971784712) (lf 138551552344150) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825655849) (lf 13690912808) (lf 3825655849) (lf 3825655849)) (node (lf 7047258181) (lf 105014501015590) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 8560118002699601379364) (lf 3457327) (lf 3457327))) (node (node (lf 14832345243) (lf 918839886764048400) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 131949449314348) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 107764958199876) (lf 7584211023) (lf 7584211023)) (node (lf 3539297) (lf 93465736609834) (lf 3539297) (lf 3539297))) (node (node (lf 25841275035655) (lf 1080966172666970136) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634058124478159274122) (lf 138552156323926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13872528070710125199416) (lf 6272640657369000624136) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 89619862323216)))) (node (node (node (node (lf 90119) (lf 783715955829489692) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 1080983764853276696) (lf 57728185999397) (lf 57728185999397)) (node (lf 184724396556304) (lf 9298239990318203011150) (lf 184724396556304) (lf 184724396556304)) (node (lf 70926889492573) (lf 7305739390291907379208) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 79174032212100) (lf 1135007172595253302) (lf 79174032212100) (lf 79174032212100)) (node (lf 4094107699) (lf 8855419025868775440412) (lf 4094107699) (lf 4094107699)) (node (lf 139103053766861) (lf 909808494965243924) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178761) (lf 8117450179329202356244) (lf 3178761) (lf 3178761))) (node (node (lf 1946361877) (lf 864770297587499024) (lf 1946361877) (lf 1946361877)) (node (lf 12886417590) (lf 1135026961187029032) (lf 12886417590) (lf 12886417590)) (node (lf 108203214782563847118569510) (lf 93465736896554) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3547567) (lf 990882085223497764) (lf 3547567) (lf 3547567))) (node (node (lf 1826977) (lf 1134986279256850448) (lf 1826977) (lf 1826977)) (node (lf 178125514752004) (lf 864791192066850870) (lf 178125514752004) (lf 178125514752004)) (node (lf 17248952553) (lf 122609103372362) (lf 17248952553) (lf 17248952553)) (node (lf 3441009) (lf 9003056040948131495986) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597579) (lf 10939105320) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 981870486713860124) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728661) (lf 131949449314400) (lf 1728661) (lf 1728661)) (node (lf 1056891) (lf 909801898767892488) (lf 1056891) (lf 1056891))) (node (node (lf 10537279627) (lf 107215269314624) (lf 10537279627) (lf 10537279627)) (node (lf 4093943829) (lf 119852807585832) (lf 4093943829) (lf 4093943829)) (node (lf 6510321697) (lf 1004400584444756004) (lf 6510321697) (lf 6510321697)) (node (lf 3490073) (lf 7453232293481722200100) (lf 3490073) (lf 3490073))) (node (node (lf 31337759285257) (lf 702640713149677584) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575931) (lf 112163071459372) (lf 4362575931) (lf 4362575931)) (node (lf 13282196226605860044840) (lf 1004410481391730744) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3211601) (lf 9002839861568947552294) (lf 3211601) (lf 3211601))) (node (node (lf 4362346513) (lf 105557411561496) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 102262635233338) (lf 13893165191) (lf 13893165191)) (node (lf 9224480056519836713138) (lf 1099000919389798492) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3416479) (lf 9003056044246666379320) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 102265520603180) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594852390) (lf 7084333436405832597532) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248573974) (lf 1004403881100640264) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056431) (lf 9002749779680795328532) (lf 2056431) (lf 2056431))) (node (node (lf 5301723143) (lf 13691805816) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669479) (lf 102261024309288) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 1044957720103157796) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 801730897652367396) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 79171280011280) (lf 14698111115) (lf 14698111115)) (node (lf 4094009373) (lf 1080977167783411756) (lf 4094009373) (lf 4094009373)) (node (lf 62129722712109) (lf 7248535612) (lf 62129722712109) (lf 62129722712109)) (node (lf 3490139) (lf 7231925411090868355114) (lf 3490139) (lf 3490139))) (node (node (lf 3020234789) (lf 8053424152) (lf 3020234789) (lf 3020234789)) (node (lf 12175328513094792527882) (lf 9298239982621621616704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147447) (lf 6125057697579801018376) (lf 8121147447) (lf 8121147447)) (node (lf 783715955024183312) (lf 1099005860212703292) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 11208351879) (lf 13087211564) (lf 11208351879) (lf 11208351879)) (node (lf 16107552912) (lf 927853683893977116) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029675162) (lf 1004392886789505044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 828743699323617300) (lf 8658034753) (lf 8658034753))) (node (node (lf 1204243) (lf 1135026965952036954) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 13691191336) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 1004413778718703654) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 891802890870947876) (lf 3391797) (lf 3391797))) (node (node (lf 990879889489084564) (lf 927853683088670736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 8855274920576303972398) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 1099000917779185732) (lf 16175194347) (lf 16175194347)) (node (lf 3260771) (lf 909820590465564714) (lf 3260771) (lf 3260771))) (node (node (lf 88859811120682653817520134) (lf 105559559241752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960038027460) (lf 1135026966556016730) (lf 120960038027460) (lf 120960038027460)) (node (lf 8389615707) (lf 7305658325498614562824) (lf 8389615707) (lf 8389615707)) (lf 13086588952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490923020316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786378440712) (lf 138546787385368) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 63228026216531) (lf 1135026961187029078) (lf 63228026216531) (lf 63228026216531)) (node (lf 68726792364093) (lf 828737105475076104) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5033385995) (lf 927843788759089210) (lf 5033385995) (lf 5033385995)) (node (lf 4094058533) (lf 85769960816668) (lf 4094058533) (lf 4094058533)) (node (lf 14832738461) (lf 1004423673115541524) (lf 14832738461) (lf 14832738461)) (node (lf 3440907) (lf 8117477200926966628372) (lf 3440907) (lf 3440907))) (node (node (lf 10537312389) (lf 981863889643962384) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 131949449314344) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 122607492366386) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 1098968476817391652) (lf 3260741) (lf 3260741))) (node (node (lf 1826971) (lf 85764591550488) (lf 1826971) (lf 1826971)) (node (lf 1679557) (lf 100063611977782) (lf 1679557) (lf 1679557)) (node (lf 7852679219) (lf 1004423677276291154) (lf 7852679219) (lf 7852679219)) (node (lf 3277173) (lf 990893079265771576) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1089541) (lf 105564055535656) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1134992876326158364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810629) (lf 122606552866852) (lf 1810629) (lf 1810629)) (node (lf 1007727) (lf 1098953083654602760) (lf 1007727) (lf 1007727))) (node (node (lf 13758505093) (lf 107215269396544) (lf 13758505093) (lf 13758505093)) (node (lf 11363716799950966112276) (lf 138546786959400) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 876647) (lf 105014366797860) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 9002758795676143108132) (lf 3522845) (lf 3522845))) (node (node (lf 10330428900450345582600) (lf 79167790317584) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094124077) (lf 1080969471201902636) (lf 4094124077) (lf 4094124077)) (node (lf 131957033582820) (lf 122607895412792) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342673) (lf 990883183661121574) (lf 3342673) (lf 3342673))) (node (node (lf 12953329821) (lf 119852807553048) (lf 12953329821) (lf 12953329821)) (node (lf 13356277897) (lf 927853686309896256) (lf 13356277897) (lf 13356277897)) (node (lf 8389566579) (lf 1099005867393450088) (lf 8389566579) (lf 8389566579)) (node (lf 3539325) (lf 107759387836476) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1006706695) (lf 13691543596) (lf 1006706695) (lf 1006706695)) (node (lf 11745452175) (lf 8855220867485170778140) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278171) (lf 909801897895477256) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023647) (lf 8117315071340380995604) (lf 2023647) (lf 2023647))) (node (node (lf 13892722831) (lf 981897979403911246) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418967) (lf 112163071459368) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925315) (lf 1098983323445657636) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 801730900873592868) (lf 3162411) (lf 3162411))) (node (node (lf 51129237069845) (lf 9297942718657935556624) (lf 51129237069845) (lf 51129237069845)) (node (lf 532543) (lf 131948912230444) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 1004411581708681284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277149) (lf 7453313361573549899818) (lf 3277149) (lf 3277149))) (node (node (lf 3020201989) (lf 864791188308672536) (lf 3020201989) (lf 3020201989)) (node (lf 129206509478091) (lf 113263388655694) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781943) (lf 738665109706276872) (lf 16577781943) (lf 16577781943)) (node (lf 927831143100301328) (lf 1044942872938086468) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 13356032135) (lf 864786796906020910) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1080976071224852508) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 1004396185324437524) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 8117396136133673811988) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570453523) (lf 13087211616) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 113256140750888) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443580645) (lf 91266713640998) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 1044925280483246116) (lf 3359035) (lf 3359035))) (node (node (lf 516129) (lf 1080976070419546128) (lf 516129) (lf 516129)) (node (lf 1153027620231119008) (lf 927837188803641390) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943823) (lf 990900776048754758) (lf 16040943823) (lf 16040943823)) (node (lf 3506535) (lf 828760191998033970) (lf 3506535) (lf 3506535))) (node (node (lf 819750800901554310) (lf 113263388508184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 131955086524528) (lf 7449731143) (lf 7449731143)) (node (lf 16980599027) (lf 747672312182259720) (lf 16980599027) (lf 16980599027)) (lf 13691543576)))) (node (node (node (node (lf 1335429) (lf 981874339434151964) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 85764860084252) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470512451469747699730) (lf 131949449314390) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 114852675792886373586534460) (lf 909801896486076424) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269899) (lf 1080966176089964602) (lf 1269899) (lf 1269899)) (node (lf 7852154917) (lf 1134992876326813724) (lf 7852154917) (lf 7852154917)) (node (lf 1826911) (lf 1098983322371915796) (lf 1826911) (lf 1826911)) (node (lf 3358995) (lf 9003056024455457079316) (lf 3358995) (lf 3358995))) (node (node (lf 3691192343) (lf 1134986279256260624) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 112161863352364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 1004413779524010034) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 765703203366191142) (lf 3211591) (lf 3211591))) (node (node (lf 8191210140627507527822) (lf 927827290380009496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1080976073238118458) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 122609640243282) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 8560172056890246201400) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 119857706909736) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 927827290380140572) (lf 59927477723173) (lf 59927477723173)) (node (lf 1613973) (lf 860268901815189512) (lf 1613973) (lf 1613973)) (node (lf 909407) (lf 6789140490831622602772) (lf 909407) (lf 909407))) (node (node (lf 918820095555354756) (lf 1135012670153392192) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 31339772796967) (lf 1080959575597105192) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 1004411579561197604) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 7305676355290286866468) (lf 3473695) (lf 3473695))) (node (node (lf 6107389979) (lf 79171279978512) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 13690912812) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181262891) (lf 122608700391484) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 882796793678037030) (lf 3277139) (lf 3277139))) (node (node (lf 319523) (lf 138546786926616) (lf 319523) (lf 319523)) (node (lf 1908933) (lf 1080976073640771648) (lf 1908933) (lf 1908933)) (node (lf 13724936103172250681444) (lf 6124985639985762959368) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3473791) (lf 1098987168514752572) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2617368583) (lf 13086933036) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 7600896313666168111132) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439179) (lf 1044909887320743944) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 765693304540315668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892706439) (lf 113260637388878) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 1080969471201902632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 860285396503117862) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 7305739405685070168100) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020239958042) (lf 7600896307069098344464) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1581247) (lf 1135026961187029036) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314358828) (lf 990899676537126980) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3440993) (lf 891806189405831210) (lf 3440993) (lf 3440993))) (node (node (lf 125355399856260) (lf 100063611633688) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478226456770) (lf 119860458373206) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 113643749955258445950943288) (lf 8117306057544056471560) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89619862126608))) (node (node (node (lf 22541666164743) (lf 95668451147822) (lf 22541666164743) (lf 22541666164743)) (node (lf 7718002739) (lf 927827291588378652) (lf 7718002739) (lf 7718002739)) (node (lf 1567320846489067610) (lf 1004403881905946644) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3162371) (lf 882786895388966932) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 1135039058432458864) (lf 12013707411) (lf 12013707411)) (node (lf 3825541145) (lf 119852807929896) (lf 3825541145) (lf 3825541145)) (node (lf 15369543845) (lf 1099000915765919782) (lf 15369543845) (lf 15369543845)) (node (lf 3506491) (lf 7453367401470543560740) (lf 3506491) (lf 3506491))) (node (node (lf 778267) (lf 927820696129224720) (lf 778267) (lf 778267)) (node (lf 614467) (lf 9298140893534214635566) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 122608834936902) (lf 1974385) (lf 1974385)) (node (lf 3342697) (lf 1044932977064640562) (lf 3342697) (lf 3342697))) (node (node (lf 8486322024707295297670) (lf 131955086458904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 113256140816462) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315739) (lf 765686707470549000) (lf 16846315739) (lf 16846315739)) (lf 13086933016))))) (node (node (node (node (node (lf 90117) (lf 89620666974236) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 113257751363608) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583948817) (lf 113257751511118) (lf 7583948817) (lf 7583948817)) (node (lf 9298289549712696230074) (lf 9002812823478508863496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9740061028098481635332) (lf 927841589735833654) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089971177395601554) (lf 1080949679992782876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832853197) (lf 1004410478975811604) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 81371108704276) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 79167790186512) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 119853210615848) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274535) (lf 1004423674591936554) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 909817291930681380) (lf 3473729) (lf 3473729))) (node (node (lf 1319067) (lf 9298140877041540218896) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 918839889314185270) (lf 1728707) (lf 1728707)) (node (lf 8657969261) (lf 1044946171204460618) (lf 8657969261) (lf 8657969261)) (node (lf 3285391) (lf 9002902918560800620594) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 107212853674012) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 112160655343644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810643) (lf 1080983765390327898) (lf 1810643) (lf 1810643)) (node (lf 140754468946140) (lf 7453367386077380771848) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 11476885643) (lf 112163273834560) (lf 11476885643) (lf 11476885643)) (node (lf 3825508373) (lf 13690568744) (lf 3825508373) (lf 3825508373)) (node (lf 1827035) (lf 765702100834664484) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 747687702123823140) (lf 3408153) (lf 3408153))) (node (node (lf 100065692762246) (lf 918820095554453520) (lf 100065692762246) (lf 100065692762246)) (node (lf 1126004372998078618) (lf 112162668757036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642281) (lf 1098983324385181746) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 7305739406784581795878) (lf 3244363) (lf 3244363))) (node (node (lf 2214797329) (lf 1134992876326060056) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 1080966172667199546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846315731) (lf 120953527591004) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 990893080339775544) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 138551552344104) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 85769960390684) (lf 1433647) (lf 1433647)) (node (lf 1098999269451923604) (lf 1004393985495842824) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2105567) (lf 8117306064141126238228) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 13691543648) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 1135007169977434152) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 990882084351082532) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 765702103854563364) (lf 3227941) (lf 3227941))) (node (node (lf 12550627475) (lf 112159850070032) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 138552156323884) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772246187) (lf 122610311200828) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 9003056034351061729318) (lf 3490135) (lf 3490135))) (node (node (lf 1400995) (lf 119852807585816) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 105561170116672) (lf 1663051) (lf 1663051)) (node (lf 8121147507) (lf 8117233999950018412552) (lf 8121147507) (lf 8121147507)) (node (lf 734172510832263184) (lf 120953527566396) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 10134560903) (lf 131952334995500) (lf 10134560903) (lf 10134560903)) (node (lf 16174817425) (lf 864776896805077020) (lf 16174817425) (lf 16174817425)) (node (lf 138003407790235) (lf 1099000913752653832) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067521) (lf 801722101559345172) (lf 8658067521) (lf 8658067521))) (node (node (lf 1187983) (lf 119857706958938) (lf 1187983) (lf 1187983)) (node (lf 3825655833) (lf 119860458373160) (lf 3825655833) (lf 3825655833)) (node (lf 7047258149) (lf 122606687060006) (lf 7047258149) (lf 7047258149)) (node (lf 3522863) (lf 828752498637864996) (lf 3522863) (lf 3522863))) (node (node (lf 10805813397) (lf 864770299735310352) (lf 10805813397) (lf 10805813397)) (node (lf 11806208975238779568160) (lf 1135039055815114796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584210991) (lf 107759388057668) (lf 7584210991) (lf 7584210991)) (node (lf 3162467) (lf 1098971775351881770) (lf 3162467) (lf 3162467))) (node (node (lf 56628003282983) (lf 1135009369000722456) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980293) (lf 119860458422362) (lf 13758980293) (lf 13758980293)) (node (lf 2056315) (lf 6789149491433807593480) (lf 2056315) (lf 2056315)) (lf 1134996725959720976)))) (node (node (node (node (lf 155655) (lf 819744752848519196) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 1135026961187029016) (lf 57727112224777) (lf 57727112224777)) (node (lf 184725470298128) (lf 1135020364117508174) (lf 184725470298128) (lf 184725470298128)) (node (lf 68727329366109) (lf 7453313342881852227592) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1138699) (lf 864793393975787578) (lf 1138699) (lf 1138699)) (node (lf 3825623077) (lf 981870488727535644) (lf 3825623077) (lf 3825623077)) (node (lf 121510733389981) (lf 1004413777510744084) (lf 121510733389981) (lf 121510733389981)) (node (lf 3211529) (lf 8560172037099036901396) (lf 3211529) (lf 3211529))) (node (node (lf 1677893637) (lf 112159849906192) (lf 1677893637) (lf 1677893637)) (node (lf 1515702) (lf 131948912312360) (lf 1515702) (lf 1515702)) (node (lf 16040927463) (lf 1098971775352168490) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 9003001990056021557284) (lf 3178821) (lf 3178821))) (node (node (lf 1269911) (lf 1080943083460100112) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 112162400550966) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 140753663541480) (lf 1098989367538212938) (lf 140753663541480) (lf 140753663541480)) (node (lf 3457393) (lf 1098976173398786098) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 95668450738216) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 85768349745180) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832787605) (lf 1135039055815114848) (lf 14832787605) (lf 14832787605)) (node (lf 1056887) (lf 8560280116893024223240) (lf 1056887) (lf 1056887))) (node (node (lf 13758505099) (lf 981890282822516800) (lf 13758505099) (lf 13758505099)) (node (lf 7852236837) (lf 6442811432) (lf 7852236837) (lf 7852236837)) (node (lf 12987084341976450695200) (lf 860288694903832612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 8117315080136474017828) (lf 3375389) (lf 3375389))) (node (node (lf 10330428900450345598996) (lf 8855139796094808195088) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026797) (lf 927847081589604396) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196226605860028456) (lf 1004411580903374904) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3244369) (lf 882796790993616934) (lf 3244369) (lf 3244369))) (node (node (lf 6509830161) (lf 13690535960) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 1135009369001033786) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007157) (lf 127550597431391) (lf 2007157) (lf 2007157)) (node (lf 3441021) (lf 1098979471933669432) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 107214866432044) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 918829991964557340) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1794139) (lf 122604673794056) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 6789149498030877360148) (lf 2056415) (lf 2056415))) (node (node (lf 5301985295) (lf 138552156323875) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669463) (lf 1080966172666970152) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892547) (lf 105014367191076) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 7231925407792333471780) (lf 3326247) (lf 3326247))) (node (node (lf 14698373275) (lf 1080943082922672144) (lf 14698373275) (lf 14698373275)) (node (lf 8389107757) (lf 113257751363628) (lf 8389107757) (lf 8389107757)) (node (lf 68726792478765) (lf 14966161468) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178845) (lf 9002812842170206535722) (lf 3178845) (lf 3178845))) (node (node (lf 55528357437477) (lf 138546786959384) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328519691862294538) (lf 1135012667536113728) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986798679) (lf 6272631650169745866760) (lf 7986798679) (lf 7986798679)) (node (lf 837759150552727568) (lf 134148204101692) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 13355835527) (lf 138549404860460) (lf 13355835527) (lf 13355835527)) (node (lf 131954281660560) (lf 112160655720476) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029609626) (lf 860278798225293332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 7231952420594004721684) (lf 8657969249) (lf 8657969249))) (node (node (lf 3422724115) (lf 131952334995552) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 138552156323880) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 1004418176765280294) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 909817289648865316) (lf 3424565) (lf 3424565))) (node (node (lf 270363) (lf 112159850414096) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 112161863680046) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 1004413780866187334) (lf 16175194343) (lf 16175194343)) (node (lf 3309923) (lf 8560280135584721895466) (lf 3309923) (lf 3309923))) (node (node (lf 88859811120685952352403462) (lf 1080969471201902616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 131955086458976) (lf 1695823) (lf 1695823)) (node (lf 8389615675) (lf 7453232278088559411208) (lf 8389615675) (lf 8389615675)) (lf 95668450738200)))) (node (node (node (node (lf 1106053) (lf 112163273539612) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 131949449314328) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 131948912312406) (lf 50033618214931) (lf 50033618214931)) (node (lf 114852675792889672658419772) (lf 9002839845076273135624) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5033517067) (lf 102265520832570) (lf 5033517067) (lf 5033517067)) (node (lf 4094058517) (lf 1134992876326617116) (lf 4094058517) (lf 4094058517)) (node (lf 16980353181) (lf 1044957719029415956) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 9002920916466635718676) (lf 3440913) (lf 3440913))) (node (node (lf 85771907383428) (lf 79171279847440) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 1135039055815114792) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 6789167522324991524902) (lf 3293509) (lf 3293509))) (node (node (lf 1237135) (lf 85764859985944) (lf 1237135) (lf 1237135)) (node (lf 15369609413) (lf 1135007169977974838) (lf 15369609413) (lf 15369609413)) (node (lf 7986896979) (lf 1044950569250971730) (lf 7986896979) (lf 7986896979)) (node (lf 3252619) (lf 1044936275599523896) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 13691543592) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 783712100156801052) (lf 33538124898341) (lf 33538124898341)) (node (lf 2007261) (lf 122606687084582) (lf 2007261) (lf 2007261)) (node (lf 1007711) (lf 6125057704176870785044) (lf 1007711) (lf 1007711))) (node (node (lf 13758603409) (lf 1080969474624847936) (lf 13758603409) (lf 13758603409)) (node (lf 11363716797751540088852) (lf 112161863352360) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 942183) (lf 122606552842276) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 112159850037264) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 105561169854508) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 1098983324787834936) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 1044926379994873894) (lf 3162451) (lf 3162451))) (node (node (lf 12953329809) (lf 6442778648) (lf 12953329809) (lf 12953329809)) (node (lf 1908935) (lf 112163071639616) (lf 1908935) (lf 1908935)) (node (lf 68727597867109) (lf 134148204101727) (lf 68727597867109) (lf 68727597867109)) (node (lf 3359103) (lf 1098986069003108412) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1543577607) (lf 13691805740) (lf 1543577607) (lf 1543577607)) (node (lf 16040452267) (lf 7084369465202851627036) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 945830694914506760) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023615) (lf 8560036929110215540756) (lf 2023615) (lf 2023615))) (node (node (lf 11745222795) (lf 113260637192270) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 927847081589604392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 1098968476817285156) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 9002812838871671652388) (lf 3309867) (lf 3309867))) (node (node (lf 51131384569877) (lf 7084369458605781860368) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 138546787303468) (lf 516155) (lf 516155)) (node (lf 13429734148749317144620) (lf 909834883244310596) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3318163) (lf 8560118005998136262698) (lf 3318163) (lf 3318163))) (node (node (lf 6778363941) (lf 112162400288792) (lf 6778363941) (lf 6778363941)) (node (lf 113813212455051) (lf 1080977173957705806) (lf 113813212455051) (lf 113813212455051)) (node (lf 135805928259766) (lf 7231862342004387381256) (lf 135805928259766) (lf 135805928259766)) (node (lf 927848735286345744) (lf 1098986069003436100) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 7305658333200028598407) (lf 878307492130979886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959873587) (lf 112160655999004) (lf 3959873587) (lf 3959873587)) (node (lf 53332555816989) (lf 801722103908155412) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050817) (lf 8560117993903508357140) (lf 17249050817) (lf 17249050817))) (node (node (lf 82814444134824463330082835) (lf 138549404860512) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543145) (lf 1080977167783411752) (lf 4362543145) (lf 4362543145)) (node (lf 15638241477) (lf 122606687453222) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 90167201726500) (lf 3391803) (lf 3391803))) (node (node (lf 778273) (lf 112159850692624) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 9298086850338686091310) (lf 1597507) (lf 1597507)) (node (lf 16040911055) (lf 1004423676470984774) (lf 16040911055) (lf 16040911055)) (node (lf 3178857) (lf 9002839868166017318962) (lf 3178857) (lf 3178857))) (node (node (lf 1035927981531652258) (lf 13690912792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302181903) (lf 1135039061183922288) (lf 5302181903) (lf 5302181903)) (node (lf 16980599019) (lf 9002758780282980319240) (lf 16980599019) (lf 16980599019)) (lf 13691805720)))) (node (node (node (node (lf 1597573) (lf 89620667432988) (lf 1597573) (lf 1597573)) (node (lf 32438613270539) (lf 783712100156768284) (lf 32438613270539) (lf 32438613270539)) (node (lf 12470512453668770955282) (lf 1135039055815114838) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139105067245789) (lf 990866690986704904) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1400971) (lf 102265521111098) (lf 1400971) (lf 1400971)) (node (lf 7852154901) (lf 95660598984744) (lf 7852154901) (lf 7852154901)) (node (lf 794719) (lf 1098959680724262932) (lf 794719) (lf 794719)) (node (lf 3424531) (lf 1098959680724369428) (lf 3424531) (lf 3424531))) (node (node (lf 5838675991) (lf 702640709391581200) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 95663954444332) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 1004418177570586674) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 801731997163995174) (lf 3227975) (lf 3227975))) (node (node (lf 2214830105) (lf 981870486713761816) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 1135019268766662714) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846332147) (lf 1098993765584724050) (lf 16846332147) (lf 16846332147)) (node (lf 3473785) (lf 882806689282687032) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630683653) (lf 10939531304) (lf 4630683653) (lf 4630683653)) (node (lf 1351112876580225060) (lf 85767678689308) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 2007189) (lf 1004384089891045384) (lf 2007189) (lf 2007189)) (node (lf 115457138689183988937637950) (lf 738671706776043540) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 112159850840196) (lf 1135014321366990912) (lf 112159850840196) (lf 112159850840196)) (node (lf 65424633258023) (lf 95665565057064) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 909817291058266148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 7453250307880231714852) (lf 3490079) (lf 3490079))) (node (node (lf 10537361555) (lf 1080943082922639376) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 119860458373164) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 122608834625596) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 891803992932794406) (lf 3293523) (lf 3293523))) (node (node (lf 352291) (lf 100059182366744) (lf 352291) (lf 352291)) (node (lf 1613961) (lf 112163071918144) (lf 1613961) (lf 1613961)) (node (lf 16980549875) (lf 6567707497755597504520) (lf 16980549875) (lf 16980549875)) (node (lf 3506559) (lf 111057922768956) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764852231) (lf 119857706909740) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 837755299040804892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 1044957718224109576) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 7231889370199221420052) (lf 2105473) (lf 2105473))) (node (node (lf 13892968591) (lf 1135020366734786638) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 105561169854504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 1004400584578973734) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 7453313358275015016484) (lf 3359023) (lf 3359023))) (node (node (lf 10478164998020038606868) (lf 8043618164838932889616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564859) (lf 131948912312364) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 1004423676336767044) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 909820588183748650) (lf 3473761) (lf 3473761))) (node (node (lf 125355399856260) (lf 1135007169977434136) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 13690994774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13872528070710259515448) (lf 8560027915313891016712) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212048171024))) (node (node (node (lf 22541666164741) (lf 95668451344430) (lf 22541666164741) (lf 22541666164741)) (node (lf 92487031319406406267060242) (lf 8855364982673246896156) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1567305453124927516) (lf 81370236289044) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3187075) (lf 891794094777925652) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 1135039060579942512) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 6443155496) (lf 8120639529) (lf 8120639529)) (node (lf 1099005867796758692) (lf 1004400584847409194) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 9298086833846011674640) (lf 778263) (lf 778263)) (node (lf 680003) (lf 95665565466670) (lf 680003) (lf 680003)) (node (lf 7584211053) (lf 1098987168514957382) (lf 7584211053) (lf 7584211053)) (node (lf 3178861) (lf 97863783120946) (lf 3178861) (lf 3178861))) (node (node (lf 31338833174565) (lf 13691191320) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 981897974907617358) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315707) (lf 8560054936911655288840) (lf 16846315707) (lf 16846315707)) (lf 10939531288))))) (node (node (node (node (node (lf 286725) (lf 89620667007004) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 1135020364117164056) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096273) (lf 1135020364117311566) (lf 7584096273) (lf 7584096273)) (node (lf 2072701) (lf 828737102253850632) (lf 2072701) (lf 2072701))) (node (node (lf 9740061028098951421958) (lf 981884785264377910) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1089973376418857106) (lf 85769960734748) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353243) (lf 891794096455729172) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 1098959680723976212) (lf 3326211) (lf 3326211))) (node (node (lf 14161436819) (lf 819734300642705424) (lf 14161436819) (lf 14161436819)) (node (lf 66524279021593) (lf 1080983764853276712) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449927751) (lf 1044928579018416170) (lf 7449927751) (lf 7449927751)) (node (lf 3506497) (lf 945846088949710884) (lf 3506497) (lf 3506497))) (node (node (lf 1319063) (lf 1080943082923098128) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 7600923349557583544374) (lf 1613893) (lf 1613893)) (node (lf 13577380161132323242088) (lf 1044957722653294666) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375473) (lf 9002920932959310135346) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 1134996726765027356) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 927827290380107804) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728709) (lf 9298239996915272777818) (lf 1728709) (lf 1728709)) (node (lf 139105000128732) (lf 882780301003620360) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 13624369291) (lf 927847087293972544) (lf 13624369291) (lf 13624369291)) (node (lf 7852204069) (lf 113254932512808) (lf 7852204069) (lf 7852204069)) (node (lf 1827023) (lf 1004396186398179364) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 7231871364596804927524) (lf 3424537) (lf 3424537))) (node (node (lf 13745439023113) (lf 7600761199080276983824) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998013082) (lf 102261024309292) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282160193960349040680) (lf 1099000916571226162) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260747) (lf 8560118003799113007142) (lf 3260747) (lf 3260747))) (node (node (lf 4362346521) (lf 2953117720) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 8855419042361449857082) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315699) (lf 122610311331932) (lf 16846315699) (lf 16846315699)) (node (lf 3375485) (lf 9003002001051137835064) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1220741) (lf 95668450738220) (lf 1220741) (lf 1220741)) (node (lf 25841409253391) (lf 1134992876326191132) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 1004400582565707784) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105535) (lf 8560027921910960783380) (lf 2105535) (lf 2105535))) (node (node (lf 3154255887) (lf 13690994755) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 112162668757032) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 1004423674189283364) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 9002776810074652622884) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 927820693310373904) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 113255469662252) (lf 68723839311917) (lf 68723839311917)) (node (lf 1126030764498567338) (lf 127550328922172) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539287) (lf 1098969576329019430) (lf 3539287) (lf 3539287))) (node (node (lf 1466531) (lf 6442811416) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 1135012667535917120) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121147495) (lf 8559955857719852957704) (lf 8121147495) (lf 8121147495)) (node (lf 89619861667856) (lf 1098999263142838332) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 11208302727) (lf 131954482479148) (lf 11208302727) (lf 11208302727)) (node (lf 12886327440) (lf 864776898415689756) (lf 12886327440) (lf 12886327440)) (node (lf 9224371956933029675210) (lf 860277698713649172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 8560090972305744085012) (lf 8658034801) (lf 8658034801))) (node (node (lf 1187977) (lf 1080983768276009050) (lf 1187977) (lf 1187977)) (node (lf 8120639543) (lf 13690994728) (lf 8120639543) (lf 8120639543)) (node (lf 7852630117) (lf 1004410480183771174) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 9002839860469435924516) (lf 3162419) (lf 3162419))) (node (node (lf 14832378013) (lf 864770301345923088) (lf 14832378013) (lf 14832378013)) (node (lf 11806492703664705601592) (lf 138546787581996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960527) (lf 1098986074036666436) (lf 7449960527) (lf 7449960527)) (node (lf 3195235) (lf 882798992701292586) (lf 3195235) (lf 3195235))) (node (node (lf 88858040197222780681601030) (lf 112163071459352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832738507) (lf 1080983771027472474) (lf 14832738507) (lf 14832738507)) (node (lf 8389615731) (lf 747672308961034248) (lf 8389615731) (lf 8389615731)) (lf 10939072536)))) (node (node (node (node (lf 286727) (lf 837759151358033948) (lf 286727) (lf 286727)) (node (lf 57728185999369) (lf 131948912312344) (lf 57728185999369) (lf 57728185999369)) (node (lf 184725470445584) (lf 119853210615894) (lf 184725470445584) (lf 184725470445584)) (node (lf 68727329366077) (lf 8117396129536604045320) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2885804043) (lf 878307492936286266) (lf 2885804043) (lf 2885804043)) (node (lf 3825623061) (lf 9298140883638609985564) (lf 3825623061) (lf 3825623061)) (node (lf 139103053766813) (lf 945837291984273428) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 9002893894868871446548) (lf 3293449) (lf 3293449))) (node (node (lf 10182728842672787832836) (lf 927820693310210064) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12886417590) (lf 8053850152) (lf 12886417590) (lf 12886417590)) (node (lf 16577798375) (lf 1099000916034355242) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 1044925280752042020) (lf 3195205) (lf 3195205))) (node (node (lf 1269903) (lf 9298239956233342550032) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 112162400632886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990771) (lf 1099000918181838922) (lf 1990771) (lf 1990771)) (node (lf 3482023) (lf 882806686598266936) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 100066497314856) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 1080949679992406044) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14161584277) (lf 138546787582048) (lf 14161584277) (lf 14161584277)) (node (lf 1056863) (lf 1044909887589253128) (lf 1056863) (lf 1056863))) (node (node (lf 13758603403) (lf 981891934036115520) (lf 13758603403) (lf 13758603403)) (node (lf 7852236821) (lf 131948911886376) (lf 7852236821) (lf 7852236821)) (node (lf 843877) (lf 1004403882979688484) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773))) (node (node (lf 10330428896601853558792) (lf 702640714760290320) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 105558888153132) (lf 35738222026781) (lf 35738222026781)) (node (lf 16175145191) (lf 1004413779926663224) (lf 16175145191) (lf 16175145191)) (node (lf 3260753) (lf 891803990382575654) (lf 3260753) (lf 3260753))) (node (node (lf 6510092321) (lf 113254932480024) (lf 6510092321) (lf 6510092321)) (node (lf 1630405) (lf 1080966173204283450) (lf 1630405) (lf 1630405)) (node (lf 68727597867123) (lf 127558314983528) (lf 68727597867123) (lf 68727597867123)) (node (lf 3473789) (lf 891820483057057852) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221798021) (lf 105564055535660) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 7600842270470639566876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278219) (lf 891787499385962504) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 747678906030800916) (lf 2056383) (lf 2056383))) (node (node (lf 9731956871) (lf 138552156905596) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 102262634922024) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 90167202013220) (lf 1892515) (lf 1892515)) (node (lf 3457321) (lf 8117369123332002562084) (lf 3457321) (lf 3457321))) (node (node (lf 8043618171440365453450) (lf 79172890624016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 1135020364117164076) (lf 8389107741) (lf 8389107741)) (node (lf 62129722662957) (lf 134148203995196) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195229) (lf 828755793951522858) (lf 3195229) (lf 3195229))) (node (node (lf 2751766533) (lf 112161863352344) (lf 2751766533) (lf 2751766533)) (node (lf 99740291233317385788735498) (lf 113263388573774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 6567779555349635563528) (lf 7986667575) (lf 7986667575)) (node (lf 864780748316999696) (lf 891820485607211076) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 11208417415) (lf 138551552344108) (lf 11208417415) (lf 11208417415)) (node (lf 131954281660560) (lf 981896879422521372) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956382669815962) (lf 747678908379611156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 7305739396888977145876) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570207763) (lf 131954482479200) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 113255469662248) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564517) (lf 1004423674323501094) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 945846087204700196) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 981896878617214992) (lf 270359) (lf 270359)) (node (lf 12953526433) (lf 112161863761966) (lf 12953526433) (lf 12953526433)) (node (lf 16175194319) (lf 945864779774967878) (lf 16175194319) (lf 16175194319)) (node (lf 3342691) (lf 990885383758381098) (lf 3342691) (lf 3342691))) (node (node (lf 100617059360903) (lf 105561169854488) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302214727) (lf 13691191392) (lf 5302214727) (lf 5302214727)) (node (lf 8255332443) (lf 8117315064743311228936) (lf 8255332443) (lf 8255332443)) (lf 102265520603160)))) (node (node (node (node (lf 1138821) (lf 927831143905607708) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 1135039055815114776) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668972421186) (lf 8053850198) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 114852675792889672658288700) (lf 882780298319200264) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9814001136677396004875) (lf 981886984287633466) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 7852236851) (lf 1080949680529866780) (lf 7852236851) (lf 7852236851)) (node (lf 139103053652125) (lf 81371108990996) (lf 139103053652125) (lf 139103053652125)) (node (lf 3457297) (lf 8560280123490093989908) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 1080943082922508304) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 138546787581992) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 765703200144965670) (lf 3342661) (lf 3342661))) (node (node (lf 1826967) (lf 864776894657298456) (lf 1826967) (lf 1826967)) (node (lf 15369609413) (lf 918839889582620730) (lf 15369609413) (lf 15369609413)) (node (lf 8255332435) (lf 1044957723190165586) (lf 8255332435) (lf 8255332435)) (node (lf 3375481) (lf 101162318004280) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 113260637044776) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 864776894657429532) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810581) (lf 122608834625599) (lf 1810581) (lf 1810581)) (node (lf 974959) (lf 6272631656766815633428) (lf 974959) (lf 974959))) (node (node (lf 13758603397) (lf 1080971125838446656) (lf 13758603397) (lf 13758603397)) (node (lf 11363716799950965997588) (lf 927837185984806952) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 843843) (lf 882795693293994020) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 765702100633337892) (lf 3408159) (lf 3408159))) (node (node (lf 3959660571) (lf 927820693310341136) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 1135012667535654956) (lf 8389107771) (lf 8389107771)) (node (lf 7315742795) (lf 1099000916973879352) (lf 7315742795) (lf 7315742795)) (node (lf 3195219) (lf 91266713354278) (lf 3195219) (lf 3195219))) (node (node (lf 105563922071696) (lf 131948911853592) (lf 105563922071696) (lf 105563922071696)) (node (lf 1630345) (lf 981896881838440512) (lf 1630345) (lf 1630345)) (node (lf 8389599349) (lf 134155384815724) (lf 8389599349) (lf 8389599349)) (node (lf 3383707) (lf 1044943972181000252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 113260637044780) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 7084387479601361141788) (lf 11745419407) (lf 11745419407)) (node (lf 67626072694811) (lf 1004418174752014344) (lf 67626072694811) (lf 67626072694811)) (node (lf 1958111) (lf 9002758786880050085908) (lf 1958111) (lf 1958111))) (node (node (lf 13892706443) (lf 1080977167783411747) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 981890277923356712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 1099000915631702052) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 828752495416639524) (lf 3375405) (lf 3375405))) (node (node (lf 10478020867438799962132) (lf 819734305072136208) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516151) (lf 119853210615852) (lf 516151) (lf 516151)) (node (lf 13429788193594314407980) (lf 945863680263340100) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375457) (lf 828755797172748330) (lf 3375457) (lf 3375457))) (node (node (lf 88255274378863047984037892) (lf 927841584031383576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314784459) (lf 113263388852302) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528306077753) (lf 7305649318299359805448) (lf 66528306077753) (lf 66528306077753)) (node (lf 89619862044688) (lf 1044943972449714246) (lf 89619862044688) (lf 89619862044688)))) (node (node (node (lf 1122313) (lf 112161864310830) (lf 1122313) (lf 1122313)) (node (lf 7717969971) (lf 1135019266753396764) (lf 7717969971) (lf 7717969971)) (node (lf 68725718605853) (lf 1004400583371014164) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952513) (lf 828743702544842772) (lf 17248952513) (lf 17248952513))) (node (node (lf 10134659219) (lf 138551552344160) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 113257751363624) (lf 4362543129) (lf 4362543129)) (node (lf 15638241445) (lf 1098983323579875366) (lf 15638241445) (lf 15638241445)) (node (lf 3440955) (lf 1098968476816998436) (lf 3440955) (lf 3440955))) (node (node (lf 221207) (lf 1135019265948090384) (lf 221207) (lf 221207)) (node (lf 565315) (lf 1080959575597432878) (lf 565315) (lf 565315)) (node (lf 16040714415) (lf 1044957722384859206) (lf 16040714415) (lf 16040714415)) (node (lf 3211625) (lf 882803388063383602) (lf 3211625) (lf 3211625))) (node (node (lf 1035923583015338118) (lf 119860458373144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998051014) (lf 138552156323960) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599003) (lf 6567806576947399835656) (lf 16980599003) (lf 16980599003)) (lf 113260637044760)))) (node (node (node (node (lf 1138823) (lf 107212853477404) (lf 1138823) (lf 1138823)) (node (lf 32438747488267) (lf 819740897712603164) (lf 32438747488267) (lf 32438747488267)) (node (lf 16309248211) (lf 1080983764853325914) (lf 16309248211) (lf 16309248211)) (node (lf 1153060609606975708) (lf 1044909887320457224) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1663115) (lf 1135009371618508858) (lf 1663115) (lf 1663115)) (node (lf 4094107685) (lf 100059182366760) (lf 4094107685) (lf 4094107685)) (node (lf 778331) (lf 1099000914557960212) (lf 778331) (lf 778331)) (node (lf 3490067) (lf 6272640672762163413028) (lf 3490067) (lf 3490067))) (node (node (lf 5838921751) (lf 702640709660016656) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 100061329932332) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076870068535266164902) (lf 1004423675128807474) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 9002812839971183280166) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 85768349646872) (lf 2214830097) (lf 2214830097)) (node (lf 56630687883271) (lf 8855364999165921312826) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443662515) (lf 1099000918718709842) (lf 16443662515) (lf 16443662515)) (node (lf 3506553) (lf 8560181064089500958776) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630814725) (lf 131952334995496) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 981870486713892892) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16443482309) (lf 738665109907603464) (lf 16443482309) (lf 16443482309)) (node (lf 2105595) (lf 7231862348601457147924) (lf 2105595) (lf 2105595))) (node (node (lf 112160656195722) (lf 113263389204558) (lf 112160656195722) (lf 112160656195722)) (node (lf 93696104730989123407855638) (lf 112162400288808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 1004413778584485924) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 7748398213060121411620) (lf 3522847) (lf 3522847))) (node (node (lf 10537361547) (lf 79172890591248) (lf 10537361547) (lf 10537361547)) (node (lf 4362575917) (lf 13690994732) (lf 4362575917) (lf 4362575917)) (node (lf 16040943787) (lf 122609103093820) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 909818391442309158) (lf 3359063) (lf 3359063))) (node (node (lf 417827) (lf 105557411594264) (lf 417827) (lf 417827)) (node (lf 15637979273) (lf 1135019269169315904) (lf 15637979273) (lf 15637979273)) (node (lf 16980549861) (lf 6789068426640514777096) (lf 16980549861) (lf 16980549861)) (node (lf 3539327) (lf 1098989367538040892) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4764917767) (lf 119859854393388) (lf 4764917767) (lf 4764917767)) (node (lf 12953444497) (lf 8855274910680699322396) (lf 12953444497) (lf 12953444497)) (node (lf 121510733373595) (lf 74774039224328) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 7453250299084138692628) (lf 8658067577) (lf 8658067577))) (node (node (lf 7600842263877932630150) (lf 10939531350) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 1135012667535654952) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 860288695038050342) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 7748461263454904713252) (lf 3408175) (lf 3408175))) (node (node (lf 10478164998020239958036) (lf 8855274904083629555728) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564855) (lf 8053850156) (lf 1564855) (lf 1564855)) (node (lf 7584211051) (lf 1044942872669577284) (lf 7584211051) (lf 7584211051)) (node (lf 3490145) (lf 990885382684377130) (lf 3490145) (lf 3490145))) (node (node (lf 1368103) (lf 112162668757016) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 131955086458966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13872496543863466164280) (lf 738665112927502344) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1080953530431176720))) (node (node (node (lf 22541666230281) (lf 1135002774548742190) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816619585683) (lf 9298086840443081441308) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492374438441861148) (lf 122605479100436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3219847) (lf 909808493555843092) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 138551552344184) (lf 12013723795) (lf 12013723795)) (node (lf 8120639513) (lf 131948912230440) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 122606955495466) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 882795694166409252) (lf 3375425) (lf 3375425))) (node (node (lf 516111) (lf 79171280355344) (lf 516111) (lf 516111)) (node (lf 1614019) (lf 1135002771931267118) (lf 1614019) (lf 1614019)) (node (lf 7584211049) (lf 1099000917913403462) (lf 7584211049) (lf 7584211049)) (node (lf 3195245) (lf 1098976173398392882) (lf 3195245) (lf 3195245))) (node (node (lf 22542605918217) (lf 138552156323864) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 8855419053356566134862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250203) (lf 765686710691774472) (lf 16846250203) (lf 16846250203)) (lf 131954482479128))))) (node (node (node (node (node (lf 548869) (lf 107212853051420) (lf 548869) (lf 548869)) (node (lf 31338833158153) (lf 119853210615832) (lf 31338833158153) (lf 31338833158153)) (node (lf 184725470445646) (lf 1080977168320561230) (lf 184725470445646) (lf 184725470445646)) (node (lf 68727732019261) (lf 7231952413996934955016) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9740061028098951421956) (lf 1080963977066709046) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8929061901273685835922) (lf 1134992876326535196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 1004411578487455764) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 7453367392674450538516) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 837748699420622864) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 119854821228584) (lf 12886417590) (lf 12886417590)) (node (lf 6912794663) (lf 1044957720505810986) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 8560280132286187012132) (lf 3522881) (lf 3522881))) (node (node (lf 1319055) (lf 79172891050000) (lf 1319055) (lf 1319055)) (node (lf 178127595151426) (lf 864791190456238134) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194345) (lf 111057922941002) (lf 16175194345) (lf 16175194345)) (node (lf 3408241) (lf 9003001997752602951730) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 1135014318951071772) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 85767678656540) (lf 129205167055019) (lf 129205167055019)) (node (lf 2007251) (lf 1135026961187274842) (lf 2007251) (lf 2007251)) (node (lf 140754468896988) (lf 891787500258377736) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 13624500363) (lf 927848738507571264) (lf 13624500363) (lf 13624500363)) (node (lf 7852204053) (lf 5771722792) (lf 7852204053) (lf 7852204053)) (node (lf 8657838173) (lf 860285396368900132) (lf 8657838173) (lf 8657838173)) (node (lf 3473689) (lf 7305658340891777351716) (lf 3473689) (lf 3473689))) (node (node (lf 18143619751945) (lf 702640712478588944) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 1135009369000722476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196222757368004648) (lf 122607895019576) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178833) (lf 828753598149492774) (lf 3178833) (lf 3178833))) (node (node (lf 6509830169) (lf 100059182333976) (lf 6509830169) (lf 6509830169)) (node (lf 15503843527) (lf 9298140900131284402234) (lf 15503843527) (lf 15503843527)) (node (lf 16309182643) (lf 1098999263142862940) (lf 16309182643) (lf 16309182643)) (node (lf 3391869) (lf 1044936275868319800) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1351813) (lf 100066497314860) (lf 1351813) (lf 1351813)) (node (lf 61026049810471) (lf 6862972507520915324956) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 860288693024784392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 738671709997269012) (lf 2056439) (lf 2056439))) (node (node (lf 5301723147) (lf 131955086876784) (lf 5301723147) (lf 5301723147)) (node (lf 101717107859607) (lf 927843783054671912) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 1044925280483532836) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 6789203550022498926628) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 981863889644126224) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 113256140750892) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930667) (lf 127558314950716) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359067) (lf 801734196187250730) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 131948911886360) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 1080969471739166784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 9002677715489687502856) (lf 8121147479) (lf 8121147479)) (node (lf 89619861700624) (lf 127550597431356) (lf 89619861700624) (lf 89619861700624)))) (node (node (node (lf 13355786375) (lf 10939727916) (lf 13355786375) (lf 13355786375)) (node (lf 16107700398) (lf 9298023790048298139676) (lf 16107700398) (lf 16107700398)) (node (lf 8191345281055680184474) (lf 738671709124853780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 9002812830075578630164) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319057) (lf 119859854639194) (lf 1319057) (lf 1319057)) (node (lf 35737953558569) (lf 131955086458920) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693637) (lf 1004411579695415334) (lf 7315693637) (lf 7315693637)) (node (lf 3277107) (lf 882795691481989156) (lf 3277107) (lf 3277107))) (node (node (lf 14832345237) (lf 9298023783451228373008) (lf 14832345237) (lf 14832345237)) (node (lf 96718788228421268288241696) (lf 918836590242381870) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449731119) (lf 1098986069003329604) (lf 7449731119) (lf 7449731119)) (node (lf 3228003) (lf 891806191956049962) (lf 3228003) (lf 3228003))) (node (node (lf 88859811084653856798556166) (lf 927847081589604376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738501) (lf 119860458618970) (lf 14832738501) (lf 14832738501)) (node (lf 8389615723) (lf 7231871349203642138632) (lf 8389615723) (lf 8389615723)) (lf 10939105304)))) (node (node (node (node (lf 155659) (lf 864780749122306076) (lf 155659) (lf 155659)) (node (lf 10920940896786378440740) (lf 8053850136) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1728595) (lf 1080983764853276758) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 8560117987306438590472) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2885902347) (lf 112162669617210) (lf 2885902347) (lf 2885902347)) (node (lf 7852204083) (lf 1080949679992864796) (lf 7852204083) (lf 7852204083)) (node (lf 16980353229) (lf 1004418175557320724) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 9002902902068126203924) (lf 3326217) (lf 3326217))) (node (node (lf 10537312403) (lf 79170608758800) (lf 10537312403) (lf 10537312403)) (node (lf 1573049) (lf 138546787385384) (lf 1573049) (lf 1573049)) (node (lf 15638257863) (lf 1004403883919212594) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 9003056033251550101540) (lf 3227973) (lf 3227973))) (node (node (lf 1564827) (lf 1134986279257047056) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 927841586850152502) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679251) (lf 990907373118521426) (lf 7852679251) (lf 7852679251)) (node (lf 3506545) (lf 909828284765143096) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7158066364012550996100) (lf 102265520603176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 85769960357916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400341) (lf 1135039055815180400) (lf 16443400341) (lf 16443400341)) (node (lf 1007735) (lf 9003056017858387312648) (lf 1007735) (lf 1007735))) (node (node (lf 10537279621) (lf 105564055797824) (lf 10537279621) (lf 10537279621)) (node (lf 7852040213) (lf 8053424168) (lf 7852040213) (lf 7852040213)) (node (lf 876645) (lf 90164181827620) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 747687705345048612) (lf 3490077) (lf 3490077))) (node (node (lf 10330428900450345598984) (lf 9297861653864642740240) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 105559559241772) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145189) (lf 1004418177973239864) (lf 16175145189) (lf 16175145189)) (node (lf 3293521) (lf 909818389160493094) (lf 3293521) (lf 3293521))) (node (node (lf 10805813393) (lf 5771690008) (lf 10805813393) (lf 10805813393)) (node (lf 15637995717) (lf 9298239979323086733370) (lf 15637995717) (lf 15637995717)) (node (lf 8121131123) (lf 1099005860212703327) (lf 8121131123) (lf 8121131123)) (node (lf 3506557) (lf 1044942872669356092) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1105927) (lf 107215269134380) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 783712103512260636) (lf 11745452199) (lf 11745452199)) (node (lf 67626206978131) (lf 1004411577682149384) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023663) (lf 7231871355800711905300) (lf 2023663) (lf 2023663))) (node (node (lf 11745239183) (lf 113260637110350) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 1135009369000722472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 122606553235492) (lf 1990891) (lf 1990891)) (node (lf 3522857) (lf 8560090981101837107236) (lf 3522857) (lf 3522857))) (node (node (lf 1286173) (lf 1134986279256424464) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 6443155500) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930605) (lf 134155384815676) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244381) (lf 7231952432688632627242) (lf 3244381) (lf 3244381))) (node (node (lf 6778331173) (lf 95663954444312) (lf 6778331173) (lf 6778331173)) (node (lf 120410416455883) (lf 981897982155374670) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880247) (lf 6789140484234552836104) (lf 16577880247) (lf 16577880247)) (node (lf 878307490117713936) (lf 909834884116725828) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 13355901063) (lf 837765199141748782) (lf 13355901063) (lf 13355901063)) (node (lf 16107700368) (lf 112160655802396) (lf 16107700368) (lf 16107700368)) (node (lf 1810525) (lf 1004393986301149204) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 7453313349478921994260) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570224147) (lf 10939727968) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136297) (lf 981897974504865832) (lf 66524279136297) (lf 66524279136297)) (node (lf 6778560549) (lf 1044957720237375526) (lf 6778560549) (lf 6778560549)) (node (lf 3473719) (lf 990882084149493796) (lf 3473719) (lf 3473719))) (node (node (lf 270351) (lf 112159850496016) (lf 270351) (lf 270351)) (node (lf 17248559289) (lf 1135019267961356334) (lf 17248559289) (lf 17248559289)) (node (lf 16175194287) (lf 1004418178912763974) (lf 16175194287) (lf 16175194287)) (node (lf 3424615) (lf 1044928579286925354) (lf 3424615) (lf 3424615))) (node (node (lf 127005875364007) (lf 1135012667535654936) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 138552156323936) (lf 7449731147) (lf 7449731147)) (node (lf 8255135803) (lf 8560036922513145774088) (lf 8255135803) (lf 8255135803)) (lf 107215269134360)))) (node (node (node (node (lf 1204357) (lf 927848736091652124) (lf 1204357) (lf 1204357)) (node (lf 25841543503883) (lf 138546787581976) (lf 25841543503883) (lf 25841543503883)) (node (lf 12470404365078690807826) (lf 138546787385430) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 114852675792889672121417788) (lf 891787497708158984) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1171595) (lf 102265520914490) (lf 1171595) (lf 1171595)) (node (lf 3422855189) (lf 9298239962830412316700) (lf 3422855189) (lf 3422855189)) (node (lf 1135028616763637916) (lf 122605479493652) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490065) (lf 990873289130475540) (lf 3490065) (lf 3490065))) (node (node (lf 1677910035) (lf 79172890460176) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 864786790262095916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 8560054953404329705510) (lf 3162439) (lf 3162439))) (node (node (lf 1826959) (lf 112160655245336) (lf 1826959) (lf 1826959)) (node (lf 13758931077) (lf 9298023806540972556346) (lf 13758931077) (lf 13758931077)) (node (lf 7718199347) (lf 115455969452114) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 1098979471933276216) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 13086933032) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723179) (lf 112160655376412) (lf 59927477723179) (lf 59927477723179)) (node (lf 2007237) (lf 127558314950719) (lf 2007237) (lf 2007237)) (node (lf 974943) (lf 6567779561946705330196) (lf 974943) (lf 974943))) (node (node (lf 85771571773572) (lf 107215269593152) (lf 85771571773572) (lf 85771571773572)) (node (lf 1499191) (lf 95663954444328) (lf 1499191) (lf 1499191)) (node (lf 843811) (lf 1004410480049553444) (lf 843811) (lf 843811)) (node (lf 3440927) (lf 7231889378995314442276) (lf 3440927) (lf 3440927))) (node (node (lf 6107144219) (lf 981863889644093456) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 113263388508204) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742763) (lf 107758515421244) (lf 7315742763) (lf 7315742763)) (node (lf 3227987) (lf 1098969576328626214) (lf 3227987) (lf 3227987))) (node (node (lf 303139) (lf 8053391384) (lf 303139) (lf 303139)) (node (lf 15637995657) (lf 112163071721536) (lf 15637995657) (lf 15637995657)) (node (lf 8121131109) (lf 6051198663690790535176) (lf 8121131109) (lf 8121131109)) (node (lf 3441023) (lf 108858899480636) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4764803079) (lf 10939449388) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 918836589034422300) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 1004423672310235144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 6789167512429386874900) (lf 1958079) (lf 1958079))) (node (node (lf 11745222791) (lf 1080977171206242382) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 105559559241768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 1004396186532397094) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 7231952429390097743908) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280084) (lf 918836588229115920) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 1080983764853276716) (lf 516143) (lf 516143)) (node (lf 13429788191944845590572) (lf 1004418178778546244) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408225) (lf 882798990016872490) (lf 3408225) (lf 3408225))) (node (node (lf 11074289796) (lf 100062001020952) (lf 11074289796) (lf 11074289796)) (node (lf 120410282221707) (lf 1135020369486250062) (lf 120410282221707) (lf 120410282221707)) (node (lf 13872528070710259515496) (lf 7453223270889304653832) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 79171279937552) (lf 1044956067077619804) (lf 79171279937552) (lf 79171279937552)))) (node (node (node (lf 22541129293831) (lf 981880387217866798) (lf 22541129293831) (lf 22541129293831)) (node (lf 3959840787) (lf 8043708243428550230044) (lf 3959840787) (lf 3959840787)) (node (lf 68725987057693) (lf 828743701672427540) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304157569216) (lf 9002839851673342902292) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10403094675) (lf 131954482544752) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 1135020364117164072) (lf 8120705081) (lf 8120705081)) (node (lf 16443547813) (lf 1098969576328912934) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 7305793448880598712356) (lf 3473723) (lf 3473723))) (node (node (lf 221199) (lf 8855364976076177129488) (lf 221199) (lf 221199)) (node (lf 581699) (lf 981880382721572910) (lf 581699) (lf 581699)) (node (lf 8855513644349823500462) (lf 108858899685446) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309929) (lf 990889780730888242) (lf 3309929) (lf 3309929))) (node (node (lf 1035927981061849222) (lf 13690994712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 999912930287337614) (lf 981897974504931406) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980598971) (lf 6789167505832317108232) (lf 16980598971) (lf 16980598971)) (lf 10939449368)))) (node (node (node (node (lf 1204359) (lf 1080953531236483100) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 837755296490520604) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569875) (lf 119854821277786) (lf 14698569875) (lf 14698569875)) (node (lf 140754468946164) (lf 74774038937608) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 11476787339) (lf 1135014320964337722) (lf 11476787339) (lf 11476787339)) (node (lf 4094107669) (lf 102258474057768) (lf 4094107669) (lf 4094107669)) (node (lf 778327) (lf 860278799299035172) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 6567788577942053109796) (lf 3326229) (lf 3326229))) (node (node (lf 12282159251) (lf 6420169578360718196752) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 100063611633708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908841) (lf 1044957721042681906) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 828753594928267302) (lf 3162443) (lf 3162443))) (node (node (lf 4362346525) (lf 1080949679992307736) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 927843785873408058) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577880275) (lf 1044956066809110620) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 8560199078488010473528) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122437) (lf 10939727912) (lf 1122437) (lf 1122437)) (node (lf 1351139265865949226) (lf 85768349777948) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 16443482261) (lf 738665112055087112) (lf 16443482261) (lf 16443482261)) (node (lf 2105591) (lf 7453223277486374420500) (lf 2105591) (lf 2105591))) (node (node (lf 112160656146564) (lf 13691805782) (lf 112160656146564) (lf 112160656146564)) (node (lf 93696104730989123407757334) (lf 100062001020968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 945846088077295652) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 8117333094534983532580) (lf 3178789) (lf 3178789))) (node (node (lf 12550643867) (lf 1134986279256391696) (lf 12550643867) (lf 12550643867)) (node (lf 4362575901) (lf 131955086458924) (lf 4362575901) (lf 4362575901)) (node (lf 16846250187) (lf 122609640030268) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 8560280133385698639910) (lf 3424599) (lf 3424599))) (node (node (lf 1351843) (lf 13690568728) (lf 1351843) (lf 1351843)) (node (lf 1908873) (lf 927847084408291392) (lf 1908873) (lf 1908873)) (node (lf 138554908754148) (lf 666607515668217864) (lf 138554908754148) (lf 138554908754148)) (node (lf 10939293740) (lf 1098993765584617532) (lf 10939293740) (lf 10939293740)))) (node (node (node (lf 4765048839) (lf 10939531308) (lf 4765048839) (lf 4765048839)) (node (lf 16174817455) (lf 9297996768450533867548) (lf 16174817455) (lf 16174817455)) (node (lf 120410684874907) (lf 122604674187272) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 8117333085738890510356) (lf 8658067569) (lf 8658067569))) (node (node (lf 1187857) (lf 13087014998) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 113263388508200) (lf 4362543159) (lf 4362543159)) (node (lf 7852597349) (lf 1004403883113906214) (lf 7852597349) (lf 7852597349)) (node (lf 3440943) (lf 8117396144929766834212) (lf 3440943) (lf 3440943))) (node (node (lf 10537361557) (lf 9297996761853464100880) (lf 10537361557) (lf 10537361557)) (node (lf 1564847) (lf 138546787385388) (lf 1564847) (lf 1564847)) (node (lf 7584211047) (lf 1044957722250641476) (lf 7584211047) (lf 7584211047)) (node (lf 3514795) (lf 1044928579018129450) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 102261024309272) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 13691191382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13872528070710259417144) (lf 9002749773083725561864) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1080971122617221136))) (node (node (node (lf 9739988966106397196292) (lf 1135014320159031342) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837769598262853778) (lf 981870486714236956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1567320846287716380) (lf 882810540257738772) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3252619) (lf 990873288056471572) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 702640708586242064) (lf 14161207443) (lf 14161207443)) (node (lf 35737953443865) (lf 8053768232) (lf 35737953443865) (lf 35737953443865)) (node (lf 7986815079) (lf 1004411579963850794) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 9002893903664964468772) (lf 3408193) (lf 3408193))) (node (node (lf 778255) (lf 1080943082923016208) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 1080959576134516782) (lf 1630403) (lf 1630403)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244397) (lf 882803390747803698) (lf 3244397) (lf 3244397))) (node (node (lf 57727112241189) (lf 113256140750872) (lf 57727112241189) (lf 57727112241189)) (node (lf 7584096335) (lf 981897976518230094) (lf 7584096335) (lf 7584096335)) (node (lf 16846250171) (lf 6789203534629336137736) (lf 16846250171) (lf 16846250171)) (lf 13087211544))))))
set_option maxRecDepth 524288 in
private def p25918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x602359c6b903011a7635e81808d371adc0c046998d660602079c69d01e51a4634d80f28d0b1a6407940958d220252008c68500211a0e34180108cf319e4008431786a60c5a18cc3530631111e24f84468893127c22443c786f20f1a1e5c37907950f161bc83c488370dec20d44ab893612aa852c1c32149427e0d6909ea1370d6c84d507d86b241f2842c649210941fe1ad907ea0ab146c82a41d7837e075a81bc66f206d089629c8224a0a30e0482850538702414a82cc5a720b1410e1c09042a0270dd48095011838a4042826c381209940b61bb902ca083128c820500586b640127f7c48d1fdd42d60258ff684b70d7c12d43fd894a0ff2114c1c3045108b60e1822c8457070c1154465894611921f0c38107c10f6e1c083da87b30e041ec49d9838a27621fbc4a507ed0fd625283f487f712941fd42d586ba0b5216cc35d05b10b6e1ae82da864f0d6c193432186b60c8218fc35b063d07de0e081f683e707040f941f9838207e2117c1c3045d09fe0e2827e850707141414421870610820f8c1c103e10b4e1ae82d285af0d7416b4287838a0a1a140c1c505010a160e282848463070c11843ab86fe0eaa1eec38107b90f7e1c083de86e30d641b84b898ada2e22236c4a308d911a6251846888cf128c233446b894611aa7f4c3811fd1428e1bf90a2a0eb070c83a50b389ee0762817c1c5205d15560e08554a16313c42df50af825642b63ac86a58f321a92855c19d01c205dc0aa46b58d6a0602854c03b071d429e2788531099216fa3a1c75f0e854296128809f0459428e038851b0755035e06b80d3005d4286265802303e9427e24d866f095542762fa848d0c41420e0df8043210612f40ed46b18e121ac2845c1ad2115426e2fb8320a13315ac2b484d8a12f1d643cbc7990f2d42562888530a1270194848c0410111423e12b858704cd013627c804ca11b1b94385508b893619bc255903f06d14226022855886470d6c1915087803e0222842c6410c45420e03281f6a103146428a8658a0ff17dc19150218a6e06ec11b9020a06719c4819507d8ce60dc283dc7770d1b1d4c3465079838214440f9432586b60c9283bc35b0bee0c9283ac543014e08ba839c65d0b6a1852838c4e10a4d0e36270838ca0df2f945f9847117d541b632f8614844b06ec04982248e271d4c389506b8b12161c32c41d7808e075a834c7150d3f1bec34f506789ea162a026c04d03b5419626384c90c053fb628d8feca0c71934324864703de0b6c0c9825aa0c319cc31147878f4e1ea43c3505f8cc60d9a1c5c37509ce0e2a82ec4e50c1a155a82dc37f094a0eaa111c09304451b963d086e49e432cf42a78bee83b306fc02581d89daf3b5c10382011d493b5e79081fd1dad3f4e82d84ed09d23f4a82dcefd09ca3bfa82cc10508410af61aa82bc80ff00dc1c5807f0d171a2c386503786a240da82bc037071541561608feca0a702741ed5051828204f41ed4969880a0ffc4b446db8f6a1b6a827c7570d5b1ea435640c18be617c426c40bd817a005406041f5838207d2826c09d07b93fb60e08feca09714fc1ee83d9004e17e426c504989e214c2823c5f5091a188a822c13708ad0fe625280db07f1410e04e83dea08317e420e8468a07f1c143aec75f0eb940f627a903b808e076a81cc35505ce40de0d6836aa06b011407a802e8bff0d6c2ff90338ad21962818c4a306b6180432c502f8b4e04141415021897640842ab4b8385fe0bb45c1502d8a0e017c1d2502b81021b04345c7a30d1540a62fb8658a04f037c05d5025a02a1b0a3bfc20b03a919fe38785810cfe1dfc2a950238cf61c2a1c3c375070d40863bd87a10ec5407e29a8552a03b00fc07280ba871f0dd41c7501b816e057c0b18198a0330e2c2ab90178e1e40563c9877e8e3f1c7c3d0870aa02713ac01d838ea02316943008284a01f06840c084ab0d661ed43aa500d8236171c09785df0ddb1aa43af879c857f0d5408c85c9057e177c37687b50f29156604d80b68aab1444163806d03ed12be2ac84af0aa9402e29a8556a00b17fc1904ffd8136093c11640f78226009407a80e7016d03d607b80f503311b2680286c887f315d41fc4feb846e3afa313cebb046e3baa312c6250c7a189a003c1c51fd5000e00380031ff91b2e25283f88d0f1a1c365471d8ea61c727fcc24f04d11b467fc86d0a0131e8438f471789ee076a33dc67b0e2d001600280010a06079a803c717200b1e843b950038f421b42800c7190e411ce600280030a6e088a340c6810e713ffe00380010eeb14041d1467d8cfa1dd2373c6810dcd1c6633e87189ffb14d41e44ffb89ea076a7fcc7a10ef53fde0df81d69feb1e8436441db837e076a7f9c5df0b711a563c686949fe3048408f802e9fdf17d40a084689fdb01c40fb4b8989460f3c1fc417d82fa05dc2f583190c2e1bc43da87a486d30d441b449d981f20a0a16fc2df13b20bf417289d093b30b7c5c482e313d90b7e17b82df05ea27627f5c0f90b3a0a0a7f4c13d02820f7a7f2cfa505563b7a0eac1b703a93f867f18fe11fca3bd41458f7c9fc73f8c1508289053a3b4a7f3c6450c7a04fc1914fe5851e0a947644fe19fc23f8e7f1829505563b1a7f1cee505223dca7f0ced51ee20a647cb4fdf9f2616047ca4fdd85ea0bdc3ff4fdb80d201b40cc438986ea0e227ecc1ad06cd) (q (ReplayFast.packedGroup 6 0xa1c26481f29acb015c09480829a270d6c1ae8d6519ea344a8c1c5370d751c5e8be8716a30314e413d517f8942032c0c04905920a0bac484517d86ba0d7c83c517b8a020e7a8bcc459208531ae1af835918d5457637086b2a1670d6c1af8cd899eb16741404ce186ba0d641844cdd807a457266cc09b045109fe1ad835d050209fc2608c9f802e076a635c58b04cd1c5e8bc8cd90e2e327c1488ce08e2f45e466c835d06b231ac67a828f0e2d31ae8bc8cd906ba0d648598c6b051a1c5e1838cdc8087010c38b517986b60d74140827f226213042ce801718d6076c67a82af193d45de1a0878ca2eb0d4c2f58766a2e700f4873c38721ce07522d0c5a50b41185e2f58616a2e312ac84b85e0a2df015401b808322db1a2c1c4516b8b8e046c33381a702561a84354873d0f3a11242ef83990a3e0f028b4c14b0c0211a28b3c1350bd60c5a8b2c391088543ce1a7821521e5458e23b8158a2c3046c2e38446a2bf0ffc4e0515d89de0e3a8adc47117cd45665eb83ff17e540d604d81c32069455e0d0813708e642e685c84aaa24706848914f219e422faa5acd15716b211cc522515788e211dc51e515588e2268a8a9c1a7025d45462e385da81ff040c07f8198a29f27f423b8996a29b06941a0866305ea0d9a8a5c35b027e0662882c0d90ada44128a4c13f0649451e0a083d508d5443e2008bbe985319ac2a785e908e2185a601c22d0ae2443a4bcc9791852262c2008c0692f325e42028403180525e64c383ff12f145162ba80db07f542fe85f8b60a1bf0cac10a90dea28744c47f0511d86320da437986fea17f2d74202894c8e0744741c746d9a17e08fa36ac5630656085411f86d50db21b6c381824b02de430285ec1ad2179436e2f790daa27f44fc4b95141827e41fa89fcbed080a2fc289ec3d702961ec41925123826a17bc23983192246056289dc391091e435289cc03f016d44de02a81e8a26b17a430b513397da11dc539411f823e0b4a898c0f904fd44be210844282fb08540be512d87060e0423343d787ae05242355129879e44a2895d121025d412e8258154a25318f4320912788d644960c686ca8d631ac40ac51238d5e1be2890c6a50d35447e02280b6a23b149c88dc67d0e194466238909ea1cb43941b540638082018c017511780c6022288ace1b1e6207f4777511386864402888c70106d5443e2a186caa21b0ea41fb510b9c3e3cd40fe8ef2a21313dc81d47b1845a08a42a187b0a20f1cfc3ac510587520fea881c6710c4544061b481590d5e1c1287fc13b027a00ba83bc13f20ed43f609d810f02d143ee31f86470c45427684e842f02d143e62fb86228b43168432c50f78ace092a87ac135065a0562865c347219543ce09a85eb063143be33190eea1e30e441f450ef86d2185c876c7710dfd43ae10a8318a1d32e241e780d901aa119c20f802ea1cf1b1c38a50e5a08a04ba871cff105b14386300846c8b9b173408e84488e8f1d1c35547b1829611aa358c6b10f61437e09c85ef063143762dd861ca1b704e422b50d98a22434a86bc39121ab0f3c1f450d380ca07d2868c56f0b15433e28881f4a19b046c09750cb8cc60da2864c3cf07f140e63c286db0de240e4125417d8bd6185c0be87a50db6092a863c3cf218b052c300846a8b4f169c3d750c3833e43063368368a17f1b6438150bd8cde0da285dc04303b542e68278158a16f03445c4505f826a056282bc09d017d3fee0218ffaa0971ab435150458d521c1281cc177063140ce2b3824ca0371a0438850198956185c3b88756a01f1c143ae909e9ffb012c7fd4fd98ece1d523dec063007e0222031c06100c60662341c6830d6d1eee0c0876a8f7315b41fd47b7807e02dc3dac01d01111ece2b6858a8f53010c7fb47a78cc21e8e23b84aa8b4f1d742554105820a169c14240f7808a03da3d0c04520351e6624d900e8f270dd480c407f86ea01fa15fc2f1057d0e3601b838c8f2317cc819478d86a2417a3c5c37520ad088e29c82228eeb1274822475f86ee1dd23a9c66f20711d261c0904a879b070c7fe436b86a20daa125c357049508860dd822087930de41e6439f86ee0e7a1d2c377074907a60dc81e883cf06e40f341e5837207920f5c1b903d509361ab824c84f70de41e4424986ae09220dec1bd04f51c261a88fd886cf0d441b3436586a20d921b1c35106c510661bd841887430ddc1d043a386ee0e8a20ac37b0829105e1bd841688af127422b469d8e121a72383c7090e0d1b8e38486e28d9f1c2436741818ebe0602079c75f01e51abe3af86ae8df71d7c3a446978ebe1a5a354c75f0d51004637d80108d8f1bec363468f8df61a3a341c7530d051cbe3a9872e8e771d4c39d47838f1a1e2a370c78d0dc11b663c686d88d9b1e3436645098f321422348c7990d211bae3cc86ea8e7f1e6439f47718f521e9a379c7a90de51ba63d486e88daf1ea436b47678f6a1d9a34cc7b50d311a163da86848e8f1ed43a3473d8f6a1cf2378c7b50de11dbe3c187908ea31e0c3a8474f8f261d3a395c7930e551c8e3c987228e531e8c39446bb8f421aea33cc7a10cf11cce3d087328c771ee431d476d8f7a18ea3b5c7bb0c751da63db863a8ecf1ecc31d45098ede14223b2c7710a1112ee3b484ba8ec71d9c25d46bd8eca12ea35dc76309751ae63b684ba8d6f1dac25d41818d76) (ReplayFast.packedGroup 6 0x1144046869d034e068c204405d811e281c6af84a31b5a139c8f18d070a6e06ec32a86430b16002c2138d9500b610ec649803b086636841c48059088a1c443a8870b1416046c07683750b5630dc24c84a500ba1aec2ca8091073e11ec5fd819b02a2031c34e439f8932128c25284a70ece1e542eb8c2307fe2ffa048c4a3094a0fc41cf408f940e357c2518dad09ce478c683853703761954321858b0016109c6ca805b0876324c01d84331b420e2402c84450e1a1ca438887510e161ccc0768375186e1264252808f00ba1aec2ca8091094e33243b6839f8af62ff2048c499094611e460e86090af61db2047c445096614141cd841b089e1db42538583080d016638a870b1416016c08d800b086636842138d95094a35d48518cef0372023c226805d1b0a172c02c87450891023e2528d75214633bc0dc87110ea21c2c39990090e2a282c02d811b140e357c005843b192600ec2198da1084e36540768375186e126420d84b90b2a164c22487450e8601646c283c50796031c1f780910ed61a74253819b08f5016625290a319de06e4505805b0236281c6af800b0876324c01d84271b2a03b41ba8c370932478c68383b500b2316c09380550d3a023c008405d80b6002c2198da1084e36545038d5f06ea11342088d8523c6341c6d6853709ce1aea02dca071abe002c21d8c93007610cc6d084271b2a03b41ba85ab141630dc32a86430932128c2528db11b0a478c04e8d071b5a0f842c5838b098e12fc2678bf70e161c54228844f0cf61ccc20c84b30b26165c68f805b1aea428c82d8cef003e019c02c8c5b0252049c092869d0f3e16fc14285dd20ee0424542405b89320e941cf805d00b60fc48e78c151826160c2eb91f18f2e1da28e7c1a70d3a33226d8ca071abe002c21d8c93007610cc6d084271b2a03b422684170d021c441c44cc987e2129c3b64c2180be141c1d1400b8016357c503c4311b4210946ca8391094612948298d85089a128c2528bcf07da0eb46ba400ba39e36c4664800a8d33069c077c6670956425c2ef400b940e324c6d891f90b1e3084275838f0e221d4438587331fea19ec1c28375141630dc325864309320bf42da84351b4211342288d8523c6341c0058481033603bc30e8c1681df06ec08d85c7082604ac350873d0d321124046805b0cf1002e50581a70cce47c45058667034e30dc24c84a50832002c077812b0d421aa434c879d0bbe17142e483a51aea428c677824503d5281e6498db123f2163c275838f0e221dbc2dc8a0723e947e66d884a323f130866d884a3184247e66ca838320b2347c214829b192547de39f869a984336c4275838f0e161ccc2c7841b01da324c61091f5886a3682857c11b034e198485784aa9843282c6d884eb071e1c443b7858f0e161ccc20a841b01da30846d651f3860a4032610c46f09d60e1432586430946182c30e8c210b72069c17e866723e3403403a916aa3df019c82d51ed81da04328f5c0df04c947a604e83e0a3cf128c25283db07b200948f2c4cf0841478e25184a523c3029c2a183e0a3bf16741424a0b941610d464984331b62332615781d71991351e00e80b681930ffc4fc40c7818e032433c4a0b894612946d091d11336351c5028a0b1421351e6d091df0696351a8efd1df08e227128efc4a31385477625191c4a3b710ec32586430c39476623989f4a3af03e48eac2db0615474e0fe916ea3a3192c3218622941727f405984011231281e3078d469337266c8e88a0708ee282a8e8c47308ea284287bc0cb21ed2f862518bd908e22f828e7c03d0076332485a8c92a0d341a408651cd82ce02f28e5c3ff17992fde25184a5181a303c1ff8bf6a3931954321858aa1db43b430a51c781f610828e2c38320b1470e386867d0e2a1a3c385867b204918663308618a38318040a58324a2ab139c183499b933645544ce50298ce240a28dfd11b0a4946f602f81e6a37714448d451b9849e07d28dbc4cf045d46d6327858aa36717d423251b1898e07d28d7c54307bd46b629a85810aa546ae2808057074531ae2808c6aa3530b040fb51a78bee187a8d2c503226d468e1608282a31f406c1c751798d0e176a880c19f220132ae078859708351a1e383879e84e309c43438ce119552e9e5d38bab08e6297a668c3e522f132c633485db0f3e1c1c1b54ca78cd20daa02cc1b9011a01640084c65889a106a343cca7051232c213fc6870e2909c6138827f06b60d7489882810b3a334463282ad196135867fa81e684e309c427784e91ac109c6138918ea343005c01280ba9a6714dc2a94c39803a02ea183c38f202e154a138c27118fe1c5c18381fb18720a8c1834d13802e009405f430784e231fc1838c3906b60d7467082af19ea34ca61cc0df0e2e039461c8c4780aa464a183c71703fa03941ae8359060e311a63fc35b06ba44c2138c27106b60d748988d13055e31fa812c50100ae1494040840307454006812855298d7015c80047178cae191438b8c6aa33f14048cec5810a49466e040907b0a4940061f683a280070fb400190011ffd46662808524a32f400413d51958c161e4a118c4cf0461464e01b838f0d16020238ec71d0d6d464610680370e2a1c34347867d01060bc4838518f86be0d64132518d823645448c5c6ed0255462602b8082a30f133c2df518586b60d741af81f1003e))) (q (q (ReplayFast.packedGroup 6 0xdec62f44b58d7614cc5fe447b8cce455a02ec51f00ba10ec1cf800d22120e3420c4451998a054c6594419883232a41548d1088330a5c1498cb2871b192c0c8859d05820a0c140801f07190546028910908760e7c62082a918950176006805d02a20824106910900a231020a8c00d221232b41058c4900a300fc028405d811a138428f843b073e00ec1c7870d0cfa467a006c51f001a0e7c2c98ca1085233ac27181b7011a0ddc021805d19f2163c21c8ce508320e3c38586bb02a233ca02ec51f11aa0036679847b19d6023425a8ce50a3e1064270838f0e160174676843319f2163c2288ce90cf60ddc02185350d76003425bc3ed0ebd114604683770086478c66b8d8519e5017604684b519ca147c20c84e1071e1c2c399900908f633ac22884b700ba33a225bc4b50a3e339420c84e1071e1c3c80a8bfd19e614cc2c085510c22338a25ac47b19d610dc2188ced020e023425a88cb19d112d625184a507da11348b28bce88f7128c1c1905919b6109c14d8cf888a3128c07680eb19d6471466d4025804a005c05b4419807600f42c98ca086f7192c0c88065058246a40f884c906f60a021c6c1f106f7093c1924125872202ea086c0331ac90236092839d0a3e02340868593055a34aa092c08d221204362528a0a811b147c086839f011a10a4627408d811a04941ce41518a6614d45fe8ce8811b0dec086851f073e02342208150811b0234621820b09c6010c252838d0e1a19f420c90a3233a35e220cc08d1886082c2718043233a33ca0a8c4a508f504361548d2a811b0ed469d83b5011a12f481d8cb90552147c1cf876319cd02368f7803f19ce01460328c708087147c27e85030a02014462191ef0086164c1cf8a85021a023414c8c36821b147c27e85030a02014462191ef00860e7c0868cdf210e30da086d1ef20e1010e281850100a2310c27e8ce702a22a1485d804309820e74153829b19be04340464151852e0a8c046900f19bd043667382c10506007c8d440518a02140c28f8051073a04342c98a85024b0aac695410d8a02140c028839d212613f4157829b150a023408680131fed043682d91a919cd02362528d6e80a314042818c350a0a00dc61984ff095a12cc25a84b70932129421d85950866109c1c78151189e1c2c07687330832106c22684510af6478c0868127024a11243a2869d00a219e40468c92821b140c2808427189e10cc0a884b3087616540768c350a0a00dc256838f0e161ccc20d845108321c54347869f186613fc24c810d08e6446c2908a0ea237021c041819d00a601448fb8448a1271404281851f19be421c1ce88d50a02140c66f9087073a0a8c8848a84a10f147c15282a7210d30d628f8c35075a14042819093086e0e72849c501055a34ea61ac439073d30ce2528c35214630ca843c593150941c6673900f80ca46a26d6c70f202a15426b7cd172146336a627c4a519d6428c6b74c43894a313c8518c429a5734ec25290a319c5337e2528d2b2146337a683cff50d11325e0ff820b18852a162528a849917026c1164c7181ca022246ac43b073d1d8e0729092873f325c005859318d2138c25184a511aa0e7c64e87631916478c82988cb18e20f946418235192200f48ca47638b2631a40db839f0016138c46a8595193a36b41bc8763202a16042a88db10c16320c2188c90873f23541cf4bfd894612948f448d58a6a14dc64591e318e10e7e1cf8427191d0e7e2c98c690016195432184a3094a0e7c641843d1922232c645844d0b1616045fe83ed075a321a465c4a3094a0f8c829439f89c600f41cf8c8b23c631c411a867f8cfe0e3a1cfc1b709c616541bd803d071e1c2c35d859718ea1c3c80a870d0cfa16048d68525046a31c410481ff041631e4637839f1875164e8848da1192e368446585931905232e2188d068b27368425284a3193a164c8298c8b0a6a0de46d6800b09be165432586431b6231f430f860d1195164e6d08dad0016137c2ca8d070caa190c1f283e71916320c64b858b06f214d42c08db1094a06e446a8c6f07da164a6d8c6b70e260e1a6d6c4a30b1e164464791c518e9368621a8d069b2b19ec8164d85837613748c14d759b6a36a43088d4e9a0f42d46834d6b85ea357e095904506cd347e6c4844d1b31341e6488c9722123274305864b0c8618746488c970016195432181890322128c0b4858b0b0230966128a9699ff10045a64cc9887232da655d11b20e1324e67f90a319ad16e630585b898b710ec6b44c3788760e72612cc2508e630aa611c0f90225304e1f68c2097ff140c02a820503cd1dfe271877e97f7138c0ea4bf789c20e3a542c5030a02282e65090a31971281e5508609835a19bc807836a8b97103c2214595894a140c2808c6f0b27428c643457b894a140c2808ce9214635aa282c4a50a06140423dcce521463542222c39907810e7e03282c1049e07c21cec4a519f2428c6be439b8946471a0a8c4a50a061404063cced214635ca048c44d1955023e2ce805b81f20a1202cc017210d002e5038d5f001610ec649803b086636841c4870b0e6640242138d9501da016402d8d8500bb11341f6841b09720f1202dca071abe002c21d8c93007610cc6d0838900b21c34394870b0e661c54505805b0236109c6ca80ed06ea30dc24c91e31a0e06ec047805d09660e741cd841b0022) (ReplayFast.packedGroup 6 0x37ec0ff8de0a51f4a3c70e8dd103fe3792947d28f1de20814751528f83fa082c799471f8e3e09ea941c32d25054a362b8904324c54a2e945820504163a72945cec103fa3c5a4eac2eb13a93d9677e8f6504663ec2345c78b006e1a2a32bc1c50cad4a2602b80551e754a1e01c8dc0a50b139c7e952739bee08d46e74a63a4e6298a941c13522014a061788b84a48b0bc4922527f8dee497e37090f694c7497c531526f8cd249bc1b5527d8b8e480261ac019004e02fa5c8c21521ed275e61a8b910606275a93dd08b24f3207c23988e4a4ef13bc8b94249842a0922593cb270b091e0e3c18584a4eb0f3c1fb507f815602c47f84147a136051c83f5273a4be06940cf899c972330d45c84485890a1872938c5b5229a49be34385dc83d3017c0f446ed82361bb48a847a38cba1e8a936c2fd2471483e334920e8ddf1b8437751778b6a19740d482f722ee49ae34391509ee339a47b882971da945c62d5846f22e1195e32b802e92ab0424734490592aa241418182f112a525564b2891705d225520aac19b0212055286ec6490c824372907c65d1789169e23b85a68caf195c32a80fd241d49a62398bb49fb30d4c7ec45138a260eaa529c10914a5499e30f84330c4549962ce8282a4c703441fb52018cd24802066c0cd00e5498617e9236a4bf06b40d081a713293f76066812100e51fbe7ee88b705fa1fba531c9e90336298a434c11b10d12ee65dc8bb707fe2ec292ec5bd18c9496e2739192a4b3026404b81989adf35bc4995257809202da92ac53d0459494e0518198a4a3057c05f522b8026007405f4115822a0b6a7ecc49b1fb21fe28b1c5b50cce48aa3ccc473026e1e62827c477209e458a927c7430e09462e2e3811b2316177a926c0470ab1492e1dd83e89abf121c6af524988de110a923c4c9099e15da0abc109067e066c1b387010e0a1a943578156a48b04642e4922285ab0b5c16a812103e9051e0a3822ca47319840848477247145e6181914d0b6a45e2921c0cb0d3548de32e81a1246d42b685684aaa48310741e78464a47f0114089523d8382071416a523b8a7a322a91bc34d246d48e60cd84ab0eb21d5c35286ad02af055c095523788ee16d4915d22b095548d632486410c3d48ce2858530a05700d4815877e99cf15cc673523185ea21a2917c34d1469357e20e8d3090d30694084833f1abd21863f387e909b118ae433886909b1178642f886109b117762f0862b0bb948b606e8198a4571d643ab87970ee2176c3179072a453027c11646b58de61ad2222c0750889169e2d38616a43b1e5c3b885b52439489e17b82fd137948961a38a3ea447462c2ed46198336197423b85a70c31251620283ff128948860d381a31271413e82784aaa43f199c588521d8c2618bc2ed503f88ee0d1c81f521b83160b6a90cc1a120bf0cdc82f52178212412a90ac5c70891412e0cd904b025504c60848130a0f7015c83d9198a42703d4091521186360662890d1210255483e08081988ddb1bb40974fa58c2218347d251bd8cce1ac609786ed0bb505b628391bc82bb0ffc555415b826e1ac489a413182b605ac0ae412d826205b4096415782ea055a49ac93b126a48361ff8938a41719ac8ab5209860a27aa903c4890c3948160a58326a40701c40fa468b8d16021a5ffc54f15d51b262818bff0d921492900c3670d0e177a8ffc40f22c947f62da9150a3f719742da85da9a8f004c6a351f98066374a54ec2f1060a2a720aac12b02ea05528fbca9d155e0bc44d251f581ea044a8f7c48f092602f281fd09f207e1c2283dd07b01013f662f78fd8a3d303fc2104b4988022d228e7c68b0f15471e1f2904ca38747c42ef4b278f2e1e22194d1c306820ca459351c396420cd459a51bf813602ea8dcc2c301fa0a0a683c03700aa2ffc6838080a35b00fc05d51a59fea2ffa8cfd1bf071d467656e834f144146565588a19068e2a828c1c01d045945fe26084bd058246a400f82868f27139c3c945b989ca16e28b3c4dd2339458e0d09162a27b180489e47f983421fe2621c4731885451e0729138a1531384854502986b640a288dc4dd233d444e26e91aca1eb0d5c8bf42bf8cce0afa865c34321851dfe01a877ea12708148d250878676459a245c48b228d41c60cf90ca844706ec11147098cde1c226d0c1071b41416e06887b89fdf128c7f74cef801a33ba82cc03d071d403e8079059113a0cb44125059865e0d1c406500f911622e419d880e9b0b13843c54d7980920f8c82b4d6f95be10045724d658a16143432c4d3b8a2246e215ec5c9057934c60a084688b53193c32485a9213134ae29d83e080d701ac0cc4d0d835e03340cc4cf38b420a12675c1a502551fe623984aa8fef1fdc3fc84d899d31134048847f0e6f1d3c39b4ce78ae21362672c6490d95336e0d0866f2225335e052845d07bd324e04d822e98cb1904324861c98bf06c41b84c43826e310a627c1a102ad310e0d08158986f067c87a4c3585d60ba45074c338cce4542542cd8d23c63432505c2af0b2b0a6c654457b894611cc5ec452188e227f2282c0ed18c90e362ce85be80bb147c46a805d221210dc65b800d054634a414b838d1a2913f651283ff14550dee8a881518e7a1e5202ec51f11aa442402e800d0a3e0dec667820b02a10dee04684e100760e3c0068ccf05460a5c8e18d311a42)) (q (ReplayFast.packedGroup 6 0x18e431b817902f605fc11a8549012a1aec33c80f30ec905ce0db90091a1600dc6c3837502f205cc0bd817f00fa45cc11a82a50532025433c86850d4204aa348c5af0d75142606f817302f61a9428482a5025514263cb849f0cf612841d081b709b600dc6c3868f06ea18e431b817902f60a9404181fd0a120f1c2a486bb0b221a44008808b0a8e18b66428c7718e64154636454782ce447a1e3c1b709b60dd41e386bb0a8e18dc3168ff2878f12e41e345b1836e1c2c1ba8537046a1aec1e3c5b10f25079e25f8639094212740bf862d1ace3ffc6bd8585078e0f143c28009012612c436d8d0904960f3467881fd03cd350626d878b18ba30fc01e838a88f31c443a8847918c2330e66182ab1a8111e624e849b1b4611e43078d4898cf136c62c8c671b3e1e2c388875118c236aa633c4db006e361c2118d928f1f11646c1878b0e1640246858daa882f010426d84170f1e0e1c38587110e661d4420a8c611b26108c6cf478f882e136c250849f18ce013c03383870e161c4433d87330ea20e8420a8c611ada35c4215878e98cf136c633870b070d319e399841501ca42443c7c4172012342c27a84bf0f1e32ec65f8c6720261c443a88c6119a2330a63dc24304d11e3e15582af18f5105e03a863902e605fc3168d67082e3ffc2c2878f0d2e03826b3cd671b55361e1c7901b082935ee6d18d8719a2365a6b3c4f5199935362cd83869903059c64082ad1a6d10562c7849d093e105239bc49d093e163c63087370829318624e849b18c133de04d802e99a710a41578c8081f7127424f858f01f60e2a630c60b08f103ee80d84148097025c04e86ca808301046b380fb18c233dc6d7804b0e4e40246d98d0b1b160f8c6a6820b009a334a6a6c49f15c1342e250849d0a6a0f12025ccf7009636ba398c0810d1e1cc267bc0410772359a07dc0411ace03ec1de8dae81f703ec393867b0082359c64d83b11af5326e250849f22f503ee02583bf1b5d012e24d84a11b4d01060208c9b00764b74250849f09361c2c386867b0e52101c6a68daf07660efc0254041808247ca025cc611af6015c1d040418942127c0258cd309de010463080fb1af6015c1d0867b0e161e2a20bc4a109364b5a07dc04b19a601046308d0b19ee01c41bf81c10942127466e870b20121ccc02280fb005e022c04e83c71b1503ee24e849f01d203ec20b8d9a808301040258cd30942126c66e870b0e1a19ec394840901be0224250849f009e019c1d08d7aa5af33742cd84089fff128424d92d680974b6c630903d1b5e012c250849b01ca36cc2c084070e4e1ca433d870d07163ffc6bd806701114b761c58db2a5b7128424d903d1b5e361438687291b4f101c6a6c5811b65342e0fe84ef25b2037c8b984ef006e127424d838f0e221d446a6834904660d2c685847d2112059c6d352d989de07f462351f38872359a1e5c5350795464628180550e1646447fa9136a35f068c03e91f29fb7029c8d745a38032009c05d41f99fb607e22cfc5a30b3e196296bccdd080e166e395870e8b33166c2cc8658a4d706a4334926b06d54b560ce834f02b149062fc9240a5a717dc19352d183524b3e1a28368a59b06a41958368a067032c81950078e021cfc90a84012332401c3af504585fe4112965c5c70bbd411603e9153208a40da90ac11b24294b1e13590f581b615d496383f888ab0c0c81b42418ace0d5c24e87010e0a1bf439f90f50ece1154223408783920902042c087000202123a7c74f08fd4b260e0825aa58f41d412d52c583520da2961c1a924dd4b061c0837d07d11a1e3438364a23b08dc77850ed833a0d3c0ad50c18682198c876914c8de7124c31241778c9218f42c5416f8a5a14bc060416b86560854336856302d6092c0b78177223905ae36e86db0de61bf418c816b2181017602e800a979319ac3308bc8983b30746158475151d4afe587847514554a76277929ca41f199c9074d5f8bf2357a901c51b2405122e2fe848aa1d344b487452b98aea15b413352a1a5424afc95c8bbaa57f0c0418289e4a57b199c25552bb8aa2405e80b8386a5730bfc4fd505787ca415a95bcb37167a0ffc59f450b8a1615da95ac4790e9f1d3c38752b3814a117c0a652b194462b1419b8aa29d1738f472781ff1d153cfe9558ae69d570c045074ded9bda3aac10581fd1e7d145628a81f2a55f3c7c70281fd1da93d4677082351ea537ee29a85371ea137866fd82031bc13d064d58ad105d22af2716cf411c5a080c6f84f41841a08047a04d079c223c9c7cd8d071f4d4ab69578ee3255a3772957d2af255a07ec6f852af9c2207f4793415d82ba2ab2956c20704023aba0aec15d15494aae57283ff15bd4a7e94f8f411e1a07f4716529fa53e37740ff8df0a53f082c94f52a9945a0d0c5565181812646026f6cded1bb207fc71552a787fe28e2952c1b320f93ca610381fd1e514a8e1008eb08d07017c3414eab9e0e081475552a193562ba41818ad0a53f3abc1028f0ca533015402b8ea69d5b187c21e86229bdf3ab46f78ddb1b92080c6e74defa53208240fd8deea5334a647074eada53e083410082071d594a7e94f8ea1040a3b8294fc20b03fa3c9294ec4e709c23c327e8c4e309d213bc7e8529b8a2a07d294cc1ff1bc5341e1028d06a52f00f43c952959e4e08d478952939df63a941028dd2a523) (ReplayFast.packedGroup 6 0x119a392c1af02d11c8612791b107991c7e4fb80c9819227c238cc663026e11d488046dd8dae1b7237ac04d07811a1610082050bbd1a0e2fb90608d03015427091928c7307cc0f884c72305027e114809f24a518de18090368c67228c450802e8c5b1fcc3f8802e8bf3484c0cc432f8bf22d0c1978b228bf30d141958b9a8b630c04904454794260bfc5e344f9898e12fc298442387da108a25bc4cd098a14c223cc1c3259111662818524883b06940d48912882b1c043cb873f0d4a0c0c2028667242a046c9658c33208a454c26f8057200d0ef629b8556818f0ef466280c70f52315a063c3bd198a11e42c98033018e1054005841d1ab60dd42708d850e161c54386867b0d1e19f422c9025096e023404581b90cf1116620e8d5b077a331423c85930066031c00582052076023425f845917fa360225bc479001610746ad84e1077a331402380c71b4206240c8919301be05a405b4479877a40f4662441d877a0134662441783721a0a1dec3bd08f20e446ad43bd877a107425292b6877b0ef42748da4877b15e423c8d5b1196360420e8417077a315c01a81d50d86405480f8da4877b11e46ad8579082e12dc1de800a896f11e46ad88cb1b02107402185250ee61de433d86c703aa1dfc0008c57076212dc6b94417882e11e46ad85791196360420e8da50a6a154c3c0872f09f20ef462b44f988f2356c4658d81083a12940fe8ced214635cc1f6840b00fa270223cc41d09de11e462b84f90af21e2c8b9870f03fa40546768da51a66154c68185098a660f3227cc47918ae13bc20e9173082e07f46768511209236a41558d4288f313bc01e841d077e105c873446d88062d1a232c40515e1031e252805500ae031a22cc3ed17ee408c3af44238e3e337220ecd430472369220ac0ed01d6105220bc00b041607fc62b805d001a36a415787631921105668e91dd1b2105ee33182f70f1a1c0490e86fe82930f8c02480b881f7184c318858481e7068485c4095829205ea020c0fb082a126c24f849d181a010407983cf084e025220ac433008109360a58601064505ee0a2802e82f3062c0c98ce508d905ce1d3857307f5025623284670c92449203bc14b21c10106250849f09362fe40b98041093e126c60b913b17b50106126809500ee0104250849d093e126c46f8c0d17f2237460a85b302f61924673841d02f211b40c683f682f7127c24d84a117f21274606824d07ea0eb40bd809500820ecc1da81791aba1e3c62c43c98bf217f426c43178ada1b2a126c49b093e2f6c24f849b094205cc1e78bf883cf03441fd4179875a0ed41d98c591aba364c01b84eb1b0d025618b824d008202540f384151aa605e43938733079211e220ac5810a110f2e1279202862f10c4126c317012a160402084a1093609342128d8f082a1cd43948406849b02542c080410942126c12643178082025418b81e789be079a1e4c49d093e0f9422c8bd8878f011c05b417f8e561c6a04ac09502fe1cd438c8c9b075a35da0bfc3c7008102566b1804109be01dc04a8d87007a40ec6664095812a11bc0bf40959b2e108c6d1407780ee010404a83cb09b613e41e48431082e330a284c4a10936342c203847d8e521c8220bc5810942127424d860b080e1c9c39687290e5e40243a8877d0eee342c23e8551029e12c48b38d79041632ea1e5c095008201dc1e483bb0b020f2c64d83ad18990f2e250849b0e361cac20343c989f2333421c82af19290f1e20a84251b2d025603b84f909e6331c6d584db0082128424e849b009202541f383e31b3e360c3058d0b0e4a1c8480487510e521dec23e84092016053c06f82350ab2341204ac077009213cc6d58041093a126c1e3814f012a367c30583c908fa022c04e874b1b0640241e54095893602546a2860d17dd0f26250849d0936182c23e874d0e52409c20443c780ee01242798dab0942127424d80bf011602746c1853507921c843948417081101de1e380770082128424d8d630a121c9c3bd8409080e16046ae84f5196a151c1f28d530a6a34dc11c905c8a8f037c64080bc8a1312fc80487331a16354c6688479882a355220bc0df01790f1e02080771ab20f1c6ae8d630e6e355427a8cd319690f1e03b83178082356418b8d628743027405d43178942126c2c0824d880e1cb43a88c6080ef01dc0bf41e79a9a05e20bfc17302f703cc1f483cf01f505e6250849b0b02101a0b9c49d093e126c60640fb8942127c24d8bf881e7127c24d8bda80ef010426d8077082a1a04388838680ef010403b84a1093603cc809870d0e52101c2c084231b2d03ce26d84a109360e1c3868729080e16046cb84291929025624e849b091a2f8a03bc041097e105c63384f51a821c2c23c900900ee317461f8d0b007a03ec6288cd118a501de237870d0e521c2c8048ff5097e136c250849b006e361c0f38d0b0812101c03b8cbf19a232ea03bc0df0e16402468584db006e361c25f809500ee45cc11a82af01e632246688c8c812b0abc24f870b0cf612841d080df2012342c26d80370e221dbc38a868f0a1205cc152808303fa025425985910b6218b4079c547013a026c680409585321b7c0bf8639049a1bd424f867b09420e8415581b72012342c26d8d8720060dd4319817902f60c5c34283c701e6004404a853704410f1e31c86370f3a1d941e34685836e)))) (q (q (q (ReplayFast.packedGroup 6 0xb400d81130216045c048819b103902462e382fd0236006c0168113022e0d841fe802909a208b426181db0c0a13541be84cb070604ac35086a30d521cf435686e90f3a458490a8131088631442d5918d0bba19940ab85e106fa0e040bd81d303a2024472d8e5d071e113495a417b87020acc15a8e3f069233a2048c1d30392074411982b106fa0e048cc87730eee1ccc3898091071e3a1a0abc5010986006c0ed837306fa0e047448e911c86397c27081b7007a14e41c7870b0e1a1aec33e84110a4a072442e413189aa130c26884cb08de178440e83490261045e1be83830cce069c911812b0b561a94221875908de4af2085c011021218141be83811026228c1f44011822e21b408b88fd10020bf445a84d5098616fc1be838300220dfc33481a5067a0d9c6b58705020e1d74221846f213e23d2008c011005213441b083fd045a045c261801b03b623f440082fd09aa16fc1c0838310860c2c0e4810b1d8a3af475d8eb506620ab444f8e3500ee10d4474844d1d7d042e01484d106c20ff4116887f06b2130c00d81db100200b410a889f0216044c0d8813f22920c7c32582c302f5042e1c1838106c20ff443f8215113e01dc47488e1093e210c0e490a1116a042c0ab8109104e06c409f81e1119a08dc78841e186c20ff41ac82ad05363b241618cb302f71f7c0cc415786ae0e041c18e3f1c66390422982452241042e0d388f4802300a4268836107fa08b408b887f0986006c0ed88fd10020bf43e084d50b7e0dcc1c083832142210c0e48ee51db63acc76e8ea10b6e16bc10a8219042e07840f1889f0d7201dc47488e1089a104c76f8011086a042c71c41178ffa0dfc3f486630fde212c261801b03b613542df81170ffe4534382875d02ae208c3ed88f12232239a0abc02d06fa006c1c1814f02ae044c9244175823633aa08bc663022e05d434391fa82eb135426184d10996171c3fb41178b6a198c1b9837d070645340d291790e021bf40bd862f0b8617142e486a50dd61bc42a59285218211bc221810719d60ad41588175022e06dc11a84bb06321b9c0de47e98cc6135426184d109961fa4315885922f11ff626a84c309a2132c41b87fd0fd218ac40392610bc11ff641b80290036130c0ed884b016e00b408984d50b7e098c5e3854f0ff920de01484d106c20ff411684c30036076c26a85bf005a06c441b83710c7a45241428fe0906f0b7442984c30036076c42584d50b7e23342da88c90fb6239c3ff837d07061244221810711e211c477790af039220da466c02909a20d841fe822d1ec63bd411a8fca90a71f6c42584d5098616fc26884cb07020e0c315885d0b6a3efc7de844d1f8a124442947df80461f7a425c34106fe0d6401484d107fa08b426a802d00460d341a58335100e212c0d8813f22920c7c31e864b0506317c161914b0fbf038c3ef88de917719d462f48b78cc2068482748b58236238242cc5c710b122c609f8bf89153069c91148a7868e1c62451c8a30922124c46648a39026123c413488d83221962439c03d09de463c0484865827e0c7a3efc7df04d1213e01a84e920020752410c1a50cd24392408c1a524dd1f4e27781d48f9f473c04141e98a0e07a2319c6470c3d0dfe1bf88bb0046006c0168029189a18ca1bfc8a306fe22d4458882110221f7c453840101661f3a0bec33902f90dfe458884f06fe0e041ff87d2909f10143e748219162208445b865d11520ff4439835707020e0c24d81a108ee12ac3aa875d0ed645d4446482187fa21cc1bf83810ab6159c1fa88a68fbf0dfc1c08c148fa7498c45343fd98ba1f4c12e88bb0fbe208445a83fd114e0dfc1c0884f0a9e3edc1f68fba8fbf1f4c3ef8c5d04ba22ec408834f109d208613087d28ffb23ec43288ed11ee1ff44108c6d869e49b262ec7df0052006c05f8c4d86fa0e04606c48f07d11f7e3e9825d0166228a3edc48718191cb639686d08fa731343ed87d307fa1f7c62e80290036124405d48ad859207da40bc5b51de91f7e40b825f080620823edc14f11591f4e3e987da8c2f153c30b47d387fa1f4c12f83ff0fbd3176014801b18b9319e21d862498c34a7c6f68611251d317696080ba98b30bf48b54c57836241f2629c6650a4646ba628c381070646ca454c5c711513136451838106fa0fa424888ad8052006c05b43fd8aea0ff2446c88d0bd201dc45643fd86fe0e0406d83fc987f062c0c28168982f305c7e18f5d046a3bba60bcc171fd63c2260bc23304723db260ac56d07e930360a0912c97f306c40b44a1394262b925fbc305060227ba5ecca99060a268a5e3ce831de60abc7e54b4996920aac3684b499692392414a8e3696930a4c1568ed28b37166c2054a13944640fc5754a01814a0f824a5c11905e2454a46fd259245923768e08b02859b0b3490848cb95562a8450c903f156122864a58b4916b51fce25f91868f1f2bcc2008b0a8f0f3f4494e8efd09ba3bea3bec673234d0c8e11682290a820c8a033c1c300ce0dfc01f8cf6895f405c25747659c8a0a4c767476389c2140c8cf474d88022802289c56d0a250c5e06883168e971e1c2c247379956361239ac36d04dd1cbe29f845b07bd029e053854304591cb614c82ab055e398a368c6d1052e0aa47be46d19d0a0a447334225846e155c368822482b711d40ad441f8b420a1a0a2c145083e) (ReplayFast.packedGroup 6 0x3d7a061c4d504c61a9c42080c3033d1a9e26a862d0a9e1a8e06186a1810e06fc0e081c31e6a3bcc7b080e5042a387c0fe882e8c5b13541318087107a23e4431862d03be221c34b88990672067e072819e8d2f07140e081c306420c7c323921a8c5b07140df81c1038618b444c8865103e0d3c34acf151d4608d479a462d810e07040e1821506723c52315c3390a9708547b042bf83be148c15f44d78e9644d226ac4d5004200642a5862d105221ac3e385c30cc206ac044869509ae131426984cd10ae18ac08d8661060a171c8de91530c1e42b234ac1bf038237946e881ff10ce46bc42b462d8a96008400c862d01121a1e0df81c31bf2374411a8e1e8c5b1a5406145e1810e16bc1a781df1015152e0e281c30bc21f1c3f1862d069e0ce42a5462d8f8e1f1404381c5004e070c00c85c5042a1a1c3e545e18bc220a442085af0fca18b426a4695838a009c0e180190d0f219405b462d9082021c26b81c5098a070c41f85bf18da16d44018f6310ca085441745e1838a070c03e85c30bc20d2c06186178692179e43288248bc3021c0e280270386006405b88650b8a08543f645c5837e07040e18f1503fa3ad22e1c4d7098a134c26688608b6f021c0e18339042a37e22d7c1c5038620a41a78339105e2194401454b8f9621943e144d591e6135442f81c503860d3c19c889710ca206a26ac4d510bd067e26284cd0a62067a26ac83b004e006405b8087038a06fc0e18865112e0d9e10a81a983923ad20cfc1bf03824a3a0a3c14710920d24406414786620ccc40240c381860cd41a58848818721ac198889c810f051c04380c30352067c20087c483530bac130883507fe20f20cfc2eb1069030e41d8087828e021c13080c30fb2152c0e0826104be1f343f08301206e1c043cb856f037e067c28f8def0b160d9c186419f8cde4b2c3ea40c38382070c0a380870ade096c0c9818d04be0bac0e2819f10be22bc06184d511e64b4c44b88ef0cd24b32061c14705d6021c0e0856f0386097c12d80c30326067c45781a90e0a1a5c3fd80e180fa03822a5c2610042006404444d58cc64b420cfc401033d0cb6338858a833f22940e281c1033e0b4c46782dd206e236420a87f4833f229444187f50ea61c04352807d12962362043c087028e0bac46188bd07fe231a043c087065a051c17584d5033e1f6226ac14705d6101420188d2865b051c04382eb0fba235c20088ea833f0ffc3e84087828e097404381d1033e0cb447580b309a322cc33788f91132207c23b9282865b051c175832d09a221541ff885e89a3051c175854f11b60ffc479432d84ba1344059832c89a306fc0e08ef31e6a07f40728e1e833f021c2448147019e421423c4087828e067c12e80b3028e0cb42d7814705d613442a584d510be206c86186ff0dae021a2d7c14705d6229445983ff115d067e0a3825d033d152e93c88ea89a31344475881f11ca04dc66d886289a3051c175866d09a2135685e870507fe1abc40a8c4311a1134647184d51035067e0a380cf08f202cc196854b033e49ec475419f828e0bac268819f102a0ffc40d419f8cda009c269814705d60f840cf90c30e0a1abc2d788d107fe238a2d7d157026e23cc0ac846f07d210dc632454b9166203c455920b115d135609b910089a3153c261c8050e32216a196c4c3065a2134407833711150cb62688805065a2122268c32b06862032265c84d11720ce444544c3838a070c18f8321031a192423c4367838a07040e1863f0c820b6c0c9825a85d7036c2ba8478828f0d9c1328147016621d20a3c36704ce0bac42281bf0032009c05b880909a221f443c81c509a6051c43784cb01ca37441b38871033e0704751882b251e08042c483630e0a1abc90c8c4308de130a268c2eb06ce21c4331871910ee0744437928308ee21e2265c36704ca0704175884509a208d479a80e50996387a268c36704ca0bac0e181c11e2a03946fc84cb83fa20aa175c84506ce21c4195834510de0bac43e44c38c4617d443b4453821201f409643fd9f8a3bbc14c8f7686cf211441581c906ce0ff422944bb85fa485a1b3c36710de0cc4422445390561f2401081bf00321fac209c08900fa37421fec82b037e070413184b701ca4a3a1c1c6a30d4e1ab434a90aa870312dc2918ef086ff009c00c80b686fb197c30b4367838a070c432880909ae131484d831f10fa060c0c68191069a0d9c1be85bf038a06fc3688ef486fb0d6400c91f486e73cdc77a81fd1c410d9e2da887a83a3052c0e842eb838a070c84d42b5879e449a159c2150ac640e42c242b197da2f541ff8bf0843315046454151a596054490a41e1896236b20edc50309c607fc29341d3807641a41c741d1838a070c300832682f74a547504157a4e63842098c1b306e1042e1a78c2881231984255402d806e1f3a014c5e70bca1af200dc5c905d6176a008c01b00223134464401b8036004462688be8047046c410401b80223134048802d004600a400d862c8123046c17e85c7002202441bf8669034a21a40859111022f0bf4352879702560ab42ed410b834a19a417e837d07060d9c6b587010e0a041c3cb875d0bb616ac221846f0926427c40e40918022135401680910362124c08b8169187e04fc1428c5706c20ff487d810a822f0044048849318cd042e85091d48123046c17e85c70022)) (q (ReplayFast.packedGroup 6 0x218c41e8215033d00660e281c30186426c42482450f9603840108019105e02243f6807d0d0d091601380b3038a070c061909b111d038607080270166091406181c50386426c198888e848f02cc013424590a2009c05980e082d703443654117818619c4013904710b503862d780e1022e0cc43e3411781c2045c1988828822f009c06182bb0ce2411c62b80e1010e031416e83570662216c24e813910ae05ac3f340e1838a070c061909b113607140e180c321361fb40e281c30186426c0708667112d03860e281c30186426c3e581c50386030c84d88930b8e046c0d18087018a07140e180c32136045c34980e1105d05ae08d81a300fa44aa0a3c1c5037e070c7a3816b1d6900ae24790fa804f051c013885f100a06840e281c30186426c4248135005606fc1be811510c620a41c08866822b07140e180c3213621240df8ec9062a021c0e08ea3048a091c010801906fe211c08a884d04c61f1c41484130fcd045624d808706ae07140e0866f217a1c1437e8181022a1d9a1bfc4c3010d0df6013885f100a06840e281c30186426c424802b03820dfc1be8f1b062a115c2448f31091e30d2244c0c308de11cc0e8885a88af2014043884d217a1c1437e86fb0db640cc42a80d1098a0c5c1e1845710b62e24428445788e61dd21bec85706fa218c33588290fce219c0fd81fd03fe40321bec263109a20a40fd81ff24fa219a190c85710521f9c43381fb03fa07fc333900c857731ec0434027805607140e180c32136021c0138019042a225c0a382bb046a02dc0e281c30186426c35042bb828e07140e180c32136021c10a880d004e006405b8c35064242f4445826305750c860e281c30186426c38286af188622542fa84890c4619c4894889907fe224215dc1c50386030c84d8899037e20bc1c0889a828f07140e180c32136051a0e8c5f520c100ae0e281c30186426c0a381c3037e3ad40e28f4700560064089816b852e3962061c0870486030c132832102d607442f382bb0186021c26584d1042a0df422b44d1901a11dc44b44cb901e11dc457437d8bce0c840b5861709a20744265837d057513461908c3488af0c840e884cb0bce0aec06181c31ec2153c26888ea86fb021c33184d50dfa1b6c37890f7216e224487988148643021c19080c30486115a190c37d0642168a1bec1d1111e07440b5846f01661f2c44b84d70802435c448416b83a2030c043824302d60df44478457816609921bec16b010e030c121826506430aec2658087042a179c07280b30b6e1714419416b83a2132c2f382bb010e009c00c816b101a085405b80e50b6e1714401416b83a2132c2f382bb0186021c0e1816b1116085409a90f31eba1be437b86f10d5e1b843d292d506fa1f3445983210c2905ae0b584cb0bce0aec04381bf20e21bf436d86f121e6115c2f08235186a120c77745e1804e006405b82bb03a21a8a190c0190641115e0e884cb010e070c7ae90f711223d840e885e70576009c00c854f113202dc190d057062d05ae06182bb0bce132c0e88321010e203c40c880d0bd2085486f813902d61be437b86f1103e1bec37086fd08ae43dc2f083c3062e2052190c1d10bce030c19088ab112a198c941432183a2132c2f382bb0186021c2f481370642222c10a90f30df21bdc37886af0df61b843d292d508ae0df43e683c311660c5c30ad0f711490c8609b84cb0bce198c88041d18996179c0e281c303a20c7c34b813f0c2a0c84442871910150c860e281c3063e04fc0e885e70642185e35384770c590c860e281c3063e04fc15d80870c2a179c33181330642178c26581bf0382440435c880303be185a35cd0ef035a206a353c81908e2206a316c47511c5185606181c30d2e220426582bb037e070434a80c3010e077c41844cb8bce0aec06181c503860d141a784cb10ca203a2f3c2bb018607140e188b90c2a0cac1a185e71139185630a87e30576021c0e188410c5a077c4448697113a08542e280e51bf118b615d81bf0382070c34a4615810e030c12191ea8bc3198c96290710f85170e21b8e208b5f021c121826485770aec06180870486201413280b310a104562e0811489af2274238889489ab0da485e81a50ff50aee15d80c3029e403c435884d1092217c33190710bd604d423b87050dfa1bfc35786f10ee2313c843829b0c291316043824304cd0aee43581c503860c7c09f880501860aec1a3884c8987077c41442bb838a070c18f813f03a2030c261884c8187021c0e2802b0382070c00c84c5057620a443581df0186219440285c3069a04240898e4c8577131431684d5010e06fc0e081c3057617842a786a10b5e077c26b45e18576131404381bf0382070c420889d03be085478a8f1904723a7215dc4c50c5a021c0df81c103860aec42081df0bc21a5230bcf15046a3a8a2f0c4c50c5a0aec0e281c30c2d0aee0e281c30642178c43281d1056e021c2b181bf0382197c2a782bb0bc2135e75782331e310aee0438357038a07046a48f351ef6077c15d883910061d9c23a87a522691316043862d0ac607140df81c10386030c0e888650d2e2214405882d1112211c23a834f0cbe153c79a8ef303fe135a061c0870c5a158c1ab80c3105221ac3f3884910ae197c2f5849f10ce171c3b487970a460c14965419f837e13140e084cd03863c5475a81ff0a62) (ReplayFast.packedGroup 6 0x141666a858f0372333c1e186870a09163e2c785910bce3302343c1cf08de141c65c85fd875e0fa2282c3790cae335427286b70e76141466091dd0bf9195e29a8537197a478c6524595855e0aa46a7421f894634648e28d7e83b3075c0ec81070c5a087a23fc4a31a4247146cc421f88de110c8ee861483b3002c677859503fe075c2e2821f1a9e075c00585c519de16540ff821f073e01146a581d9087234e20ecc60b20b200f438a871105321b1c3a88d11085207546118d3f046a053c67e847f23c6076210fc39f08720aac6b48db520b208e438a86c7043d16560eb8cef0372002c2e2804319aa18b465b83750b2a0e7c2c68cb30c1e333c8108ca523c632f429a8db08b1b16342c7839b1981165666a846f020e110c8ee85948c5b0e440e745e7a3ba32a22f0c4f70b3a327c141457b988a361468a44f583ba325c1028c40848f002c02e8241848e36120ecc44d1a79073e2f084a3039e47141208be308de192c32184a50c3a2fbc8298d1f0c1636342268d9c839f128c23784a50bc2073c0ec90530af50766026844303b213d46d041cf8bc2073c8f3857b0caa190c833903a8bc3109c88484a304822f8c59e84a520a6347c2f082391a7a113469f45e1997a1134660457b894609045f1857b0c2a10a42f0844d1b1a0a6468c45e19b3a0a6468d457b997a113466091dd08521852120c46f0c96190c251862d0d4615ec32b824114da042430e81a70b562f9c25382fd23190906251862d039e17842bd865704821a1c23985e68d271ad48754241834e046c251866f05ea48c451b8a6d067a1004384892314e609842e3824114951a1e9348a608caf47644cb462d8c86128c32b82dd0d0e148462f862d05fe1882343c65705ba315c95046578d26128c32b86870cce073c25184a515462b8c56f8ae1135618842e3811b034e1ae4568833d0e1235bc120826115651a1e25186870d7214840e7846f0312064434b81688d4f25d4238896c8d2f2f8432a8643020e10e48b583bf0b151a1e0e78687035a199c25184a503ae0c3c65681c916722cdc59d89bf0b8e046c822894304c22c6412090368d0f2ca418781c903ae32b2046c0550119195e8ad8bf48c5b2ed42388bbc8c432bac2388ae28bcf098c2008922839f1a5c0e78b3d0d0e041c4fb85e706922f6c08d84a317c604dc82545e785f22b920e7c687020e128c2f386210d4e41bc35e862d039e14845f0811b0946129432b81a708e20d2c6b58bb48d7b2cf45db8f2117de0d146a546218c422cf435c8f2117de0d2c6a546b988de192c83046218d0e041c237864b0c86128c25286b90cd60ffc5e68bcf13e211c40d38bd718ae188416e85ab231a2f5235cc4a320de1a9e343846f23b5148629089f48bcf128c2f085e714dd1a8e25186a18d422fbc5f1847514dd1a863508a7508e229b2349c64b0c8611bc3114687894611bc0c481910d0e1a4c34b8bef17c611d40b48a6e8d2f128c23786870d2641bc25184a50d4611c434b46a3894a195a350c47308ee2fa2349c64b0c86109c30e468789461294829846f0c96190c34986871b111a4e34984a3094a11345f28be30d2f0ffc5e7469388de192c3218d990d0f188c25184a51e4241bc316854f0caf0ffc5eb462d967611c45a146179b3a0abc66046158bfa3274634829918e917f65058d25052e33522f3c3ff14e211cc5f245e1894612945e78bd108e629a22ebc0131871171626f84e319a915ee2bd8a6a8afb0bf4938449b8cc2126c83687ab0f4a1e5c3b3857d0bad16de1ac86750b3d16be13182de871b13c41c645a9849618c487545a78bea481a2d1c21524fe43ca039c195032e01ca035c06f00d514ae23a90ec8a530f7c29f86228a2f3bd414d8ec8891b06c433981411fde123484e450f81b200ba26cc48f0c49135e57e83ff15d91356201920c89a300641c680c1220510b61f1904d20a617f404e80491af202ec82884870e4a10b469844cd8e3a0e8a265c4cd0a22143c039802e898b02649284077a2d2471c03b44c38a5612b429443c9869641ca0a3c141016a051a008c011079102560088094893b004487f44898022438a0b7c01102dd1216008865688af004483f441d8022339a20bc0110b51104e008903480c70044031438180224262060c01101810dfe0088ff0805f0044017437d80221362190c3cf02d50c562398cda85774a2c9488dca84f31ca42054277831e22320cfc1a1033d091e1009190848b17d4242421f807a1f4a10ec5170755078e0d6841c829302740a441cf8cde2f220e6c4832481035e0088243010e035a0cfc6610b4d051e24190e8822f4a340f34115869a48e2070c20b2055030e0cd87a2804f139c2a84019810e06fc0e180e10032045410a8eb5039220cc0438019022a085407080c3004e1254312843b028d0456428885f048e1f1c08a840110a90456013819f0186125433886230c921ecc08b811507c60ebc1fa4117848e1f1c42f81ab01c206fc0e081c31e2a0c8475a4115833e030c12387c710be021c00c8117027206ac07086050382087c08a83211e6a4a5c795419f898a067c061802718ae0b7400c80e1010e07140df81c1096e091410a821f043a20a43df885710ce1f9c33285231e663bc47bc815103c6073c0e6827904ee105a122c1c501c206fc0e18f471d6a051c14c843b1ec5067e00c80e1010e))) (q (q (ReplayFast.packedGroup 6 0x10c17c82fd0a4e1ddc3898387021a32da006c05d09a2022c1cd839f084a11fc041839b00ba114426891dd073e022c094800b09c242a400681d3076a076202ec08301160b8c0398651032a0e6c02e81dd05b2022c1cf808308de190c0c4819106e205a417a8a528117022c1cd839f00e610440398651032a0e6c02e81dd05b2349c14985e11a1d022e1cd839f00e6134469a91dd0931020e0398083083202340398651032a0e6c045805d03ba0b64005808309c606dc021839f088210bc0038d291a5e343c1ba905910e6165c38584b51a5902361cd808b11aa0a8c041408b811613b4041408b810601cc25240838106442404540838736022c2c9808300e6013423f8d288117020c3168cb68107020c01d839b0b26002c27080eb070d020e1cd800b09c20e3c38a869f010602346d08593001a073c27b8427043e42ec04541cf8736002c270808300e6073c237916523ba074c1da84a303b31c3433e870b1fea010c10185270baa34946be82b903d1074e0398c4918c60a3c622400d8736164c6d08073039e11bc02e9165001a1204624400d832a01cc328839b1b4211bc0e7805d22ca477416b800b21060032046c39b001613841c7808d00e632b40418c410736002c270838f0e1a19f43858ff50086080c29383b519720b940f440eb80e632b4386867d0736002c2708043073e023410185270baa10ec66a408d80e632b4388876f0736002c02e8cd50baa163c0ec40838736073c04185930722023465b803701d502361cd808d039e0e44041839f006a03ac1528c5a821b0a946b440eb8736002c046820d0086091c6c2873722de1c542ea80ea811b073c1c8839b0106164c00580731a5232b46c280370416474c38a808d19bd03ae1ce808d8d1e4622041c10709ea14148ee839b001601cc0e78391010634a468784e101d6074c0a98d268107073c1c8810709ea14148ee80750736002c041868f0e2a0a342bd4083841a00cc041810d01191416039839b09a234bc12384371aad13d61cd800b020e01cc20784d100ba08140e7839109ea45bc69444f58736041c20784d1039e0e441518247221232da268c1cf08de45921cdc62d0a0a134415084f507363ff4659450589ea0e6c21d8ffd19a913d6268839b087613b6152829d1a9d13461cd807309a23ff465644d180e60e6c21d84a59a6a0aac693439b80e611bc1cd844323ba129463c8c9d051e31d2252d1dd00e61204251cd3509330a6c6874481a3ba0a9c1468d2488ff0a9c6b4439b8736114603984118822106463c829d18f9106615182a91a4d10466568c69053e32ca1cdc0730c8606241b8839b05be178463c8d270526343a1cdc4f100e611bc0ca865105ae0b6428884d12129087e237864b0c86128c0a78623133507662dc8cce80e701cc0ec9109043e0c2c1608418843f07648848073043e31a418582c118ea0a4463e41d9843e0e6c0e78391094a01cc851846f22ca103c1e0903d03b10ebe8f283e0843f01cc21d839b039e0e4425290a308de192c0c884a307823ff41f491e3013a0f84192853309f215e410f82c12261087e0e78391075e35a410f8cb6875f0ebc6da821f199d0ebe0e7839108de4a141c3870f202a15443058d7487370144039438da07612fc1e64379897e40ea045cc3b23da3152039c37919de002c03981d709460e341cf839b03fe13d420c91c5076a022a1cdc379071a33bc0dc807303ae0b742378189032205a41cf800b0086073c1c885ab0c96190c31191c90f0e1fcc1cd83af0c96190c2378623031206440b4804309460e1c93b870d08320aa433e91c51a7e352c292854f13362ff40848d3d089a2a321cdc64b0c8611bc3118499094612946188cb7196611446678375070e184432b870b15262a1c53e8a8d15322a5c35d866b1866171c2b085ed23e10e3621d8072832f11c4514408b839e0e4432a8197094612946508c69196e330465c81b900760dd4076805f0a0e0e24385870f0cf619e480a902d1842304c0458cbd07c2478c66785330fe6096c65284e70d7618141de8217082215441ff8b7686f301cc21d81d708de0de41c68c6886f30efc1d980730876075c237847f06f249dc24083490735120663e838d883247441c6439ba4ee337438887510e1619ec27782a9069631bc6438c3b0902017c610840123250de61bc82a9073511fe0e7839119060ebe1548d388737338c0fe8c4a86f331bc0fe8c3a843f0a641558d1083b3128c30a91c50c2e323a039c1d9043e01cc1d98d7c80e7087c28281d900e60de41d78439190d0de61d98d5080e70de41c2821f0a0a076423782990736110c1d980728737477468b8c750bfa179c1cd421f86f214140ec846f07320ddc316858d09da01cc6418c6f08864164283840f23ba087c2c88c7480e7073c23781950ca20efc03983e9008a02745fe84d323ae00ba10fc4ed036e1c2c35d829908fe14d429b821f23c633ea2c6c1d906f218b467c8d691b6a073c23783bf18c60fa40fe83c324ee08d454243798a0a07640eb8cd51942333c63484e50b1a06e432b8595197a1a1c1bc86b70e260e1c66445fd839e11bc2fe459599aa333c305858d09ca478c6528595076632e22f3c4cf17f916561bb8507204232ca282c1d903ae073c2ca8cd51942333c27281b90cae163c2828cbd076632e41bb85070d6e1c4c80983e3196d) (ReplayFast.packedGroup 6 0xb4611a9273051637d213cc0df1bf23d5c7ac87bf1eb509c603f809b04e20124071826101ce34ec66c806d0377074c0dd427184e20984053427180fe026c0ee871701c609840738d3b20f23364166801300da074c05f83e9086610d4396407f877201fa049ceeb01263ba20f5c04903770e4405f407f87660c9c03f903d04f21f6203fc2d1064e40f494c905b01be15e413c826304e20104297852d06ea139c2ff878b24b601fc385870d0e1e006433d8ff50e52405420681a70c0e02742c682470b8207ac0dd8537046e154433087d3195e3ba4100850707e60fc48168ed50d76046c18685e505961eec0998590828702740a141eba53201046518e9d1d72080428383f3205a3acc08d830d056e0b2c0f5859121ee04cc8ae46078af217fc30386b9046e16da35ccebb02fe3ae2168c32704f21f420a1c14305a1195e1bf85d28c7703946e44327847208d413c8f5704f2037c1938239046a1f0a193c27901ca0fba0a1c18b0286052c066802f0162414a168c591064e0b4432b43ef846a08e46fc427984f2039413183ef07660984053903d0af2037c31d8ef71d4a05fc77c463ba5320984053857901be17fc92d860704020c3c35c46079d4e0fb475443ef84c2029c18b8c8b0a8214cc66c90b30426010481e857901be374c6e48c3d1bae139c12385c102fe37543ed813f1ba20e1c386870f0e524054205840d0aa20fbc3308607068a0d3c31d925f149105fe60983ed02fd09e613c83b3006a08e41308c8b0a82133c859857901be091c3ef877703fa015404086891fea1f747d647df81be3cb479580a70bfe0fb4797427981ca0ecc13c47db81ce1f6a13cc23904c2029c2bc80df04f2385c3ef870b0e4e337420583ed1c451f7e053867b1826386213ccde71bd237ac01e827907151f760f482b70ba51f6e035821c8a73115c18640938a72024a3ecceb7046e3b9a3e8c0e50fa11f5675982371da91f4e74e82371d451f4681e87cf9b9608dc6e847cd89ce182c95d409381260fb48cb8c128847108c1198f671ed2166e1f6859b19b9108e7b08fb708463eea3e5cf5504663e523e4c4ef0f8e07f48c947c79e3208cc79a47c581ca37f23e1cf150eef01540fe925a86571ddc1958a550672299a3e0c35d06fa173c0ec82d48f7f0fb42ff42298a5e14b40e185890b0e34ec164801d031208a23dec54102191e9675589e88f4726a417b89b68f4326e417e8b148ba714342e9432b86560d1452f4791865e2e5419c8bbc8eef0d0c1a78337172d1dd6338861e8edf0cf41a4834b14cd108e049853908451d4e0d189288ea311c48b1400b86b2002c1cd84428e97170434c439d87360e72147c28f20911cee28884b30c2d1cc633285de8e3b199c32e8c2a89d713ac27792851e2116fe278839b0b7d131602284c48e33309423b847115111ad6277919283130d6c08681890d69151632385450b9d180630092048e230e7c05f43d387a61b2a384c5b517851bee1c883c083e312cc0f846f78b9e0432375c0af0c2d1ba691581228c5b3fdc81d80130c591b9e689923e8da311dc85741f7832207da35ec2c902191ae676c83ed1db51ade07a80628d6b17ec1be46a388022ec2328cb870ca22f0a34fc1a712110e761ce84428cb3131c32c4697a0ea492a2e7c5d10b9e0df2092c04902491a1e29f810c8cb3133c2e94657821a0c9c0ec85d28cab07644ec437986f2322a328c2f113d1192e1a789ee8647026c1914643803219c40b7861e8c5b12f40fb43dd8a3222b20fcc09d07ba02fc263905103ba1c5c077837f03f1185e0fb849d06fe03ba30ac49d0e4917fe27385fd8b361e2a2fcc18d030e05a22f6c16502c203ba256c03700aa12b203bc09b0a8641d403b83e08bcf46741a18345146112b604091930d1212b46b045e1a35605fe0bf840a8b8b166c6c245b99f2e0abc73442798e1a0fb413c45b79dd60fb477445a189c2467a2cfc1d32455166602a850323350a9e1538ef48b2b0e7c05d459381f200ba2c8c0e701c603ba2c7c0c10c39163600885168af703f409142e9977e0ba45c74531a0820f82293c4630a2f14fc1f042258a6e0892282c105218a471227ac0ab005d0ae615c922a8493158c12444ed8e5a145c71d44d1890645a225cc0d704b512d612780a6896701b403480ee894b06348288fe90ae20fea251c3ff122512660af80ee8903036c3dc400b801616da035c00b00d511fe005911688a3002c3de4441801647d220fc00b11bd0b3600582cc8833002c2fc409f8016027a209c00b083d10460058cf2873f002c92c439d8016167a1cdc00b0b3107e600581f88573002c686428f80163592123c00b20d5087e005902883b3002c2d041d38016452a0e7c00b082503fe00580fe80c7002c031419980161e820cac00b0f21064600590808313002c2ff40f5801603d207bc00b01ed0436005865881df002c0cc40eb8016167c8f440c7807e31c2046c00b02be47d2045c3f91805020e1f680570e62102a004c4b9096609ec00483a280e72f544b9840117d901760d385c701dd010e360867d2331003626085308017003400581d719aa353c15480431939002e0eb800b018e017465982af086a31f202ec1d705560ab46348043801610d4063400d801610cc063400b801a10ec1cd800d1b4201cc00584a51959002e041800d08720e6c6d0800b0b8a)) (q (ReplayFast.packedGroup 6 0x37c0ab8f5109ba05ec03f80350fa9072e7938fa71c220b447cd417f82fe072c0fc82371e260b447a741f99e3e0b447c641cb9ea608dc7c9417f9bee08dc702400f9f4e138c00740839e9a3b5411a8f9480db002407380e301ca03a413080032406098c2bc80df2166322c66c8379032a05fc037808303a60c342d78def0bce3b547c98f1f1f2a01b4702417f84c2322c26380e30136300c1d5800281d318fc8da4083861e0b62001c00904c2000c2c5817f010609c491d80e88107075c00480e502fe000c2c58261247615a482d857901be09ec0418217039607e40348228842f037c76187c500d23dba0fcc1f91e1905fe0eb80090006162c130923b059a002407280030b16098491d905b0af2037c0bf827a81070f8c8264081807a140c0ff85a08007416c004826304c215e431f86450ce2039400180830102085c138c1d71e01085e7138fd501ce038c06f803509c6082c03f8f3b042e03a466c81d30bce3eda040c08301021bd478040819c4e3f5407380e301be00d4271807f1e760204074cf6704663eda040cc8b19b2131c040408381be020c07483c1009a09c40348ec3085a08a61148f0284e301347868f6f03f308cc7e341cb83963772074c08301d206ee0e58dfc81d3075c6ee408381ce038c0e1809b19b206ec04183c1009203a2041cc8b098e0de466c809b01be0f04024808305be3b8c7d3806989c601a20ddccd91916131c1bc80a70136070c07380e301be3774138804903f203a607481ba83f3384404182de8007002407286450c7e098c130857903f2075c00142d1806e01fa001c003059b0b3411a82391eb10b3675c82371dd107e62bc800904c2098c82d863f0c8a039400180df04f601340bfc42d037a07e40bf862683f308d427481f884f7002413cc0e50781086e88e8ec0842f0b1c18641f9847201a47af41bd87de1f3a0bfc22907da1784760414383ae3742078c457254103b621b83c08007039c071800319b2026c0e180e701c60f0402480e903a60e443884069806a01a2074c37f0619000e64584c706f2336404d80df01020f04024808305be000c7918ed91f3a3824036c4e9001f00d403f400386f2336464584c7010237bc05380df00da003c76d80031dc102060f982cd05a901b664584c706f2336404d80df09d208e41e08049010607cc6f7808123321dcc33d82df01d200d403640e9814e382c6098de28103029c0408e1c8107070c16a82cd0911020601a81f31bde0b7c0418f9e80ff08142cc406d89ba41ea001c003010501a6105907a801f037c6ea8dd702fe18ea004c3b300d214bc296903d0af2037c82d80e501c609842c3858901ce01fc6658ddd1e02015c04081c120f2433c15b8013003a007c25980091e0601b40fc858d1dfa02cc1238037059e173c76883d5029a03ac1888f0501e2165c193838880130fb415b8ccb08161c9c33d86e520120e8c004918109623b0c13d8cd9059a003c18881bd1da10206034903d00fe3abc7808ccb20b614bc296857901be05fc781809d010201241f18749209a0f6c00c8247099e09e2040d03d00fe01a413080df0af23c04757817f1e06029c761809d037203946ee805706ee332c2c4858704c6416c297852d1dfa00dc07680b301620f94784808100324ab42c68539048e16440668143005e03a408181011e0a3b441c485970e161c3439986790e52106c10d8217081a11cc5234081806e015c8b6808081db01a4072903d00fe377477e803704c2037c2bc8f011d5e05fc78180a71d8602740dc805706ee332c2c4858720b614bc2968749209a0f6c12384cf09a6050c13c8013002e011472382d1255a108c22f8f05071203b438586790436085c5b344238b220b2c09142d1895a08545624279817e195c0a0859080ff0ee403f422987da102c23e918080ff0984072905b00d214bc29680df00fe07040ee9079219e1c5c027801d0452163412382c9059e0b4413c8f9b05163dfa168ce1105163802114c0e700fe077438b8261219e12cc00f801d009e41e40e085890b0e098c07280690a5e14b42bc80df04e208a42a28247031205bc008814d01661e442118fb0845300d42bc822904f23f347e78f9b040e020a13cc4ef0392464a138ce271c4a166c714407f80d209c4944803504c2037c2bc80e500fe029c13187c91e723f3428381fd01021a247fa9137056e16bc1868f9a84e3037c2bc806901ca01fc13080a70f8a072e1198e1e80ff01fc01a928903960204347871519ba3f347e7817f1e71072e0e581fd1e723cec79e83ed0bf901fe6f88e2702fe38a2034c07f00d209849014069877201a2036c1c107c607e2034c07f04f20984867806d03ba1c5c138859101ce01a400f801d002641e4296905b038214bc16881f90b1a02cc12382cf0b9e0f54802814c87e70c1417f8a64864f42340de42d184c2433c03681dd0e2e16442c48587003e0074296826320f243640e0852f207a15e406f854504ee06240b78011029a02cc3c882d084f301fc193839104f10c9e03f81dd0e2e40f4071826101ce09e483c8cd9014e0fa411482cd08663f82168cdd11dce16dc2ff427981c609840738d3b19b201b42cf4271877201fc1388261219e007402790790a5a436411c823520b6077438b81c10a5e40f42bc80df04f2163412382c9059e0b441938f4f05163d22193c1c924b5) (ReplayFast.packedGroup 6 0x10044f3471187f2428a2b8c3f703ce15c466b4709894610143a646fd807e16bc05d411f86ba03f408f46f78c9e151237ac285248e1042211c98d1856100460442ed953a0bb458f40fd81fa108a343c2ed17250a061f483fb140106fe932859d0203040407e81bf05010bce34383de85c70be41718ac085c30be417982e113a11b9655782fd13491b264f389eb07fe27a2097c673025d1ae6923839a8d0f14ec34345d18ba21ae2096c109025919be20e81e68ba325a44b8840117a5085e10b87a30b9f0bd417e8ada89472454251890c8b63242c4fc840513ed0a1e1ae86f684630c6c11882868a8f151c4da866f15b1151e2d88546875717442e783d107551ae64b78bd108062faa006c4c900190b9e1738f4089ab29ec4958401151d119649a878f126a135423246a3883a0fea344c40515551a165738933080a2b9233cca7114d20ffc537466f86062c42328ca710a4629ca322c5cf08f918ee31d82a90522399231dcf79052e3a02197c76f065d006e334801a8c4f199438e460783421e9a168c5a505a10876037821c832307740c845198a3204322ffc2050d9117964b086a3176d178615482ab1ced16be00a87b48b3f0174599459b812e03722cccb3d1286100459b459781ba03ba2c6cae90b6a2baa173cb8305cd14e61718abc89df0aac14a8ecc85af0b5c91e837e898f13bc26345318606288217fc30105fe280a277c7a505fe0c145e144c795ae2c3418189b289131c245e2447da47a1222216c9d70ca1108e08080ee85cf279417389d288372c3c1a68a2a8703133c2a085d302190da60d389e486cb09140a64363a44e272417a8b3286830f94221432f868248bc59a419f8676067a131c4b303e90986298837c81c302a4057802e80470d8c4de40038046000c070826315420984011800301662a8a130c33f143103c690183c080bb290c1a38b648047008c2c480030032098c02e8b2f01e22cd44de81a70a3e05bc1c08b330c461dd4333917081e3098c001805d165e008c2c4858701c200640788a3508ee0cec59089bd0a3e14bc296838116661d2c0c440f180ba03c20bac5f70ee9017601185890a3e000c00c8263070201740b786230eea11bc2d58609138a20445ae405d8006038402e817508350176001802306ca098c1c0805d034a0dac38087970a3e02cc5a092cb16710176001805c825f17d4086405d816626fa011c2630006008c59989bd165e0cbc51a9261166a04bc1318003165a26f459781a71666098458b92bd00ba1d64595873f20b60e6490a432f804603c2097c46f065d01764de8b2d02362cbc0d38b3307024af402e87590eaa1a9436d812f040a40ca078c263000602cc59440238006098c1c080230c1203c42378175065f19c419686490c4505d60018263070240dc38087970d4a1824070836306d219bc0ba81531486291430791508047000c1318381004503c60018263070211f413080e5065e075c6f7920301e20f02197c0e10c1211bc05980e504c2075c6f79203078210e4197813f0e49106e9128b5e86d328ec1a38b5286cb19a43318b64804709840018b5d163627145a780230cd206942e3836b0e021bf439f87970db6485434283992066416c5a3402396ba27140118b4e86c7272c1a3899286830d0419f8a4483f3144c2c540e1898e000c070851f085a2692070c4c7000626940018263098e2a84557866906c603942bc80df034a0c0c1b48e051f261bf436d841b1e3e07e402a804d01c23b521b1c4c705ba000c1318aa1155e0d9438087970cd20d8c28f842286c7098c16e8003098e26945578aa1034a0d8c380873f01ca13bc1d686fb154513be1e08399242a2a9a263c0e508fa098c13080030af20e042638f95077238147c6803709ce0e2c38790151a66407c27744c781ca11f4130857901be131a277cf4d014e3e3a26dc4db040e080475144db9ba207ec6f244c7898e480c1e0804d09a7134c26d8ef1040e387226dc209041a3742269cf931daa082c70244c79bde01340fc84b1896238741008f32896308341018de483f33e4c7c68e0509c207e218bc3171daa3a8c1018ef0862f0c5c10481fb1e6512b66df8e4d03fa38ea1b2c66906c911f6131830e8837000c130841b153510b60018aaf04c62a84334830306ca1c043cb8423a5962a9a20dc1dd240640cc82d8aa48817115c16c43ef89ce405c2a943db9dae381a1c0c38116660bfc4e4438186020c144de435ba4ba0d6a0c8c71703210d6e86e8380864f162c3d98d2a80bb2cbc5968b3300ba26f2094ce151f1a04a473c43179e3e07fc7c94095812a119a16fceef1c36082c7e042d1863a040414342cd9c1a3e841058ede84f7198480c42718a260f0210dc9ab15d22b948b58ae0842f0be417982fb13d9072e5098ad0837f0d6c07741bb932226e44d488a7136105fe10d8239043608d47af40f18ce2162c3248eac80db10cc30f400384c60c3c001400f8f8e3aba004c7d3046a08e478a400380da002407280e904c2000c901857901be003c0df804d2076011c25e84db01e216bc0bf81ca81e30b64244806f013a0c5c1d5400f80da002407280e904c2000c90182630af2037c10b80f1001d05ee0dd8ddc801f055c771800f02f508a6271807e842f00241308003240603a4131821701e3006416f80f105b1085e00480e504c2000c901806d0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x39222dcc5b90bc3178477282ad1c7120be0788dee8fdf1fbc76a482d9fca3e42411c2a3053a0a9474240b98bf202e2287c3f92406208a224c50f083b1074365437b8b8e046c1bd84489057468c26491a88d63143c1fd45c980961cba08cc5c902321ac21e9c02f0a1e0f4a0a6c14d03e9034e0b180d2900f171c4034829880a10045ce42e385c630b2409cb15161a11dc517433590260cd2388c7110781209e01b803b1b6d20961fc85d090470fdc1fa80d92535165e25982c70b2d09de16182c5063a09dc077481f903e0aac410ce2f03fa3d0a40fc2ab103b082c0ff8df2903707fc6dc433594ea0cd452b44a3894627fc2018a0c9033158c3b54815884616d44bc4813869a0ccc5cd48118c4e19843358c2e8aef15dc086450f81aa143a407cbdd23962f6a406c3ff1249202e2b18561156920267678e9f040a37322bbc1910aed201e3328b270e6120167738f7505323eca400d13113b216948a4431d81de0c743d147f786fe0b6a3f3d24f242913be8088d3088cf050423342d1a30a0b421fec4ef07f90b460f981f105a206423efc10325651f4e6ef8f0f040a3ac23e7ce45055a3c3a277c4ef1e160a447c3428389aa24a42018a788203040414147c7a28a3fb43f047c5860226823e1c53f20990bfe17f8bbf060a1fda3e0c1630b291ef6103820d1e0d173688385cc8f730d1c84547a58ce21d223d0c03b006e36fa325c39f223d03e607c84108bf7192c2fd89948c970d0c32542ed85da47da3c8cdbd1b9e0aa47024733800602f2372c42700ed1b467d28fab0c1e3e8a2fdc3451345168651f891d080228e22becc8b010515ee4e289c9132611ec4e143db87b62aaa2acd0b30f7a324a2a2c53722a9105651782f1143908066f0820d04023c5a1e3ca25069e2bda0fcca2b069e2c3a069c10f02be01ac017403183f219d410b81d7006207e432086710cea099406983c10c7e000c6f783c7082a096c06d8544882b46fc0228d6f07f23f6c83a824d090e45a461f82d9205d0f1e33a86710c7e000c2bc80b5015a11f424883e90ab20f1c5508aa7155e2aac4d28931082a40da1e3c0ad016a006404190751fce40bc03b83a9005e043c8b285ab06962c0456e8b1524d624fa069c0030af215ec92683c701a6096a2bdcdef1196179c2acced51f263e340408f1e83f300c40fc800311761cca0fcc003017a351c0fc86fa83c30e3c0f085a08a8b468412d80d7008e37bc6b7419d833a244a20dc1ab034223fa018d03d00610d064e284011381089e1a78339143d00c61138031042d0cae2008af485c711d460f42d3a2ae2c1a018c25f044e099c1d9852f0a5a16242c3832b06e2317c0c387b90062061400180bd0ab21b9400c841b0b7e0b8c3e082d905a615141ea91c5068115660c38185086a1f140cc441b8fa64ab2018c5890656089c1d9803082531f9c5514031814e000c8448559017a00c41f484330dca04a41a5834917b21e82094c4db0fbe04a41c4870b0cf6106c1528eeb1dd2304c751441b9e6e3ee46098fbc844f40f411343db88022a920cbc477032d0e0657b8401161d089e13383b30a5e14b42c485870a3e00641ed826509020cac11383810a66106a1c0c5790af62abc55089a50afa2ac2113c26504ce16242c38226865700640b79266844f020c00c8381044e0df414385fb1925089e04187a50006089c2a1832b0da212441f446d19ade1e443e1432b8106000c84480bd06560fa476a8e6908660abc7cb438180320e0420d43db84ce0ecc297852d0b12161c00c825f06e2317c0c387b907b61b440b7806d20c11b462bc86d10a6615ec55589a51562045450c46d18032106e1be81d907363f821edcc5f0a3e000c00c85790f4a020c84480bd014e322c66c855907d214cc0c4803108de123c21985c107b61f7c20d8699145e2bfc08486d11629106e20d895514550f6e95687b507b618343e140838f8e1f3c04143dba55a0f6c3ffc4e71b5a0e2a3fec5bb0b7a0df23fdc39f01711fde17f89e6829b007c0a647f58322098a3f7d2771f191fb633a87b28fd707b413247e9938a457c4e347e796820c144df475b96ba1d6c4a647e387f6036486744f5816213d2176c2ed13920bbc4dd457ba55a0fbc1ed44f389e64252037c06f0af51f862ba80db04b51f7e4d98901080226b23eec3e9013a145a3eac7c5223d186648b8619141d05ee0de817a8c73093c31c414d803a053425947d3801208040de42d585aa41e23e8d14504d11f3e11b82391d651f2e01b803b1b791f26132826f01c6096a3e3c7cb1dc51f1604e83e88f873b540fe8f1e8a57153c32f852a856b120c15a475b88022d2a30cc401140503de07180f68bab153c0d3866708ee030c1a7861904f61d6c2ea86310f050b8e17189b705ca269a171c2fd05c51efe04d87bb84a649523dacf291dc91e9e25990ce84cf0d6413346e58dca0be417d89c88f4b373c70282391c2116e62dc8ed48f4703f4142478f97fe2b9a282c505014e47021afcb0d080a24f2133c35f04cb099c1324777a0ea0fe2049ceb501263a8a3bac33904f51dbe01f805109711c5e38b89e88847108c3b78989080630123b7c3ff080a25ea399c73304dd099e00182668e9b1d3415582911f011d3677f82951d9513b65a484ec8e9718ec778474980061cce86882648e4f0e9c1e8837c8e3b100459547179212) (q (ReplayFast.packedGroup 6 0x1dfc35f86c50d8219ec346867d0b42075c76980511c061dfc3628713006a3e2c1d6838b1f0118be0eb8fe0846708cc7be404389c6082c021877e8ba7075c69185d309da03de07b88348ba7075c0e08d231fc213b40b1815f03e212cc163839f021d16868128f828ab7075c27644cb861e085c7b944af89ce1604257444f8c7e18ca19fc18d0276132a13bc33f067a044a080c27702011106001800a8227264c5218a3b14320c1451f86670882044c0018a410a460ffc2274113923a044c51f449f834a171c1818cb0889f054451c839903cd110651f844f148215b42208a38889f4a9c51d849f0ab615b42ba8a4114660d5c51f866b080a28dc48e80d11326290c50c85c70a460c14965869902a21e743ca83990e861d9c93a9161089e28f2220c00308022472089c4051482264c51d80030b4228fc48e8a190236411451a86751486199c8d7851f0f65023600c804503660d6407180f508820c2c0708113011a048415c459b87fe2bd226bc4d715f515c62b8866b243d15c6585866516190d0633983408ad7059c07b45578a0a04322a0c003256d0da61b48bb7034a27da1b4c1ad06d1044e02280b3022514861a980c50d250376308855680c3018406e42c9859207ca28cc78f1545144e1f2816a8a0b150411644fb88720f02275c09b1805017602e8bcb069e29921b2c3651fad122e16180a301dd11d65fa854f17e1117e00187e8888b169c28b861c884318bc2ec441f909228ba20bc2c50ba50fbe2b18fd887af1ddc3e343d589d63f4a1d7c84d107228621b2cf07046a3daa1a1cd790a310b363de82cc86831df41b2432784ae1af2051c0a3063646dc3d1429b85363f22036c63f0c8e01b487d42cb8c76040e3b2874a814b040c052845f075d017602e834506862a62143c26701dd09c641e88511431098e0018f3e846303bc07e823084c303442b8421b96b211d20f1c6a50e7e43342229214833b078c34f418983c6217c0d1896281f3066c0ce400b8016006421a80f90ce2053430e40f9801600641878ce1061619d41b682710a5a14bc2c3821b01f20b140c4421b861e002c21a836d04e214bc29683b3077e006418590b504be0adc670857904360fa402280a7013a02dc432810f02be441413182610a66122c143817b07fa1d3401b83890e163fd416583230d2a07a47748f59046a3eda191c33106962b3a165c1c906460cc41a582cb00fa278a191c3730f9a3bca165c3310696257a143c3fd0e9a217442a83ef068201f470f8e010522377210dc00b086a0c3c1b682710b0e14bc29683b3077e006418590b50cea097c670810705ba1b9c3e084c52342175c19180450aaa0b2c358810f021a0274008821b0b3205ec1fe81c90d4e024c03e834b0a422842138c00b003210a4187830b216a19d4670858b09f6144c20b82c30f8220dc88f400b801619c400c861f029b05bc0bb4105a38a1414082400b861e097c33a836d029a14b4297858704e20a1c221800b106200942104287850e0c3c12f867506da053481e83b3061633842488d4707ca30542cd84ed0b0e076416282c3063a091a143c30f04be19d41b6814d0a5a14bc2c3903d04e20ecc05e82870886002c4184287861e19d412f830b19c20a1c0258c1505e60b142764287817a05842eb8ce1083e0b0c27642718616338400c88630022218408682870596027c37b83d501790536187836d0cea33842c5814d0a260c9c1eb83e90bae407413843d78cea162c1eb84911a8e1edc1384513803a16bc13843d78cea162c24b81610bae1144138414d861e19d42c5856b0f6605dc1b6825f0616218c05e848307ae110c89e9139029a041428983c090c7121c6af885290c340c4162824c90bf078c34f89e890bb2aa455584711561216e4b0860912dd1f7e543847114fd1f5611a8f568b2f1f5405e435da53e0aec11b928e829b0d742cb814d0906110c3ef83e8900b2d7c67f894e8e9b1d34402485980aa079234fc1ab0d3d1f0605e80450f81144e32782db0242144a42bc13b02d11c7638e8b2e90ab251c4a48471129d214e418844290a320f41a58a308eeb17ac3ba484d86920cc450f484b93aa279a421d13317e920b623b89748a330eb41fb451583e6145483285188d4f1a9c4b747db9b7e3a041058e3a88d7192423547bd8f7a38ac1048dd88b7320b42dc82a1053a3c2a174c3a70d45028605086a2852f39fc77782971eed016e153805b1fc10ae615c85d6831f210c174408d831e02322e7d143054d08c6051823086530be42e741478032051a088c11106511cee06c910c825f0d64097453d8cc64b3a12cc53d04b1149e05285268b2707142c946eb835e1baa30bc1c10e7513360e0861686ef0ddc266400b8cea002a046c183011914a604e85288ca7194c3ed4849960e11cc586447596be2d5423a8a3e908f15d41e9c84107a50b8e1718a91153211c45454845854e308c7f0484386064a02420c3a90d612036450846d928a11b44a444d5860a266a20ac41513210a0e26a8283080a13544068282907b0d341a48ab090730ccc54f4837815a02d400c815f01a611fc37d4111867a0cc41a58b96821f0444087802e906b009491f42e385c611dc2398c26906305a409d81410841208e5868abf05e226ca20dc1a70835096612c92288b733bbc1528fc4854f16e44118831054e38ea418c2a1053e) (ReplayFast.packedGroup 6 0x48541d1857116164b2c8a881a709be04ac019907a87470d5439f92150732171c3cb80e505ba1cc428f86fb25550d5620985c70942038c1b7825d0366000c1d18419101619941ff835515920d4c3b485eb0bde2c0c8238b0e86ab452443281d30bc60b0c3b48355157d106636f84a115720d5c2b390f7042a2b2c8a490770bc62c4c32e876887471b7c08d84a104ba000c20c8ab9145a0d5c06590f703361a6c10a81370745106608d83ff145609740cd8419159247042508b03156e04dc1ab9242883312841a981350d36032c55b404f809e01540049203219e0f02209c00302b90f661a4928e87472c148e08aca863f43dc36e823e863b02a40af837f0b210c463148420860f030431142c9a56e000c2cc427f98fe1952010c02104fd08863268220839f099c0e7419d8a0a1ec20c4c19d031103e60d080f8816f011405b816304ce126207bc26701ed0a060c682808383070437541e189ba078213fc013108109ee17c84528443169418e420985921c5a011c5fb004507ce3a390da81430f7c05083d88347136c9574199a54a0992087c215066e448a05dc65f0411026624885f88087043c74c80991d36010c74681991b8e00b472a80bb1c920e340d140bb9d3602ec04c410f9d36026481e827a81333a6c04c8e930a6a010c74681f309ce19fc0878e9883e7010c746803d006e39243d48dc6821f010c74683bf1b8e40f40f98e488133026408783b31d31043e74d80431d1a139c0cc8dc70f161c3c80a8581005a395425a8e61021e34ca04cc0991c9240f40cc80430781068e0878e60813306646e38e9b00863a3404c8e9903460c1a0f9d277034707f41038e5503e639da016c055006e139c6c282050a061c2c3b19193005a1cdc7fa857f03464914849419382da034e13f878a81333a6c0218e8d0416034c93b8235096a3982021c3b9008606646e340439d320264021804d1c9202ec74d40439d320e8c021820b1559010e74d80431cc214dc18f8e8d09ce06646e380370af2064a021ce9b0332371c2bc82211d320c4472480d307963a3c05d804286230c7c74681991b8e088474c8e9b09ce15e41c68e550bfe090c1bc4221862206646e3831f1d1a00dc74d838b0e2a1b1c27382210176075218fc3a300060c7c7308049237e3a6c11083e31d2614d40cc8dc70af202ec42743a3809a392218fc2211d3614dc0cc8dc70af201347248235109d08861108e990332371c18f8e77040e0c4218fc2211d3206646e381f31caa07f4188d03d1c9108860cc8dc70416075c72441f3877e371c0f98243049e398474d8537207a392401a80bb062208843698713063d07ce28881f3058240f427643118a223264188841904ae0e8c16091bb22fe007c2098589212910660f982c1074700041898e84863f0ee41c58e8c860f02ec93b419983320eec74641999d3606643d4827b817639220ccc03f01ca1ea472483bf1d32022493b806503fe39520c9c307021f08dc74240d9838e0a9a069ce55040a140c74d91670ef21b1c3bf80bb84723a1204cc5811d35018e2f4847104f5002e21c84350b2e099c0b1815f00320264056810f096610d487e8063087610e405d800b006102ee133816302be006404c80ad021e12cc02280d3086a43f4031843b087210a40eb83e9078202ec06c84f907c1036600c916909de11a432387f70616173a05dc26702c6057c00c80ad021e12cc02283d3108e036491d819907ed026621d8439013202ec00588ba8177011405d809d104a09a204cc5d702c6099c0af87c10326106402280bb086a46fc21d843903ae0e8c0058099058e0c7c96385d089731c6460e43a38de64a841d180831685066600c8267008a0c2c1bf826901ae066206cc01904ce061c0c9809701b2043c32544a58a6228ba177c2ef13722b0c1788b1485df0bbc3438a1685df0c1417789da87ef0ec462f88bb0c8212e413443b184de09942b7825a87471b447cb8f910c163e5206ec4e701b90e7e3108ae4861b0fd412c83f68203076408042b38b023b82124c003155908f68ef82a68407197c2a783390bd6085410142098ac6153c0be420385660824101823d0dba0922180c3ff05fd0b2600186c88467434c12187390cfd064610386b48293191c31f8191059103be7a281fd1e2102661cf809b05862002030c0730bca0c046b74005858241e412e830c8003075c76985551f12026478e81ff0a06000470184e31efa00142bc85250ef21b1c265877e800b15547c480011c06075c76980991e3a138c2ad85ff048608cc13440019f16075c76980ef0072399c01e8f81000208cc00c80991e3a15547c4850303fe138c69185810a4a1dcc33d8ff5000a090c1d88f8318260e8c7c283eb013a0f8c0a48061094a058c35b40ef81323c742aa8f890a06075c76981ff09c63e2c2c085250ef21b1c0778bfa8ab715547c485811f1508ce2ad82331f01156e06f80991e3a075c76980e525b2380a2aac0991e3a0efc70181d71da607f41198f8124ee3df4265c2391f1508ce21c855a81df08e47be409984663e2404c83bf1c0502662e982331f1218bc2aa82550b42026412e84ca813303bc04c8d230332156a2d0c5d304663e247c581d71da600d41278f4b0a6e08d42bc915507723e02077cd230b221cd407742338ba6093c7a581d71da608cc0eb8ed300a2380c105803509c6))) (q (q (ReplayFast.packedGroup 6 0x70426d82dd1bde02cc00192a502620974177863d09f20bb464592ad067245242a78b98838302a405780e3035e09d428882b9038204fc00182dd05c204c412e863f001a0c3416a42e18fd60b8213ac0e300320e7403880ed04e90e7605480af035e070424e80e10a3603d41e084310e4909d605981af05ba09d403884c507820134153405387660ee402983bf00610c762da8fa885b71c744a042cfa1f6147418342818692088e0848004825b062c111408981ca0222052d0fb210a0fd409782f28113022418783b5077e0dbc3d987d081130c3c1b6803f043e02240c5818d063a0c3c1b7836d043e0634208810107760efc2c5818b00a200fc1da81e905ba01d4167830b05b6170487d812d0886214c052839c825b06343f985d112f2108c14091fb02821e741e386a9246e04b4251441183d2104420e439da4960e7220ec64f061e0db410f818b00a20eec2d7805906160b6c20e924b2039107669580a522d2477c2214411861e0db410f818d031600fc044831d86ea351a133c2670639098e1338262881b099c2b543a584ce122a080c2670201028e13380a2864f099c19343a184ce14521cec2670ff50e6e1338576851f099c147437584ce17b2199c2670b290c5613387f4861b099c3d142f384ce0bca07ec26701f90b9613386f485af099c35c42cf84ce0e7215ec2670b7d0ae613386168383099c0e041f784ce07da0f8c26703e109d613384b28493099c15c424784ce1332114c2670b2103ae13380ea80d7099c035422384ce11fa10fc26708a1027e133809e8433099c208420784ce0e6a0ffc267048d076613381d881ff099c07f419584ce065207ac26701e90436133810c83d3039400541e1826e0c520edc3ad07d106e60f78264836f279403e8ad08327069c0cd8a6e823b0ccc0aa407f802e09f416b40658e4e107202fd145014e0c32029c56d228a1f8a027c3e3074100160028e81005a0ee473c4005809e38ec0298dbf00be1dfc74182351cb200b473c8049000a0e448df405f809e147c02987db1d0638ec2c084e90d861b0480a867d0322446c22c849880a700b41dd8e78809f013c016c07f1d023a0c2c0802d1b7e014c03284e700be38ec66e870f202a06443908e5880bf00b43d48dbe80a700b46df87a91c9a3a0c71d80531cf601fc02f8e80810308d493b405f83fe141c02f803d0372139c1ba8cdd0102108493b870b0a9208d433d8ff50d761d7c1d2816d03d243dc1728275023a1bbc15e407f805a0efc6df40539c76393474180531d0201a62c0808080a700b41db8dbe805b00b40eb8e3a805b014c7408d850e1a19f40e380750fb63a0c03482351cb200dc002802d1c9a093c1e682690af2078426186050b6a1fcc021402d9b0a1c3433e870b036e139c1ba80810a0600b40ed85490d2101a602981c700ea1f6c93b4053838e00dc03a8e8309ce0e2c387901500a615e42c3858900d2081c2568e6900fe39640c8c2351a6501fe1338d3b049e00740a4855680d30e142c485871d0649dc11a8e5900d201fc02186430432163203fc2670b7e01b410f855880d3099c2c48587038e39a401882a7051618e41e685bf1cc60b3c0ca40539d0600dc1c5870b200601a473f8053038e01d40028e83095a09a4121824f1cb213e41d98235044645148e38e7c80d33a0c01b838b0e1e40540e3807509ce001403484ad04d2144412790491cb2010c11a860b077901a6741805389ce001493b82351cb20ecc73d82691ff2090c0c98e4c800b3a0c03f8e3b09d203946df803501be01a473c8cdd0e1a19f439480051d021f6c2c084c322ce496c34581e1081a197417e85b509fe014c454400581be03946df807f1c7601a473c92d91c9a000c28883b31cf6015c0c88e69000a4124276406980fe0ee40728dbf1c7600d406f8e831d021f6c2c0822900d2393473d8249046a11a203fc0e5009a39e43d08e8309ce36fc06f903d1d020f042c085c500fe0fac8518e4c8933393473d8469879639620ccc19904d10a2614e8289053e38da188c3110c25114e17e91fc88530d5c40c425984ce09642ab418f831e212c501442189c21c0a209d17d0f4d0f1e1fd828285ab144416a435988523d9218fce3d1d16393c1df81fd1b81098e187836d08fd093600189b4844b139c1124231840a1d8a10cc391088107e68a2826482574074042c0e50b5d013e0268e78808f011c05f403383ae09740198213009e10841318085011a104c1ff80b3135a0f1c512408595e22aac55b8b0f0a9e02cc0fc831e809f00cc1b7825d0366000c1ac804f08422c4a027c00315e6084c55c90f70dc6159c2508b0b0cc2000c55c8357014e038c91d821919b204342e0876d0bd22c141268861218a121c07e823109061ba2019c0031e7e104c09580e502f6097400180df0722013c26b8f65006e0e2438a868f010a00cc58683ff1621013e027925b08531f6411c87d488430dbc0018f3f0156123c0368391210a188c1f4812f0a2d106656292b10a950e8e0598f3e82570e8c09543c7878e2bdc2a781091d050e8e578800315e6153c57b8adf04ba2ad41b78359016628941a48355158e0854891858115de3d7c2fa828f04890d56247868282572bc40018af30cd6097455a8f3f016628941a491571ec22bbc10a91c1158d00ce072841302f60b7400180df02360d54352873f0f2e) (ReplayFast.packedGroup 6 0x27e44df854f13ee1fc4064825d01a22734275806f0c562772037c0a9015e03440d991c103a6219408b837f00dd05f607889fd02ea27e44df854f13ee197c23b81a1069e032412e80d1139a158c0be84eb13ba056c139d1c113e9040e07883d913f903c607882850ce626fc4d581c902ea27e40eb833d04e60c5c21f861b021a0a3c4fd830b0a460b14081431784e6075c07882850ce626fc4d581c9089e1df44ee855906623ad410a89cd04ba46848e6821909d909ce31281d701e20a1433989bf135607243f890fb0d06188c18b89dd0ab217cc00b833104323ad4764821504e627344e990630ff90c5e142833d06da075c0788673137e26ac0e490fb0d0604bc4ee855913ea14a41988eb5182e3bac10a844d139a3bb412e842f017a30fc19940f1a10a03c421e923481e319244df80f106920cc40c989dd0f7e4522078c285062e19cc0789234867b19cc62f92a5017903c632489ab02ea04ac147928f04ae03c218bd10924690a164df89ab039205d44fc89e525420cf41878ed5207a3f7a0bac1d707da0a144d589bf0392097c4e68317000602f40ba89dd042a336475a43ed937e0c5c198834913ba064c0bad1410006023c0ba4317850a19d44fe83ed135626fc1a581c9062e161c81e82bd102e27ea18bc25f00ea19d400181d7251e175c18b43ed80061bf44d589fd137e0d2c0e4814283bf077c004428593ee0a14001890b080227c42b6832d13ca000c48589fd13f645dc4f943d9868a26fa142c9e51356000c48589f713f618dc38087972542147c3f8852d0a5e0f649618609050a16ac237858e87b327ec3388285850a171c4f943c58a9e26fa1cfcae515d60e7c23b8d3103250ede04d9256874b0bd417b8a16874303641548f94805b0a8c14e802c871b161c13a43198db61bc41d24317a536162a18ac1090af50ae6334866516610a860a4850f062a0f94179429f80320534830428d81120c5a125c439000908de0028f7105460a34764414f873a1b8412540cd85420a7c02140b9878a1c6a04bc709094500ee01e8826807300ec01c91f8812b02542188097087230fa04bc0b9012e0254024830f03620cca05cc097009a025421b83ad0006039407384310c4a10e42078725187e08dc09f80cd061e09740a782c10171025e026843708720a9a04ac04d017a10e40728437009210c404b809507720eb405c82a7017a000c07381170cf23cfc07e922b059220ac1ec40b9875a0ee427d84ec812f038c04b80b8848f0ae415340958862025211bc36f0ced08d657b8ac701762ad204ac3ad012a109469884670c9208d43e14095809230d49158d79084a025211ac1e7009d08ce9018dec84630aa4155804280bb01742cf421f8bce46520eace5f1c8608d474b404f8092013a0c8c0330261060609a81810df20c620a7c1f102820e8206cc14f1cd6064471c843701b106460a7804d1cd5053e73a8191029e1604739857903aa40f471c41d589ce36f43c587150d8e39a411c82ab03aa010c72584f1212906460a785811ce615e40728ffb04d209bc71c8cdd0e1619ec80483b71cda45140c88e6f18260fb47259181049e395a0c8c579013a44e462b846d0a9e108a0a7ce750322395c10f8385029e39cc81e8e39007a08c46de915524ee14cc0fe83cd1c9508c60c88e57070a053c1df8e72843f064472b83851cea053c739903d080e38e20c8c1911c72091c0c88e39007a151473a4191843e36f473a84e70a6e08c42a9877b200639d429b84e7070a40ec81e84bd1ce608cc0c8421f843e08c673a82371cd1087e81e8e7309c2361438790151a6639d20c8ce6b1c9601a471c814f2176395c27b80431cd2183411b84ae829f39d40c88e6b0b02137404d838d1c9608c4072903b203a44e425f84f7029e324c021813f043e0ed4734816500be183473883e923c20e1c225874e846336f43e58230832339ac2c084dd1c7201a466e8e4b0e1e40540c88e57096a39bc8898407847239a21e2c5350e561c8c80a8407078a11c42a84247846a39d2038c51b00e2091a0c7c401031d11465fb89b906062b72214c3b9006100760b080af01520dfc1144013802600743f5847c881f06bc87e801901c10e9609a82150b510c4623b8b4283271ccc5398a2314e229ac0c9892318a6265a0c9ca71062229cc53585c714461944398879d0e8619944cb9161242a103c1cc80e514de064c34c918b08de19e408381e724c615cc6bc83c12092110a188c997074a29ca07dc65f01f61e5c18885d90f5a18d43c140fb8cbe1e243d580fa874b0c1451143158a1e116c22e831480ff02d4056807e85b3188c2de80c080ff01fc0174285a41e177a01ac035250d004600886a71a620886491882d12dd07161d281be83730c3c1b6830b058610cc83080e30441003e8c9805500130024007408f8b7a10a4338849321f233d424984290ce243e40478c3f038a43ec1838285061e06e416c4429892609bc142c59d03621a0c87e828488430d741644041808210a220ec041238510460208520878f01048ba439d80821aca0c0c04103010de6020869c85cf01043b642e180821daa16ac0410ecd0ae608084ec84eb13c4103837c83ab00d40fe81d48383039416e80b3015e02a40e0827508fa18fc62f92a084eb07040598275207a12c471682e704ba0bb4100c379046e080213ac0b305ce)) (q (ReplayFast.packedGroup 6 0xda49378bb881230194824850d0866003427c84f12466425400c910908760efc1d983b90c0a03240f381b91e7e0c3c097868304ba0284164822b182e0d640bd800903fa024c0c18153032602bc09e872480cb161c29680190b12019413a401192d625bc04885c700221a62048c97512de1a9c0d38090819317448a2826d07ea04bc05040658b0e162415e806d0329015e03280c9086e015a064c0030b56147c04a803100a607746b7821100e5019670884f10a3e0ee41d990951c0e38246f184e700ae01940648627070e01bc790870b034e40346ca40658772015c1d98e111c0a06648a2903d067a373c13782390a81015e03283e500ad019621983e880af38441f4809d1c0e139c70684f1207a373c66e870f202a015c00c8e050552184406e829101b20ef42998dff008a37dc1e68645000d015e81e84f102ae070c25a85430852429400680650dc900a614290cd00ae00a209dc0b501b615d40a386cb02760f940b440298cc60d449659215093e171c26f91990a0216b43b9867d0cf61aec014875f0aca0b9a162c39101290ace0b380f6836b0db40da429b86da0a1a14ac5890719088e1a68222851f168c5bd424d81f2106c3a9421184221b343cd85dc843326543e2899083572f744b5840517b504061b6810082ab059c84440c18056030417e89b4818306140608b13069600ac0aa893b161606ac10c8751160908660aa8685035a11920c8c6af188503060aa8685003205540608185145a0d24585801902aa0304516802b08f62c1449d913b08022bca060c48f04de09a40d8867318ae0c2c1aa90fd210a1bcc83082190b7a17cc0608c9320c505561478a2d02aa2c4c1268b0b24c200aa0aac15515b219cc14a8a2d091a124c20781910166045e1d48116852b055456c8185049a0d2408492a5011a00120aacb0b051e0d8495490bd0e021c1435286af0a8e0a3c516815504990a3e0598ae6850b06943f38ca684f701f41a4827b02120e0a12ccb0f156e02ec5644185967e0a145b18b5b16c2271c0c2849124c2044a0c2c259050a2d8c5ad8b610cce2d444e381a724c216d42298113231a06141bd86ed0f3a041c238839900ea1d0c5ab86fb22c2357c85891fe84b32d8412c89c6850b2d844e38259051e2cc41428b57091e2d844e38b5b16a2006414a851f0722199c0d381e30eb21fe408981b121fa0e4483080b5210a0fa405683d30a2d0a561478b31050a2d5c2478b5b16c2199c5a885c7138e069c8c581510d32041c1cc8473022602cc04c880d210a0fea147cb5b16c2199c4e381a716a20c0c22a870107221e5c0f1851f25950a165ad8b610cce2d442e389c7034e046c339848d0226042417e92230b56169a139c1671161019603286a284b30c14556411985e20462124c8210fa5048e0918286844b0bf401541d9836205040b38168839b0dbc18741ad8722063e24190d4831b02541e0418b87e20f1a0c3c6730889059e005816702be02cc207824902420c2a0c2d151212e4af20c1ce471c6a001471b8e3f06260892000c0010086001414a8e648003060c7bc82ad0001060e149829a825b0614096413d831604f20bec0e50f6d033606685e0829b12f40a64035807a00d2051c18d0145008600f802082eb0b5c1be413d827a0cfa0a6c4c905d1028e0c180a2828f0bac4234145920a063c216410f879e143a081c3cf028a0734224839707d103c61598ee2819311d45a0402b961a00ac0788ada805700ac58a80c9145e040c5888003127a2abc1a7881304be2aec062810f159a486418c86aa821f05340878146829b040c5888003127a2ba40158b15019228bc557840115ea0d3c330818717120b4a0a3c1031622000c49e840115ea19d40a3805f07661eca0a3c02b162a03245178aaf069e198430082d2821f040c5888003127a100457a856d0cea076412f804b021e13ac12c8371082e1eca087c0c900562c545178aaf069e19848e082d2820700ac58a80c9145e2abc1a78661102606842a7835f07fe2ba40d98af50156097406884eb157602c405d815b159a2c1c19083cf0c021cec24240f1819200ac4098b150f7228ba015caaf01e200ac58880c9020611bc20f8ae9218e166a081c02b16220d7c078802b0ae22c440648a2f0342040c3b084aa82071c1c8658adb0ce604c4019825d01a213ac84d81b90ef903c65748aaf00562c440788adb020644ec2cd4103819228bc0f08b0681e32b34557802b16220324517835f07fe2bd412e913b1576043c583402b95d2000c49e832b0ce215b441f814d00560432064c83f01e2040c5888003127a10045748af5220a15b40a38b15092a19c4196826521f205340ff852f0191051e0818b11000624f42008af515d203c456d81ad155e14f438281470eba2c1c2388090820703c42bc810304dd03c6081835f162203c445d410381662ba2078cae9061e000c49e883f0362124487e80b5015a1004017910515e903261eb848107560fe2037c0f113fa27dc03789e50192064c8a787b8819303c44fe817513f20f144fb80c9042601bc4f28103217a1bfc36b823f137d03260ba89f901e227f41e281750e3e01bc1b489e513ee03c44fe817513f203244e689bf068a1b5429e89dd0dfe1dc461482728193036c2ba87e1019206bc05780a900e2079a064c1750b6101be0ba85b102fa064c07889fd02ea) (ReplayFast.packedGroup 6 0x3946f784b1004609741008e2c8047000c1b1805d098e151c0cc80230baa1142064c0c901ca034e0eb8dee8193075c07280c9058a20ba064c0e509a6097412780830006061407880e114c609dc15482ab166626f48c68b2c8177079c320813125710296057801d0c2902865188a1b0176287a049c0e501be034c2c08e0f1e4a311c7cc40758606024a034c0e501be0462027cdef0022013c70981691bbd013e79480a4809303d4050403d81de38c2013c143004e00f470280111c420abc1598004807b009c15281a4804f012401e81b9004e055400282af0b8501260168e1f0b02071c26980c10372009c0748e05007a012404d804f0192099412783f908fa051201ec02d1c3e16040018185000600b470f8581038e00f403a928f018100f600181c709a60302013ce1f1c2a00f40dc802d038e1604034838b1bca1c3c1279015037a322c29980270c0a01d470282a50fe638820dece15007a00b40348de50b0206e42849154837300b40e38df90372385401e8e1f02f616042a2407580ea06f20dcc3bb0b860abc12541b7854600120d2c0111c4105fe0bf800323dd05fe842862500220cb20b7c99b060a0b8a04cc491182e0264601408fa282023c3124029834a329c38087970e7e1a9438390cd00fa00a20b6c3cf08d60c820b2c2c507810486072818c82333e6c7d38f270d023842069c0e51f363e9c7938e11040a034a07bc00302ba030411a83ff04b1034e07280df1c22311c79340b981ca097490180ec816f099c07b40558776374404a83e707c63bcc77783ad077200b42c084dd1dd63ba42db80b918d500b601681e900a900b602a80d303ae3bc402a83bb005a3eba02acfc70232015400281d7016e3bc208cc43900ab075c7d7805509a64a3c08c9055078104660eb8ef11ef20b2c14c843b1f91034e0448f92816f10dc1578fc881473fb41e040559de2015493b4067a1460f0202ac17f01363bc402a804505663e4c14582a51ef23f242c980a3000e04841149089016e023c3f990a480ab3bc400282cb05460abc0518f931f92167402a91b9045101561518f93055e3f240e48055214a150c3f9808f017a0edc60640558f7e026c0e2836d00aa08b40db826a80ab07141b6809b09d2090c1278f3300ce10f40b28faf004a44e493291df1c3a034c02a406780ce10dc7d7406781360e1466e870b1fea04641f49075061201560b68fb5056e09f40f2806700aa387208cd1a1235a499470e82b710b101d6127814901b901868aa853307be37ea00dc23d02dd004e45d83b503f2000c009801b05ea0bdc30c401b8006062400d801300c214f437f86d7068a0efc1dd805100b21d2413286410ede084c11f823b1f1a3e4c0348f1e80c3000c1df80610f4a2fbc5eb840112e90186009801b0f520ed40018075074a1244005924b054e020c213806080eb0efc00c81fa80270efc00180190bca004c0fd81ce8027000c2f280750c0a06e490781190912004c0e141198c0a01d400181b9241e08242f28189002607fc2008119170907fe4a981198b6a04620e7cbc112ce10045e2401b9176073c1df8019003607ee196849506b5006e00181fb039e006c009c3bf01d2004c05a8c70803720140c4875b05b619a41b1836b0e021e5c2da801a83f70ed40fc401ba2a2006c58e41cf877e0ed416487ed03f1070e0c48209037204645c341b992ca443c5e141b7865a1fca04fc31b013d06ae1dc8440834f171c20e419984320fcc252414f86ae053a0cac35701962e44370839c83070ed41d690a3006105be11b828901b20aa41498ec682d307ec6f94163a406433c0c6415f9556153c587415388964afc0cb8473146104f603781090325038633682b91665021e1ea80110f0d01ae1da800b010e0994067806a810f002c071813c80d7090c043816302be011407a806b005e03840e783b3015a02741d880950e2104f60d880f502be006403580e1001504be1c886a081bb026c06e412787c6025206ec7bf04ca14141b7810c81ab0b041b6836f05a1032633a87bb0b15029695187b48143059c91f40438142029402182ab1b6d029615482ad1bbd02860028373055e3742049c2ff15a501de03782f90a7101ce4ce89df1422273c2d189c480db0a0c2118223012d019601c8e3c80c3017c03b40118032004426484cf052a0032008c0112161015e18a8112802310cc008843707d2027402b84f1076601b400c806102de07fa030d23309f209a41379145025e0f8202bc01109e2000c1d98057086610dc21385bb096e4124919909509f219bc28683e901560f8403b812f0f91015e00190a680230ecc032801100ae02440398061228a014c13640738022019402b809108660a7c0394091a54a4a8202bc01100ca0ecc27885ab0a3e015c001923303ce0ac4952809280af0044032805718ae02f2039c67300320ecc82485d1029a0354052405780ca0efc02b85ab0a3e01bc1b4807300fa06dc937802a80e725cc9378960802310cc2138065077e0244001852d00a600640398d6f00de13c42d5851f060a015c2ee807d0f3a1d74008409180de10ec25b84f909e248cc8248065077e0ecc2d5851f0122079c1588f3f060a015c06c812724de2ee412e82c9207a15f2048d13f0d0a17440d58627060a05342e385db235e17e43ce897512de064c3ae80c280cb019404890a68127)))) (q (q (q (ReplayFast.packedGroup 6 0x17e339846f008e02042378047015611bc33986230bea07ac3ee404781ca09743418cd903ae19cc007922b02c6189400880710841003e023800f00be11bc5758ae5032611cc57185f520c201ca02fc00f00462a8c02f808d00de0a040c9405f801e008c16e8ae50c122b42007c047004601cc0d9825d00be0dbc040808b15620344275802303ae02ac07280df02f6305c1f382a1001d022e039805f00460dbc04081ad00e9020604092350a261892040c48f00e3034400c814d05b1011e040808b14c61814023807508de000c060802305ba087c00c809300e213f423b8ad701221e3410987010e0a1a9435791c1023a2b22049c103072a063a040c08b0c0a0202045c605008e01d4001825d00be034427591c1035a146455184191565017e0198022808f008c02f809b008e0974053925502d600ca023c6050116011c040408b8006030401182dd00be084c5318605043e02442a78a06808f000c060802305ba017c1098a630c0a087c04883ff0136197c0238a2115a6056c071808b079e2b52023c047004502463028ad71556057c36c878c80bf039404886050046037c0eb80930066017c050817b182e125c1f283e70a1e003e043800f06b1028601182dd134a0454089405f8126097430280030182470407b80a100be089c19d8a9e81430284089405f916e04cc09a805f1589024e12e80030182197c30289b314562aac0af819b069e09640ad88dc8123008c16e8a6301222b5c51583470f1a1c143578c3702b22b2409b88dc8123024413240818102008a048c605043e000c06083ff0cbe181401182dd039618245108ad322ae1f840878ad481030b740e5405581ca009c016820b00a901de011825d1916196406e4073861e008a02fc48302d9011e16e86088047008c81e802300220a9c0238023002210d42dc405b96960ffc5ae4047808e008c81e80190022000c0668fe3008a02dc00689d8808f11bc01180110006011c1dc805f05920fa405580b3207a01cc12e8187014e086c00691c100b501ce23780230022189403b8023008e017c164903d016602ac05880030022086c00c800d0cee01cc02d4077804611bc023805f059240f41dc83e900060574072853b0a16097484781a2808f011c02f80031e7e02cc0588023207a0044422405f80be008a03ac1531612065c581406b8a4e0fa2023c023207a0ee423780e5008e0fa403592af096a020a039d0310296195c114406b88de008c1dc804707d202cc1d980e3002201ac93a81e718ca05ba035c003004613e4055846f00220f84035818700d60974059800300ea052c039807701020c144cc847713fd02065b88b9f0406301a03bcc0b060a2812039c07700e60c140348c2c80ef000c1ff8077185e0c1450a407787fe000c0348477060a267a03ac01901ce008c81e80e50452104c22b804f255a182c177406b8006131c180854680d301a4548828f175101a6001847707fe2a5202fc3b30175011e001804700be0ac4011851f000613e40348369177248042e3805c80d3008c81e825d0af9017e01183b3207a017c041405d8006203a023c06f03820c14048884280470394035825d00ba01d406883430782480c1d483990366011c05580b10006008c06080690fca26cc4c889af005e063c335811f1362269c2e687f880d30394035825d00ba01d406883430782480c1d483990366011c05580b10006008c06080810cd601dc4018a27005e00ac08f841500d10206072806b04ba017403a80d106860f0490183a9073206cc02380ab0162000c01180c110762bec017811f005615c44118069812601a4272837a80ef01d4072805d01a20d0c1e08399008e000c01180c10cd6063c03b802b154e2aa490a91070ff101de072806b00ba01d4068834307820e640238003004603040c7802b254a19ac03b87590eae1cfc3b892151602042c57c407781861fe4584407580d601740018023018203940ae84fd00e20b14015857107820e6403a83ff15da485439e875501864a9457b407580e2066c00180c104ba202c5788ab715f60d5c065811b242a171c3a087450e860b8437083790bc62e4487b81331592084c1924071800603044d683ff136501ae0018023018201ac0ae8265048601c407280df058a0f0485180930a9a341a038c003018200ac26383ff00ea26b2035c0e7008e017406880e506860f040c783a70162000c01180c104ca4ae423c83f9028e0f441f280ff01ea45943fe821f03760ca47ef404781ce008c0018f3f008e032402540478046000c02e80950182011c3c3806b0126008c02e819315ca2a8c0378003018200ac04885d515d501ae02e80bf008a011c01180e5031a000c79f83a72456025406081f50e42097495080f1074216047a980811f31017607281af00d602cc038805c80d7008c00180d10745017600180230182039405980951e7e0f041d4806b106602940eb878700ee024a011c0e5004606bc02e80a91bde006402680af04ce007481d91090982214a054c0230152033c90180d28153008c0d780e5016601c605780a900e2063202ec02300ba034e0598120819319041b892b880bb03947f680d2804703940648023005a0834013402381920174070802301ca0974901816480bb032402e80e1a54a085a02ec0c901ca12c400c802303660dc431f805d05da102c094405d8192) (ReplayFast.packedGroup 6 0xc0364145800609320a1c003036901fe00188148033006403f413380320b3a096c003025904c600c8306825f000c131400b8006002a094c00310b5049600183f68243000c0c440f9800603e208fc0030441047600c83d2812f000c04b40258006009208cc0030835045e00c8726822b00643fe410f8006175a086c0031a8d042e0018422820f000c2e8410580060a0a02cc00300b1040e001868481ff000c09240fd8006119207bc0031ff103d6001880c81e3000c91040ef800642fa073c003223d02f600180bc81cb000c13740e3800609a2070c0031229037e00187d6805f006401740d3800624c2068c0031235033e001894e819b000c4a440cb8006240a064c0031299030e001895c817f000c4af40bb8006241a05cc003123d02de00189508167000c4ac40b1800625ea057c00312ed02ae00189188153000c4c340a7800625f2052c00312fd02860018984813f000c4b94093800624e2048c00312010236001896a8117000c48940878006243a040c003122d01ee001898e80ef000c495407380062482038c00311fd01ae001892c80d3000c494405f8006262a02ec00312e1016e001890880ab000c493404980062492023c003125d01160018956807b000c4b0403380062602011c00312e9007e0018982803b000c49b400f80062442006c95b000700340d780230006003c03781d7003201cc12e803d008a011c08b82b1059200cc2e3801f003a058402481f100ee2e340ef8b6c803f003c0068023008a011c08b80330592007c1b780e504ba075c0b3800304e6336417284ed002203b4851835c8093039412e8019004600340eb81af05ba11bc00e81610d3207c403b851f06b9011e00c8023001a059c052830a808b0034011848703b100f6007800d00e6097400c802302ce01bc001805d17be2f6c5ee8b6b15c20afc5c5801d014a076408b400f81660036011830f0046003c00881d704ba00f40069079086a0b04276400d8046003c185800d036600640eb804509ea00440718023009203f4276404581ca0ecc7ee403d801a09740078011007a008c0eb82b300d24592007c00d03ae02ac01e80e504ba003c022823303d609e2022c00d03ae039412e800f00060f9c13c9203253e4a3c21a8045030a0d7411c8c8b252614cc01d87ff086618343e94045801e06cc072825d004600341f382792406011421a81d7253e160402380dd0ca6087404f82ca808f003c0728023001a075c12e83e704f2480c94f85830b0206cc022839905ba0d7422f804702a2016a023cb4507fe2d3a022c0e5086a038c0eb929f07ca02ac058800309d605ac39d835d090a06142c082ca801b039412e800f00aa011c06881d7245613ac0b1805f092e4704006928f06ba044c5a1833b1645003602a805f092e011c0358229001a0114215905702f100360d9804701a2015402f8003001a09742758497238210cc0eb830d09d901ae1d9826080bf011c072825d2456058c0eb8055007a003c0018ded222a13e402f4069820a0ff202fc0d104ba13ac02f904323820cd202fc3b324c5011e023803d01ca0974007800303ae48ac1648163182e37b427c8c8a80ab19cc02a805f00e2189202fc673086648d430f85c902d501560eb803d04ba0b24023868319b2305a023c0030e3e0b2433c840d050100f6237803d008e00f412e846f0ce6000c05581d1003218943118081002217cc3ee8517072605d405c8625002243ec84281db0a3900f602f846f04ba000c034803d015601545278a8f1526153c035913d033a18ac52d406b80be01544ce803d0156008c072806906de075c237825d001e000c06f812f00d5015601e80ab00460394034836f03ae017c237825d001e000c06f8055025e266c035c3e9014e05ec1ac807b07121c34394840907d6145c69583e1021a13e40a4835c80ab008c072836f08de097489e819d010e0d3c0358c6100aa480c13c406b88de0394008806b2216182c1b9406b800613e412e81b3004613cc2098149021e01ac1cd4087975602345be403d801e039403481d700be097400186a11e4248ac0b1929f2216004427c803d1916183c8e08bab066e2a4a034c21b0006061402f806916be11bc12e82c9227a197c0078b47164a15842f5825d16360d5c01182dd16ba2d3c29181a680d306b459e405f88de003c02f80690032021c10d811301260c42043c023001e017c03480e501a209742758087094e11bc16e83430116064c1f483cf13360b8c3ef8523023645ac96585c702a2041c3ce83990e8609e422380110b95022e072800f00be01a4068802304ba13ac1a182dd08ee11cc04591c113360b8c608810922d5022e2398477001e017c034801908de022c5cd8093174d022e00c825d066e022c10a8b6f01262de2045c0d103ae097427581a9001d021e0eb80d107d6039400180df030a05ec1a180870bfa0d62034c4a908de0974001808b015602440c284b9033a4704034847718122e0450a8baf026a065408d8c1a80d3008c04581d70006024425c80e5030a0974055846f033a47040bd82dd14a2297454b8a7b17220ce410a86df1d6a3d843cb820b0c16177403440918116075c055846f04ba0ffc0488113149a29f42a7847114ee44f40ce862b14b102461ff846f04ba11dc2398b4d16e630040ce91c11742023619b83668117000c33c847722b1)) (q (ReplayFast.packedGroup 6 0x4c00581b1007600241288253013608bc3f982468013038c01f81d702f6009400482c506b2002c01a80130072090c01d803d0f0e0d741c783230e164694016403d807e0094008807f01fa042c1a5837280370dbc00d403b81c6049c1fc8089020d00e601290f4806f09540df4025806e038c00882c500a20094388402f816a02b4017403783ae0214071800b04ae0954153836f007500960eb8051004a12d40bd402581c6095412b8085002600941f1800b096a00dc041836f06da00e4123820701460b1c19381ef050e14fc23180e70c0500e60088246806f00dc10680c101c60954042802507ca002c01e80fd0b0205cc1e783d10072045403a808f05463c2201bc037004a021407183e5096a00f41b283e30072019c1e783d10f8e07bc08a82e309aa01d201ec2dd003500e616e8056806f0b740304025896a0214071825704aa00e41b7809d017a043c1ee8037004a0bca01cc085003602f2014c2f90449009639781d8803706c4005801303ae0a9c00d843321f9004e00581d7004a004c458813f092210cc04380e301b6041a012c013010222c2009c0e3021a009405e801301220a9c1b6836f0051004e07180bd007e016c1628013078200e40b780f507f20f9401e868901a500f610d8ded059a415404582ca80730b1401f80130782038c02d80bd00720fe41f2803d04e20d241a581c90242268c023807d00d900f60168099018201d401e4099805a072416f8ef30b0205b201cc105021603f41a790a30071004e071805b076645140094091884e1342047c011058a01d42198e891d2a390c6e1824124ee394407b81d4811705bc089821b052e09c41a6852316c9021e276830b05860a6a040c433054d01c654984050241016e2fb800320c100a68e0814b0f7e09444308122804301bc0b7815b010e050401081550922025c01483e9015a049c074847100e206c402d816703ae04ec04c407180e2056c043814102de00840aa806f092200a41f4812701d211c4304812e80e30b74042805b810e05040b7802102aa01bc2488097016a06c487e811d0c82317a010c15b00de00a401080e90cc20d3c8ab402183c204bc239848f06921a0c6068c4302c60f0c0f9400f80de022c010805b011e02040388087001e04dc66d80ca811f021c007808100e211cc0454021819602040388087001e022c23980f9004202ac1c8848f181a1a0c1e180bb21b61d1c82f4021810201c4043800f01c20d3c0108c28810f025c0d6806e810301bc040800f035a025a040c081010e171c04780ab0b6a022c07085e908e202443d7875d257a032c0b8834b09350246045808f015611c42f480810792032a047c08101c2023c2918090811f1bcc0088493011e02ec01683310195039e24784d90b7a04c206bc3910ce63034247809d0c3a17c40738025225d022624a812721e10166291831c807f021407180890256014401f812d00b205f406b81b1024a0dd40e98696824f1bcc042848d18ae06c42199061210a05dc09380b502ce1f7442b811c82ef1234339852882eb0304515840501a101b66ed85811bb9004e009806c8183004c060407f802601fa0b7c013030905b600984b882d7004c41440978026025a0b4c0131021042e009810a820f004c083410580260412081c013020503f600980fc81ef004c07b40f5802603d2077c01301dd038e00980e281c3004c07040c38026030a0b2c01314b9058e00989e082c3004c5d6415f80262e92057c013015d05760098a8e82b7004c506415980262dd20abc0131745029600980a48143004c0504077802601da0aac013133d054e0098b7e80bf004c02f405d802601720a6c01316d105260098c18828f004c528414180262822097c01313d504a60098a828243004c54b411180262f7207fc013173103a60098a1481cb004c5f940dd80262eba063c013151102560098c0e810b004c0724029872201ba00cc7d3103a0922009c0290032004c0be4019829200a40428019007e0734097858b203a451c2b4814102c20f8407f83e8805302540a4802880770db412340378076096a014c029058a00640334029812a0064014830f012a075c94f82c50f0e03a40bf857904be037494782bb06ba34cc0638781086a1c4c01a838f063e0aa4949402980320b1404a81d70f0e03a40bf85790222097c06e802906b205ec00480370ec6311c016834b070104461878094818f00a46308146812b031c04a83b9075a1bea063c1d700c200640c183c080c3004402bc00b054d014e00580d88097002c06c804b1c260ab4013404ba2121e4201ec5811f8500e6146928e80630d4c0c0402987b6034a010c1910f5d006600c814900a5006616287ed061e1fb4090856d0b16196c0bb832d0af204a42138433029a00640378029007a0e7c03e8177001615b401085790096031c1e080311c22381c1e59109017a1f2c0ab8d3100c100660a6800b01b21fb40bb856d01d20cb40108579056a075c06383c1006200e47f683cb00ae00640888f4d1f2a3e34041854480af0cbc0418056829b1fb410b41298016075c153403d813e023401e81e3222100a60a68bed118a2edc4608bdb17de00a4094414d8c1212ac5dd8bb303c61d620a4c011035504ce016820b004d0196842813280770c9c0fb4035807600d40324003800647ba047c003011d051e001880480db) (ReplayFast.packedGroup 5 0x72014c00500420aa400482c105660072010c03f0265007601f81c7003900260058008803b0084105881a801300fc00480d90552071c26987ee80130a740db400580560014042801d01a20024069401d880a0302002c005003a004c558401d8052040c016809301e20304069854f069e038c07e90c900c60072016c0c100261a22002c103010a0014015c013155500161aa80c1000a002420280d2800b002c01583af000900ae014810902e900a600989a48047042417e80528043391472981fd1b89007e1d980e3228a03d200dc2310f9d004e04280038026000a006c36f0201000e00d8009001a000c00f8673048a00fc20282c501ae003c09e808d18b2027a00fc00d0b7a10dc21980110ce600240129061026201942fa83a70fba02f2001c01f001a002401080030c490086010843b0502041200fc0210036007c0d08039001a008c014814900be058408d80c5066e04d410a802a80530d5c333802902ae030c08d80c50f3203fc89d815e8053068419b8135042a00a402e8111018a046c015c0310c62053a014c135227612ec08d847b0129008e0a9814d02b20cdc09a811b0975007e0068009007e064c89d848f0722035c1f480110b7616f408b80ec801b006c004811902d2007c0068021004600e4014816500ee04a40a385eb0672046c2088193027206b40634029869e181c23b87570d5a310c82f80ff035a057a011c1050c0e1d643aa87570e7e1ab401180a500be030c05785c703164852011c47720be05aa006c01b080a006c0048119003e153c1ff8169007e003c0118039001a01cc0358055017217ac3ba8029023d00362a7834f033e018c02281ad0019008e059819f0091007e00d8169001200b4015803b00f600cc2e3801f07fe02c200fc169017e008c01c81ad016e0fbc00f403b803600240b48405005b048406e8337026a03cc072816d035a042a015c00900e2011a014c5c70ac60d5c02082d50e861e1490a85850732147c37d401b805600a45078029003600fc054801300fa009c19b8ba8805700ac014c01b005a00a401d80c0805300b400d8029007e00841a7854f03ae0094885402d8052038c0378a11091e1a0c01c80968053006c004803f028a00b401e866500a22bec58785c7023619cc08483490052488c82585ab026e091458140518cca0514291830504f6029c084918a807b028413d80c0805b0d3c01680a1018201f4013402d8cba0d3c2a7803b0a460c1401380fb00fa01e42d985ad01be00b4053403b81c6024c295840315ca2c0c8648af0805b054440385610aba157c1bb401b80122674004806902ba2a045158c531521002600d80e303ae))) (q (q (ReplayFast.packedGroup 3 0x71200ac1d7001600460028007251e006c0218019040a0ab47194009800e4a3c165880905260022000c01100160c3c006843300020c3c006800b086613b40a1862d058e038c002802504aa0a1c7fb816f0226005400b8523068227241118b64802300448848011061e18b41b7836d009a002c22180e3058e095412b8327050e1184075401180160c3c00682cb000a00940b7852301dd003606a825504ae0032004cdb7040a38ca003c00b000a001c39680090022082c31d4009800e00fc01382a9052236ea003c2c50026007c00980e3007e0024042836d06de00140108029003a001c13f8257103d00761548231006e) (ReplayFast.packedGroup 2 0x5ba003c9c5019a2aac03e803f00960c145ae4005800e083a000c03f03ae0b14009800b010a0db4000800500120042002c00b06da0034002830b09da0b2c21990fd01c605bc0f68523005e2d02000c30f06da0b14009800b00020054004c433000a001c0eb8035253e00249498c610f2614cc29b82bb214a)) (q (ReplayFast.packedGroup 1 0x33c62b81130192008c0074005800e034c0b780c905f6148c2da803f0bba1e7c367800503ba013c81e910900b1001e0038001803e0002003c007080a) (ReplayFast.packedGroup 0 0x85000600040428007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25918 : (runProg 6 (evenMask 217) (s25918,get4 s25918 0) p25918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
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
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h70 h84 h86 h88 h94 h100 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4120 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z978,(R Z5033 u76 76),Z978,Z978⟩,⟨(R u40 Z2039 40),Z5831,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3166 127),(R Z6816 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z164 u36 36),Z4426,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1283 u90 90),(R (R Z5179 u107 107) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6131,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3324,(R Z7125 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4734 u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R (R Z5302 u84 84) u107 107),Z1412,Z1412⟩,⟨(R u49 Z2597 49),Z6319,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,(R Z7263 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z741 15),(R Z4893 u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5507,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u40 Z2871 40),Z6616,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3816,Z7596,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4180,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1045,(R Z5062 u84 84),Z1045,Z1045⟩,⟨(R Z2135 u107 107),(R Z5865 u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z3226 u94 94),(R Z6838 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4518 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1301 26),(R (R Z5197 u84 84) u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6172,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,Z7176,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z555 79),Z4756,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R Z5352 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2656,(R Z6444 u118 118),Z2656,Z2656⟩,⟨Z3663,Z7333,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4919 u76 76) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),Z5686,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2953 113),Z6692,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3866,Z7682,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4250 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z5085 u86 86),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u106 Z2182 106),Z5964,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3250 127),Z7047,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4605 u38 38) u112 112),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1369,(R (R Z5245 u84 84) u124 124),Z1369,Z1369⟩,⟨(R u113 Z2527 113),Z6212,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z648 79),(R Z4788 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1513 26),(R (R (R Z5388 u38 38) u86 86) u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2744 113),(R Z6519 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3721,(R Z7395 u118 118),Z3721,Z3721⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4944 u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5731,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z3018,Z6738,Z3018,Z3018⟩,⟨Z3970,(R Z7727 u94 94),Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4300 u86 86) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1218 88),(R Z5139 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2340,Z6027,Z2340,Z2340⟩,⟨(R u63 Z3267 63),Z7081,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4692 u107 107),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u26 Z1396 26),(R (R (R Z5279 u38 38) u84 84) u107 107),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2544 49),(R Z6250 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3540,Z7235,Z3540,Z3540⟩⟩,⟨⟨(R u70 Z706 70),(R Z4850 u38 38),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1606,(R (R Z5415 u86 86) u124 124),Z1606,Z1606⟩,⟨(R u63 Z2814 63),(R Z6562 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3764,(R (R Z7442 u94 94) u118 118),Z3764,Z3764⟩⟩,⟨⟨Z923,(R Z4999 u76 76),Z923,Z923⟩,⟨Z1923,(R (R Z5806 u38 38) u107 107),Z1923,Z1923⟩,⟨(R Z3097 u44 44),Z6764,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4130,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,(R Z5048 u76 76),Z985,Z985⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5836,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z3191,Z6820,Z3191,Z3191⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4466,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u26 Z1289 26),Z5184,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2382,Z6139,Z2382,Z2382⟩,⟨Z3351,Z7133,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z471 26),(R Z4740 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5306 u84 84),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2619,(R Z6343 u118 118),Z2619,Z2619⟩,⟨Z3620,(R Z7288 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z746 79),(R Z4900 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5606 u124 124),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u88 Z2903 88),(R Z6624 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3828,Z7631,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4190 u84 84) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R Z5068 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5869 u112 112) u124 124),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3232 63),(R Z6861 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4532 u107 107),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u26 Z1305 26),(R (R Z5203 u84 84) u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u40 Z2469 40),Z6184,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3437,Z7180,Z3437,Z3437⟩⟩,⟨⟨Z579,(R Z4764 u112 112),Z579,Z579⟩,⟨(R u26 Z1501 26),(R (R Z5364 u38 38) u86 86),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2672 u36 36),Z6456,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3690,Z7342,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4926 u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),(R (R Z5703 u112 112) u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2961,Z6700,Z2961,Z2961⟩,⟨Z3875,Z7686,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4266 u86 86),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1151 u24 24),Z5091,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2214 u44 44),Z5984,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3254 127),Z7052,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4616 u38 38) u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1376,(R (R Z5254 u84 84) u112 112),Z1376,Z1376⟩,⟨(R u113 Z2531 113),Z6224,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R Z7216 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4795 u86 86) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1517 26),(R Z5394 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2757,(R (R Z6527 u94 94) u118 118),Z2757,Z2757⟩,⟨Z3739,Z7413,Z3739,Z3739⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1894 u38 38),Z5751,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3025 63),Z6748,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3990,(R Z7731 u94 94),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4308 u86 86) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5157 u38 38),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2344,Z6104,Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R Z7107 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z406,Z4708,Z406,Z406⟩,⟨Z1400,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1400,Z1400⟩,⟨(R u49 Z2548 49),Z6264,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3564,(R Z7239 u94 94),Z3564,Z3564⟩⟩,⟨⟨(R Z720 u94 94),(R Z4868 u38 38),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),Z5451,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2834 127),Z6568,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3771,(R Z7466 u118 118),Z3771,Z3771⟩⟩,⟨⟨Z941,(R (R Z5008 u76 76) u112 112),Z941,Z941⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5810 u38 38),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3127 63),Z6770,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4148,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z995 u24 24),(R (R Z5053 u76 76) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2095,(R Z5856 u107 107),Z2095,Z2095⟩,⟨Z3197,(R Z6827 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z212 1),Z4482,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1293 26),(R (R Z5188 u112 112) u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u106 Z2392 106),Z6156,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3365,Z7148,Z3365,Z3365⟩⟩,⟨⟨(R u106 Z503 106),(R Z4746 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1447,(R (R Z5310 u84 84) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2624 113),(R Z6408 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3637,(R Z7292 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4904 u76 76) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5648 u112 112) u124 124),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u49 Z2921 49),Z6660,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3847,(R Z7639 u94 94),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z35,(R Z4210 u84 84),Z35,Z35⟩,⟨Z1075,(R Z5072 u84 84),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5886,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3238 63),(R Z6883 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u70 Z286 70),(R Z4540 u112 112),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u26 Z1311 26),(R (R Z5207 u84 84) u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2514 49),(R Z6190 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,Z7187,Z3458,Z3458⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4768 u84 84) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1505 26),(R Z5370 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6488 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3696,(R Z7349 u94 94),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4932 u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1848 100),(R Z5717 u38 38),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u26 Z2972 26),Z6708,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3879,(R (R Z7695 u94 94) u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4278 u38 38) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1158 88),Z5099,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2302,Z5999,Z2302,Z2302⟩,⟨(R u127 Z3258 127),Z7064,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4630,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1383,(R (R Z5259 u38 38) u84 84),Z1383,Z1383⟩,⟨(R u113 Z2535 113),Z6230,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R Z7225 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z678,Z4812,Z678,Z678⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5405 u86 86) u107 107),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2774 u38 38),Z6536,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3746,Z7426,Z3746,Z3746⟩⟩,⟨⟨(R u26 Z881 26),(R Z4980 u76 76),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1900,(R (R Z5792 u38 38) u112 112),Z1900,Z1900⟩,⟨(R u127 Z3062 127),(R Z6753 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4018,(R Z7766 u118 118),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4326,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5162 u38 38),Z1235,Z1235⟩,⟨Z2351,Z6112,Z2351,Z2351⟩,⟨(R u127 Z3292 127),Z7114,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4716 u112 112) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R (R Z5288 u84 84) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2569 113),(R Z6287 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3589,(R Z7245 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z729 15),(R Z4873 u38 38),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1655 u94 94),(R Z5486 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2846 127),Z6587,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3791,(R Z7567 u94 94),Z3791,Z3791⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5021 u38 38) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1983 40),(R (R Z5814 u38 38) u124 124),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3151 127),(R Z6777 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4086 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4170,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R (R Z5057 u84 84) u86 86),Z1027,Z1027⟩,⟨(R Z2107 u42 42),(R (R Z5860 u107 107) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3203,(R Z6831 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4502,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1297 26),(R Z5192 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2401,Z6166,Z2401,Z2401⟩,⟨Z3401,Z7171,Z3401,Z3401⟩⟩,⟨⟨(R u15 Z518 15),(R Z4750 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,(R (R Z5318 u38 38) u86 86),Z1471,Z1471⟩,⟨(R u113 Z2635 113),Z6420,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,(R Z7305 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z757 79),(R Z4913 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z5677 u38 38),Z1765,Z1765⟩,⟨(R u113 Z2940 113),(R Z6668 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,Z7649,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4234 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1094,(R Z5080 u86 86),Z1094,Z1094⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5958,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3244 63),Z7041,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u70 Z295 70),Z4550,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1343,(R Z5219 u84 84),Z1343,Z1343⟩,⟨(R u49 Z2518 49),Z6200,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3464,Z7193,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4780 u84 84) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R (R (R Z5384 u38 38) u86 86) u107 107),Z1509,Z1509⟩,⟨(R u49 Z2719 49),(R Z6496 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,(R Z7360 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4936 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5722 u38 38),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2986 u42 42),Z6732,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3884,(R Z7704 u94 94),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4292 u86 86) u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1171,Z5130,Z1171,Z1171⟩,⟨Z2326,Z6019,Z2326,Z2326⟩,⟨(R u127 Z3263 127),(R Z7071 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4642 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,(R Z5265 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2540 113),Z6242,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3531,Z7229,Z3531,Z3531⟩⟩,⟨⟨(R Z695 u6 6),Z4841,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5411 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2779 u38 38),Z6555,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3760,(R Z7435 u94 94),Z3760,Z3760⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4989 u76 76) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1918,(R (R Z5802 u38 38) u107 107),Z1918,Z1918⟩,⟨Z3093,Z6760,Z3093,Z3093⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨Z149,(R Z4354 u112 112),Z149,Z149⟩,⟨(R u26 Z1242 26),(R Z5168 u112 112),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6124,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3317,(R Z7118 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),Z4726,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1408 26),(R (R Z5298 u84 84) u107 107),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2577 113),Z6292,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3595,Z7249,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z734 15),(R Z4881 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5502,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2859,(R Z6596 u118 118),Z2859,Z2859⟩,⟨Z3800,(R Z7585 u94 94),Z3800,Z3800⟩⟩,⟨⟨Z969,(R (R Z5026 u38 38) u76 76),Z969,Z969⟩,⟨(R Z2027 u104 104),(R (R Z5824 u107 107) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3162 127),(R Z6782 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R (R Z5034 u76 76) u124 124),Z979,Z979⟩,⟨(R u40 Z2040 40),(R (R Z5833 u112 112) u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3175,Z6817,Z3175,Z3175⟩⟩,⟨⟨(R Z165 u36 36),Z4438,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1285 u90 90),(R Z5180 u107 107),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2379 106),Z6132,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3325,(R (R Z7126 u94 94) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4735 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z5303 u84 84) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2598 49),Z6336,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,(R Z7270 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z742 79),Z4897,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5599 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u40 Z2873 40),Z6619,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3823,Z7604,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4184 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R (R Z5064 u38 38) u84 84),Z1046,Z1046⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5866 u124 124),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6840,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4520 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1302 26),(R (R (R Z5199 u38 38) u84 84) u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6173,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,(R Z7177 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4759 u38 38),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1496 u94 94),(R (R Z5354 u38 38) u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2665,Z6446,Z2665,Z2665⟩,⟨Z3665,Z7334,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z763 15),(R Z4920 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R Z5695 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2955 113),(R Z6695 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3868,(R Z7683 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4252 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R (R Z5086 u86 86) u124 124),Z1129,Z1129⟩,⟨(R u106 Z2187 106),Z5968,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3251 127),Z7049,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z300,(R (R Z4606 u38 38) u112 112),Z300,Z300⟩,⟨Z1370,(R Z5246 u84 84),Z1370,Z1370⟩,⟨(R u113 Z2528 113),Z6219,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R Z7200 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4790 u38 38) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R (R Z5389 u38 38) u86 86),Z1514,Z1514⟩,⟨(R u113 Z2745 113),(R Z6520 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,Z7396,Z3722,Z3722⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4947 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R Z5748 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u63 Z3019 63),Z6744,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3978,(R (R Z7728 u94 94) u118 118),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4302 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1228 88),(R Z5144 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2341,Z6028,Z2341,Z2341⟩,⟨(R u63 Z3268 63),(R Z7096 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4694 u112 112),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u26 Z1397 26),(R (R Z5280 u38 38) u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2545 49),(R Z6252 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3543,(R Z7236 u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u70 Z708 70),(R Z4855 u112 112),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1627 u24 24),(R Z5416 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2815 63),(R Z6563 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3765,(R Z7443 u94 94),Z3765,Z3765⟩⟩,⟨⟨Z924,(R Z5001 u76 76),Z924,Z924⟩,⟨(R u70 Z1957 70),(R (R Z5807 u38 38) u112 112),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z3124,Z6767,Z3124,Z3124⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R Z5050 u76 76),Z986,Z986⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5837 u124 124),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3194,Z6821,Z3194,Z3194⟩⟩,⟨⟨Z194,Z4470,Z194,Z194⟩,⟨(R u26 Z1290 26),(R Z5185 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2383,Z6140,Z2383,Z2383⟩,⟨Z3352,Z7134,Z3352,Z3352⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4742 u38 38) u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5307 u84 84) u112 112),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2621 113),Z6347,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3632,Z7289,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z747 79),(R Z4901 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5619 u38 38) u107 107),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6627,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3829,(R Z7632 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4194 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R (R Z5069 u84 84) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2169 106),(R Z5870 u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3233 63),Z6878,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 Z277 70),Z4534,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u26 Z1306 26),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2477 u44 44),Z6186,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3451,Z7184,Z3451,Z3451⟩⟩,⟨⟨(R Z588 u44 44),Z4765,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1502,(R Z5365 u86 86),Z1502,Z1502⟩,⟨(R Z2673 u36 36),Z6460,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3691,(R Z7343 u94 94),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1817 u107 107),(R Z5704 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2965,(R Z6703 u118 118),Z2965,Z2965⟩,⟨Z3876,(R Z7687 u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4268 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1153 u24 24),(R Z5093 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2295,(R Z5988 u94 94),Z2295,Z2295⟩,⟨(R u127 Z3255 127),Z7056,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4617 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1377,(R Z5255 u84 84),Z1377,Z1377⟩,⟨(R u113 Z2532 113),(R Z6226 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3506,Z7217,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z660 79),(R Z4796 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1518 26),(R (R Z5395 u86 86) u124 124),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2762,(R (R Z6528 u94 94) u118 118),Z2762,Z2762⟩,⟨Z3742,Z7422,Z3742,Z3742⟩⟩,⟨⟨Z877,(R (R Z4951 u76 76) u86 86),Z877,Z877⟩,⟨(R Z1896 u38 38),(R Z5752 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3035 63),Z6749,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z4002,(R (R Z7732 u94 94) u118 118),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4310 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5159 u38 38) u107 107),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2345,Z6106,Z2345,Z2345⟩,⟨(R u63 Z3272 63),Z7108,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4710 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5284 u38 38) u84 84),Z1401,Z1401⟩,⟨(R u49 Z2549 49),Z6272,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,(R Z7240 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4870 u38 38) u107 107),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),(R (R Z5475 u38 38) u107 107),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2837 127),Z6572,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3773,Z7483,Z3773,Z3773⟩⟩,⟨⟨Z943,(R Z5009 u76 76),Z943,Z943⟩,⟨Z1977,(R (R Z5811 u38 38) u112 112),Z1977,Z1977⟩,⟨(R u63 Z3128 63),Z6771,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4156 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5054 u76 76) u124 124),Z1023,Z1023⟩,⟨Z2096,(R (R Z5857 u107 107) u112 112),Z2096,Z2096⟩,⟨Z3199,Z6828,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z213 1),(R Z4490 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1294 26),(R Z5189 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2393 106),Z6160,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3394,Z7151,Z3394,Z3394⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4747 u76 76) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1452,(R Z5311 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,Z7295,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4905 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1750 100),(R Z5652 u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2926 49),Z6663,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3854,(R Z7640 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4218 u38 38) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1081,(R Z5073 u86 86),Z1081,Z1081⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5890,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3239 63),Z7037,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u70 Z288 70),Z4542,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u26 Z1312 26),(R (R Z5213 u38 38) u84 84),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u49 Z2515 49),(R Z6192 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩,⟨⟨Z618,(R (R Z4775 u38 38) u84 84),Z618,Z618⟩,⟨(R u26 Z1506 26),(R (R Z5371 u86 86) u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2700,Z6490,Z2700,Z2700⟩,⟨Z3697,(R Z7350 u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4933 u76 76) u84 84) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5719 u38 38) u107 107),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2976,(R Z6711 u118 118),Z2976,Z2976⟩,⟨Z3880,(R Z7696 u94 94),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4280 u38 38) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1159 88),Z5116,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2313,Z6007,Z2313,Z2313⟩,⟨(R u127 Z3259 127),Z7065,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4634 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,(R Z5260 u84 84),Z1388,Z1388⟩,⟨(R u113 Z2536 113),Z6231,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3524,Z7226,Z3524,Z3524⟩⟩,⟨⟨Z690,Z4827,Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5407 u86 86) u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2776 u38 38),Z6539,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3756,Z7431,Z3756,Z3756⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4982 u38 38) u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1901,(R Z5793 u38 38),Z1901,Z1901⟩,⟨(R (R Z3068 u107 107) u124 124),Z6754,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,⟨Z4020,(R Z7768 u118 118),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z139,Z4328,Z139,Z139⟩,⟨(R u26 Z1236 26),(R (R Z5163 u38 38) u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2352,Z6119,Z2352,Z2352⟩,⟨(R u127 Z3294 127),Z7115,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z429,(R Z4718 u112 112),Z429,Z429⟩,⟨(R u26 Z1405 26),(R Z5289 u84 84),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2570 113),(R Z6288 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3591,(R (R Z7246 u94 94) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4874 u38 38) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨(R u127 Z2849 127),Z6588,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3793,Z7577,Z3793,Z3793⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5023 u38 38) u76 76) u107 107),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1984 40),(R Z5815 u38 38),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3152 127),Z6778,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4088 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4174 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,(R Z5058 u84 84),Z1031,Z1031⟩,⟨(R Z2108 u42 42),(R Z5861 u107 107),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3209,(R Z6835 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4506 u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1298 26),(R (R Z5193 u84 84) u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6167,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3405,(R Z7172 u118 118),Z3405,Z3405⟩⟩,⟨⟨(R u15 Z519 15),(R Z4751 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5323 u86 86) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2636 113),Z6428,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3645,(R Z7321 u94 94),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z759 15),(R Z4916 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,(R Z5679 u38 38),Z1782,Z1782⟩,⟨(R u113 Z2943 113),Z6671,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3862,(R Z7650 u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4238 u84 84) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5082 u86 86) u107 107),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5960,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3247 63),(R Z7042 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4552,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1356,(R (R Z5220 u84 84) u124 124),Z1356,Z1356⟩,⟨(R u49 Z2524 49),Z6203,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7194,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z645 79),(R Z4781 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5385 u38 38) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2738 113),(R Z6500 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,(R Z7368 u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4939 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5723 u38 38) u124 124),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u106 Z2997 106),Z6735,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3885,(R (R Z7710 u94 94) u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4294 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R Z5134 u112 112),Z1181,Z1181⟩,⟨Z2329,Z6020,Z2329,Z2329⟩,⟨Z3264,Z7072,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z346 79),Z4646,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R (R Z5266 u84 84) u124 124),Z1393,Z1393⟩,⟨Z2541,Z6244,Z2541,Z2541⟩,⟨Z3536,Z7230,Z3536,Z3536⟩⟩,⟨⟨(R Z696 u6 6),Z4844,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5412 u86 86) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,Z6556,Z2806,Z2806⟩,⟨Z3761,(R Z7436 u94 94),Z3761,Z3761⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4990 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1919,(R (R (R Z5803 u38 38) u107 107) u112 112),Z1919,Z1919⟩,⟨(R Z3094 u44 44),Z6761,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨Z155,(R Z4362 u124 124),Z155,Z155⟩,⟨Z1261,Z5169,Z1261,Z1261⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6127 u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3318,(R Z7119 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z441 65),Z4728,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1409 26),(R (R (R Z5299 u84 84) u107 107) u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2593 u118 118),Z6300,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3613,Z7254,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z737 15),Z4882,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5504 u112 112) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u40 Z2862 40),Z6599,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3810,(R (R Z7586 u94 94) u118 118),Z3810,Z3810⟩⟩,⟨⟨Z972,(R (R (R Z5027 u38 38) u76 76) u124 124),Z972,Z972⟩,⟨(R Z2028 u104 104),(R Z5828 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3163 127),Z6790,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4126 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5035 u76 76),Z980,Z980⟩,⟨(R u40 Z2050 40),(R Z5834 u112 112),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3177,(R Z6818 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z166 u36 36),Z4450,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1286 u90 90),(R (R Z5181 u107 107) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2380 106),Z6135,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3327,(R Z7127 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z452 65),(R Z4738 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,(R Z5304 u84 84),Z1414,Z1414⟩,⟨(R u49 Z2606 49),Z6339,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3618,(R Z7281 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z743 79),(R Z4898 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z5600,Z1712,Z1712⟩,⟨(R Z2881 u24 24),Z6620,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3826,Z7611,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1048,(R Z5065 u84 84),Z1048,Z1048⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5867,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6846 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4522,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1303 26),(R (R Z5200 u84 84) u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6176,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,Z7178,Z3434,Z3434⟩⟩,⟨⟨Z567,Z4760,Z567,Z567⟩,⟨(R Z1497 u94 94),(R (R Z5359 u86 86) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2670 u36 36),Z6448,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3666,Z7340,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),Z5699,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2956 113),(R Z6696 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3873,Z7684,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4254 u86 86),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1141,(R Z5087 u86 86),Z1141,Z1141⟩,⟨Z2203,Z5980,Z2203,Z2203⟩,⟨(R u127 Z3252 127),Z7050,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4607 u38 38) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R (R Z5249 u38 38) u84 84),Z1371,Z1371⟩,⟨(R u113 Z2529 113),Z6220,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,Z7201,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z657 79),(R Z4791 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R (R Z5391 u86 86) u107 107),Z1515,Z1515⟩,⟨(R Z2750 u118 118),(R Z6523 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3724,(R Z7397 u118 118),Z3724,Z3724⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5749 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3023 63),Z6745,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z3982 u84 84),(R Z7729 u94 94),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4304 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5146 u124 124),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2342,Z6102,Z2342,Z2342⟩,⟨(R u63 Z3269 63),Z7104,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4698,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u26 Z1398 26),(R (R (R Z5281 u38 38) u84 84) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2546 49),Z6256,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,Z7237,Z3553,Z3553⟩⟩,⟨⟨(R u70 Z712 70),(R Z4857 u124 124),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1628 u24 24),(R (R Z5417 u86 86) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2820 63),Z6566,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3767,(R Z7451 u118 118),Z3767,Z3767⟩⟩,⟨⟨Z938,(R (R Z5003 u38 38) u76 76),Z938,Z938⟩,⟨(R u70 Z1959 70),(R Z5808 u38 38),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u63 Z3125 63),(R Z6768 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4054 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4142,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z990,(R (R Z5051 u76 76) u112 112),Z990,Z990⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5853 u107 107) u112 112),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z3195,Z6825,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z206 1),Z4472,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1291 26),Z5186,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2384,Z6147,Z2384,Z2384⟩,⟨Z3357,Z7136,Z3357,Z3357⟩⟩,⟨⟨(R Z481 u42 42),(R Z4743 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5308 u84 84) u112 112) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2622 113),Z6348,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3633,(R Z7290 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z748 79),Z4902,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5621 u38 38) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2912,Z6628,Z2912,Z2912⟩,⟨Z3830,(R Z7633 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4202 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R Z5070 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2171 106),(R (R Z5871 u112 112) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3235 63),(R Z6881 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u70 Z282 70),Z4536,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u26 Z1307 26),(R (R Z5205 u84 84) u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2509 49),Z6188,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3452,Z7185,Z3452,Z3452⟩⟩,⟨⟨(R Z589 u44 44),(R Z4766 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1503,(R (R Z5367 u86 86) u107 107),Z1503,Z1503⟩,⟨(R u100 Z2679 100),Z6464,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3692,(R Z7344 u94 94),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4929 u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5705 u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2966,(R Z6704 u118 118),Z2966,Z2966⟩,⟨Z3877,(R Z7688 u94 94),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4270 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1154 u24 24),Z5094,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2300,Z5995,Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R Z7057 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4620 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,(R (R Z5256 u84 84) u124 124),Z1381,Z1381⟩,⟨(R u113 Z2533 113),(R Z6227 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3512,Z7223,Z3512,Z3512⟩⟩,⟨⟨Z669,(R (R Z4797 u86 86) u124 124),Z669,Z669⟩,⟨(R u26 Z1519 26),(R Z5396 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2766,(R Z6531 u94 94),Z2766,Z2766⟩,⟨Z3743,(R Z7423 u94 94),Z3743,Z3743⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z4957 u38 38) u76 76),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1897,(R (R Z5790 u38 38) u107 107),Z1897,Z1897⟩,⟨(R u63 Z3037 63),Z6751,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4006,(R Z7739 u118 118),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4312 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5160 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2347,Z6107,Z2347,Z2347⟩,⟨(R u63 Z3273 63),Z7109,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4712 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R (R Z5286 u84 84) u107 107),Z1402,Z1402⟩,⟨(R u49 Z2550 49),Z6280,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R Z7242 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),(R Z4871 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1649 88),(R (R Z5477 u38 38) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2840 127),Z6579,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3774,(R Z7484 u118 118),Z3774,Z3774⟩⟩,⟨⟨Z960,(R (R Z5010 u76 76) u124 124),Z960,Z960⟩,⟨(R u40 Z1978 40),(R (R (R Z5812 u38 38) u112 112) u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3136 63),Z6775,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4158,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5055 u76 76),Z1025,Z1025⟩,⟨(R Z2104 u42 42),(R (R (R Z5858 u107 107) u112 112) u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3200,(R Z6829 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z218 u6 6),Z4494,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u26 Z1295 26),(R Z5190 u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2394,(R Z6163 u118 118),Z2394,Z2394⟩,⟨Z3395,Z7167,Z3395,Z3395⟩⟩,⟨⟨Z512,(R Z4748 u76 76),Z512,Z512⟩,⟨Z1465,(R (R Z5312 u84 84) u124 124),Z1465,Z1465⟩,⟨(R u113 Z2633 113),Z6412,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,(R Z7296 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z753 79),(R Z4910 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1755 106),(R Z5654 u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2929 49),Z6664,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3858,(R (R Z7641 u94 94) u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4222 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,(R Z5077 u86 86),Z1083,Z1083⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5918,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3241 63),Z7038,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u70 Z291 70),Z4544,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R u26 Z1314 26),(R Z5214 u84 84),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u49 Z2516 49),Z6195,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3462,(R Z7191 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z621 15),(R Z4776 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1507 26),(R Z5372 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2706 49),Z6492,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3699,(R (R Z7351 u94 94) u118 118),Z3699,Z3699⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4934 u76 76) u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5720 u38 38),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u26 Z2978 26),(R Z6712 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3881,(R Z7702 u94 94),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4282 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z5127,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2314,Z6008,Z2314,Z2314⟩,⟨(R u127 Z3260 127),Z7067,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4637,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,(R Z5263 u84 84),Z1389,Z1389⟩,⟨(R u113 Z2537 113),Z6232,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3527,(R Z7227 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R Z692 u6 6),(R Z4836 u124 124),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5408 u86 86) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2777 u38 38),Z6547,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3758,(R Z7432 u118 118),Z3758,Z3758⟩⟩,⟨⟨Z887,(R Z4983 u76 76),Z887,Z887⟩,⟨Z1905,(R (R Z5794 u38 38) u124 124),Z1905,Z1905⟩,⟨Z3086,Z6755,Z3086,Z3086⟩,⟨(R Z4026 u107 107),(R Z7794 u118 118),(R Z4026 u107 107),(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4334 u38 38),Z141,Z141⟩,⟨(R u26 Z1239 26),(R Z5164 u38 38),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2358,Z6120,Z2358,Z2358⟩,⟨(R u127 Z3299 127),(R Z7116 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4720 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1406 26),(R (R Z5290 u84 84) u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2571 113),Z6290,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3593,(R Z7247 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z731 15),(R Z4875 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5496 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2852 127),Z6592,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3794,(R Z7578 u94 94),Z3794,Z3794⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5024 u38 38) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u104 104),(R (R Z5816 u38 38) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3153 127),Z6780,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4176 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,(R Z5060 u84 84),Z1037,Z1037⟩,⟨(R u106 Z2115 106),(R Z5863 u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3224 u118 118),(R Z6836 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4510,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1299 26),(R (R Z5195 u84 84) u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6168,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3408,Z7173,Z3408,Z3408⟩⟩,⟨⟨(R u15 Z531 15),(R Z4752 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5346 u86 86) u107 107),Z1492,Z1492⟩,⟨Z2645,Z6436,Z2645,Z2645⟩,⟨Z3649,Z7331,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4917 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1785,Z5684,Z1785,Z1785⟩,⟨(R u113 Z2947 113),Z6672,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3863,Z7657,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4242 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1098 u24 24),(R Z5083 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 Z2179 106),Z5961,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3248 127),Z7043,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4590 u38 38),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1364,(R (R Z5238 u38 38) u84 84),Z1364,Z1364⟩,⟨(R u113 Z2525 113),Z6204,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,Z7196,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4782 u84 84) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1511 26),(R (R (R Z5386 u38 38) u86 86) u112 112),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2739 113),(R Z6504 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,(R Z7375 u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4941 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1860 100),(R Z5724 u38 38),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u106 Z3008 106),Z6736,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3886,(R Z7711 u94 94),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4296 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1216 88),Z5135,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2330,(R Z6023 u118 118),Z2330,Z2330⟩,⟨(R u63 Z3265 63),Z7074,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z349,(R (R Z4678 u107 107) u112 112),Z349,Z349⟩,⟨Z1394,(R Z5267 u84 84),Z1394,Z1394⟩,⟨(R u49 Z2542 49),Z6246,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3538,Z7232,Z3538,Z3538⟩⟩,⟨⟨(R Z697 u6 6),Z4846,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2808 63),Z6559,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3762,(R Z7440 u94 94),Z3762,Z3762⟩⟩,⟨⟨Z917,(R (R Z4993 u38 38) u76 76),Z917,Z917⟩,⟨Z1920,(R (R Z5804 u38 38) u107 107),Z1920,Z1920⟩,⟨(R Z3095 u44 44),(R Z6762 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4038⟩⟩,⟨⟨⟨Z158,Z4366,Z158,Z158⟩,⟨Z1273,Z5171,Z1273,Z1273⟩,⟨(R Z2372 u38 38),(R Z6128 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3320,(R Z7120 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z446 65),(R Z4732 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1410 26),(R (R Z5300 u84 84) u107 107),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2594,(R Z6308 u94 94),Z2594,Z2594⟩,⟨Z3614,(R Z7255 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4890 u107 107) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5505 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u40 Z2865 40),Z6600,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3811,(R Z7587 u94 94),Z3811,Z3811⟩⟩,⟨⟨Z973,(R (R Z5028 u38 38) u76 76),Z973,Z973⟩,⟨Z2029,Z5829,Z2029,Z2029⟩,⟨(R u127 Z3164 127),(R Z6791 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4112 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4128 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z984,(R (R Z5047 u76 76) u112 112),Z984,Z984⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5835 u124 124),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3186,Z6819,Z3186,Z3186⟩⟩,⟨⟨(R Z167 u36 36),Z4458,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1287,(R Z5182 u107 107),Z1287,Z1287⟩,⟨(R u106 Z2381 106),Z6136,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3328,Z7129,Z3328,Z3328⟩⟩,⟨⟨Z459,(R Z4739 u76 76),Z459,Z459⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5305 u84 84) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u49 Z2610 49),Z6340,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,Z7287,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4899 u112 112) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5604 u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u88 Z2892 88),(R Z6623 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3827,Z7629,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,(R (R Z5067 u84 84) u107 107),Z1064,Z1064⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5868 u124 124),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6854 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4524,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1304 26),(R (R (R Z5202 u84 84) u86 86) u107 107),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u40 Z2468 40),Z6182,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3436,Z7179,Z3436,Z3436⟩⟩,⟨⟨Z576,(R Z4762 u107 107),Z576,Z576⟩,⟨Z1499,(R Z5362 u86 86),Z1499,Z1499⟩,⟨(R Z2671 u36 36),(R Z6452 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3689,(R Z7341 u118 118),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4924 u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),Z5701,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2958 113),Z6699,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3874,(R Z7685 u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4262 u86 86),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1142,Z5090,Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z5982,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7051 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4610 u38 38),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1375,(R Z5250 u84 84),Z1375,Z1375⟩,⟨(R u113 Z2530 113),Z6223,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,Z7215,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),(R Z4794 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5393 u86 86) u112 112),Z1516,Z1516⟩,⟨Z2755,(R Z6524 u94 94),Z2755,Z2755⟩,⟨Z3733,(R Z7412 u94 94),Z3733,Z3733⟩⟩,⟨⟨Z864,(R (R Z4949 u76 76) u86 86),Z864,Z864⟩,⟨(R Z1893 u38 38),(R Z5750 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3024 63),Z6747,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3986 u86 86),(R (R Z7730 u94 94) u118 118),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4306 u86 86) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5147,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2343,Z6103,Z2343,Z2343⟩,⟨(R u63 Z3270 63),Z7106,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4704 u124 124),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1399,(R (R Z5282 u38 38) u84 84),Z1399,Z1399⟩,⟨(R u49 Z2547 49),Z6260,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3559,(R Z7238 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u70 Z715 70),Z4858,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1629,(R Z5445 u38 38),Z1629,Z1629⟩,⟨(R u63 Z2826 63),Z6567,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3769,(R Z7459 u118 118),Z3769,Z3769⟩⟩,⟨⟨Z940,(R Z5004 u76 76),Z940,Z940⟩,⟨(R u70 Z1968 70),(R (R Z5809 u38 38) u124 124),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u63 Z3126 63),Z6769,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4146,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z992 u24 24),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2083,(R Z5854 u107 107),Z2083,Z2083⟩,⟨Z3196,Z6826,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z211 1),(R Z4478 u38 38),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1292 26),(R Z5187 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 Z2391 106),Z6148,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,Z7144,Z3359,Z3359⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4745 u76 76) u107 107),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5309 u84 84) u112 112),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2623 113),Z6404,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3635,Z7291,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z749 79),(R Z4903 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5630 u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2920 49),Z6659,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3831,(R Z7635 u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4206 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R (R Z5071 u84 84) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2172 106),(R Z5872 u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3237 63),Z6882,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4538 u112 112),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u26 Z1308 26),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2510 49),(R Z6189 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R Z7186 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z590 u44 44),Z4767,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1504,(R (R Z5369 u86 86) u112 112),Z1504,Z1504⟩,⟨(R u100 Z2685 100),Z6472,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3694,(R Z7345 u94 94),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4931 u76 76) u84 84) u107 107),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1847 100),Z5706,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u26 Z2969 26),Z6707,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3878,(R Z7694 u94 94),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z88,(R Z4272 u86 86),Z88,Z88⟩,⟨(R u88 Z1156 88),(R Z5098 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2301,Z5996,Z2301,Z2301⟩,⟨(R u127 Z3257 127),Z7058,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4626 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1382,(R Z5257 u84 84),Z1382,Z1382⟩,⟨(R u113 Z2534 113),(R Z6228 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3515,Z7224,Z3515,Z3515⟩⟩,⟨⟨Z671,(R Z4798 u86 86),Z671,Z671⟩,⟨Z1520,(R (R (R Z5404 u86 86) u107 107) u112 112),Z1520,Z1520⟩,⟨Z2768,(R Z6532 u94 94),Z2768,Z2768⟩,⟨Z3745,Z7424,Z3745,Z3745⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4962 u76 76) u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1899,(R Z5791 u38 38),Z1899,Z1899⟩,⟨(R u127 Z3057 127),Z6752,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4008,(R Z7746 u118 118),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4322,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5161 u38 38) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2348,Z6108,Z2348,Z2348⟩,⟨(R u63 Z3274 63),Z7110,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4714 u112 112) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1403,(R Z5287 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2551 49),Z6284,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3577,(R Z7244 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4872 u38 38) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),(R Z5480 u38 38),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2841 127),Z6580,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3787,(R Z7486 u118 118),Z3787,Z3787⟩⟩,⟨⟨Z961,(R Z5011 u76 76),Z961,Z961⟩,⟨(R u40 Z1980 40),(R (R Z5813 u38 38) u112 112),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3140 63),Z6776,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,(R (R Z5056 u76 76) u124 124),Z1026,Z1026⟩,⟨(R Z2105 u42 42),(R (R Z5859 u107 107) u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3201,(R Z6830 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4498 u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1296 26),Z5191,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2398 u112 112),(R Z6164 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3397,(R Z7168 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4749 u76 76) u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,(R Z5316 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,Z7304,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4912 u38 38) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z1756 106),Z5662,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2932 49),(R Z6667 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,(R Z7642 u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4232 u84 84) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1085,(R (R Z5079 u38 38) u86 86),Z1085,Z1085⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5942,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3242 63),Z7040,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4548 u124 124),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1341,(R (R Z5218 u84 84) u112 112),Z1341,Z1341⟩,⟨(R u49 Z2517 49),Z6196,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3463,Z7192,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z622 15),(R Z4779 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,(R (R Z5382 u38 38) u86 86),Z1508,Z1508⟩,⟨(R u49 Z2707 49),(R Z6495 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3701,(R Z7352 u94 94),Z3701,Z3701⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1854 100),(R (R Z5721 u38 38) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u26 Z2980 26),Z6731,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3883,(R (R Z7703 u94 94) u118 118),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4290 u86 86) u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R Z5129 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2319,Z6016,Z2319,Z2319⟩,⟨(R u127 Z3261 127),Z7070,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4638,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,(R (R Z5264 u84 84) u112 112),Z1390,Z1390⟩,⟨(R u113 Z2538 113),Z6236,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3528,Z7228,Z3528,Z3528⟩⟩,⟨⟨Z694,(R Z4840 u38 38),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5409 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2778 u38 38),Z6548,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3759,(R Z7434 u94 94),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4987 u76 76) u112 112),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1906,(R Z5795 u38 38),Z1906,Z1906⟩,⟨(R Z3092 u44 44),Z6756,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4033 u112 112),(R Z7849 u118 118),(R Z4033 u112 112),(R Z4033 u112 112)⟩⟩⟩,⟨⟨⟨Z147,Z4350,Z147,Z147⟩,⟨(R u26 Z1241 26),Z5167,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2364,Z6123,Z2364,Z2364⟩,⟨(R (R Z3316 u112 112) u124 124),Z7117,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4724 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1407 26),(R Z5291 u84 84),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2576 113),Z6291,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3594,Z7248,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z732 15),Z4880,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5499 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2855,(R Z6595 u118 118),Z2855,Z2855⟩,⟨Z3799,(R Z7584 u94 94),Z3799,Z3799⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5025 u38 38) u76 76) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2025 u104 104),(R Z5823 u107 107),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3154 127),Z6781,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R Z5061 u84 84),Z1038,Z1038⟩,⟨(R u106 Z2116 106),(R (R Z5864 u112 112) u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6837 u94 94) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4512,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1300 26),(R (R Z5196 u84 84) u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6170,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,Z7175,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z550 79),Z4753,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1494 u94 94),(R (R Z5350 u86 86) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2647,Z6440,Z2647,Z2647⟩,⟨Z3661,(R Z7332 u94 94),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z761 15),(R Z4918 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5685 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2952 113),Z6691,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3864,Z7664,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4246 u84 84) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z5084 u86 86) u112 112),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u106 Z2181 106),Z5963,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3249 127),Z7045,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z4600 u38 38) u107 107),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1366,(R (R Z5243 u84 84) u112 112),Z1366,Z1366⟩,⟨(R u113 Z2526 113),Z6211,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,Z7198,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z647 79),(R Z4783 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1512 26),(R (R Z5387 u38 38) u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2743 113),(R Z6512 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7392,Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4943 u38 38) u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5730 u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6737 u94 94),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨(R Z3911 u86 86),(R Z7722 u94 94),(R Z3911 u86 86),(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4298 u86 86) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1217 88),Z5137,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2339,(R Z6024 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3266 63),Z7078,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z353,(R (R Z4680 u107 107) u112 112),Z353,Z353⟩,⟨(R u26 Z1395 26),(R (R Z5277 u38 38) u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2543 49),Z6248,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3539,Z7234,Z3539,Z3539⟩⟩,⟨⟨(R u70 Z702 70),Z4848,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5414 u86 86) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2811 63),Z6560,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3763,(R Z7441 u94 94),Z3763,Z3763⟩⟩,⟨⟨Z922,(R (R Z4998 u76 76) u112 112),Z922,Z922⟩,⟨Z1922,(R (R (R Z5805 u38 38) u107 107) u124 124),Z1922,Z1922⟩,⟨(R Z3096 u44 44),Z6763,(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4040⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4368,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1282 u90 90),(R Z5178 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6130,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3322,(R Z7124 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z447 65),(R Z4733 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R (R (R Z5301 u84 84) u107 107) u124 124),Z1411,Z1411⟩,⟨(R u49 Z2596 49),Z6316,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3615,Z7256,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z739 15),(R Z4891 u107 107),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2870,Z6608,Z2870,Z2870⟩,⟨Z3813,(R Z7595 u118 118),Z3813,Z3813⟩⟩,⟨⟨Z974,(R (R Z5032 u76 76) u112 112),Z974,Z974⟩,⟨(R u40 Z2038 40),(R Z5830 u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3165 127),Z6806,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25918 ok25918)
