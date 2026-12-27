import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 12348784696) (lf 57349)) (node (lf 103914654638221) (lf 7896125281440327368728) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259986953) (lf 12818571300) (lf 57729259986953) (lf 57729259986953)) (node (lf 1126030764498567338) (lf 6936777487219280986120) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9740205143286557491204) (lf 3244381) (lf 884828) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 9150566931048665137180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214409) (lf 12819005460) (lf 13893214409) (lf 13893214409)) (node (lf 1675407239156768868) (lf 801717705660317708) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1187857) (lf 900809545336029200) (lf 1187857) (lf 1187857)) (node (lf 16443220153) (lf 131955757547606) (lf 16443220153) (lf 16443220153)) (node (lf 51133398212635) (lf 1004418177570586674) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 9932865556) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 123154966773776) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311901) (lf 1008919572671742016) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 122609103372362) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 8560172046994641551398) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3440961) (lf 9002920938456868274236) (lf 1335431)) (node (lf 86441664369572614215221262) (lf 9150593950447406153752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829174317131) (lf 891787499385962504) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449731119) (lf 7305793433487435923464) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033385995) (lf 3309923) (lf 5033385995) (lf 5033385995)) (node (lf 1908873) (lf 12214337590) (lf 1908873) (lf 1908873)) (node (lf 16174882961) (lf 107758515421220) (lf 16174882961) (lf 16174882961)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 12483584058) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 1080959575597252654) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 1099000916973879352) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975676) (lf 846777889042399268) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84626873552489231146975240) (lf 7896134284241535614992) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705601592) (lf 8265060189303468556360) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1564780) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 7453367404769078444074) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 909834884116725828) (lf 2483200005)) (node (lf 2214830105) (lf 7379481341585722294300) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 860285394758287372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 127552476479496) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42333143932933) (lf 3441009) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913991695749628042) (lf 138550948364346) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 127556167467044) (lf 14698602707) (lf 14698602707)) (node (lf 66528440295481) (lf 1044912086343974924) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1135007169977516086) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 107764958068804) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 107758314094628) (lf 2105567) (lf 2105567))) (node (node (lf 1946378259) (lf 100065759117336) (lf 1946378259) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 8855401037858544992332) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 630578717038575624) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 9003056036550084984874) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 127556637229126) (lf 10134560903)) (node (lf 303139) (lf 7896107269240841109532) (lf 303139) (lf 303139)) (node (lf 13758980237) (lf 122604942622732) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 945832893064970252) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095555379332) (lf 3219847) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16107552912) (lf 138551887888456) (lf 16107552912) (lf 16107552912)) (node (lf 65426781003847) (lf 1004418177033715754) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410180968632) (lf 7231889370199221420052) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537345173) (lf 6715299469142098378768) (lf 10537345173) (lf 10537345173)) (node (lf 103916399648939) (lf 9298140900131284402234) (lf 103916399648939) (lf 103916399648939)) (node (lf 942115) (lf 108858027245638) (lf 942115) (lf 942115)) (node (lf 8658067521) (lf 134148203970596) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 9298122896727891165262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016073) (lf 81372987424776) (lf 16712016073) (lf 16712016073)) (node (lf 3309861) (lf 1044932977064902706) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548869) (lf 3506487) (lf 1044936275868319800) (lf 548869)) (node (lf 846764701413228692) (lf 9298077831044803428376) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13490512069) (lf 860264503768612872) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930637) (lf 801715506637062152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490004103) (lf 3318163) (lf 16375513196) (lf 13490004103)) (node (lf 15503581351) (lf 100067235512366) (lf 15503581351) (lf 15503581351)) (node (lf 15101190345) (lf 122605479362580) (lf 15101190345) (lf 15101190345)) (node (lf 16980549875) (lf 7453313345080875483148) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224988445433233416) (lf 10200834072) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134153036562610) (lf 131956025983066) (lf 134153036562610) (lf 134153036562610)) (node (lf 104576584825608357357895706) (lf 105015306584114) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019261) (lf 1044916484390486036) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642899) (lf 819734301314039824) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 981902372551442496) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 14966997074) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 891803992932794406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3547567) (lf 12617351228) (lf 1597579)) (node (lf 1564833) (lf 100066027552796) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 9127583752) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 8560172030501967134728) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3260777) (lf 11476770955) (lf 11476770955)) (node (lf 10994520702000933650442) (lf 117659958689846) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1080987069697327248) (lf 111057050353700) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 7986896951) (lf 9002893890470824935436) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 8043708253324154880046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718491165) (lf 1099000917242314812) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468896956) (lf 101161244229668) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10330428900450345598984) (lf 8265105194513416765456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 8265069196502723313736) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 16375513183) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 882798992701292586) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 13154091076) (lf 10000343173)) (node (lf 2214797329) (lf 9150404801462079504412) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 891817738975625228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974511) (lf 74774039199752) (lf 1974511) (lf 1974511))) (node (node (lf 9887797112474236461066) (lf 3539313) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11142112669538808283150) (lf 14362001472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133605361377491) (lf 134155384815652) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943288) (lf 9003056020057410568204) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243008891927830546) (lf 102265520652346) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1515673) (lf 9298077847537477845046) (lf 1515673) (lf 1515673)) (node (lf 12987084341976450695200) (lf 1044942872669577284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 13288128548) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 112160387203096) (lf 6107389979) (lf 6107389979)) (node (lf 13490495621) (lf 8855419052257054507084) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860028488) (lf 7231754255613330292744) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3244315) (lf 846774593728774194) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 1044943972449714246) (lf 13355901063)) (node (lf 1368227) (lf 7600977378459460927516) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1004393986301149204) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 76973061996556) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 3539325) (lf 3154255887) (lf 3154255887)) (node (lf 12550856883) (lf 123158993305676) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 93464864456746) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615707) (lf 101165002326036) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 85771570872336) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 1008916274136809536) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 108864469827654) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 93469628776486) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384602653) (lf 8855256894083166552088) (lf 51131384602653) (lf 51131384602653)) (node (lf 127008023060679) (lf 9298140911126400680014) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255283307) (lf 882780298319003656) (lf 8255283307) (lf 8255283307)) (node (lf 3227943) (lf 7305793459875714990136) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 8560172059089269456956) (lf 77978150488493595035746308)) (node (lf 270359) (lf 8855364980474223640600) (lf 270359) (lf 270359)) (node (lf 13490512009) (lf 1004384089891045384) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314408012) (lf 101164197019656) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10268844169) (lf 3473761) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 112161863598126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190289) (lf 105014769303588) (lf 15101190289) (lf 15101190289)) (node (lf 16980582645) (lf 8560117989505461846028) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956877) (lf 10469269532) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 882810542673657912) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 882796790993436708) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7896026202252887867526) (lf 1008885487811166224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532543) (lf 1117015860944044096) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 115461539594322) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 11140956198) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1098981670956924988) (lf 1089541)) (node (lf 1564827) (lf 112160655638556) (lf 1564827) (lf 1564827)) (node (lf 113813212455051) (lf 1044940126038065160) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 891787499184635912) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3195245) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 138550679928886) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 122609640030244) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 111060070252556) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 8855446057362144362542) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 909834889686761540) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 12616957988) (lf 1007727) (lf 1007727))) (node (node (lf 101715094446217) (lf 85772107743256) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 9298140907827865796680) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 12818677852) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 111062083518506) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 1044942872669552708) (lf 13221666949)) (node (lf 6509830161) (lf 9297996768450533867548) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468997) (lf 12818939916) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986913395) (lf 666609713080860684) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093899) (lf 3342709) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452175) (lf 16643981376) (lf 11745452175) (lf 11745452175)) (node (lf 16443400341) (lf 14966636582) (lf 16443400341) (lf 16443400341)) (node (lf 136905775456441) (lf 882786895388770324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321931657363) (lf 138546787147840) (lf 86321931657363) (lf 86321931657363)) (node (lf 1531963) (lf 9150593966940080570422) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1098986074036666436) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 111057922768932) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 123155503644696) (lf 12550643867) (lf 12550643867)) (node (lf 8412634141899923931268) (lf 9298167931624653324364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 630578720796672008) (lf 15638257865) (lf 15638257865)) (node (lf 3440927) (lf 882803390747803698) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13556875338) (lf 13745036271623)) (node (lf 160535408844834) (lf 9298077833243826683932) (lf 160535408844834) (lf 160535408844834)) (node (lf 12322920488879339945998) (lf 882810540257738772) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 7231871351402665394188) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 117661569302606) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 1098983323848310826) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 7453367392674450538516) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 963882476215304256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 13556768842) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 8560118003799113007142) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 900803493190172696) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 8855446079352376918102) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255266891) (lf 7231871349203642138632) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 882806689282687032) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 8560181066288524214332) (lf 1335429)) (node (lf 188431) (lf 8265123213309972791320) (lf 188431) (lf 188431)) (node (lf 15638012041) (lf 860285394489851912) (lf 15638012041) (lf 15638012041)) (node (lf 7584211051) (lf 103363220307976) (lf 7584211051) (lf 7584211051))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 131953073193006) (lf 12416508041) (lf 12416508041)) (node (lf 16175079629) (lf 122607492284452) (lf 16175079629) (lf 16175079629)) (node (lf 16980549861) (lf 846753701934104588) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 89620667170844) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 138555109113976) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 12819300408) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 1044928579017981988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143619751945) (lf 8043699229632225706000) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 1135043453861691456) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 1826908) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 101166478721066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 9002902928456405270596) (lf 4630585349)) (node (lf 1826967) (lf 123155772080156) (lf 1826967) (lf 1826967)) (node (lf 8634058124478226456770) (lf 860268902083624972) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 909801897694150664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 837765199679471754) (lf 113262180548666) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12470512453668972421186) (lf 1826852) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 9395994636) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 15033172003) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262908952) (lf 918834384642506806) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 1098981670956531748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828746454143238280) (lf 8264843990133075312664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728707) (lf 8043708269816829296716) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 1099005865245966440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 127554758180906) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 9003056050843736145988) (lf 4764803079)) (node (lf 15100813469) (lf 1008892084880932892) (lf 15100813469) (lf 15100813469)) (node (lf 12249124496039062568972) (lf 76972190040076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986896947) (lf 8559955859918876213260) (lf 7986896947) (lf 7986896947))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959233624260750) (lf 117661166649416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16376283284) (lf 1004410480452206634) (lf 16376283284) (lf 16376283284)) (node (lf 9445854497302812360888) (lf 81371108507668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312403) (lf 1080977171206242382) (lf 10537312403) (lf 10537312403)) (node (lf 67623924883483) (lf 1008908577555349562) (lf 67623924883483) (lf 67623924883483)) (node (lf 876647) (lf 13289119814) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 884772) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 7600842268271616311320) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 8043744299713359953998) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241481) (lf 666607514057605128) (lf 15638241481) (lf 15638241481)) (node (lf 3178789) (lf 11946131506) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209157) (lf 3359067) (lf 1044946171472969802) (lf 40133852209157)) (node (lf 1368103) (lf 8265105201110486532124) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 909832138022010900) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250681444) (lf 93467883945996) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 10939924496) (lf 11745222791) (lf 11745222791)) (node (lf 12685041813) (lf 136353267253326) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 1004410480989077554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 882786898073387028) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175955) (lf 112159850332176) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 1117004865827602496) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1044946177043005514) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 103365233573926) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280076) (lf 1080947480969347096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 9150666047623862812768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 93467615510536) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 8560199078488010473528) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 127555697705016) (lf 90117)) (node (lf 103914386137229) (lf 8043699234030272217112) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 107764958093380) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722712141) (lf 7231925392399170682888) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731907719) (lf 3277149) (lf 16375513180) (lf 9731907719)) (node (lf 10847144912192639614982) (lf 9298140883638609985564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101190349) (lf 9932890132) (lf 15101190349) (lf 15101190349)) (node (lf 139104933028083) (lf 8560090967907697573900) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 927831143100301328) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187349) (lf 136353804124246) (lf 16443187349) (lf 16443187349)) (node (lf 67626072694811) (lf 12819251250) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 127553281785876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 131951059927056) (lf 12282175639) (lf 12282175639)) (node (lf 1423205656064114716) (lf 1080977167783411776) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1876069) (lf 1098989372571549770) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 882796793678037030) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3473729) (lf 115461338054716) (lf 1597575)) (node (lf 1319067) (lf 9150666008041444212760) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 909832137216704520) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 7453367386077380771848) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 127555698213000) (lf 109963377180726) (lf 127555698213000) (lf 127555698213000)) (node (lf 1080987069697327304) (lf 122608700391460) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8121147479) (lf 882782498953134092) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 7600959373956556062766) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057741) (lf 1004410481660166204) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975676) (lf 882806686598234148) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330320810210796666888) (lf 8043708236831480463376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 96718788228421268288241696) (lf 8855355999663247949896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 884831) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 107763548586026) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3375433) (lf 9002920942854914785348) (lf 4630683653)) (node (lf 2214830097) (lf 9297942725255005323292) (lf 2214830097) (lf 2214830097)) (node (lf 1679437) (lf 1004403881369075724) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723048) (lf 9127690248) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 13422362688) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 12818677796) (lf 16309215443) (lf 16309215443)) (node (lf 70926621122665) (lf 76973062455308) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944596496403) (lf 16107724912) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416639129) (lf 9150485880549023481910) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 107758515617860) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 1044942872669356068) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 102264782405656) (lf 3959660571) (lf 3959660571)) (node (lf 11953940561512599404548) (lf 9150548943038434689100) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960349040712) (lf 6567671468958578475016) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473689) (lf 6936804531906789441586) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 13288439878) (lf 11208302727)) (node (lf 319523) (lf 8043681221830785957916) (lf 319523) (lf 319523)) (node (lf 112713566560397) (lf 1099000914021089292) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 9395535884) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 113263388508236) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 12819185706) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315))) (node (node (lf 10268876933) (lf 684626312492679184) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648923) (lf 9298167921729048674362) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 122608834805830) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 127550597431332) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 7527091320773662916632) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 8265123242996786741326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063176) (lf 666607517815701512) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326245) (lf 1044932977333436466) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 7305793462074738245692) (lf 155655)) (node (lf 846764701413228684) (lf 7896134288639582126104) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595147973) (lf 630578720997998600) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630988) (lf 8560090965708674318344) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268778629) (lf 3375457) (lf 127550597431388) (lf 10268778629)) (node (lf 12282290311) (lf 102266258800686) (lf 12282290311) (lf 12282290311)) (node (lf 16174932169) (lf 1044940126843371540) (lf 16174932169) (lf 16174932169)) (node (lf 2007283) (lf 7748461250260765179916) (lf 2007283) (lf 2007283))) (node (node (lf 1224996691971784716) (lf 10939990040) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134152768077972) (lf 136354072559706) (lf 134152768077972) (lf 134152768077972)) (node (lf 104576584825607806998102042) (lf 1044940128856637490) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926889492541) (lf 1044916484659019796) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12282159239) (lf 7527091316375616405520) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 1008923970718318656) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 115455097012306) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 111061815083046) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3178821) (lf 134153036005436) (lf 1335443)) (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 14966390792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 882780301003620360) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380318601250) (lf 123157516910646) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1080987069697294480) (lf 122609103093796) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 13423370312) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 9298086850338686091310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861196) (lf 891820491177246788) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056891) (lf 1044936275599491108) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345582600) (lf 8855401004873196158992) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 565315) (lf 8043744296414825070664) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 16376389748) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 9002893906963499352106) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 127556503011396) (lf 13221568645)) (node (lf 4362346521) (lf 7379535384781250838556) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 909832137485139980) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974505) (lf 1098953083654471688) (lf 1974505) (lf 1974505))) (node (node (lf 9887797112474035109892) (lf 3178869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11142328850567594852366) (lf 14630469696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 1004410480183771174) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 747678904554389524) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1243006692703223812) (lf 1135009371618508858) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 2039993) (lf 8265069186607118663734) (lf 2039993) (lf 2039993)) (node (lf 12987084341976450695200) (lf 107764958199876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 1044943972181000228) (lf 2056383) (lf 2056383))) (node (node (lf 85232590957988797898440714) (lf 113259898847256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15369609413) (lf 9150566957436944203852) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803303) (lf 7305541231908302716936) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 107764085456946) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 9003056051943247773766) (lf 13356032135)) (node (lf 1400995) (lf 7896125283639350624284) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 1004396185324437524) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1098955282677268492) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 3359103) (lf 5301739535) (lf 5301739535)) (node (lf 12282388627) (lf 131955086458956) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 122606955757610) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 8560117993903508357140) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 702640711002193936) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 1117002666804314176) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1098987173548294214) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 97867675353126) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 837753097870065688) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 8855446074954330406990) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 891787497707962376) (lf 7315742795) (lf 7315742795)) (node (lf 3260711) (lf 7453367412465659838520) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 882808888305942588) (lf 1106053)) (node (lf 270351) (lf 9150512885654113337368) (lf 270351) (lf 270351)) (node (lf 15638012101) (lf 105012487553032) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590604) (lf 828737105475076104) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13490069641) (lf 3490145) (lf 13490069641) (lf 13490069641)) (node (lf 1515687) (lf 113261375242286) (lf 1515687) (lf 1515687)) (node (lf 15101173961) (lf 93464864047140) (lf 15101173961) (lf 15101173961)) (node (lf 16712114405) (lf 828739304498331660) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187983) (lf 10940022812) (lf 1187983) (lf 1187983)) (node (lf 31339772796967) (lf 138553498501216) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331803290) (lf 1004410481391730744) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 11140382756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253401) (lf 1116971880478670864) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 1135030259721961536) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 122609640243282) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3293509) (lf 108864805060676) (lf 872488965)) (node (lf 1826971) (lf 113260167282716) (lf 1826971) (lf 1826971)) (node (lf 129207314784459) (lf 1044909887320743944) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040714415) (lf 891787500258377736) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3244397) (lf 13624369291) (lf 13624369291)) (node (lf 129205167055019) (lf 12482773050) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618214931) (lf 516132) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 909804096717406220) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 837769590544482358) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 909834883244310596) (lf 794719) (lf 794719)) (node (lf 974959) (lf 103360267517988) (lf 974959) (lf 974959))) (node (node (lf 6789122479188201341064) (lf 6715317487938654404632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 9150593976835685220424) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 7248535644) (lf 16040911047) (lf 16040911047)) (node (lf 3440913) (lf 909820589391822890) (lf 3440913) (lf 3440913)))) (node (node (node (lf 882786900221427845) (lf 3342667) (lf 107759388033092) (lf 882786900221427845)) (node (lf 6510092321) (lf 900805692213428252) (lf 6510092321) (lf 6510092321)) (node (lf 51132458639373) (lf 9396019212) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 6124985642184786214924) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 16912449600) (lf 16040452267) (lf 16040452267)) (node (lf 16443285653) (lf 122606687322150) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283625) (lf 891794094777729044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268876947) (lf 1008916278633300040) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 9150666024534118629430) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1099000917779185732) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 115455969345572) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 131951596797976) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 9150666036628746534988) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 8559919828922833928200) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 108863597101106) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133852209159) (lf 3473751) (lf 134153975529546) (lf 40133852209159)) (node (lf 1315106069256880132) (lf 7896134290838605381660) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 1004410478975811604) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 91268860657676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 12685090995) (lf 119860592590926) (lf 12685090995) (lf 12685090995)) (node (lf 999917328870719638) (lf 1099000916034355242) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 107762072190996) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 102264245534736) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 981896874993221696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 14966931530) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 828753598149492774) (lf 17249050849) (lf 17249050849))) (node (node (lf 85835946946058649289785356) (lf 918817891968090136) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7896134315035445444742) (lf 8855446081551400173658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266859) (lf 7231889363602151653384) (lf 8255266859) (lf 8255266859)) (node (lf 3195179) (lf 108863999754296) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 891816087560699964) (lf 1597573)) (node (lf 778263) (lf 9150566928849641881624) (lf 778263) (lf 778263)) (node (lf 1044945627757707400) (lf 882810539452432392) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211047) (lf 846751502910849032) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3195235) (lf 2885787659) (lf 2885787659)) (node (lf 15637733513) (lf 136351119769646) (lf 15637733513) (lf 15637733513)) (node (lf 15101173905) (lf 105015708942372) (lf 15101173905) (lf 15101173905)) (node (lf 16980549861) (lf 846753703007846412) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187981) (lf 1134996726765027356) (lf 1187981) (lf 1187981)) (node (lf 65424633258023) (lf 918829986595995694) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 14966784056) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 846774590507466788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31338296188949) (lf 8265060158517142978576) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564855) (lf 7600977402648716738632) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 15570821224) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 8560118005998136262698) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 111063828348996) (lf 1409392645)) (node (lf 1564815) (lf 131951865233436) (lf 1564815) (lf 1564815)) (node (lf 8043708269824413548682) (lf 105012755988492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 70926084186217) (lf 909801898767892488) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42333143932939) (lf 3285391) (lf 42333143932939) (lf 42333143932939)) (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470404365078690807826) (lf 12818546724) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 127552744914956) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242404376) (lf 927841584031465526) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1843423) (lf 13154902084) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 891820483057057828) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278472) (lf 9150287705672744402968) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1613893) (lf 8265069198701746569292) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 134153237332076) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 11409391658) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3440975) (lf 1098986069003436100) (lf 4764852231)) (node (lf 15100813465) (lf 1116978477548437532) (lf 15100813465) (lf 15100813465)) (node (lf 12249124504285601153036) (lf 1044940126306500620) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8255332435) (lf 828739301008506892) (lf 8255332435) (lf 8255332435))) (node (node (lf 918813498284261508) (lf 3506553) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (node (lf 134154513055892) (lf 891817740988891178) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410315284664) (lf 7231871355800711905300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220755) (lf 1117024659922944112) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665770) (lf 1116994970222854202) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 13288333382) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 16375513124) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 7895990173451506008088) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 8265105228598277226574) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803273) (lf 6936642379230459625480) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195173) (lf 127555295051826) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 9003056054142271029322) (lf 40133852274697)) (node (lf 30239724199943) (lf 8855401011470265925660) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714439) (lf 909808494965243924) (lf 16040714439) (lf 16040714439)) (node (lf 1675407239156768882) (lf 6936777489418304241676) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 13892706439) (lf 13087408144) (lf 13892706439) (lf 13892706439)) (node (lf 16443220147) (lf 138552290541646) (lf 16443220147) (lf 16443220147)) (node (lf 1794139) (lf 891817741525762098) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 108861583835156) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659603) (lf 113259361976336) (lf 5838659603) (lf 5838659603)) (node (lf 35738222026781) (lf 1135019264605519936) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 1044946171204460618) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281824) (lf 846767996659007526) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 86322065875085) (lf 1134990677303099416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 9298240000213807661152) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 765686709618032648) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 909828287046959160) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 12348915768) (lf 155653)) (node (lf 6936696433977169445004) (lf 8265060162915189489688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1477237857281687620) (lf 1826879) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 68726792478797) (lf 7453286321284087955464) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10268778631) (lf 3293533) (lf 15570141288) (lf 10268778631)) (node (lf 12282355879) (lf 9298167905236374257692) (lf 12282355879) (lf 12282355879)) (node (lf 16174932173) (lf 14966489108) (lf 16174932173) (lf 16174932173)) (node (lf 16712114419) (lf 7231952416195958210572) (lf 16712114419) (lf 16712114419))) (node (node (lf 18143082815497) (lf 1080953530431176720) (lf 18143082815497) (lf 18143082815497)) (node (lf 16443220117) (lf 138552827412566) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357961290) (lf 11946156082) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 9932996628) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 136349106503696) (lf 14429659287) (lf 14429659287)) (node (lf 1423205656265465884) (lf 1117005965339246656) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7315726437) (lf 14094426194) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 9002893904764476096550) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3506497) (lf 12617220156) (lf 1204363)) (node (lf 1319063) (lf 9298275989428408090648) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 945830694914506760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 107761266884616) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 1008919579920498832) (lf 108864469516324) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121147447) (lf 8560172032700990390284) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1335360) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8265042160611307880494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555702301) (lf 1004418178241675324) (lf 53332555702301) (lf 53332555702301)) (node (lf 140754468946108) (lf 891813885987192868) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10330428900450345598996) (lf 8265069165716397735952) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705601568) (lf 7896134315027861192776) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 1826924) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 882798991627550762) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 115461874925636) (lf 4630814725)) (node (lf 4362346525) (lf 819740898383806492) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688581) (lf 882810539720867852) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200706664) (lf 134149546344456) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 13690830912) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 14966161444) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077753) (lf 1098955282677727244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 16644333688) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 8043699250522946633782) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922204) (lf 122608700588100) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 107759387836452) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 10201071640) (lf 6107144219) (lf 6107144219)) (node (lf 13758963909) (lf 9298122895628379537484) (lf 13758963909) (lf 13758963909)) (node (lf 13282196222757368004680) (lf 6789032397843495747592) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490073) (lf 101167015591986) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3195219) (lf 134153707094086) (lf 13355786375)) (node (lf 352291) (lf 8265042150715703230492) (lf 352291) (lf 352291)) (node (lf 13758931085) (lf 105013292859412) (lf 13758931085) (lf 13758931085)) (node (lf 16443662547) (lf 76971988254732) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973579) (lf 3416479) (lf 1140973579) (lf 1140973579)) (node (lf 11289920813158002606098) (lf 117661435084876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248672278) (lf 14966669354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 7231925398996240449556) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268876933) (lf 8264825971336519286800) (lf 10268876933) (lf 10268876933)) (node (lf 138001394393267) (lf 9298276008120105762874) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 1044943978019749958) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 1099005860212703268) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025429) (lf 7600878297068635340824) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393167559) (lf 8855419053356566134862) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 666607518889443336) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 7231970454783723536440) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 107764756545596) (lf 155659)) (node (lf 846763051944411276) (lf 8043708241229526974488) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 110514274869385) (lf 860268901815189512) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 801715507710803976) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 110511187370117) (lf 3408225) (lf 1099005860212703324) (lf 110511187370117)) (node (lf 15503646887) (lf 11677466670) (lf 15503646887) (lf 15503646887)) (node (lf 13893181585) (lf 81371108990996) (lf 13893181585) (lf 13893181585)) (node (lf 139104933028069) (lf 101164465455116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784712) (lf 13087473688) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134153036513428) (lf 138553095848026) (lf 134153036513428) (lf 134153036513428)) (node (lf 1126021967331868874) (lf 105015306715186) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 9003056024455457079316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 9150404794865009737744) (lf 14429642887) (lf 14429642887)) (node (lf 138551150198940) (lf 1080981565829988416) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852630117) (lf 122609640112210) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 11140825126) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3195205) (lf 103361341521980) (lf 1597587)) (node (lf 1269911) (lf 10469507100) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 105012488011784) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 9002893888271801679880) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 131953610063926) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080987069563076752) (lf 115461539381284) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16712130803) (lf 8560181039900245147660) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 13691543628) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 8043744282121173909550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406604316) (lf 891820484734795844) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056879) (lf 101162317971492) (lf 1056879) (lf 1056879))) (node (node (lf 84122774184073) (lf 9298122862643030704144) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 8265105225299742343240) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 127556167467100) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 108863060230186) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 13154222148) (lf 10000375941)) (node (lf 6509830169) (lf 8264979100320919928860) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 1004413776973873164) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105585) (lf 1044909887589253128) (lf 2105585) (lf 2105585))) (node (node (lf 9887797112474236461060) (lf 3277173) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11142328850567594819598) (lf 15033172032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400389) (lf 12819152934) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259417144) (lf 765693303332306964) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1243008891726479364) (lf 131952334995520) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622809) (lf 9150512902146787754038) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922144) (lf 107759388057668) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 13556596772) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 117657945423896) (lf 10537361555) (lf 10537361555)) (node (lf 13758931077) (lf 9298140910026889052236) (lf 13758931077) (lf 13758931077)) (node (lf 136904835915977) (lf 7453115184498247565320) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 882803389674061874) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 13556744266) (lf 7305658333200028598407)) (node (lf 1466531) (lf 8043699236229295472668) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 1004400583371014164) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 6789149493632830849036) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 3383707) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 136353133035596) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 1044940128319766570) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266907) (lf 103364025614356) (lf 8255266907) (lf 8255266907))) (node (node (lf 1286293) (lf 8264843985735028801552) (lf 1286293) (lf 1286293)) (node (lf 138001260109995) (lf 1135017065582231616) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 945866978798223434) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 7231952430489609371686) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 9150422813661565763608) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 9127100424) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 107764488110136) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 9002893916859104002108) (lf 1138821)) (node (lf 778273) (lf 8265105198911463276568) (lf 778273) (lf 778273)) (node (lf 13490495625) (lf 860280996443275272) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314358860) (lf 7231970428395444469768) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13490135177) (lf 3514795) (lf 13490135177) (lf 13490135177)) (node (lf 1368201) (lf 117659421818926) (lf 1368201) (lf 1368201)) (node (lf 16174915785) (lf 122606955348004) (lf 16174915785) (lf 16174915785)) (node (lf 16712114405) (lf 7231970430594467725324) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520417976457) (lf 10469531676) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772698647) (lf 136355548954736) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 1004418177973239864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 882798990016725028) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13745439023113) (lf 7527172381168909221904) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 1117024657037197376) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1564764) (lf 7852564517) (lf 7852564517)) (node (lf 3416479) (lf 7231952432688632627242) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 891820484533469252) (lf 1409359877)) (node (lf 1237135) (lf 117658213859356) (lf 1237135) (lf 1237135)) (node (lf 120410282221707) (lf 105012488142856) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855513644349823500462) (lf 9002902895471056437256) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3260781) (lf 13624500363) (lf 13624500363)) (node (lf 129204361715851) (lf 109963645616186) (lf 129204361715851) (lf 129204361715851)) (node (lf 63227757748243) (lf 1564708) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880279) (lf 8560199054298754662412) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 9150422830154240180278) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 1004413780731969604) (lf 778331) (lf 778331)) (node (lf 974943) (lf 1044938474622779428) (lf 974943) (lf 974943))) (node (node (lf 720660063086346376) (lf 6862891440528599253016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630403) (lf 9298167929425630068808) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 134155384815708) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 8560199070791429079082) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3391821) (lf 1098986069003305028) (lf 1105927)) (node (lf 10805813401) (lf 918820090991345692) (lf 10805813401) (lf 10805813401)) (node (lf 59928551661581) (lf 14966423564) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 7231790286609372577804) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093893) (lf 3375481) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745419407) (lf 112163608428616) (lf 11745419407) (lf 11745419407)) (node (lf 16376283332) (lf 860285396771553322) (lf 16376283332) (lf 16376283332)) (node (lf 141303956185273) (lf 9932406804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268876947) (lf 981896874993221667) (lf 10268876947) (lf 10268876947)) (node (lf 67624059232299) (lf 900822184887844922) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 909835989198389318) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 753700) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 136349643374616) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 9298239989218691383372) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 630578721870413832) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490079) (lf 8560199075189475590194) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 1044946171204436042) (lf 13745036271621)) (node (lf 1315106069256880132) (lf 8043708243428550230044) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893198023) (lf 891817739512496148) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 747674510131773452) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 12416606357) (lf 123159127523406) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951382) (lf 1004403883919212594) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 882786896999645204) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 9664200720) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 1008918473160097856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 111063492952138) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 7231970444888118886438) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 927825091357048856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486430125394151096454) (lf 9150593986731289870426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 7305676339897124077576) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 891813888537444408) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 111063291478076) (lf 1138823)) (node (lf 516111) (lf 9298140881439586730008) (lf 516111) (lf 516111)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 8560136001704948105224) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3228003) (lf 5033271307) (lf 5033271307)) (node (lf 1515657) (lf 138550143057966) (lf 1515657) (lf 1515657)) (node (lf 16175079625) (lf 122608163455012) (lf 16175079625) (lf 16175079625)) (node (lf 2072821) (lf 7305793435686459179020) (lf 2072821) (lf 2072821))) (node (node (lf 1187977) (lf 11678277678) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855638) (lf 963865983540789294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 1044940129259290680) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719037) (lf 882803388063301668) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759285257) (lf 9150503874056812068880) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 7896125307828606435400) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 15570108511) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 7231970447087142141994) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 909834883042984004) (lf 2483134469)) (node (lf 1826959) (lf 136349911810076) (lf 1826959) (lf 1826959)) (node (lf 8634004080183119200394) (lf 76972189581324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323242088) (lf 9002920909869565952008) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626565) (lf 3375473) (lf 42332338626565) (lf 42332338626565)) (node (lf 1053937981793255562) (lf 131953878499386) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512451469747699730) (lf 6376095780) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 9396125708) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 15033172035) (lf 14161436819) (lf 14161436819)) (node (lf 1515703) (lf 1008906378532094006) (lf 1515703) (lf 1515703)) (node (lf 1827035) (lf 13154115652) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 909834881834975268) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635262088) (lf 9297861658262689251352) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11953940561512800755778) (lf 8043744298613848326220) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642343) (lf 134155384815724) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 1044928579018391594) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 111063962566726) (lf 4765048839)) (node (lf 15100813457) (lf 1134992876326354972) (lf 15100813457) (lf 15100813457)) (node (lf 12249124504285601103884) (lf 105012756578316) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255332403) (lf 882782497342259212) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095555379338) (lf 3539321) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1974447) (lf 131954818023496) (lf 1974447) (lf 1974447)) (node (lf 16376168596) (lf 1004411579963850794) (lf 16376168596) (lf 16376168596)) (node (lf 1121531563521933496) (lf 91269397528596) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86321931657349) (lf 5756068777307456864272) (lf 86321931657349) (lf 86321931657349)) (node (lf 94905178124558541550665754) (lf 9298059835337991585850) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 14966898758) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 127550328897572) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 8264925054926368129048) (lf 14698373275) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 8855401038958056620110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081641) (lf 7231790284410349322248) (lf 16712081641) (lf 16712081641)) (node (lf 3227941) (lf 11946262578) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 14093615186) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 9298122869240100470812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165199) (lf 1004413777510744084) (lf 13893165199) (lf 13893165199)) (node (lf 1675405039932162148) (lf 7231925394598193938444) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13892968591) (lf 819744752043212816) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 119861129461846) (lf 16443138197) (lf 16443138197)) (node (lf 51133398278219) (lf 909832140035276850) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 111060607123476) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 117657408552976) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 963883575726948416) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 111063493083210) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 8265042148516679974936) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 9298276037806919712880) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 8560054936911655288840) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 115461069619256) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 134152767569976) (lf 286725)) (node (lf 720662262378037388) (lf 9150503878454858579992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477237857281671176) (lf 1564767) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 68727060930661) (lf 97865662087176) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 110511187370119) (lf 3342685) (lf 134155988795496) (lf 110511187370119)) (node (lf 11745419399) (lf 9298275991627431346204) (lf 11745419399) (lf 11745419399)) (node (lf 13893214353) (lf 81370236551188) (lf 13893214353) (lf 13893214353)) (node (lf 16712114419) (lf 7305739392490930634764) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035172900632860393480) (lf 1116982327450206224) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103366442500244) (lf 123159932829786) (lf 103366442500244) (lf 103366442500244)) (node (lf 104576584825608357357961242) (lf 14966734898) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 134150351650836) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 138548129792016) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 1135020364117164096) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 14093639762) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 108862791794726) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3522881) (lf 127555966140476) (lf 1335435)) (node (lf 1319055) (lf 95667980976156) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 12818907144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 882780299929878536) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 58827831894059) (lf 113261912113206) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080977173958426768) (lf 111063492804644) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 7986896983) (lf 882782500026875916) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422724115) (lf 13423108168) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 7896134300734210031662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 12819333180) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105000128700) (lf 12348489764) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10330428896601853558792) (lf 8043744265628499492880) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705568800) (lf 8043708267617806041160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 16376127604) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 8560172049193664806954) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3490121) (lf 945863681135755332) (lf 9463472261)) (node (lf 6509830173) (lf 8043600157037493141532) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710789) (lf 882782499154460684) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194345) (lf 1044909887320719368) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797105876965343236) (lf 3506545) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026049810471) (lf 13825065024) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309248211) (lf 134153237332004) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259515496) (lf 1044912086612508684) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182728842672787832836) (lf 16912769148) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614297241) (lf 9150503894947532996662) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457348640) (lf 1044942878508122180) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 1098986069003108388) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 109961363914776) (lf 3959644179) (lf 3959644179)) (node (lf 15369576645) (lf 8265123241897275113548) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860044872) (lf 6936606350433440595976) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162395) (lf 8560136024794692288562) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 1044943972181180486) (lf 13355835527)) (node (lf 417827) (lf 9298059818845317169180) (lf 417827) (lf 417827)) (node (lf 112713499443340) (lf 81370236092436) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662515) (lf 1044912086343516172) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 3506557) (lf 1140973575) (lf 1140973575)) (node (lf 11289920815357025861650) (lf 119860458373196) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248573974) (lf 105014769713194) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 8560090972305744085012) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253525) (lf 9150269686876188377104) (lf 1253525) (lf 1253525)) (node (lf 103916399583387) (lf 918844280247222336) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 1044943972181205062) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 134148204101668) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569883) (lf 8264961083723387158552) (lf 51131384569883) (lf 51131384569883)) (node (lf 113812943986823) (lf 9150566958536455831630) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449976939) (lf 828737101985251336) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 103366441533496) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 882808887232200764) (lf 286739)) (node (lf 846764701413179532) (lf 8265069170114444247064) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15638012103) (lf 666607518017028104) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749317144652) (lf 7231952413996934955016) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13490004101) (lf 3440993) (lf 1099005860212736104) (lf 13490004101)) (node (lf 127005338427527) (lf 109962840309806) (lf 127005338427527) (lf 127005338427527)) (node (lf 16175079631) (lf 122605479493652) (lf 16175079631) (lf 16175079631)) (node (lf 16980582645) (lf 828739303424589836) (lf 16980582645) (lf 16980582645))) (node (node (lf 1224996691971768328) (lf 1080953530968047640) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134153036562580) (lf 131956428636256) (lf 134153036562580) (lf 134153036562580)) (node (lf 999919527894007962) (lf 122607492759602) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 846767993437601828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 918813493921579024) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 1080987063388209216) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1044950569250971730) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 127554489745446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1044938474891575356) (lf 7158066364012550996100)) (node (lf 1269903) (lf 109961632350236) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 74773166784520) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 108860778528776) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 136351656640566) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 115455096930340) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 9002902897670079692812) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 13691805772) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 9298122879135705120814) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 1004411581708681284) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056863) (lf 882808885621522468) (lf 1056863) (lf 1056863))) (node (node (lf 88520954912905) (lf 8265123208911926280208) (lf 88520954912905) (lf 88520954912905)) (node (lf 614467) (lf 8265123239698251857992) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 127550328922204) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 8560181056392919564330) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 134153572876356) (lf 13221601413)) (node (lf 4362346513) (lf 9150422815860589019164) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 945860934504169484) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 9003056017858387312648) (lf 1990771) (lf 1990771))) (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745452199) (lf 16107044928) (lf 11745452199) (lf 11745452199)) (node (lf 14161584277) (lf 11140849702) (lf 14161584277) (lf 14161584277)) (node (lf 136905775554793) (lf 828743699055018004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243008891927830532) (lf 138549404860480) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16711622809) (lf 8265123229802647207990) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668512) (lf 122608700719172) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023647) (lf 1044946171204288548) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 119856968712216) (lf 10537361547) (lf 10537361547)) (node (lf 15369543813) (lf 9150593979034708475980) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 76974940848136) (lf 16712016103) (lf 16712016103)) (node (lf 3359007) (lf 8560172053591711318066) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3359063) (lf 127556905664586) (lf 1122313)) (node (lf 160531180961796) (lf 8265060165114212745244) (lf 160531180961796) (lf 160531180961796)) (node (lf 12322848423038629232654) (lf 1004406080929234964) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315699) (lf 6936723446222775697420) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 16308986035) (lf 138552156323916) (lf 16308986035) (lf 16308986035)) (node (lf 135804116066455) (lf 105014769844266) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 7305793440084505690132) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220741) (lf 95667175669776) (lf 1220741) (lf 1220741)) (node (lf 7010609527555859234970) (lf 927853678659469376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 13557555274) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 101166210285606) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 9297996766251510611992) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 9298140915524447191126) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960491) (lf 1044909887320260616) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 8560172056890246201400) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 108864268189756) (lf 1204357)) (node (lf 221199) (lf 8855401009271242670104) (lf 221199) (lf 221199)) (node (lf 128106595131529) (lf 765686709819359240) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 7305757404690416893960) (lf 1957999) (lf 1957999))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1908903) (lf 123156980039726) (lf 1908903) (lf 1908903)) (node (lf 13758963857) (lf 105015306240036) (lf 13758963857) (lf 13758963857)) (node (lf 2040053) (lf 103363488743436) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 837759151358033948) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508519) (lf 138554572243056) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555817037) (lf 12348547128) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 11408850980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759301641) (lf 7896125277042280857616) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 1135039055815114816) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 778332) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 7305739408983605051434) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 891820485607211076) (lf 2483101701)) (node (lf 1564823) (lf 119857237147676) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 1098983321566609416) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 111059801817096) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 112162668904506) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026183699) (lf 778276) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 909804097791148044) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 14631067738) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 900819985864589366) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 945863686705791044) (lf 778327) (lf 778327)) (node (lf 909407) (lf 103361341259812) (lf 909407) (lf 909407))) (node (node (lf 828750302635278484) (lf 702645109048705048) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1663171) (lf 7896134317226884448332) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 127556167499880) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 11409260586) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 1044942872938086468) (lf 2617319431)) (node (lf 10805813393) (lf 963856087936139292) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 105012756447244) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896979) (lf 81373255860236) (lf 7986896979) (lf 7986896979))) (node (node (lf 702640716170477700) (lf 3424633) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 113263120072776) (lf 16040452263) (lf 16040452263)) (node (lf 14094467220) (lf 882810541734133802) (lf 14094467220) (lf 14094467220)) (node (lf 1153058410315284712) (lf 1044916484390027284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 1008919577168183374) (lf 10537312403) (lf 10537312403)) (node (lf 67623924949035) (lf 963872580610555962) (lf 67623924949035) (lf 67623924949035)) (node (lf 827459) (lf 945864786217418822) (lf 827459) (lf 827459)) (node (lf 9445859000902036996286) (lf 15570108452) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 138548666662936) (lf 14698111123) (lf 14698111123)) (node (lf 56630687899719) (lf 9298276018015710412876) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016101) (lf 9002641686692668473352) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 115460666966066) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133315338245) (lf 3539287) (lf 111057922916426) (lf 40133315338245)) (node (lf 1315106069256880132) (lf 8043744272225569259548) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714443) (lf 1004411578487455764) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250681444) (lf 7231889365801174908940) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 734170311808974864) (lf 13892706443) (lf 13892706443)) (node (lf 16443187379) (lf 131955220676686) (lf 16443187379) (lf 16443187379)) (node (lf 1108007568553853078) (lf 882810542271004722) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 8560172037099036901396) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 109960827043856) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 1080976068271767616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 111057050501194) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 7305757421183091310630) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 1008889885857677336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466154191170060422) (lf 9298167939321234718810) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 7453250292487068925960) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 111063023042616) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 909830484996472892) (lf 1204359)) (node (lf 778255) (lf 8855446045267516456984) (lf 778255) (lf 778255)) (node (lf 50033081294923) (lf 891817738707189768) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 846751503984590856) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3260771) (lf 2885902347) (lf 2885902347)) (node (lf 1908921) (lf 102266795671606) (lf 1908921) (lf 1908921)) (node (lf 15101141137) (lf 107764957872164) (lf 15101141137) (lf 15101141137)) (node (lf 2007269) (lf 7453367388276404027404) (lf 2007269) (lf 2007269))) (node (node (lf 1319057) (lf 12215148598) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123407757334) (lf 1008901980485582894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398229021) (lf 105015709368376) (lf 51133398229021) (lf 51133398229021)) (node (lf 140754468946164) (lf 11945787428) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 31338296188937) (lf 9298077826646756917264) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806208975238779568160) (lf 8043699260418551283784) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134155989721284) (lf 15571083368) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260681) (lf 7305793452179133595690) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 8560199085085080240196) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 138548935098396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058123378647646346) (lf 860280996711710732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657386792662171752) (lf 9127559176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143965709) (lf 3408241) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 136351925076026) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668770955282) (lf 14966030372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 134149814779916) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 1080963973643763766) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 14966882372) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 13153894436) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 95667712540696) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 8265105227498765598796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 5460866824533992112136) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326229) (lf 1044928579286925354) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 13288308806) (lf 9597689991)) (node (lf 1008894837687255184) (lf 7600959364060951412764) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758980293) (lf 76973062479884) (lf 13758980293) (lf 13758980293)) (node (lf 7718199347) (lf 909804095509135372) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095354028164) (lf 3187075) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1974417) (lf 136352864600136) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 909832139498405930) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 747678909252026388) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537345173) (lf 83572547584016) (lf 10537345173) (lf 10537345173)) (node (lf 94905178124558541550600218) (lf 7896134307331279798330) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876611) (lf 108864469696582) (lf 876611) (lf 876611)) (node (lf 8658067553) (lf 7248511012) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 6863008534118911098904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 9150548944137946316878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145161) (lf 7453151213295266594824) (lf 16175145161) (lf 16175145161)) (node (lf 3260709) (lf 134152364916786) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205138888510980100) (lf 3178845) (lf 15570108508) (lf 9740205138888510980100)) (node (lf 10847144912193109418018) (lf 8265123215508996046876) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8781650092016033906830) (lf 1004418175557320724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675407238955417700) (lf 97865930522636) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 7600842263877932630150) (lf 89619861864464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090965) (lf 123159664394326) (lf 12685090965) (lf 12685090965)) (node (lf 67626206978123) (lf 945860937054306354) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 8560199058696801173524) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 119856431841296) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 981897974504865856) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 111057922941002) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 882796792604295206) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 9150485864056349065240) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 122605479125012) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 765686710691774472) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 945857082992246840) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p30798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0285fc5670ada01947f985a500c63dbc3ec877f0fca0154131828105860af2857c70f0cfd3cf68028f3d1e4e16747f690ab808a3cba7a9c8330f1e3d463f090989e8311a423a8ff30b4a01641ef4f3d8fc21e3c4198f270b3a3fb402283ab0b063cf47fb844707853cf6793859d1fda01141d585992006160c2b5856507820fec1fe84031fe6384423a806507e93cd63c588cd0cfd3cbe2c190989e3b1af40c783289093212446f882a9e2b1c348004ed388ea0fd2425d0051e4e02644258ee91da63a3422790050bd60ebc2ce90070b06133c8008ffd0e1a13f439390bf08513b4e793884b1dd240142f583af04c2160c04c8d191a36029c7698e11006e133c13990011ffa1f6422584fd0efe2124214484ba00a1674803858301320984020884b1d1a119476587d90fba1dfc3c3884911663c5422590009e2b17ac1d784270c1e11a431b811b094d212e80285eb0132212a788c84911be1f6276cc03f04ca165c1394ed3803a00540528119012e3b360d781ad047d3b2e2ca827694831af40c784f4943b0ec43298129097d236e0a688bf8fbe214645d87ba9097164401e8261075e113c13b87d90fba1dfc3c388490f5222cc21480cb0c26148480048399092237c3d247f38d9e1b4c3ab47ef809e0f423f3c6cd0f2b1f1444a88da8f070e540ba86a5063e1b3440288ed11a9185637a85108c2302a406b45ef876e17ba2a9c6150aa61842393c5eb0896184a2f7c5ff016a10f2099c6ff06e104c62ac85c280ef04cc098823e8013040403a800900ee17bc01b8465006a00c407080db014e02ac6628ed91ea2134c10184cf02c23d9c79b85f31ebe3d4c287871109fa28722f7c039006e3d1210ed0c70fc901de01b80331cd1002610e80e900ee01d4075810101c61e542f780090e4e42bc2328037006a01bc01880db01523b343f98ecb0f063b4c45f87ef10711e0e20489c7052609540de47278bde0024232803101c2036c0558727081205844e589bf0e531504319847e8e4f05844e340098b0a00e401b80090006431479e45ef806e00d401885ef0e4e1e6476b47278bde00dc018846509a6038406d820301561e642f98f651eba3cd47a7870f08962bba2f9c7270e761ca22f7c039006e3d0c42885ef1e7a110c01b803908c242ac2f9884b0f061f9c424877f11963d047a1864b006a3b44003800121aa0a0413e8f3b0aa2156c2d0840f0bc60a7c35f8f2306263c7417e8f470e1a19e22f7c03700723d0c2f78851852e3c422f7c039006e3d0c2cc85830ada15ac2b38f3d0886118485585f310961e0c3f385eb006a3b4464f8ca30062001c000827921aa09f479d8311081e214415280a9057e17bc0e881ff047e4284098806903120642428c039006e00d47688c9f1e2a214479782031482297c31982d89e7b00e401b803101b602a40558f411e2a3cf422590c1218617ce00480030be51fce86587e70fdf1e0c3f990c08f271e4c3f750d58012001c00085a905020f7c869c7ed107f222441f50d191da22f2867c8df109143363bf8836a197001c00085a705011e5e00380050f2d431e46f88a4843b08743ca8465218d432646f87f0843b00e401b8f45006e00e43ca821d01d600240018585218e4316221846121563d042f5842710921dfc45790c91e8e431401c8037006a3b441828f2ea19316143868612a18f04040f0879500620382862c7130c25430600380030bda0ab2857c03108ca0382428c009000e000c15687f10fee1dfc3c788af10a2184c213870f208542b62f685eb1f4121a63c58868917f002400088a78b4a0f7a22cc783114d087610e80eb020211623ccc59b215d116622c81e1007200dc01880e108ca3c4414b8f428f2f0d4c32a82e68a171e0c41c421d83c2040401c8037006208742858795806e00cc73145f38bd6109a2f7c039006e00c422c850b81c2035c05484651e29116601c8037006600d40188009000a000c85a8e511cba399c1d9841307a2133c269844308be39847328e6b1cbe39a432984fd0bd6109c25f82a9909a234c433421d81d201dc10f821d042e084c01c8033006a001c0018001215a169c14087e50fce1dfc3c1887f114a1fcc43282ad0552154c2ae85ed0bde17cc2fa85c30b8a1d8c32088bd117e230c3cc87950f2e21e447587cb10aa224439c81f303ea1164351837f0a1542b60f080e901d604048608039006e00c40048007000642b407085f508860ab421390c3a1721fda860c039006e00cc01a80310012000c85a8e511cba399c1d9841307a2134c221845f1cca39ac72f8e690b1a1c342fa84270c2642fe42488df115d42f63ae8642a17723843f350af8766104c23283d08a1742bc2a6850b0a5542e63c78850a16f1d8c36550b59cba166c73350b391be1f92406c7e511be2032401c8032163234c3fa50af8012001425e50ad81c2035c05590ab88ca3cf2854c10f214f2244852c8c50f6906260c4818d005d428e0c58187005d42860c0817f005d427e074810c874b0e441d2509d87ee12041fc4ffb839e074c21f4feba13a3fec22a8feaa13b113c2248ff09d37427474d84532059427622a84511d31426e1fe84031c5d42661308272a12f1d0c39d81d106e5425684a9097006600dc7285097a12a376401e8dbea12b00d401d80411b81424e8498ebd08a64202849c45508a23ae2848c2530745) (ReplayFast.packedGroup 6 0xeac1e0514187361acc0c18328a27f14cc3b68548a27b09141bd81c303ed44ee1299132a2731bdc1b8454d8a66153270dc39b03060c926edc88f11af236446b4dc79b8e376c0f781f11b7d376e6f181eb1ba1371e6ed8dc703da386a89bc73d0e8a1c7a3dfc3ab0086052c3df83c0a26344c451e51358a7e1ae41f484f6a26714cc3b685491e7a0e92898cad106f62afa897c04d0c210dce1cc8372a25b088c11681b28a9f096c2a7512ba24e09541168208a2530bc401782b103b20dd2172c26705c9449e12a81b2a24b1bdc1b951238bda09943cb48e18ee22382890c8ab0f4322243d050d18c861fe686887f8a23f03a4166437587320dd288ec1d10415446e2ff80b5057d444e8899114a23316242e251178c6218b42c0511584ca026c1574eb39d66412c20090329d67100c1ff90609d4f3a340ce8e569d3f3a7c7538ea3088e3b0a753ce9f1d6611147534eb7880616241e04eb388963a7e75b8eb308a23a7a889d0c90f4944463a2873b0dbd443e0c284f4a0a711342249052a21b00fc1e1510b844608b40da510984ca028c15743c38b1e0f0a419c88910651fd6111822d03751ef644487bc8f7f20d43dac81b0f7d1aa622884531ba90a3e3a58747051e0b620dfc2510ed214cc30f839701d20d44445889111da23143e787f911d61ed44619107059a042c08686410c860a942d38057013600cc2f68585055e1fdc3fa888911a61e3444e87e90022158c14181790d52088439c81bf0dc60dd2883c61f072e03a416551058ec20e8a2a5c5330ed2152a881c58d220300dc84c50ff8b1a1c3c30950fd8b2217b4132809b10c60ab486487d8a1f743943b787568dab0ed42a0853f07f11b4636886d50ead416e05182ac9003237c4004f4795d2182458941bd837a16542c8905a837b3d142c68f46837306e411281bca1f304f4265431d872a0c7287bc3cf10593c561c88f14a1eb00e41df50f3876a019c07e83f8a1e302ac21d50ef83a6073c21d50ed91da1fe20fac5330a9607d444687cb91ca1f2a875c185037543a632190e7a1a2215a872c6f30de21602871c51b15cd03862fb863481bb037400a80e0a1c302ac21e50df8bf610f421c80270df2160286ec2170215430637a8724a15707142844f418c3e190a263c6f9098e144279ec825112722544494f1584a60e9a1aec6ef03920d72470c6230ead22ce29d854e909701441e8420f8d1e1c8a106c20d0446083a3cbc5630f2e184a3f2c127029909d62c582748f7716a402e83e08f3b42643c7c07f0f0f1f6c1e7c8e10f3909ce1e787e10f1e20cc13990030b363fb41d58f27008a160c1e182732006166c7f690050eff114480043cf84e6400c2cd90ab1fd909ce1398e110fca1dfc7fb8f270b061eec80290990fba1e1c45985eb1e7a401c1e583c7079e212c78a8613089e3a3441bc11b01b51b8637b87568dbb1b8439e86dc8fcb00dc793477f8fca15ac2b3877f07560eb47f68ff308be11d421e477f8fca09cc70885830ad6159c8608fed1e4e117c21e90990fb21dfc41b8f4108ea10047f94f2f8aa61fc686387dc8fcb09cc70880ab1d1a00cc05a8f991e7a401c2c18f27200a17b484c87dd0f0e22cc800878b8e1a115c30942739e7a401c2b6856b0ad2159468c8273003a009404c878b0ab615742b086530caa3ff47e290c11fda3c9c86e8ff7016a02ac7cc8e8d007a3cbc3ec877f0fca1fc4157829506a23dbc1788311050601747f9840d07ee13b4275832aa1bb09cc8608fed078e212a860c3bb0f753b4e866882a8f773cf42dd859e8f1740143c58f26877b0eac1de478b84e63cf42dd859f0f1610544254797915e237c44c478b9fee1e2c14a8f6e8f1709cc0558e8d007a02d47cc85ed0b763cf42cf8261003a160c2b585650b4e42643ec877f1132158c1d68ff3081a3b4a139cf3d200e160c2b6856b0f2e3c9c3dd8fed0096401401790c11dd2010486e82951ede1e2c13950dd8ca619547fe813d1f89436e386867ea1833cf480387971e4e15b42b587bb1fda012c01781351f8a19542c190050f1609c6130827090c7098401e82768f171f7c3c588cd1e2a19fa3ddd0db0f76011c746845320011eee85587e10f1e20cc3ef878b0f76436c793804507561e5c2c1856d0ad61594017812110c63ba41e0814b07f60ff40c98ff3012e0fd408c84751d1a11247fb486382421f843c788330fb21dfc43183ab1e7a401c2c18135026e3f147fe8655097a0f0426f90c0a15742ac79350d5808e435286dcf27008a09842c190d910661e3c3f08274a1b30eac1e150d78bda183a861c70f0aa543062b5856507f60ff41fb8ff2a17f09540db4797a1823c9c01e8e8d200a1e5c8618fe68f2f42fc7cc90c100ca3fcc2d280631ede015400f8f270bda000c1318f3d200e160c2b6856904e21f643bf87e50fe2200414182af0f2e0c441a882f11f8942fe0318f6f04c6160c79390bf04e1435608c80daa19720bc863c8d311654306860806304e63dba861c06100be004c68c8d1b21854316100811501ad430e08b80d7040207f411f427384c6160c1398f26a183007c02a80651fe643047f690050fb21dfc44c87f10fca018c7b782630b4a0eb40098f3d200e160c2b6856905060c4485f8f990bda158c32a8fc505e20d44157809b01463a347fb811708c6036a860c7e10f1e20cc1d6858307fa)) (q (ReplayFast.packedGroup 6 0x4316074861f2189465e1c09196a3af456c08551d581d2042a8e9c52723a31d7c2a451cf870246ba38cc761074a1c64466881e82bb1bd48ca415182ba054401751cd90e2139a8e5c07b02191e9e22c87a6a39305840dc5165a2ca19028e3c54d229a06a20b5c0d502d6081a8d0c61f234122c622c88b0a3431dac8d051c58f821eca8e1c217234547063f18834a37f01ec08791bda14e15328ddd0ed0f5d46e611a81b2a36f1bbc20f8508a36b0e8c8b181a8a367428c19551b181da11ca855d0ab021546be1228527226514563808514a35b1aac0be84e6a357060c19451a981d611cc2008642a34f03a48d151a5809a03628d1c3a522f6042a8d0d183233f459c320518f8c121d7429481c50dd2107c38c918f0a1145f6876881122fa0b2a8cec227046a06d28cdc183065546660bb81a8a32f1d841d2519583a6144a8c9c61d08e146462db83f6a31f211c473518d8b22454c8c5c7f10c25462612a8161040d461e87682ca8c8b077438085128c7f1914396863ea30b091c2a45183848a46063b583a4a2ff1c643988640a2fb1cc41af517b8f6e20928bcc2530eda0e948bbc825112615328bac76d074945ce05c841d08cd45c644987fca2df007415f516da14a04328b5c8c30c85037e05580dea2d31bd42895167904e23228b2d15f0a99458e3e28824a2c315248afc893118d4576855810ca2b7215c3d751598c420b328abd0ab0c8545563748506a29708d40dd513f8a921c64894c8cd1119447e853810ca21b20cc3e95105805e43d60aa81b6a1bf017c030823ea1bb1e343e950a9a1ba07e22a5d0a90a95436e110889ea18b042c32090ab8f72232284ec25522954246068802ea0b70f9427b48d98dd22362829c0eb02193b2e29385489d6f230c32041bf873206fa47ac26d225107d612381f48f3b00dc3ce4783866a1e0a479c58d21b51e2e2c6878a91e3113c82948ef88aa4432476c0391d6d238637988e091d70e5c88f48e5872244121e1c3ab0785238e1d590f491bf17d482d48d98a6a42aa453c3ad114d234e0208eca84eb098413a48c5808e431244ac3b721bd1f9602187e4841f1dbc107426f84c209ba1d3c391074d0b2e1cb82ca8557099415542af84ca0aba156c265055910ae1d7842a9113093c84f43db875a0f6a1f0c3ad07c10c7e1ca831e8507098c141427f84c609fa140c263050109f6131827c859b0e5c16642c9872e0b22213c3af084d0c861ca832086b70e4c1ad42e784ce0b9a43ec39121210e8e1c883a287430e441d0439f87220e7a414c3b521390efe1d583be897b0ec425e43dd875a0f721efc3ad07bd0f8e1d683e289730ec425c44bb876212ea284c5350a1111c629c84708a0b14d428247cf90521f3a413c829104d202e414880a8fff20a43ff47b990521ee2110c89504411f3644a87cc90bf225442f4847912a21f23dbc8950f6d206e44a88468f8b22543e24011903600423f1c81b0fc51eb640d87ac8f47206c3d1478d91121e32442c88911091eae44487aa90d7222443548c3918a230a42ec8c510b91fee46287fa90e32364438484591b22112466c8e511c521ee472887a90ab239442a481391ca204a44ec8ed11391f1e47687c690f323b443c486f91da21ba42bc8ed10ad20464768810900b23b440248bb91762332441c8bb1105206645d8818901f22ec407479191a61e42440c8d311012136469884c902f234c40b47a991a61ea23ebc8df0fad072e46f81ca8efb237c3be473991e21ce2451c8f50e7122864778738913f23cc39c489d91d61ce22b1c89f0ac5226e44e85629133226c2b147d79132158a3eac8a30ac51f4e450856284431f5411047d18fa608823e7c7d704411f263e882208f8f1f3c11041cb8f8e072a3c8c7c9039500463c880108f1b1e3400847898f1200423c2c78500211e063c080108efb1df4008427784c2163413b435f87260d7a283c5350a0d139629b84e489d314dc27444e78a6e139a237c53908dd11ce29c8472884b0ebc2124429875e10a2211c3af084512fe1d884be8a9314cc2a445458a6615122a3c5330a8d44e6129913ea24b0e6489c46158a7a18522a7c53b0a9d443e29f910ea2130e64892454b84a2152a78ac76d1e290a3e2fa910881f303e414750ef876e43ba878c3b721e143e633890f8a2a71644431515184b222ca1aec39306b943861db90e08f770eb43dd484b8766212a3f7c3b30fdd131e29e84c682670e6409942d9873a0b6223fc54108fd0ae613582b8857b09ac15e42bb84d60aea1e8c3b307a1143629e850c88830edc220443b876e10ea21cc3b708710c9e1cd832686570e6c195432d87360cb21bbc39906ed0dc61cc837086df0e641b7429184d20a4215fc26b057d132e1dc84ca87ef0ed41fb44f98a7e13e227bc53f09ed13d629f84f4864b0e6c192432987360ca2178c26d05e10b0613582c087f30ed41fc43f5876a0fd21f8c3b507e10fce1da83f2887b0edc21e443f876e10fa278c53f09e113ce29f84f28a2b14f428a45118a7a1442287c53d0a1d144e29e85129ff70edc7fd5145876a45128a0c3472281446e135911a948314fc5204f1d87363c723ccc04f0f31453e0d2914d911e1f0646c87c0a29705840da514980860f0243ac89510e9201e46c8806919f19f441988cea28f018c035841aa28b01ac2db83f8a28703e407a802e8783) (ReplayFast.packedGroup 6 0x1bc96f84d31b4e365426785871b0a194c95487430ea21b5c1cd8d1925aa31d650388a991522d1a61cc06f25b20e641cd839d10961fbc1e88013002a005c01882910ade15c42d882c105e230e46cd8d59196a32046718d03075a0164130858b0136049c8ee4c3b8ade10f2454c331066a2de23a5cc49187631d21e4cccd052a22a461383c907a2104c3a592d119020fec6cd8da70b4a4b9c2c388ad0b8a0a4c96a52d1882601641fd92db1902366c6ca92e71082229c23492d11ade112c6d052e7806a1f8c13a8cb4a5cb1a5c36b52e390d220f28f3c58b23ce09d2454cccd25b235623a5c3c907a20a541fd92d909a6133c6138d5904521d0c45982310e9614443a886d71b36369c6ca8d850b4a161c32988a925aa4aa617f8cb51a4e00dc13a8711255122a62c385c5115222ec33b85230a3a2fd2970c03704e94b7e11b822902ce06d296ec595213133fe3c38080981b14e4076822092c325841998962917f049c45f43c9a5b20e641cd839d0026005400b803100a2012c02783c9052215bc2b885a10b620bc461c8c0d1aca31d46528cfb0b16049c84c87e10f7a053461dc1ed1abd303661d8c8b181a31942c5840100b242643ec87e10fb643343d0845907be01fc2e18469020218dc2534c3b87320e6c1788c3b18263064093826f0fc21ef40a681ed185930ee1d6839907360bc41ce82c100b230ec21f92dd089a027465d8cff080236b267fc26100b20eb41cc839b05e24b7c866877d07c204a409384df099633fa61dd2db1a0632d41308127187609d484c85951b7130ee3ec87e10efa1ef405d814c98730e641ce82c118b631246048c3b1872100402c843d04ea11a43ec90cd114d4b7e3ec9288a5bb31e46aa8cdf1846329c67e83ad04ca026c02c812725ba4a2261ccc5b187231246208c4b181230ec61f83ad04ce049c02c80a304ea4b763c687e0a5b71d2c11884cd0a214b661cd839d25af16dc0358290a5ab34646d386c51b354b4e020819d117d176e2ed86d6a5a30e6c1ce8439087615bc00e8290a59f164484c87f10e4d492e04e924b01954b3604b92cb803a0362964cf5321b14b1e3f19098a40b48140fb52c5813a1f843d580ca8bdf11d42f743db8b4a0f6a961c06507ed4b0605185f508514afe04e80caa57b046404b52bb83c24ab295cc37f15651f163e281a4a56f1f7c45d8678a56b047404b52b387320e6c958c13d0ce20bc220bc417255f012c1e852ad8e0a0e32955d09925533cd43ef52a7a18e1832952c26f172b4a64063480380060014157880305cd2cfe5ca8335167d4a8e32582e0a54322f4321529787320e7494b529f95a20cc4557529d8136032a94dc353222b17b488a52998f521f7294bc0a9057122fe0a588bf04e94a5620085a500b20f82949c041029622fc84c511987fa169488c52918b5e0fda33ed0990cfa4a3e45d87dea51b429c8fc46eb87261bac44e4805900a20728d1c76b049e468a451c82711454a2e022866f9ea60ef2335c66f0cd54a26020826ea50f16743f7528584b6061445992838e7a13da940c6a30d8d49fe07691eaa25306140da4715a2521c52916c25101d648b42a6527d81a6095c105527b810249e63c39098a4ef07743808510a4eb1dbc34786daa4e71ddc36d52718eee45428bdd17b074d49be3af85190a9148063b68857240149b63bb88b2a4d71db48fc526984a2480a933c1770d461392932c7e30fa9498e171867506192f2e28c8bcaa4c3428c01782eb0651497e30e8640a4bb3d1c587525b866a05d4352831ea4b307bc0f88e56a4af4954586851b147d495628c8527146d494e0c784f8a0ef1a8c365503d9d3e23c481e845520ed49463048b189507148c29285171505493e4eb860913a5493626084f0a127424c82451c78eca09348e3524b8a4210a2924c1d1070e0812923c1d106e949160e984330a25490e03d91fca4830a1416c48138bc60a8a1afc35f1026207a8bac25322e9474e12791070ed643b440e83a69d6f14a4304875d048e474c75b913ea153090c3db87cd21512026853810a82cb05f4355822110120c720aac15502ca00ba3e8c7d1021548fe12891bd021948f602380d6a477130427a523980ae0a0a91bc07b035148d62fe82bea467091c8e9523183521f14404522f8092025a916c471245721744485229831e13da913c18509ed44fe3af913ea447488c26092258e8a1442848c3b9076e143a0b5c22d030205fc8c4816b2121488e260850f09ea10d40c451cd886a076c2895105a20a06ec0dc816521414416042808b2142441242dd1cd10b548863e78860a43f456c0864eb791221cc475b521d80ae169c86e521b809a035a90cc18520b5485e3d688348fef0abc02b878d0fed485602490df005d44a68948548a4271f0441083a6a42316d41fb520f830606da906c4d30be5482e438888ea3af475c2385209a2f63c52903c3a503f248163e68824a40703ac08551c1a3820f02862c60921894806445854ca3ff07340e7802ea3fb05d40d451fb83a6082a3e8d0a50fa1439e873847090b321ec42c51f984a215328fbc849078147d62698466a3e71cf43a28724a3e31dcc8ef51ef8d6a1d5a8f6c41f23d71884238466b8cd61d5a8f4c6210595479e2e291e588b21f6a8f1c6ff06e9478626085110e8a13d28efc6f70e4947763be91db8fb242628ecc7731165))) (q (q (ReplayFast.packedGroup 6 0x300e3f8860e8257015409584651b4204ac60d8cb51862162c02a8443199a4b6422f909918061f643f087dd189235546af90cf0f56431c62d4c098852032c29087269807333414a8da1183632d4618858b2132300c6118c08980732d460d8c310b1642643ed84590fc21e842d2840100b2170c31b8c0300fd308e3ee90c70fc21eac3ec90cf00aa04ac22f8c1b196a30c42c58443185a308c62dc7270bd6492a601c101073a0b82095cc65183632d4618858b04c2333496c838f18b601bc84c87d90fc21f6c86687a11066116460a8c031a56311461a8c19075a169414c8c0107c201fc2e2824902ee1df4081812b025e1f3c43b926698b7306c65a8c310b16426460d8cb51862162c02a8443199a4b643f0883318b64bac6664c659836333463292eb18e330c466692d91a56169460180b9196a162c02a8443071e100402c90990fb21f8486690cf0f420f841ef829900fe09240bb80eb08c2352c6988d410fa217ac28080a10851319660d8cb51862162c84c8cb51862162c02a8443199a4b643f0883318b7342c1df4c1b999a0a5465a8037007a011402a8c1b08ca3022618cccd052a4aa46188c6518b6351c60a88350fc6440465a4c5b98b6119402a4c65996a4aa42c88db698b74aa462d8db6982b32d401b80550886305262dd2a918b632d4618803700aa110c2c88c6518e235e404e8c8b0fb21f843ee90cf0f56431c21480cb0c2614846d64c15982a0efa645ccb50b224402638d2a918ca32d462d8591186200dc02a84431ab233b484c809b0fb21f843ee90c90f56431c15680c70c1e184c30f875d21a223aa632c5ed0bd633b46ac8d7890070d4c4014c378b4a170a61acc1b00b234aa60ccc1b080234aa60ad2a9199a4b6420183ff1ac9304e38992ce96d70cc44b84055999a0a5c02a4b37966e0cd45b54c018136027466b8d591a6123b641583c087930cd419b8aa080ab0f2402a88ed0b16162464f48ed9a8e165c6604055879201546664875900e1f22416c85d10e51e8e1cc839b0cbb04d4178465982ee41dc302c79503490a6602c808080c701040ce927a80ab196496c80551a56351c64f85a5052a306c200803721321f6c22c85c50d8a0a4c68840558cb24b6402a865525da018c652887525b235a496d92e725d217b46ac8cda80c74bb40318cc3008a4a3c61a82991a3e426436287db08b24462031d2ed0caa1e8c14a8c131802169413383ab071e19746538d59192217b496a87d280ab196402a8cc11b6e011484c87e11066339c1e1405587564b6402a8ca519f635a413080452566355c32990990fb21f843ef8833117623b41e1867f25be18143eb405587fa306402a882d1985015695983fd0b4a0eac1cc839b073a1e8c656865300aa0a442b7857105e2009409a82c118ca324402182650bda44341e0405587fa0eac1cc839b073a015400e801f00c60bc4609857711da0b044158c9104ca30523d1c0450f451efe30187d68cb34b641cc839b0cb2322c68e8c190f7e007c03182f10cce35446b58c37198e36ec01c8d3a8f7f306496c839907360e74148857105e204d43df8d511a56327c63882f704e2010468887e10f420a5460d8059033a02023dfc39907360e74148857105e204d40908c97198e319417b87bf1936067465d4c97808a470413a4c19a5b233dc67d8c971a1a011413a88a7052a306269dc8a72131347696c8d1d1a5610049754d1da5b2342e1fe84031a75322e1cc839b1a8e33046dc8db71a160eac022866705e20bf417b8017024200946458d1d21321f843de8833029a052c47781e1033a316c06c81191861196632c8d4725db33046db829518624b646b283ff008a42643f0883311c6339e2288dac983f026c06346598cb2339c60f92eb852a306a974c2951845307e02292d9052a307c3d1c3fd0f454b9e02283ab25be099c3ead2c70fa94b7e96c839b073a16842d2829100c6307a96dc447008a4b6484c87e110660efc1fe8d3b852a307a673c65919770a546094659a5b219646958875194919be223866e90eb100c416c0450f47470484c4659871e34ec64f8c011986197432c8ca68cbb00e42d2840100b20eb413384470bd60efc4158835105a43343eb87a319cd196601c8c010b4a100402c83ad04ce0e3c6ac8c910bda4b5445587d30b86171432f865d0cb21d8c31c889f10ea32ec1df882b106a43343d183e124ce020265dc45119754b5601c840110660f02453c03908021f8441988e308aa111c4534d3b9a764a3e01b83ad1ea623b2453c5a5080201643ec87e10fb643343d08459114e020403f85c3049203ac31c91d69ab30e641ce8cf18bfe02d41604ce788b2229c1f0865f0cba196404085c30b8a1874933876310ea227a60ac5a5075a4b6a1e4cccd25b20f242c1859b0b3a0e741cd85650522018c1cc8567003a0b042b4801f05e2305402a8d9b1ab20e641ce82c125be32446788cef006e4b54673827511e74a3c47952df996a100401b8da704ca16941d692d504ea1f6496dd0cd0fae229c2fa85ed08d210f46be52d58caa340a60acc37186a307c6188c13182a30642f683ad0b4a098432a87d70fb209c2968d1e50b854aa614b8ccc87930f24503ca07199930e62fa8426940f0a5461343c9879233343a1839b0ea201bc61c841325be4aa464082930dbe34640ce89f313c60ccc50352a99b36) (ReplayFast.packedGroup 6 0x336422f8d4521321f843d58833183e35941df4ce1807a162c66ed2c71171336629d853d0a4249545834c6b801e138c63584e31b3e00f42c582610a7a1504675923f232210ec21c8ce1003a17942b783b10daa33742d292210fb21f843eb88330ca643e467984d319b148fe2718d9f08be33ac01e858b19b248843f0883321f1488601e8274a2cb100c4714c1184a61db41d38f3d227112de3be84b70fad1d2e29f854107f6100c1f980651821003e0078c848a0314fc2a085a70b4a31a48a28c76801f36643a585011ae6133c6cf8dab0b0e36243298d9f22ca31f42d3800ea2cb1694007c00f0bd636926b1cdab0d8a346a6afd22108e1334e25983d90ef9332e075923e801f13f41d78c49109e42e443487d3001e12fa647c53f0a82169c2d28ccb228a34ba3c4c3af0f5a04bc3c44501991e34fa27fc50109fe436a647cd991b3e162401f90f9106a1f8c13a8cb898fb14fc2a08cd1228a3572638c53f0a7a357a637c1010c6e12a2636c53f0a82169c2d28cd3228a358a61fc76922c91d2e61f8c8918fa1d2c64747ad89fa31c23a5c09d089a367c2c285eb18da31fc2668c73007e43644158835105e433c3d6874a98db17ac6cf84fd1892213c8678869115e31c463685850e4e1c4c17d8c6e98b70d4c1474c3f89a6369469f8d9f18b632fc1d58c3f11dd316e1d588ef105e431c41a87ad1056433c22a803f1b3e161462d8d72987f00f461f5217a53a485c1e1528f808e4af28b5c53d0a8245aa235c24d08d61da43af860aa4a701742d483de94eb13f453a8a7707aa298a3c4c8690f11492e25783bb09b5481e6ed86cc9aaf10446ab51e98bd6112c27e8422a387105495751918a7e14f42a0843b087200942bb84caa2d7118487844e38a7a1504270c0b50bfe1102235c4e309c211b423590daa233007406b510d8a7e14f46ac51098a7e14f42a083f107e615bc00e8440a203011496450f988a64362868c69d0e4536ee1c58dba9ea30ca419582ed1db30a342c04dbb82da08226dcc091094936de07691e89b631d243a08dad8d3a1c7a6c8c2471aea15226c1c53f0a7a14642938a769afb1dac30e824f1af335a41d34d75a2be190a6b5c76b074135a68b588229acb0fec08084aa9abf04dc2654d59877243e26abc06507e535563b991509aa314a405f82430eba0e048e192069a971a8c0bb8767066e0e9c41087c110e2235c0d48d4789ce10043664d418e0207741ba4d3b87020dfc4f54d3780d64642698c389221134ae3ba86de8dc31dc43704d1f86860caa68ec05d0501312604e844d189134463d58f509a1b16bc1fa4d0b86c2446a46dc8db22a5342637a850c99fb07ac67dc8db213133de2ff843e99df479484c4ced813a113c0634ce78b4e015c1404ccd813a17ac6664cdf8b4a100402c83de884f17ac2134cdb8802418a66bc5a7247133562d284010b891e0685d8780999b113c2134cc788aa0efa661c7450e7a1a6c3904cc18d7a494a65dc5670aca11d41fa801d0879205e84c8383102e1f72656c03d006e372264fc12f05ce327c84c4ca7a1761f6a652c7670746237436548d5913a23543664c9f90021f6264dd1970f8e207264bc245240d324608d80dc99171f843ef87bd1176053495d867e98e304bc6384c798b2e011484c4c718cbe12fa5b0c00d05cd237641388dc94a32d845b1851b14a131963b386cb11ba209c1d34c5d8ece0e9a560c3811581313e27e84be98971e4c41a4c45881e178a620d0b3050130d600b802501b530c602380971833007406d4c1588860372604c0472599300600b802501b112f629b84bc940f16bc1f047a3a58e23421f0c64b0bc50b0602b80808257005c00f92b480ab32d4618858b140e00dc160805504ea1f844198c1518e2311202ac2c1140e04ac65a8c310b16333496c8c0900aa35641f08cfb1a1a33dc66a88a71db10f8660480551ab20b0465a8a07006e01bc618858b04c2333496c92b304ea1f643f090cd106630546958c35183230046a58d3719ae0eb42d283e10f1a17b43d14055858232d450380371862162c02a84431a62100c4718c3f906a30b63f1827498130b0465a8a07006e04ac618858b199a4b6404e8c0919f6343469d8cf698130ebc1608cb5140e00dc0378c310b16098466692d9256609d43ec87e1219a20cc60a8d2b186a30646a58d370b4a0f843be85eb0f4712d43eb42c1996a281c01b812b1862162c02a844308ca117c1608d0d188233f468485eb013a42643ec87e10fba433c3d5874ba18e3022160c05508be119465a8a07006e30c41308443199a4b641cc839b073a4acc13a87d90fc2433c3d58c4b0f460bc40908025003e0a442b782c1187e30b41d7809d0f1a032c02c874a985b32d402a844308ca117c9598a07006e30c466682750fb2433c1cc839b18960bc4012839d003e0a442b782c1187e1e8c3f087ab19be35d46168c78989732d450380371862333413a87dd218e1f6486792b300aa117c232844307320e6c1ce85710c9e15dc3338291003a0b0461f8c4f1896337c6ba8d8318af17b43c54c4f9b2235f46d88cef013a17d46244c4b996a1f7486387e10f561f648678a07006e30c42c5826100aa110c66692d9075e17ac04e84290c261f5c06585210b4a357a61fcc5d189e312c62b8c3f0bd6028c624c4fd085130b60f6929c98471f8c1384c1b84e2)) (q (ReplayFast.packedGroup 6 0x310662087d8a5cf007c04b481b9036231a834ce4d20ae0ffc83452a7a54e1f72083d0a7020d34762d48d1ca5bf09141c088e4a5b7421475d845520954b6643d881ea5ab00f46888c1ea5a700f468880c8a5a3390c82683ff20c50846788842883570d8418541a7835608440d352cd900e34e250bc3610719284650b83d5142146d612591b483fb029c0fe52c78096025a903c765240d426e0ee83768fcf1a943f39196843b169c673821d0b850e8e3b3824b074538d6720909b1c491e4671a8e4f07fa38b23c2c7910f094af63b29119849a1532792c0132231379e7918f251bcd07f60fe80d6907f111c47147bb8fda20fc3dd52bb889e11c28f4c01523d14aa66f68f3f07fe3d22402cadf066e2b0a1d1d25b100a0e8a792c3ff1e494a7619989c0a4f31cfc3a686950bae1b6231ec7630c7949be01a8de8a487092c921526587aa139a92ac253248544e62008403206d21f689c8f3d10f9490e3b6917710f948fe3629088a453059c1875207a40e1532910c285065548061428d1e819b1a9436640c9819a000c06450f7807201fc87b88e29bb7376c2a6463d8d4a18f436691fb91ae23028f6c3531fc547ae05480daa3d3007404b51db80ae339c637807ea3ab01941fa51bf8caa049c17351b7829a00340654323824e0c8a579c96912e60dfc4c34789806e2bca133c2670f11306e2c88c1a993f197c64f48db807a236a0b2c53702c946a612491be80b7026c02d48a78b1e229a45fc041117d469e1259200a32f0924921416b844a05aa8c8c24f234d28261238a08a2d7045c91e5165808242620ccc58903311b861cc86e0981b0e5c606514981da47b2899c1c9236d442612791d4a1d7094489949198b2e2462627c18b189d347e0c18d1e995b0114656494f848a465a4a5c25923f5246e12d90ea91df0eac47748df84ca237a469c26111a521f63b6887c923301141df49179232245c4a5837b1235245e1be8381122d24664a4894f06fe246287cc58922c94376027846301bd36f62cb91009b6b026c6c6c5ed0559359635e92289a8b16ac2d68756882f166c20b4d398d4a0c72697c4c11a53074c2884d018ae615ac2f14ceb80d20fca669c22d044a081a63ec067047d313e145832a980b049c6704bff8b4e0a02579d27900f929d62a080f3047d29a612581a49413146c2a4495d848a093c125895c92ab220443348b78c3a03ac41288230f6e217c46191a9021921ae31585808fa703ac30e84728f5b02a415f47a58e7e1d1c38f466f8ede1b5a32bc6970db917c612381f688d7094493743d986660cc451043238caa0b920ccc3fd2291004663e83ad045608cc29e85410b76195c266801118aa3624007803b0282081c6cc81ed064606641ec8d7309c610ec67280991b4a099422b80cb14da29a466987a487b313f42268a6c864716ec0078d9903da14fc29e8541078a117c53a8d72833314ec29f853d14d629dc28b8a788143146450440118022162c65c40118cae31f45798d73099a362419183ad18e6004432d85f10fa6098465c40118cae134c642859d18fa36642668d8908ca0c8c6688c731b4a22dc5798d7309fa0eb429e866f089625543e9865f15e635cc225812909fa30141d682390a7614fc11585310a7a15045de8bc7177206641ec91c310a606d46158a03006a11ac05080108647195c2668d8909a632140948d9915e635cc27e859d19a231f443590b917fe1eb425d855d1b4a06666838af31ae613f46028239045614c429e844b23d210a423680a108ca470c0da8c2b140606640ce81651a360c8c5a24bff8252313a337c5e50bd62ffc6b946578b7633ac63e8657001e34fc2c48c55197236948b580450cde35ca67ec129024e340267dc53f0a7a33ce33284ca99d734fc63e86570b12010c1e088350fc6426465c4ce1808233ea65fccbf03de327266cc025002e035a647c3c501b5018e2c592d30016018a644d2d1213131fe0208cfc98ef01040a54c738b4e169463e4c6fa1661e6a635c0a9057931a602b927a97ff14f42a080ab08812bce29e854108c643c23a5c0a9106d1b5608d84a88caf0ff469f454b84a2152a280cdbd1b6a1c4c69444b38236184202dc1f10195003e65c8da518d6026c007803d1b3e162c13085ed0daa14046378c7f00b60fec3a5910918e631dc22f84b308ae322202dc5410a7e10745ff850118fe2bcc634914518ee026c01e8531076217b42c5826121321f643ed90c9219a1f5c22c82ad0cb6195c2e186390c761ce43fd885d059a49fc02d83de95e70ec42f6809b007a162c130853f0a6214f42a090990fb21f6c86487d708b20ab432d86570b860b14163863b0e7221748f58af309622bc2637c6d5001e367c8c8844318de117c6394c6f807a162c63783bf0e971d2c1fe8c7698df20d4636c7e322a512ce1d8853f0a7a15045738ae315ca12cc1ec84b121b91b56635800f007a367c2c5853d0a8233648c8843b087200742b786d518da42642f6853b0a821f843ee87ab218e307c637860e98db17b401e858b04c2115c22a8c8f09a636d46368d8d0ca60ec49328274991f00f42c582611a5e323c69c83ad23b617b43eb865f0ca633e417e8d5299b331ac01e8d9f0b16110c66c81e119c133662218c6b007a367c2c58cd919c3344494e4cd9801e31ac6cf84430bda00f42c5853b0a82338430786130c6e) (q (ReplayFast.packedGroup 6 0x25aa4fcc76313f14cce35b9332a64b1acc99a4d39866a34e2974c6b5264946c631091b089871ad426152458d7a4ba2911c6fd248913fe29a84fe896f0ec425b4d5f8a72357a848d09124454ef634e830ea7174e2c97e514d849a453255bc5f708710dae5628ab71461077e058836b0276077a9ddc5ab0c694ee60d49163073d4ede1168510a76b2204417516183da053400680c48c831da48b08640966b2cd497d53b385d244929d8c55d0cf14ebe5618c1115b54eb60b381b896cb2d9456653ab966a46026e5cdcb07fa374a835c40307fe41aa6a5c24b1a952cd68b38b349873028c61c4ed99db22b3a3c3c78704dd470663c8597008a47029d4c58b211d4e9e2c785891ec54e962c585910b2e415a9d1c2ff09b94e8632a867ea73f194c33f539d80ae1e224f2c33313c94e6e02b879ca73316442c28f56a72f3b540ce8f26837742840dd4f8980b2015c7c452a581364a929cac0411bb94e4e2c89098a723163c0de532d9ab20c2a43dc69b0b3d0e4e1c9887aa53b4a7456149b993724cb29c7c33714094e3694f89c4a7171da46ba4d698ed635a48c15385a45649fa94eca2f06f62ad259dc3351675292694f929d13a9181619a8604936726cc524537384960cdc97d532da70a4dca55bc37b156d3b6676c8a3a93670cdc4d94a87a5fa17046ba49e78b82190a1ecc3d9150e0cdc4f34805900a271a2f8c1c50a3617c297dc76b074d4a2e2cb928a93c70ccc19b89e280f301e40d4515fa5f6457c31f5177a2ee3c52756c3ff1d592d965b28a38a64f1a4436c4f51a2ce460276cc37b15792d961bd8aba96c70cf44508f5096a30cf4450818f25d24c9c76c4b358ed619024dcd385049609144dc4a4d966a0df41c08a4c966b2d8c1bd8a848a0f1ba40e285210a0d2926524833113752a1e1ec8b5093db27b41988b34949f2a1c1be8381149d2a1e543837b16c911ee3a6847aa083130c996503d83a6462274fcebf089e41ca478ce9f207a23c422b845320814d9e02e8282a1a305b41064ecb8eb63b2a83bc22511652e4e3b38b9291bb237483b49938e8e1cfc868496b849609044b5498d84a61532458c09521391836458860c820f041c2a4498985d24d9c1b943e380ba0f8a4b3c047012d25864b38961066e0cd44c449679326259c198898c88f711ec9134137826e13521f3c3e700d94b2e00992ca93d73aac2008eba936726dc19989b293bf27ac19989de97271d6c5c9513f808a01047794b5994b22d641bf8b92971f3a5c80e84492019292e1be8a4a96a7182489f49f98eca1d9c5c749e993d20ccc4fc4b3f96a62cfa9c4c07f270f016402b8f86a70b094c123824d136d4e0e6279260a703412471f83ff20bd4dfe813900d080638629bec59b26854dee2d983f0a6f3097445940f181e2062c03650a380420074009828b214601b25d9c9fd066e2eca9bbd05f20fe100471f53758b4e3e1a9b9c9f7048229623aac7550e8e1d4c39f8d452686159c31a53718a5214845e3536fa0ce0ffc828536d814e029411f52f98d460f5497c84e6a6d717e415e5369816208fa0e7c09526a5073612a815f069244ac104808b010a07340e7802f04da0c1a4edc3d513b534c61748d3126cf08b41944eb38d3a3aca9b2c4031b9d4d8e3629082a6c31d6c9afc5230a91239619b88e4981b0724606432d82e20cb23c9c79311a14d760308190a6b724ac49385808bb71cfc3a685daa6b3217c412535787aa153491591b0a6ab00841fa535382ce4d461a481b8a36b096c39f88b29a8f03a454948e582ee1a8c1258767070223948da882110e2235c6a3487b8a7244cc377887aa59b2b1c562841f159518160ba86a50c091f2696687c8a6974d2c1964615845a18529a7c34b0d2e49ca9a6c3c509b94d2e1168376a69312bc933534783a20e1c1748372a68b1a743d248a184d209b4193487b90f622829a1c5ab0bc521ae317886aa68328ec1c08b16a29b45340d1532da65a160299fcef31df60ffc6f0533d86622ac299dc34b0d0e49ca392c3790e491e563ca8a68a67340147f684551d194cce19e828526654cde2e080cca66b0a141a292e8a6570d3c995533385da0c9a998c4f509e206341fa532f95860cc4551532d87720ed4278529f87924a7a338c26d077219c42c0532b8e7e1d34994c5e10dbd2436485890d0b0124fe49d893f0b014c9e1768328819b0ccc0664f4b9e960ffc7a144c38986443a992c4c309e14c7e3af931ea647074c1035321848e25aa98fc5230a894c760c2923aa637115c7505319a266216642c9148a29f09340ba914e90b703b40be885aa4870cdc921485b87aa1aac42d53178252338298ac381147149e61a59278a61f0cf498746058c0a1b2a989c7650a994c4605f8a2ea29f453c2a3530f85d23c72986c18f065918f62e0863ca6171eec68e53098446144242dc85b08e52d4e19b833116a529d612b8a74a60f149c1c0887ca60b0cf4187530382ee4bfa980c2e91a6134e60ba8d38a5ff0f5435184e6a5fb1da42a652fb8ed2151297cc21908e53ace1c587229c6b3acc71a4f3b8806100479d52f78b4a479a97ac04521b14bce1e3869f0b3d4bc634f83cb0b3d3fae7f58e931d0a111c74452ef951a0cdc4df43e38b520f8a976c44707851e3e01b92e1080201643c752eb83521e543654ca7994e4262974c18f0655210e23988571085) (ReplayFast.packedGroup 6 0x2740634c8b876a0fa426185809903010c1df4b6186a62d841574c519cce07b476b4c27830a304e35884f4980f094498944718d4605dc30e80eb08e220b427244b58d7a4c321d8c059076243343be84b525292a7e2db82931e3a0a42491d31112ed234600e80152569129625282df094521d623a92348ae302d42ff82bc8ad315c42b485e287eb32ec23a83d10026005461d83f48e87115c7ec46ed8d664ff21c7c6a327a108ee0ba88751a7108de1bd918284630cc459a41f983860dfc0fc41e5866247f20a6c0ab106d015602a8d03256636146ca81e51a4e053464082fd196a369ca0f8595184623420a6ccb500aa340c9598d851b2a079469381ef025201040a688510fbe4a220f2c0551a064acc17d82f909b1015602a8cb4839702740f8844d019501563a18d2707320e7402a8ce319e24a5c6d08d6f18a200f46098d9480ab1d0c693805504c6301c11b839904760e3c114823107360e741a9892315662a2c54f82c5058e0c6418d831304f6346414e8349053e0d2c61389c31b362afc01b824b04ea1d9c3ec83a71042209440e87c1044222740d2809f038e079409286ed03951d0e11b823b045208c4645830505fe34643a887430db60e6c0b38a48991732040938cb500820e64a2e83011b4e19544698595191551761718237047608a4118839b1a3206dc185869714914a6e22a8dbca3df4a6c86487d922a5288e29f91ee8cd719ac178421386c60bc2087cb3f144504260848213021d4fd63b188211046235c46193f50d99516e1168372a34703ac8d1521f849e461e075921f0fa50d7e1bd918303860d7a45ec213230e22f29b4c2b9015a4da2a2cc6910db9515e35986dea8ab187ca29c7691aea4fea0d3c1a72427092c90953d7825e4f5aa28c58b04e14e362e785d70b014a662ba856d0bc52926524938c818700f484c92990185513e9288b14a89b15941fb544b958a2bb419b89c8a89315bc2b385e2a7c709ac9f153ff8bba1dd41a286de86531acc19442eb85d60c923cac76702ee1e549ff4781812a06e2140c7810501511e01d81eb019551162c88c0322a5510e19889d2a8832a94562833315d950fe2d385c292cb092c127896490b7188442d543d8bda184a9cfcc7109a93d4e232928687873d4c1e147a38b2a1e8c9cf543b815250e6101921b8236486aa1bc653097d50d62c592e123ca3352620cc4121313cf69fd8f3d25f550ce0e9825904111f4607487d0a8631ac427846938d261a142c0542f873a18c43ab542d8b5e0fc20ebc1db03ad505e0239416a8570614a14c2550369509e37c8581086e144a332c537090629aa331c6630cca34a2a12c1dd0e020dca474c8e9104e0e9282dc6b120b50aa6154842483af075c01746b5869a06e2264c6f90992508c2c044c989921ad49985423886614323f3c3350fcd14560ee85148c8f191c9a146f98df21bf42c0542189822f1aa0fc5950e224e7aa0ec5ad0d6a1602a0dc4c1177121fe211887f0a5548de3ba9236a83302ac86a48858fc2221429644258a7214d421244b98ca614d429b84b88a5714d4299852aa82f02ac0174115814e4db4766811512cd14ae386852aa82b21a425d52e3a5c612ea211c5390a6a17ac21143db8a7214dc1ed4425813a10924aac1ed09762554296541383da14b225dc5350a6e04a425d5411884a21fe867887ea81f433494a540d80b20f72a05c3350b89071e864809f055e071c3be53d78cbe0b92905c5eb0851139e97e920b09cd1f2607693d68247049409181270f9150261cd86b30ead33de05a8cf6a46b01ac91a45d3871617ca2e5c5d30b961602a03c019004e036a955cf9f1f4e10046f94f4b9d423aac1fe8eba9e7716549554deb9bd63cec7a552358b6e0fd26f5cdef1bd20ff46f551598d7213da5f4c369246919f62ca867c8cdb2ec41ea8be88cd319b433487568cc3198c330875691bb093c3b388dd074d346e07691589a33346c68c823ea2ef1db48bb54058d5e1ab42c05403874e086441087c122c5500612783312426465a8bdc24f22f54ffe35186cca7fb0d1c8cd52378d621b5a676cced107233328bdd17b0219458e12492368bab458c97d45cd8b9a17529fdc76923f117562ea90e4a7f31dbc38f53f78ec647e4447889111ae230c36393f58e66190a9f9c3371e294fc612b8206a7df13b403483f6a7db1ac427b521788aa485a9f5c3f126f64fa62da8756a7cf35142f153e5a216081a9f1c26905b14f8688d82d8a7bf093c9d553cfa79e09640b093de99e7137467984d680cf019c1f953df840e334c9e6910aa7bb093c1d253d9849e1dac9ec53db849e4f6645b83a48ff3187c16687f913cf1d8c4f353d78c4249fc8cf82cca5f318743b185c10c862304463887125f14f5646b87b2a7a745ec085481384d215d42b68812a5f3217c97c53d18b821b329e7c49904b222cc23293cea6ab15d49aa53cf8e7e034c06880d502be0d240db8235279e4284135826905b20b829e7c3b909ad4f3614e81b6a79718749d553c98c3a053a493c927125600ba9e3c66705e14f1634785f2950f1d8c54353c38d3a17ca9e0c68f0cdd4efe3b3917784a645da9d3cdb724fe467e42f87fc802300446cf414f8ed6467c1d04149829e00140a44d918ed236425acd08708024192526ca4d16b12e5e3b4875f172d4cd62cb93a697271d945c9496b8492))))) (q (q (q (ReplayFast.packedGroup 6 0x24943b081d1065e0e84410833d06920d2c48f890b128a092c0d241d184da5172015c92504da09ac015838106de0744489490f8ef24542483c349060d24161368269068a0eca015c02b12490cb6350832c92071a8c44e48c9904a217c93f48038cbe200c64f4021804224ec48e82db119124060c293ec91ef1da430e915724d1232647b892511f2094c97e88910ed2247479e832f1192230c85282690c3a414c321806f0b760a8a47ed1f321a9174e34e85d291ef247416e894091935194498431b86ae0c6418d90da902703ac8bd402b86fa2482010c8c9093624744648499092600ac9e7802100324ad4409825928ca09a447b82a3065e23f44808959129a243c075807b1a7249b44ad4901a8ca24c449288ff849e1dac99348fd9192124c2bf856d0af615d49ad48f78ada15d493885e29027519413682691206241448088f70c3a23fc12589070546204c2dd83b31af20cc447e49078c3a0cbc6bc85c124e2241a4c9c5c11ad1245e489837b1241239612792fa8057232448e802b24da089c9f1874d269d00ae2498499005651942bf826d0ada15ec134857504d6153c8c187590e761cfc16c822f06ee245c47c8931128224949ed935a80571264249802100324ad440988e506020bfc01591d9044e1e949f1402ba8ca4d541c68993202215fc015826904d6136426588b30e7a1cfc9e584f6932709b41358223044e519c1bb48e5a8ca4d54a3588b3044a089c9f1874d132613dc2bf856d0af615d4472546ba8ca4d542bf856d0af609a42ba826b0e7a1cfc3b982d9046a13dc472c9251226251c4a2890b26b6239449a54678e8e4f8a464c91d125a0b7446453cb846a0b628ebc24f2795232616d857b28ca009c21e940711922504a338d5511f2244ca3280bf048624c449b861d01d6107c8eb54678ee61bd4478850d099a1c7a464c94128ce519447c8931128e03ac3ae925f118e232442f88272326107c49b901112422494a34c37d27b9519e3048946a8cb03f431993e2a8c70f444785461890a0b82a2fc49905c151760b68306a4cb14841da52638a4a44ea808c1dd202138c631682d89a731d9c8bd486f84b2081a239c3d510ae21bc239873324c91b2e718926a834b1a940ba87c1100e235c0d28d390d96050493145cd80361a3c3a285cd0cdd31ae1b9836f0bfa31aa8d2c0ab2349507e5da8a650a422ebaa05cd371b2b36548cd53d18b4e162c2e253618e9a1cfc36b53578d5e16e2994c247048a090c4c8501184da09ac38083769c3b13046134107848e149405f81069af31dac6bc4e159c3a385420090109c3b0ffc1fe8e1ca64f22dc97d52c980f645ea915c24b0baa29a2902c5930781477e3b79378a3bb1dd42ee86d8a3770a8432b50d58ede4c9a822c889237623aa7d7c4031f5d38c685388889c5f178432b4d75850a0a8a64dc777265122661c881c51935083e37b8389041d1b9e359832a8dcb1b9c37288989a031a9419986ca91b31d8c46c494384964bea27cc74d09f124fe7138e3107fa391a2a3d22b0a8d24ce3b891de925f09349b049278c424d5a47dd1c1209923662e087e68fab0e0489d4717845a06da307c4a3095a03ce079847e8afb178436e4579869e1e022b9c76122f515ae1ea91b088db1dac32143b9a40a4f721dbc41f11b107de12281c503ed0ed637487610e2d0ece3598326875342cc99a402d83a20dba014c261007a02748ee402384c216442f587d4803700a468083fb0046006c1d4809707720ecc0b384d6805335d41da802923823d22014c029005a008c00d89271aea0ea4037857d0ad615e42b983b723823d34307811d092a124c24088fb128624fc499825127f611b488f460f876e3d341d48029125e43543074d7587663cfc1d483b31aea162c150904a9aeb0ecc1d48d75052a3df26bac3b3076a40cc2d48029005a008c00d8927075215f42b585790ae609c4150829d012a1f643ed904b1fda2434859845928164cd2680c11d0751300e01b892b8b22300c84c460f8892398a1e1c5eb088e183a1d4c3b3076a24ac95483a91c5e40cca2e80370b2e4b221d4c3b3076a24ac96883b3076a24ac71a8d750c964aa413082971a020ea41db83b90b220f0c01b83ff207641147be85eb0b524e4c3ec87d70ca61a5c82743c387660ed449592a90b223894a0f93d1078551761d983b520660edc82e892b088e4b42a2dc2e9064e0c943a2945aa7a30edc9e8492b9aea24aa9ffc6b327fd507e01c80451bd920fe2c7883ea7fb38949e8ce37088e390a865c58f0c1e432c47153678e8a1cec36d4d75876a0ecc20d85bb0c9615f42b585790ae6250c9b38493092e120449f88fb12661da46ba93faa6cf24bc1d983b726ce4e9608d88f0a6cf24bc01483b300360edc06d88f09aeb18746ba53358b524d9a991c7450e414c4e128810aa6230944404c8090a914c3685288910a914b0e39d850ca567187461f5297830a13ca0fcc0bf03f148fe12d926ca3fb094408690a511224fea8c1c7730a9d41461168225041140d68288e271b4f100481a472981fa1ca2194c2e906510af616e82bc9b43182432041ab83560c3a6cdc255264536562da86bd258536162da86b125850fd622f83f49adf02b405786009a4f1d3439f86de8d1b4e9499a8f450b0a3d0a341c6830d1a1602681cf570d8a3d6a671d23f210932ee39e84f4996b) (ReplayFast.packedGroup 6 0x1d04269871e814302845014725887214ec5378a710e921d0452a872522f11b56119822b0daa081c69acdb114e310e429d853d14da2f445e3852114dd29b65e68a710a3229b25e6c51b0a4e2f3236ac53b0a821b52692cae70a322bba626c1ef1a4912869cf84dc8873428421c853b0a821b5462644398a7a150425084391ae6112c6d24c1980263062630c5870b1633223a9d10d19f112863a987492142180462684a118c236042228d4e98c311442258d348943013c2b387ef094247aa626cc4d18c211346c04c4d88ae112c62650a18a7a150487890a0a147050426c50a19b4a115c62a4d3b8d1e44da529c5231821292e5258a52936b34ec4da837d136d40460b386b49ff7229466a4f1b8ef2153a4a6c06f26a5216635886da8adb25342b6848f10b1251e12a918902c21c5a49dc609166924b62908f1a83f3090c29481f8924b1304279456d804215b431b89468b8f05d40bb85c68adb15b442cc93b00560de48bc89248af70de48bc43b790b20eda2b6cffb0af6009c21e94070ada00644a0892d093a518a7fdc0210586517a63ec06918f93f263b491849f8f02fc8544fc396a2081a476c255225a081225bc4b711d93dee07d802e9e7b0cfc90746158982185491d4f1b838a455496c92de80030004005814a99ff011467f8c789e1f1ba428c889d11164742765c74d0e7e1b6273dc8b3044a48ea6d0c5231b411eee124807b0b9345744f345c78f764cd22a8c5c90aa2171a2d9c5b327d139be8698d1c8d070a5c16c401b80361a0a700c01b27191a4e00d8692992f006ca0b44c9803613225cbc01b284d1be600d86f896c7006ca0e41d78036075a5a8c01b23fd2a7e00d9404931b006c8d945cb8036172a0ddc01b0375259600d8b6292b7006c5a849598036428a4a4c01b2705073600d81cc90d7006c4354945803649820a8c01b02a1055600d8154926f006c88b416b803605aa49ac01b242924c600d910491eb006c47a4921803643ea48fc01b21c9247600d90a08313006c0c4402f803600ba2c0c01b0b01245e2e09280921b006c3f985fd0d25242e3868552920f092c9dc49038eba431247cc24f074d20563b094688e5b0e0493243b78a3a0eda236c61f08d91bbe0358a9e871f1d8c1c7457f8dea1c7a2bac2531e790ca61a083288a131db44c642138276084a25ac58b22c90bae1298964830f061c17543f58eda2e5a1d1c38927650d7620483f486af006c161802122850cb601d9160863700f495243158ece4cda0b2c39502c909a61208eca83930cd48cb40d381f60f9a066c6ad2675030619883a281231d9c066402b812203040e4927d03a6034c013857b090e1104048802b041a47d42f941c9925a15ec01580910182095c13481c884f73f443a18e7c84d3046c06041c9888608341058ffb241a23c2060c91d11f2249418a85350392093c01080e9072e09b413480c104f6242c4a28767066e0e9c412822102ea05dc48f84b512690c56015894d0ee2430449b427b805609b4348834b0611057e95e8335034a223a060c09104da057c4834091922609ec47c827b012209b4135802b224a249448b80c0858f147c98c40c1848a09b4135802b224a24840e1849b125a008416f8941058a1dac8c08937104a1bbc28f88470a12325c89980c119da468213dc26d04d600ac8928921062a249413d8091038a14d4010824301d200ac1cb831b0f8e0884163881d0ffa205448f93dd073e0d74396831311d50c6e1368269065a247c25a893502ee0c6a196c1750637460c4854315812200ac1628936858f0084074839704da09a43e3881d27ba0e7c3b3832f07662512162c77321810a9e080894684f709ec1bd892484f709b4135802b224a245c4a44091812209b4135802b224a245c49240919276244c123826d04d600ac892892103862564048826d04d600ac89289211e360d5c01082691e1e0b14163827b123e24942998021072e09b4134876d22ea209440e8221065a227213dc021058a0b1c29983971cdd024649d8913048e09b4135802b224a24840e18959054e02444898925004245d440e90ed1a3624c4931848712590246080853304da09ac0159125124200841cb857f0ada15ec2ba82c7058a240c48f827b124a1db48ba831b104a08840ba8315121a3f0c048829f1c023f1c2c5878892070084162826d04d212d449a853300420e5c2bf856d0af615d44929175104a08840b88177064a0d0c48642a79276244c123826d04d600ac89289210386256401082a7004e006447c80d7129a18dc4ad89031cf602fca228fc89207008416388f901d214cc1cb83571206247c737c31b0eda2492481c53300420e5c1368269096a24d4492876d22ea241440e89031289256e31b8019004e035c47c891304d239bc05f94451ef5256649d891d04da09ac01591250042256416f89251226250448b823724c6207449690ed1b6e121c498495984da09ac01591250042249448988f9122e070c074917522fa20724a6c021128f0b0c170491d84da09ac0159125124107ce3b0919083a30694410402b804209b44928947005607444898245129e209440f87cd10be233448e83070612050433a9265126e404449081c3227a07cc2948527017224b449d84d308ce120c20e927f126124764a78821048a1d84197833d06920d2c48f890b034a25120e8c9470056)) (q (ReplayFast.packedGroup 6 0x2e5605980af0d4d2d1e1be8a2a888317ec2204a838e26154a44dcb0515c22bec54e885b1561191604e822a8ac719146ac43738b1a17ac1d784fd0ca6226c2b1884d10d20dca540ce5b1e5207b476741d98a4e146453141d583b2075401744ef89de484253cce1907fe405a0a8c04d035a06bc370815101b207ec2a04a7186620cdc5a3439b844e46e20b1c39b030608fa077c0f701de12aa0a9c15302c60d5a536c1670d2e0c3a528c4732541292e260942282a315b4370804d02a20362523d23b14371cf445949bb84b625260c281b6926b165c97a492186ae0b62486c2cf0ae113ee27d84ca91c307ec11f48cf816208fa2eec6970bba232e1a586dc917f2b7456a88af8c122b82428c33d12911fce21e843b0bf614423dac6b10dbd1e5e9cb8dec8eaf1644138400f801e31f22d9c00f0b651d4e007890c8e9f003c9b4466b801e19aa3a0c00f285d045600781148e4b003c9f346e1801e4db2334c00f0cd1198600786608dab003c9f546d1801e5022353c00f1d9919de0078d448cdb003c370460b801e24d22a0c00f21bd14fe00788e08a7b003c368453b801e2482280c00f0fe501de007807689b7003c3ab423f801e08fa25ac7710bba1a4499190d489632a7c36d44398bfe02d422f843c85832a0c5364239866e45da119c4b10d4e1392061c1eb018508ae8a9803d172905962d487d6828f1f6c22c8c36824700dc63440a188aa4a2a02ec0370581004601282be801f366400787b50021003e007805d1b3e358c21c86770023004426c910d001e0c2a008c16500ba367c0088c850246003c05084430a7e150439281471a7e22bc2c48313105642cc99a8d571ab9051e02e800f0e9e08e4008827906561334007805d0e821d3c36f8c8502460594050822b046614f4232845f040e31546d881ed15020cd45234123824632e40a387971909051e02e81231b3e32e42c5916525261f8409087bd19f619b4305412380ba367c65c858b0142110c0918147028222fc26d91010ea5051e642805d1b3e32e40a381230e9e003c3a086d90b160284221853b0a7a44046a986c502ce05b44dd8a1b0a3628820a3c12300ba367c65c858b001e02842218d131a42011497a88350fc64b72091ccb9001e19dc64284b51a42048c621814710a21f7c46944b580ba19dc6428d9f1972162c25a88bf25261f843ef81290f7a22ec0a481ed0daa1b14340870d0a0119de65c84cf0ced1b56050846518c5051e007853f0a7a07b401d8147029604a436a8cf4915f135c8868d069007100c8e0414b824e052a3f2c279054519b663b82fb19f9182e63b81490252313202ec0a100ba0f141fd8cb91a7e182c050423d86264cd20b2c00f047a08e411582331a310176007823d047208ac1198d19052e19b46ae8cd102ca32e46d28c850082017413183ad001e14fc29e859127261f643f090b30f7a4cd41898d071ab236240948ce102961df40f081ed0e4a02648b58c5487530ea43ec416582820a5c3368d5d0142110c65c87971b56165488081651a7d1ed665c879789a602842218d808e4b08f411c822b04661c923a4c3531005003e149800f197119b629f85412859003e007829f1b3d003e007866d099a19de0508d8908ca117c6d28c551ae617ac8a98f11189119b62c580a10886440469f460b88864a2a298c5d10b0112862218dbc8873128432780a1088636ac69f84391971138e01e867c86e7482c0069436865b16549d041659b4a09842c887410e921c7c6d580a1078a0eb429e85410e1a334464285a9099e362432981650cda02842218db109c633942f6879682cb028429f853d17de117c6d8400f853e02846cf8cd118c2003c0b2832d0282010423283728a0314fc29e8d0f1ab2364a1b9c0a10886136c88691012132354c6a78cf90fbe1c3432a8f34865b367c6308cd1001e05941968c8501420bfc46784651a450cb61bc8501014211940508443065a44046a9432d8142110c8808d4f05cf09c43ef87dd1176431c141c67f0aba43fa0b2ccd1001e098c6cf8c6118e602842218cc90246328c1d58165190a0dcc1418203193a1c446629123192a138c65585eb0fae20ac45788cb077a182c2e086768507367c668800f02460594642828319920b9c3a4874106f21c8c19643738c9e194c6388cb0865b135464e87490a7608cc29e910d18e232641b9857714a21eb41a98c9485cf1c44141c2ff193905966518cc918c20284221814109b61624886882b106a20c464c88010f6a22ec09386550fca0b9c33f81e1197e0d44956412388ca0282007cd9f18c232e46d5832f18aa367c63980a1088614ec29f822b046614c400781ed007a05041038ce12132002c09381250fb21f843ef90b30f7a1eac45d8bff05060524196839701d209240b2812314f2360c34048cf8142110c88048b19496299a280c7110a0116262c4804321b11c9668c8c2b033a321236acd591a2910e62c988cf25e9028629d843915d234d439286d508721d3c29e8d25065e22c40508a71066e2f2c34b91dc9a4b08ac1198dbb087208ac119853d02da34926d8cd7309fa3622692c20914e20de492a48b18e921d0475947258e4a08e4458853b0a8236e411c909c97972f2c5eb4a7196e614645bd47258e4a10e429e90e28dab10e429e86d51a4a14ec57446d58daa10e45388cb91b0336f469f4a718e92) (ReplayFast.packedGroup 6 0xc9a899c11b196944b6026811b02da1842340c203192119ee11782d885e304e417845558d02155433d4db982de36e2892c4c10a29448e388915ea22f0b4c9b551138c3e364284fd0a5213d3f5e3588d2a9deb187c61f4bf9a5f60e9c4fc8bf897333bd45ad837f173104a609381291fad44360f68c629913162c2d38c88a20b0d5c7184cf58f4a33d2880ca3903862aea87dc595211d2c165898b05159943ce09c88f49deb293c52d413b83e207ac77a4139827204ea872d013202a1c3480750e38e22422a86fc6250b7143563a28d2ea1a71ddca2b46d78d661b5a865c6f70ced17ee0e993f08bef17dc2fd4cefa7a2162c67750a9808a42a238cc7310e3143167288ac2987711d461d91d4a183089c23f4f019d7207ac78050bfa3ce412a6fec30f1bfa0c2a70ac03f1c2942a601e80411ca93a4e74989c4a1431d1439d86d69c270e1c12f4cf19c2633c284eccf7284a33c284dcaed20d32724562823915d13cbe3878f2ea0331d343a3867310d5402e0f58c629c2750942704b5587022d5225ac34b096915861228560876311541d84231849608c208ac0a5022934062c8943c979b14945e64a4b8ece3402341c6330d05245e3b189168f2b0cdc3ca495b807e485a44cc6bd12b51bee37d8e1281271bf4525408f811e0224049856d005d0ee612183b88503098c1404029875e00a22b0c53511310ec62f690ca84770e5411d42658ac20ec2118c61f0461045600e8114838f09940e34d918a4a36427ffc25527c9251645089449d3f2ba48bb8ac495832b0456840b1815a02c43534a5596f6149c52a4b3d9d3e42224c6c8a1131919a633484f487b30f6459e413b827608fa709c2ef06e1383e70784551c253fd68138f311c321e3c80b4faf9cc6113c7a64f77831213d279ad07f1eaa417c3c78e3e96bb0dec5ae4645889e1912794c24d13e53c467888dcd088e3752788c455089238ea52ec5230a4a297238ac75f0e293c2e56f8ac306662a8a557c9d116220cdc5664a239446136a42dcaaf15be2a6c57c885b16053b8e1c489329d173a2c4e24ce183de3382767ca2f15c22b6c9838ac29d133a245664ecd95b645dc5614ec7816610ea759cf311b7a4032756cad30a462b12742ce8513893a9e1979176958328f41c08b1894db0dec560434d869a29b274ed17716213a4e8bb89d09d1f275c29189c89d17275c1be89c29d134c545894b0586fa2aea0b4ca3507022c120abc15702d200ba743c7670ec22c62742c9d7070226c2728cae1070228ba1d0c767074138ce5749179158931d65a88c7497632b0c8bc8ada80470ebc0114a67849a27122edc6250bb50766a0f81d914ce146c5d8490782ea241a620c6930dad084e1098c409ae70ba46b94e15808639426cfc20305f2367a63ac1d507192d0e48e802f00ee06da59bc05900ae3dda29ec7750dae1d4429e49ff8b3a0f4229ec7750dae48dc4ff439987320d84280853d061529c68098e1f080640ba4ffc7450da927c672190851eb21e3c83149e385760ae42b38e14937b26d44de49e193c627fc4f0833313e1278e59b8331066e2d0a454cc751152278c4f948a994e222a26d8cdb107191b363b186cc9aaf164c2cb93911ecd1c6e2cc871b0e490dde1bb86fb1aad357e0768d5e9c2f02ac23f4e15802a0f42222c44520e137f6174838c9beb1d3439f86da9b971bec37f8e009b7716bc8ac4db982b600ba690cff11c260ffc7fa474f9a421d3a6d8c2f306ed36ae380909a8bb7188c34985da9b4b004c06d4d9f86ee0e326cccebb0d8a3afa6c9c00f07ed0d061a086930db1358e6b18dcb08063ab26c4ce43209a100c8424d838d660d0486a4d818ede1b426b9c33f2355358e74e8ea50802372268cc13f005d31be1a48d149447288c35c858096832d045cc4b9198de02024f5c9eb1b9d2cf659e8d191721357612689629aaf1bfc2c04d53873a16cc8794cc99992390a6a7cea71b9d35167498e8908963a3a59ccf0b1df2100c6f24a7194e20cd459c46b78d761adc2c04d3f858600841ce82b106ce247411f46f98df2075c2894c8f809e323a69ac69326c117ee2fd84da9a4b453488c4d239bda3d5c2018f3e9a430d9c11f4c41988208fa68cc33513ed3456113823502a606ca662ccc51c31344e6e28e8507fe3a1a277c06909dd34467f390270d8a40aa687c47521dd341e2018df899fb41a489c8e2b07fa38ca67dd2ab19f63ebc6fa4cfb87fa0ffc6fe4a9f9c2a2a7c8054cf99d764d947504cf58b72247a672ccc9200931ae0548c6b0571334605380d696832d0419a89fa999306747824cc5833a3bb265fcdf9033a3b8a104c22f044e082265cc7450e761b6265ac04f08ca47aa54fd0190806385a29dca9f0a7532c623287ee99571b8406d4ca396a208fa64ec135005d326664c8e690b0a399a64cc58b0b223b1a60fd113183d32563b78c85923e1c7a63ec91d217d27064e089bf138e272c42d89cc98ef13342794c7392ea25c41998984942f285c1854c7198c61f82634c6f90a19158e2b192b098c700ec3de87ab236d310609c8190970b07b47aa4b3fa5620c2a4f4c5951881043e59f89e9021d2d365c2833116993186373832b0b5a178a62acfff03da3a2a626d15312171fc44854c43807a34446214c49831213ca621c03d196930ae358933097df17aca224bcb8d2612c2108c5eb0421))) (q (q (ReplayFast.packedGroup 6 0x6f66ab81bc96db2ed48bc8b6ca16b02cc21e507d95ba28bc5618a8f218a22fc8d05041958e28cc1bd8ab89f6f0ccc56346fb9e163b32099c1330df53d9e2288dbc9ecb37e446f8e36888b11442224b69886a119a592d177145915865b48ba9164a29945d7856117693c3e69d927498ff049c63f4edf9a764f02756cd3705b245549bd4e6b91e238ca48ec91d02aa06da734c11d26a5398669b82a28ac303b42b04e5f82c23ffa729c5950f3935762c38f630b1a3d922c3c58b0b0e16147b347499f6e40947ec90811eaa41f42f687488dfb49dc88d82bf0dfa143268cc457089a41c261dc5c127e92fde58785c116211bee37d858097b72b4451e8aed24c62c425e6d099272643ea5c9cae515da2b5457592f915c52b9e09388da950b495c9d942eb85d62a124c8c2eb172609244c8492d95de28c4562892d15cd2e4e1758a8513ed2d463af854c94ff09243e84a6f869229bc26e82ff278529be9d1833d0696127424a832f14de29fc8bb8eac969b3b7c22a8e52967738ac711844f1b91131601284c51eed2c3674789d08a2f145c5864a8584a2357253fca6f18222a844e28ad11726057a537cacd05d62b345888e87159a0e9c9b4882093eb03a4076897a8e831aec3a0495d92ba26da4f2c9e513e91a0e3fa914b016d194e29985370a722f6a09fc13f044606da1b9cb511a310b061b982c114de2a1428e8a7e816302c40aa4153844e08d40a981b68a3f1ddc36f4341920a0d0227ecb3b16990b9e38782e6897f1d448204429a5962fda1b9cbcd0a3d0ad62088c3a81eb1ddc3da400781ea0ad2002c0fd0d05000e01b80330072397403790951cce104c2698e6b099e39843298005006242d41e8845f1cbe399427e84bf10d2110c00180071cd20dcc2ac884f085132761368c9c928315b416f894094a3187452841a5866a069238ec5351e1d1c6e38e871a86831acc1a042e78b1a0b9a483c331120d4ece5898b070a4228e29cfc40f09ed4e5e17686b7065624dc9e54b3b866e2cea9c8ca8d22ee2a5a105cb5104154e3e910823524814e361428920a7070a4c8aa82e0a22f445c26d53718c3a2be22baca2d147228ec2ba8968a6db2a848bb8aaaa6d7004426d536993a2069455547238ee61c8a9b2c5bb0fcb01bc3f25361850a0b829adc92105c14c8614292448ea31cf43a85147812a4722069c0890516062c0694fe584a24c82790cfe51e410a468a38290a6ab1adc4b2534f864e0c9499ec73d20ed4cee14b9244a3c7174414682a28a3f4dc428f467b8cf6478a06cc20901b104e612d8138a66f12bc4964b5996b23912973c01725cd4bae04e8280a36740cc68e8f7c9fa71a940ba92ea9c0f195495b8270980303a469c4bf78ada300464b46779c0e3f2c1ff8fd2826f135409b84ca84531dcc8ec86f5045219da5e8c1ff2365147e5e8851f17ed04de09b84dca66b1cc43204247848e15320afc24d02bd4cbe7c98cd71c894c9e79891c1201947ee46f8df296bb3b548e08ef296ab00e40218dd894bb34dc52092d694ab297452a46cda3f61b32458c8b116ba2d541a8837f116107460e883a69ef7187c44f40f781ee3dea991c86b094d4c7e39e93228947129c9bc84a2a6334fd44a1437186e20dbc39d822311652d765ae8b6ca62b3ccc945900ea2cf459c97d52f5830a13d4511c73d0e8a1d3451147d1872e1f4296ec0bf0211459e8b3863e801b0034a2347518e8a1d343a88a22a24f058489352d98a1245c68b88d1aa0d70ba46b9874506e11e4657d8ac706fa2ae2354c6a91c56115c6e4436d8f2241ac81c840120b100462fe836d002219aa476c16111d94ab654691b1158d376e4c080bf14711b1e3b28ddb0eca1b1a955c70f15a5247e5668b1106662aaa390c91f0e414a9e0488a28919f02b44674d159a2a0b623f8c5530fe21d5a06ac0d501a2247228acdab0ae21452491c92315a92cce19a8b32a06b33f46b1845708aa40d2952cac3156a0df457052a1958a4a0619b8aec9c1f38447078fec8db334ec36c527d93ae4cf4569511f849201ec074911f263d49964d8833114512dae5b5895ea4c3272492acac506622a92929c461234948de16e8570a42f2b4c8bb8b12a42348444e84d47a0a6351c0865215a2f22712908cacd06622aaa5b5cb6b12e9483e99789c6925717b44954e6f88aa389a70bc0a51c2d383e1ff8ff29b8b39bc9294bb39c1e371252dcbb316d1291623a88f0936726cc52289b7066a296a906c97522ee26028ffc975130a0cdc4af51eb945a02fc4ba4e9b9d363a548098457201d46e65ba938f179d46de98992691a8d46ce0ac81fb001e00ba8d5c64b05451a668018e1108063fb2344c6890d321602683cfb91a0e3e8a5b1c51b182119a66dd858116c619a232ec3090cba0c3a53cca792019465e03d86ca92171644485909897334a9c84c49ef9fda4a2c79349bd936a26f44fd837b13dd293e5278b988e0717f4381515da46a45727f2d1c11fc9461631984a889df13bc23f517d8b5e11fa3a9c26b0ea5452e113914a856b0ad416c516b8c661ca407e93e0a2c303a488f515f8d6e0caa8aed24507e233ac2da832aa2ab18cc8aa4da587ee00746d25159864e13bc1925157888e41b266dd08519b6390a8aac0fd05b1369616f83f107ee12146d2514d82da13728a1c46101b544f695884d8a20b0acc88251398d6e) (ReplayFast.packedGroup 6 0x28e228fc637168e147a3d3c0eb04921f3a3cdc7a714761e6c4d88179091228cc30b8493093e28c44b4824901d628b43e7c33726e62cd441287b710be4aec08547a7936212740bc479b922628f42ed851f947a178451e932b147628f44d88179093e25a4124874d0a3e0cbc30b8493278228c451f8609166a28b20bcca390f361f3c51d87a702f225a23e7ca390f3628f448982df0c4e176c3e7479b9b5628e21efc49f12d102465198633144e03a44d8809114720f7c23dc8fd262502463198a270c4e28ec30b874d091211ec5178a3513ce17043fc88c104f2235c1c7832f233628a40488a2c87bf26c45198633144e03a43138a3b0c2e1d341288a87145e486451a8c0728aa223c44588910b7a21c487690a511d6043413c80570066020468f879b145243341ef91ac968f073c6d589b091fb42944488c068f9f25a45198a2f00f6332c3b2875f147a28fc34787a48f4f0b7c51d824d03261da42a187470c2e1d3497e88911186190c2dd8dab147a28b411d917706f20cbc93288fd13122d1c51f4179849a1da430b891512224fec61f888b1122225c8768857214a230c321858502f2289c3198a33199648b43e9926900ea113c04e8cd50f4e032a0bcc585049a14cc1cb80e911d6441c989810d00ae169c2f68033013601ec2e288a521661df40e3923902f21f3a70aca270c6628ca6d5c239145935ae3b2875f1631357e2078d0c9a1f187c7a080ed21cd33ae5f49116855f17b41574bf9a15238525edcf5108d92ed65da8b75049628125dac2531e51299e1298a6697132b3c5abce6905be510c5564b1d954e49fc5444ac19fda36f47934a579582424a163cb7d163a2d5c5c482c714ad2d669488e6095832b0498d904c967b429c0844ac188a6114475e4ab1898239ec459874526112aa601b927a93f3160486587ac92e32a2455086cb12e1273e51688ff12d103fe02f80fe8abf157c9ba9060897f0fb425f49c180f63a4a42dcce71c49206e46c8ab087e3446c2334169a362467c6db415f80fe448466a414f8696053c0b4849b02bd05a614f816883c701443664169829e05b40b4814f093e057e17f815e82d3053c17f85f305b6053c17f833d065e057c0b7849102d239a416f907d03c64dfa0b4c2df07a2133c2b284a30e7a4cc41f8816917691d3e3a792591e011d3e7768e9703da40920a7c29f029d1c8e39992068d9b166c1e8466f889640ea2d4c61f275514565cb8d588a2751341e841e995da39a483441d180d206420d2cc051bc9053e0a781a50696057e197833d02bd053e1a581a50be60b6c08d814f034a0cbc19e81d083c72b04742929d0b8230ec842908712864aaa0e8c20d0922126c24f81e30e462b040e884dd09360b7c080835d09b21304257892d167a490c3888d19162e170475d41e385be07a474b9029204a115c0f141a5829e069420484dc847728e48bc8a2c834b069416d834b04750e4e89b866e84770de4197833d0d99079e2e089e7103610120d2c14f023e046c16d81130922126c24f8379065e0b7c19e834b05e60694924838b03ce07a65688aed162a2be4a2793c883cf127c24d81e309220b7c9bc93f10eb2343c0e981e903ce4d020f4ca99155a2bdc55e8b1716121a94310851d0725079e61d85c11ad64b3483741e39cd20b7c5628ad503c627220d2d1d906f20f4c16f918f071a06946d585150e9e13b467541a585be273c0d28ac515aa078e575824b18760e7a0d2d2b904960e7c412885f21f6069461d86091e21069654c91b115ed053e1a5814f05b60cbc19e81e302bf39a416f936d0c7a27e4749815f034a092c56641a58c7a27e40af81a5159a20845fc41e38236124424d849f061a0b8c16f81011fea27c40f18b590e1e04047fa8e69041a17cc79a8a3f15823a145588a9d15f6079c0f480ed0a7208ea0e8ce6905be216c0e889c083c71c8c6aa88be83a34da46a5824b0ece074455441699cd20b7c42d89c126d24dec6a58168829f0cf416d829306960de41978513029e125c366414f865e046c289814f091a0fec1bc832f1cd2426c80d83791cd204044f8939126da4e6430483970c3e485c1c5838913722f6c22b844f0b5205d474e9179229e2b1c51681e31abd3a761cb8af52202357a5edce731b9e4e6c73146cda7224db480d86fb0c3e18f42e089e70d4a1b3231ece9d15a1053e1bc8e6921364e449b6901b0df6187c0a78609242e0e2c4dc8bdb0b822a1c6bc8acc829f18f40a78ad08a27047c08d849f093612449bc873d0e761dcc1978101276613dc278822d19a612bc96585710a2624b44f88f351a32112c758518f95362b445768b15147a513c8d049cf9cd20b7c4e489b1139e275c4e9918f13954ece1bc8e6905be040442d89c113e24dec8ec88bea6f74da41d08d4b18762c029b4cacf15932b1c97c8ac8a6832b5c45f93c915854b2e9f88db0a5732b4c5678ac7145a463c565529da6822b3a921d0811eaa3ae4322906ca1f72bec8d88a9c90fb4ae456945a9938a21f44e8455f8b4a16a47c745578abe155c3094cf58e3e44dc67a50f588ce15fc220871ea03739a416f89d3161e2c549218ace9e6f05fc87a4bb585be040445f90c5176a3cda788ca2f15ba2a3c8d08ac28e474a7486286f70e45387e3b993788b6716cc1fb4b3b9e222cea528c0ed14a1355e04e920a976b387c817878f2035)) (q (ReplayFast.packedGroup 6 0x26c4734896904a24bf444b8827067e28d435e8358867f28fc2728a3d003626c4734896904a24bf444788d70a860cfc51789170b8208ec3879122867f006c0e789b0837f006c4d8833f1cd225a448a8911037e516c1428a26862b139451e801b136239a44b4825125fa223c46b8315146a0e3c1998a2c871f006c4d8838f0a3f073c5174315803626c42728a3d1cd225a412892fd0a860c54281c37904750c563528395147e222c3b4801b136239a44b482510a660c54519861d245a1bac38e841d1456449451b4315803626c40c286a5147e222c43c888f11ae1da4299850314561bac30f83148a07006c4d88185111621e444788d71cd225a448a8911037e0c565138503062a13ca281ca3f095e130451b92570dd2141420e8729062b0f945168315145d139600d89b11cd225a412892fd112e209c3b48a2d27ba0de41a64359945a006c4d88e6912d228fc40a8d7314550a061e984f0813f187c9c5401b813e28e400d8a3f0ebe0a0451d9119112e209c5168943065e027c51c801b147e1d7c88c8897104e064c4898a2d04760d64932837906fa28f43598a2b09b7516c4c486ff051a1cec1a0cdcb06810a0604f8a39164a027c51c801b147e1d7c126854d112e209c19784db147a1dd416f8969003628fc04f8a39049a064c516828124c9136e5168337013e45dc51c4407912208648b6401b945a027c51c91770326006c489833724ca28f41efcd810de21bcc7008d8286b328b404f93f314710c762418a30813f027c516417982ee458a04fc179146a027c33a812d0d2e28f2140c76100361b4448983a5102a0de4515945b1b961bfc1468340825b092c351833718c9027e1408a2702f228d40bb809f145e04b44b4824901d201ec18e8a3d021a1ecc3e0884510e2458c0d1832f02821b7493985bb0d42101c92584e4863b05e451a8d4b145904b61408a2702f228d40bb8221147a04b497f8231905a15aa110c77726f104b62488a32813f127c4b4812d0bbe178404f8a3c825b12741408a271476027c51e87770dae42842498a29146228b4118860927f228fa04fc2811476289c0bc8a35122a244451683370ec61a8c30f80e904920e5c0bb853726e6474c4108825103a1f044388221113a06a4933809f0a0604b41ac807100ea1e12140c179146a05dc51682db12d20a0418e84db05ba28ec91588dd028219d49a68a3109120f7c51944db947a0d2c1408e2f14790c761408a2d03260cbc19b9265147a1acc64d428185b628b41ce81930036244c140832f066e499451e82850d661ddc99983b309b64e3c17485fd057e38048f482a2850305e451a8a2f05b625a4516817722c61f0441088e505ba28ea0bcc51f14760a04517891302f228f400d87770d620c741ce84db0b9a28fc24f8969091228cc1248193145a4c9493284c3092628c218ec51f147605e451e8281145e127c4b4848914661874075853904921ac448a8a27072e28b43b58c9b065e0d1447c91d3102635f459a8a29104a01c403a85850bda05d442f82210fa6071c7fd4281850225a424d8a310a3e28ec2488a3304ba0fec0c98a2d04960c741979265063f45746b2431d8986476451f428180f6147c51d8193145a1dac1408a270c3e03a4822917b04f20cbc92292648503147c51d8a2d0ed6064c0bc8a3d049201ec2e584831462245416185db147e18249928a2924ca05d48bd83a7166a03940738821104a1ccc30d87c1100e1edc18e81a1063e0424093803b0501176e0bc8a3d073a28b4992801b02f228f43bb86b109b61bcc28f8a3b0ed601ec1248193122628a49328175074e20843e091d927821a3c0d08225028219a42cd84dc8b9728ec5198a2d243e23fc1e98d6524c9147e0bc8a3d0eee0b7c4b48249093a28bc03d848f146622cc11293ed07a6414c3d7885723620b74513417982f228bc28f849d1475147e5168179145e1224519851f14620f7e30e87a707bd147e0bc8493145d130e30e893a82f3130c0bc896889870b7c51d85c1145a072619b931882f328b4048c24900f61d9c19b940322f5006e28f8a2f003628f40488a3b05be189c31489691466289c0bc89b100f6092482987b30f5e1f04438885703924c0c8d88a29146a0f4c6b2417982f246d451c4179812228ec3148a270c4e28cc16f8969003628f428f8a2f0c2e1d343b291f91996223c44588d721da215c47591b104f210045168d1f254d024600d8a3d0a3e28bc30b874d13ce231c42f817912d2130c4d8809125f21f4c51a83d3244d130e0bc8969003628f430b851f145e279c46387b700f609243dd905301d238520bcc01b147a147c51785c10c2e39a44d88a2d04960cdc6bc401b803628e491f817888e703ac82984730f5d05e600d8a390e7e4de434b8df5065e05e42dd89b10c9228ec30b8969049235e451641798c9228ec00d8a390a3e28bc39f874d02f218ac2618a3282f305e43178a330c9228ec00d8a390a3e28bc39f874d09871b7c1979379139d05e639f874d1226310200dc51f145e244c2a18179136239a44b482510bb628ec31386230c5218945198a27003628fc3af89271a6a28d426185ca80371894311874700364fe22edc5db0a8605e41a789b08bb7150c0bc89b10c2e39a44b482511a4e16ec9c5451f9226147c51d879b0bb628f23cdc51f147612745a38a388a3f1e6c39f851f0a9e) (q (ReplayFast.packedGroup 6 0x1541094b4380aa2d0a38dc0550e35340e02a8d928a77015429d400f80aa003a335c0550cd51c9602a87248dc30154370466180aa198236ac0550da91a9e02a86a68c170154305454180aa150229fc0550a7d140602a850080ef015403b423f80aa08fa661d23b09824eda51ac0551469328e08d92711e491eb64ea85c113a50fc63d683f08ddb09248e54347869a450417d86b30dda0d1c73491dd26c1079612581e492973504162894b14db006c43eca6d10f9099e00182668e472a1c2e08722871f01541c74c9b8dbe175c5e54c6580aa233c5a14c5180aa0954651493184b624c2625c6b124751b6e3b7868f00aa1ac41c786da9883096c0db48178082205a61fd2d7148245120a7c055029d136e01586b309b530b624394608bab09242ea9162982b403481480a11e610e5e1cb8f7a8273015409c92e69813340c7934a13810a022c0ea46298c5246124f2c09d0bd648724b5cacf05be25d24b1d21314d113f627e89e51425048e2c8812292bb258c4b5895c97f30214045802e97ab04741514bd1824e05125dec7511eed23561ca86a511a92e6622b8ea8971311d48704b7b894a08ec25442af86a6028c1574b6196c23a5a270c467090213825b0cebf0e1e3af25a3c24518b90a0e387858d05052cd632a90ae964b08346e3801a82bf100402c815e94df33dca12911a947f4324400865516c105961d68164947b149400d4a3b849a4e2a118c231260528e6425830e946f3aec22b878906ba419a3c4d06f089641fa005d29300161e22517c16d1811287608d8c149323287443687e311a520b673482df249d17e64828a2e804f009c41642118b220842169c5f905a50f0e2c783c2898b005c26240118e7600420a8c05502a1045602a811491c31dcc2bf440d8096103225ac74d096918b61dd8bf885d726442a182ea800f18b400340d7809a035c0ff805511c10e761298543137239a47f24399873a43ca136c26d272d0da61b48398946b01345e8471d8ebe1c72519c5951c0d00463a3801094630cf418f4a2f8d662142516c161129128ae20391c6841700ac12a820a8a63176429849638482090c1228962938327049064a2984a246f43124a27944e1dac3b08bd4944f2ddc3ae8b7a94474a3498949e9958a2a443658ae8936326c466649e7a222349c30049cf861606ac95848e38236244a281c3ff1a3a312c47144c7898e2e5a108c44f013a454c10885eb089e140c290918c936330b442946598802016401b8aa921321e74a1a814704921f643b18659281d2626636885292d33f3c82c91bf1ded24ee05f8c72922f423476481ed1e1924566288f5c80cf34dc8aa80671d59244e05591428cff195433f870f21c524469a1917d0bc5062e0c5832485570d4c15548ff8ed6464247ece69138d237616782a285a70b4c9dd467f8b2619fa460c241048a2712451c39507222a8244ec30709a60c2243cc78505620ba43a68747269520b62c08937000d201e3b5839106661a9445188e48f9f09e492247b38b2200f436887dd21311ea626a884b09b11e9e51184f08f37089c11a81b68f0b009400a82b112411c863778d3689df00f4277855d231911c666a8c3719be4a542388298881b01942068096828f162c9708401028d1bae2c5840100b22aa236cc1ed00351b5e23187ee8da3026c85887a9218e4454065837f28791b2616f8b888d7739148278403210d1a6e23080dc8cd311d420d462fa2ae4202312c10b26262642311c5911731007e2b68017003e30d47e145fd85120b622efc5370a6a2ef22edc2e105ab0b5415145cb8e3e1b6437986f11c0115d667b848309c1147e9da90d88a0700f4962886289df165495b909889cb18743d344b5846a13ba1c7c11d029d0d668b582e0863b14a42928b12862b08343a7801a84770b7c53741bf91661de425341098fde4abc7ff401b863a28f40df838f147628b418a801b136239a44b4835902ce06e425a8109066628a479e825b047504263b5824f25f645ec410882501d2039c46b87b7021235e477582950e66186c01d8f711e5627a436444b5863a28f41c78a3b003626c42e0851e86b3006c4d881bf02ce0a840dc431d803626c418e835585424d4a18ec657037f0cbc00d89b106b2006c4d88e6912d228b4127838f14764bec41188c3037e28e48c18a3f06aa28bc2e088ff0c7e28cc304831c86ab06fc1aa8a38871f08ec00d8f1b13610d56249849d06aa28c21acc34f14790d5651d801b1362460c51f8e6912d228b4244824f098628ca19fc5df08350c5600d894d136108ee51c81bf803626c4734896904a2150c18a8a3f0ebe2d4444b8827037e28a451688f904760ccc1bc834d147906fe516801b136239a44b48251062a28fc5a88897104e222c87681bf1476150c1a1850305ba289c0748815145641aca2d82a504f20b2218ac1bf1476150c11d8379062a12d451e4315803626c40df8a3b145a45dc197854304760de41998a29062a1a6c91443158ee2244c00d89b103064d542b7869d0e4106fe18a84e5147a006c4d88e6912d2094497e88911186222c31b8543122628b42ba823b065e0ccc1bc8a29037e060c19f846d27ee289c33a922119861cf435d8720867f28ac516833314520cbc1c890ed0ed214cc00d89b11cd225a42dd85c10d8228bc04a8d75144e187c883835511390c5618a8a290036) (ReplayFast.packedGroup 6 0xf746d48159188e35346a18c1d085218bc6994429889621fa0acc52b0b1a15b43c18db3185e21246438cbd008a10a46bb80ab24a607ec0ff81590c1521266d9858d008610a43178d768f0732dc6d480450a3f147c6d1452b87ba14ac0228c3c8b1b163408d83dd131116361ee858d0f0520d68818ca08a3f164c28f458d807216323c1c11b188d163608d852b9b52164c1ee8c5f18b2147e228851f0a5512e601c8043181d10a6211884925d9045e08b8428883307b463888d287bb0f746d48da3007e163422a90d91062220c20c88350fc6454c65e43dd9b4636a44a48b730f06117c1ee814109710f764a48b730f06117c1ee84cf18f51e0e1ee8b731b4636a4267878318ce321c5b384188f0736a46d1894916e60f7426784b91b2e368c6d485370e1a115c20c888711061f8c45a88d318ae324c67b8b7511c227ca25ccca91aee31ec20c891d11a50f764a48da31b520f746b684b910ce220420c8d7687bb2dcc6d18da90a6e14cc22f835d0f060f744c88bbf08ae365a4c8c4f309e208b491243dd86ba0f74436d24d0e7a2ac21eec8e107ba117c6d18da90a7214d410a821b043e14dc4368bb717c22e9422b860917ba362c65e82df1e3626444d089ab8346282a436c45f0a6e123c2488afd10da265c4d68609135521b629b8a7b178a1c344364a7b817e29f43048a7a95fb0964694873b11651e0e29a853715fa117c1ae8b850f0521b66c5886d19792e16279933d09e11e0e66085350a662f1c5a7845728622fd494b8a191ac21e0c420883d0fc621a48a984b9195d1e0e19a821504361cbc29b83e30f06496c94a923096eb13045e24b739b4636a46508b7316e921b625c8c6d10d92dd66a1852b16cf31b444349499b52368c2278539199a213c441852b1292350a4f9c5350a6e14cca108bbe9293113c29c8ccd109e220c29588690972362c65e8539199a214c3f188d3099e321a1f1c5390a6e0f8a431c09d0a7214d422694111291106622b852a87bb368c4f983fb1b5214e429b8b6716ea106420984151ace30cc02c83dd107a20ec434884d199a35ec22f84130972363c48984571b5d10665ba83fb0a7214dc6968d490832307402c83dd10821f8c2c6886319412dd6204840f1a912dce22b8d4296cf27cc1fd8d3d081210546ad8c2907b6291e42087e325c232da392c9470e49244e29b853313f2122448984c1177d27e629c85350a6e506c5db49f387f636a401f92051062368c44184550a56365a4c7c3fb07b619bc6c784191849262608e8c0a929314d4299844d2825251e76983da923b1f8c44349178eee216248ac3fd07b5244e29a8533160d1e3601f87258b1e331a337c5390a6e01641ff83dc8847111c21146318a722624666462f808e244a309c0470232244a222c4450cde41322fec62f2091178e39b85fd0bc62dda0d1c07b0dda47140d145fd8a662dd429b8b710a6a2dcc3bc8ab08bc714e45b7853316ea14dc5b8848916ce14d45b9821f0c26263c2f189f30f7617f45bc46138a722dbc299849116e917f63bb8ab08bc714d45b9853716e214cc5ba825b030a291a2c3d02f23da3efa04dc09b013a3ec22abc70d0659155679184551e59144e47293590fa506fe12793d2803f058400f809526a10606734856d01160214628401f803e0a740c041099cd215b423e806518a1007e9e782550a26007c0b0942b221604242b28d02803f058473493cf04aa22cc39d81bf0a2611d48ca942b003e33ca289d3cf04aa39a40df88b30e7e05840dc9429233a3ffc828847f1226013c262c30109b911067c4808083034f3c734856d04aa45440b08949128e1cec39f81b9036e011c0c0817f123a325c8ca8cf3082a06fc2898e16835301ec124888f11221f0485281a904321bb21f9c4af0a0d003e0078d0c81f316448c5909880e70b5c17040118d3a460c1e5849b0ada35543b9870500221264249848308ca117c2f9871f226e1e94642838905c20a249e08cf5081a03e41f980f90512178c37182a305e615b422183cd098a248401782a50132006c6b985fd00e6050e84081ed1d7901ce2fe90950882161c3d681430c62098494487e10fbe1f7445d90c70aae154c309878d0b8217ac03985551c79110648a8441122e157432a918d1d0517f684a85fd1e0a1c9476b8eff259e3c22392c7ad00f6395c1158ed48deb09d45e64631970a398a2fecdd91bbe37946df82111bc503e600e8be901f1178e17f82a28883245479d8916802312643b984930796126c2b680110b9e3212008c773090641dc1e585e30b621dcc9a185692892126c2b68d55002233644fc804f26b500461e585e30b621dcc39286f50dee4d0c24d80112236110400a802526b5099e2fe82e080230f2c318849b0be60a842f185af0b621dcc39286f50e8a15a42dd829f05c222cc6dd82270bfa33ac0088099004a132c5248e11270e3f147fe8ff704ce4002318c3cb0ee61c7c89b86f312ca1dcc83b45fd8c6217f26bec2e1067a4e3a6bccad1138a2b3c46c8aa09aeb006c122824312e935ce00d8ab515ba0d7c5614d419ff23cac108900885e3153c8f4405580aa0bc253ac05514e92e5602a8b94919f015446747a780aa1e9a675c05519d527e602a89f88b6701542d940b180aa02c269ac05526d5349e02a92f499570154655401180aa00423a9c0550ea517de02a85f68427)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14cc583842f18a6086c16f83fd085e14e4299848515e910be2178533097a2ba2217c42f0a7214cc2438af4885f0aa41dd842f086a12ac2168466886b14e4299848115e910be10d8c5307fb14cc1f6cddb15d10f76629873703da07ac6b083fd1ad1086e10d83dd090e15b424284810886068c15483bb02b214d4397853319a6119c23c8475085a13242178baf17e626bc27b93ed1aca1d445fa8b4f0b3217043f38e35030228621eec21b0346056433a87350a6a085410f872f0a6e14cc1068cd306f212f45e38bbf03a6366c53a8a051336178c1d288250f6e1bb45d0905b179e46e4652421b8a6a14cc29c8be30ca6068c15483bb0982135a0d1c21b034610d40ac85370a66134421b850d0a1e1d14116923b23ea2efa10dc1a3086a056429a8533086e47d45e341a382b214e429a85370436068c1ee84d117b2443c39e854e87bb086c21a815909a24b0c2a741a3843639a421a814102b2122424183dd09a210dc0d143dd8906086c00f825b1cd2314c0ac84d107da286c887421b886a05040ac853509a210dc1ee848f0912120c24885e30346280c2ef8bc91482086c1988b44834714dc28684290e762e740d1899687bb10d40ac843709a2050429c8537089210a45db83dd0b19112621a84370a7214d45dc8159086a47d221bc2a918a611242298d76886b12f40a081590cea14d410a872f0a66134421b860b148218bc21a847528624a5c27884f30e8a08b42888b4f17ea181450c4435897a056426884370282182c31785390a6a14cc5dd8be312ae024c31884350f4d18c60ac859925e110d62998539097a056426884370282182c317853517c62eec21a89570c620fac6dc4631897a056426884370282182c31785390a662fac5208b4b09562e0429c85331cd2283c198821b843648aa317c5390a6a2e1423a842917722f945bf849309362e9c4d1862f1166153c1128a0d182602445f3462f8e6e14e429a821f0e7a1ddc8878be70f762832214cab10e7a10a2305c7370a7214dc264858d176e2f042ef8b710912124493b8b9d132e068c39d87771a522f0c332836b1325068e29b82150436087c2a781a31401163629c82150436087c29b84930906126c5ee89a1174a2df42c6854f1355163629b85390a6a2f6493b8b5f0e6e1cec3b987771a522f845ef8a7306fa264a264c5350a6e14cc3298bbf085a2fb221bc4bd0a6e14cc21b858d07ba194c2168bbe87bb12643bc83dc886f12f429c8535086e1264247877915622ee221bc2df0ada056426885390a6a14cc21b8495090a2f8c049860b0b3213242d787a68c1714cc29c8437090a0564268853517c649dc21a8093092a2ea416f89a50ada18dc25e82a918a6368c2c788ef105e431c86b92f11a4e2ef4507804900f6446c60b443785be15b40ac84d1097a14e429a853317762f1c23a84370d3e1e9a1eec2df18a614e429b848f22a20f722c6c5390a6a14dc2998bed091e2f6225ec2a918a611542298db287fb314c154803f07fa1c92154cc531a7a0aa4221815909a6117c266860b097a18c42c6460b8a6a14cc6bb8c7b12aa35b22c6c425109e21a463388630976362a28fccbd10c632a2154c51f1a7a0aa462981590b3a0fec95784d3190630a46cb8d9d10c610046b8835d1ab5147e0ac8d3d05520fec28f845f0d9a00642c686d30d9e1a142fb8e008b1b0aa41fd8d3d18a6147c22f86cd003205642ce84cd054216ec269864b06ba0a7ca2487a7037216346cb84571b45163629b8bc1178628040e485e28a3f34f40ac84d318a614d4299851f0b1a31ec6bb8ca908ae07b444291528b1b18c463388631979147e0ac84d3097b36cc64688631afd10a639d8cc287db14d429b8a770bbe02fc4d342a9855234f21eeca73176e02fc4d043db83a621ba154c3dd02b214e429a85370a66167415483db097a147c2148baf17522eb44a9866303a62e5c435820707da4302214ccd302b2102463b8653090210a228fc2a919a614e429a853704b2081c0e9851f081212248a8928317b1147e0ac85350a6e2eac2668cbb22a112f61548cd302b214d429b845f06ba12f412c820721de074c2448c77175512f61ae82a919a614d429b8533097a2ebc4928bac897b0d7422f8cd302b231dc214c20d06f2314c39b85370a662efc3298457091612345f889a927be2e2a1edc3dd055207846298c87197a00ec21483db097a35dc2278db2897b05642ce91c3185e0d746b084cd0a5d0f6e21481590b3a470c61783db1aee0d746b0851f10821f8c9708daf08262b52214c44308be35dc1edc42510724afa154cc5307b6320c22f844302b213341e2842903da362c6bb82a909750f6e0ac859d18a6470c25e8409082613342c68c0f1842309497183da8b1b320c6ad852f8a3e20f4a0a8d86897b05642ce83d1099a006425e8c830a5707b46cb44bd82b2167429c85350a6e14cc52f8a6514c2298c43683ed06ba31a2214c5390a66297c2418a6487bb05642698d3c87b70f6c28f8c32825f197c09784bc83330ff44a3819882b30f74629815908ca36a42958da31b2e10a46b8852f283230a2297c15906ba356c29c8a4719bd14ae0ac87991b39147e29c8537281905662958159007236a428f8d968a570f746238da91a9a350c2148d330e1a163429a85330a5614bc0f0869a8a5736a46a68159110e1f8c41a41598b1a) (ReplayFast.packedGroup 6 0xb1c58a89d3160208c457b42c797b60b1a318d2ef15350b1e5688ac725f20b1a317c3d10032212c18a82fb2272292425d46178826166c1e8829f002a0f842d794491096129c30b92a309e61ca40d5843f099a1bf230bc413094e166c1f085b10c23455495145ab8ece1d845fe4229a8920f8470f822923b2129c21f82271221081e0ce900082af23cc469411182ae081a06cc7892115029608880a501b114de6f281ef1c91145e0a782a289eb148c28b428b8b560a2a067c0cf01520294133436986160da429b84d889e333643088920831b13d4278818d1abd182e074810d22b649fa302c6051d1a10541398cb08c0b3ba430284cd200e3c9c46987e10c1607b4800460b817214d4631460589b216748e1845f017212ea2fbc11b19a10dd60558465043f013c41b403f8da61b3c2fb821e807300fc01c80451b8101562bb822d046a062402a82b706e9177e57c89cb066e2b1a2e6c24f049227122d5c9df066e2cca145c9ed16b5062e145818a88e705dc124807b08e514e615282c886d70dac8bc44778d1e17349fc431b84461c5a169ce391c9219146e840e188be11fa063c3d51086101204dc09b093612442ef409b85be11dc16d829f0eaa37d434785ab08ee0b7c16d86350bca0a7c08d82d30bbe110c30b811d0b7639a4080860b0136275c58b8a3b1625026e2d5847705be0b6c31a85e501c2177c22182d3052e181408d8617023a16ec063809b1c3237e472187b31b9d026e16f81010006026c3fe88c7217a2b3c57b8a990a7217f41be8c1f1b6d031e3028f311eb21c4c7aa409b8202026c2c88ebd06363eea04dc10121321f643f090c9219e1eac04d8e731cf23ac49ce828f2582237c61c819f032e303204dc1010136031a305cf991c223a348028f27242e300c30392d488ef1814015811b05be185c2dd862b08ee121c14f862f11e2182a317c5ab0e7e1d3464d937c8c1739a416f8bb515d24e2c5754605853e181434b8df48bc7178c566460585b60de408d82df0eaa4df423b84871cd517f65879179159d178e5ed8a968bbf0b6c16f8755023e49b425245cb967a301a29ed0ef0fe513b69548041267d13ae325865687f311ec56683e98ece06fa06dc2df092a036c06e423b8bda0aaa0c8d03b11be3e8a06dc64d01b60b7c24a8c190916177c05590ef0bc615bc1fc84eb0fe5036e11d840901b6127424a84110a7a13b41f485cb067a06422e5d4290b95064616f8c3518320d240c844ed88120b7c24a8c1901b6127424584110a7a0fe4a1585ca8477122c20484112356451406d81b9093a125429e864d05ba30fc27585e30b95036e245849508220b7c026823b2356036c16f80dd228a07fc37084ed05ba30fa11dc4090475172e14d909a84770c0c11d453d8c9617f43ba853d05be30642e592e48bfb192c3ba848b0bfa451414987b48bfb102424e848b082214f416f91ab0d2e2dea29ec697092a1214325853c8bc717dc2efc4611711172e3a286b10b65163602f847e8a8347a41de922f00be035a29ccebd1806398a0dac1610369108e211881c8a6f18043384535a00a400422b8e8c8a673d6422b8e6282a30544517452f8e1a1c4c80a452d806e4e52295cc731a3e47fa28fd1e9008e259c0fe88c50a8114466e78e371bda390c1088e3e8a1f096c0b1450ba2c2301a279c00522361ca2264d155185901ce3a6864900e6466a25ec44d08ae38ea25dcf272002401474682111fed12e63a0802688a70b4415c444981d228a21cbc2c3004224da104d12b20a208240c0412f825e0e5a222c12f11a910de0978806886b04bc53f442f825e1f42212c12f21b5108e09787c687fb04bc39c43e3825e227a1eec09115990f063b785ca836b334c12a81b5040e08bc0c043bd80c248ba049c0930ea10aa673489d0853711142fe421f8b3219842c0415995c2261c03d89d6825f056409741a38b5e30aca1641599b2e368c7b38cb6825f056469e859d025e068c6ad8d3d043710246584215882201944b341998b3216bc622412f833204bc0ac8d8709a2320a0ccc21b042a06646ce421b853634f210ac29b1a7a068c10a8461043620ec4268da3084635c210dc5bb0cde0f8c10d42159b460a842dd829b1a7a0aa4097858f043e114410a83bd10564334489898e843f0aa4097821f09720f0441590cd0cde30ba10fc15909a2362a10ac1a301721cdc29c8215043e1cbc2998ba11736123c2488ba3132a42ac32142a9853634f41ff8c288537056409784cd1b0d04be0d18159095e04bc2ce84d308ca32c464191c307f614bc614412f9a7a0a6c25d812f02b2320c17e8d0485372194285866f07c6245410dcc29199e0a6c6ce41a38346320c10d82a90852068c10d82a907b60f742418c530a7214dc2958a728553086c6d183fd18a615d429582a918a623bc418888308aa14d4299852d12b633a21eecc530552368c22a821b084a123c24883dc884b068c15483bb13f2135a1eecc53055210946d1845504360ff42538475085e314c1548da308aa086c2f181a30a6e177c5e083db07ba29aa217c5e30a6a087c39792851aca10a45cf8a03168a266419892c8884b0ff410d85390a6e122424e8493097a27e43178bb687fb314c21b83fd084a433c41581a3055224d428f8c6687fb10dc0d182a918a614d42998d7718f607b42968883106224d4654421b8a6a)) (q (ReplayFast.packedGroup 6 0x42940b381b300de284c08680e3047d16ae0bd8aea8b1b513c576450f8fea452c28742cb91d61fdc165457982c215e22bbc01f159914b6354852c8ad30bac906863d272203a431290a51122208c6038c5d1599159e25484ab08ca106a296cdd11cde392219fc0db067d145623a846689f7305474b44f999c601fa277cc4f1289137e5458a9d06fa2a32265c34f0af9131e06d8da488a7164486b416584c605921e8c01507a100ee316803a842b02b42294045808a14b208cc119042904ce015813289770ba419244a382f62612238c719275510fe2918b52887b1d7c9af443b80f615cc10c85d4882f1ac430a42cd882e0b34217c3ef213510964f48212882f0b3416e863704262b145488ae9129a1b2a166c7790a9e192c24782dd0c6e0fbc4e48aed15c6084c5628a910b9a03ac19b8c5d0c42209440e87b721da0b3413c82a300de414a1f7c00b0cad0f4601280a912410f3e1d291810b550ef62468c3f08350ed64c389d715c22c5c40d8b1886d3131c67943638696195a0d1c40b03450b4e1698363006e398a1b1c2c71b9e0b4e1638033007a37b201cc039195a37a40198e5c858f0a748dd4273835a0ef2132c29d05423b2a070c56d09560384256403ba152397401d8ed084631acc4c6408d875e0232114c2db151906a60d491f884272bac16f89788417053c4c14205a1aa4c720fdc68f078106263b38763159d02c63b088e90769025e0c4802f01ee0fbc27c847e81070a7415080830dba13342ce84d3082a32c40584083882a020c0fd804b02ce4ad2041c097054200ac02581fb099e019400e8c490106134c688816703ff2c0c4ea898515be11cc57c41fb83f6012c20a83d10b3a0c3a0fdc46505420c3c26680b19dda40a479890230e9e4e6498b4097882a02c40b38097255e16740fd40b1812e02c408c8c308163025c957859d082e0a7481290291d2e3cc48158d110e1a115c2774097809611940ff845f040a121c04b84690426082c14a80b08417119474b40b180961194105802b099202c436c8eec842740b474c901f199a214c3f191531e6507fe3198627023a0b820fdc29d061d01de015912f015207ec0ff8c9d005e31ac1688076840f02145a1420580ca16320eac4ab095a10c423f41c79de6402c75040e181ee0382046c0330b0a2792043c087011a07520bdc0bf003504861ce932914b101fe090827300fe384410291c280ff05ec139807f196204867f68f27200a3d9c800407f80fe400c0908fed200a1dfc1fd89ee82f701fc801812126722b02090c205001501fe03f827302f632c47f6812126ca3dbc793900525c227bc45384471fe621d47fb417b82423c9c03f90051d1a02847f682050a6a2b52090d3651ede3c9c01b807f200a09cc2008403040e3fcc7f68ff7246a32c423489b11d1901fe03f8ff707f640142c293651ede345c4868f271f32098401b85ed25c21f643f087db219a1e8422c81211fe60eb402c85a50f1e50d4375814719be4a5423881c70fae092431d863901d61a8c0bb865b084904861fd900506ba3fb43bf89ee80ff40142f583af0b7601fc03785851e4e098401b82131fe6106c2d2817b1d1a4b84227809d0fb204843eb417b80b23c9c01b8261200a17ac1d780b9196a3e6497080a30f1e1bac3ec8249219243343be81c711be4a540bd842e84270fec80284091fda111c4f742078802100c7f9835d1fd904863278059075a4334867877d04ca4a5490581211ffa137c27d420588be119425d418d88be002a03fc11b1d1a0fec802807f1fda0284793407fa0060474708803307f604042048ff300b201fc1e787db25c23c9a089d0ef04b250cc878820481e701145aa404380860104937409f912a3b1c21d8ab71ade08fa01fd1d9044a44d424f856d0ee61a746429137273e4bca018c56f0ace0f8200cc25502c244a200bc18523c1002e325800b00621ddc209859b053e0f4400c85cf179615dc01f8297002d00fe209859b07a2006404d9322802f104c00580310eee173c01f84a3001600c43bb84130b360f4414f884b10b200645e58577002e49b426c8223172e132a01fc4130016173c01887770ea64de430884a28063104c25682db0016173c20984ad0136129414f859b07a20064009879900620fdc079803f07a200641e0884b09b2027c2fd932c813f212c26c83d1003228e41c6830b05de0d8c28a40318016104c25684130b361b6c2e7809b053e212c3cc8697061628e49b38379006219c4260809f06ba4fb46b28cd30582006c71990011cd24844364913b1d6e2b4a04fc59b0d2e28e4425836913c61802018c6970f51002e14f84130b360f4400a87990b760f84a2493430b5e002c256860f05b610fc734884b0bf626e401887a90d3a0c5493b838c806339a484d84cd147214d41bc8aaf0c62027c80d400b853e104c2cd92af07c216c42d785ad0ad251241e88019002a004c42587991262185c080811f0226124421e862f061628e401884af0452002c1098d590bf637f2005c4f710da28c4669801b149224b47749007150235140f6859505a6081c00540318c2e1244209829f0b360f842d88113023e0b6c2d6856928921e642dd818d07a2006400a8931087a18bc51c837910960c2c018801304262594174822d10de37f438288e100362e4c1188ee9200e31543d18a808463006c46088050c62) (ReplayFast.packedGroup 6 0x299c9c544078c96005c34b83550cea16ec16d800505d62abc8ff938b27ee4dc2111c6310c3e2abc6c892a104450fce1bc911d1d150fae14f807e879700c4379850080bb00dc3c3805c82472cdc0918cff20250ee612782531301027e260809e86ff0dfc1bd8b40869b187487491928087010c768434394924ce21a0d1f30a7d0cd61289119080e349218dc75f0a462022146d279072d09a639587310c8509062cd840b140d02d68b584aa815b02b405a847e845f27144af91d71395088e4e489d1222626fa107c6c10b46479a105c07f033a1e5c8e08e248413037460c801f12cd020e5368082840b118423f41f78d5a19ca0edcacd129e2c4a0d9caa71f6e2be20d4d45118f24a2477b4179942e0c3a096c591275102c66628fe681270cdc5e940879cd2292200bc09313a6005c04381791629021e00b832f025a07840588aeb0126274c5678331155a1a5c3599273010d05e619b8ace802f024c4e98017160206a40d981791306127c8ef8add03b62c520bcc1b3025a07840588aeb0126274c00b8b01128216ac0bc8add09122b3c57b80eb037e1d9c23b8b1482f301ec0bc87c3214a4b720d9c12d03c202c40d989830b5603745758b170a523ae20d9c1b3093e2c5404989d3002e2c0456e81db9a962b3a0d9c697162e06cc04989d3025a090400b8b0123321f04410894f159d06ce04989d300de06cc56e807b041601fa0d9c34b0af906a609681e101622bac043cb0f0a4a021a096cacf025a2c5400d80b115d6174c58b81a90a4606ca0d4c093003606a42e98b170ec2274c1258941025a2c541978331155a071455e837d074a2094449927123a22c3a0e2c38728b60ba49a3828d212e1bfc1a041a9825a2c5400d81c503522c5a0e2c01b1aaa07da0d4c1a9036749c458741a98162294c575412d8036005c580809313a605dc0d48b0f1aaa2c5c3ad8acf049604b419b8c5d12c619d4410814110e24d2426c41a98352174c58b41a98126274c0588aeb036624ba058cacf01622c3c0d480930472274a0d4cb15030b024c4e980b1161e2b3c0c285fd22ee0de419785d306622c5c556837d09b62af20c2c0b1161e006c0438527162e083c76c85fc810f2b3c00b8b012276021c60840b18162124c56e40b18126274c00b8b010936120c4c1847315ed024e7348983002e2c04049801f2306006c58b824301622c543ad8acf253a4f7441287b7030a08640be810d155a01bc1a1850e830b39a44c1809323062c5c0588b150eb6007c94e8acf27ba208443888250036005c58080e315d6124c2418add25fe2bda071c5291f8d02c691f8093961e024c1a48acf22ea209444981671cd2260c6038b1523761ad2049cb0f159e3a9c567837902ce2c3c00b8b0122ee082404340178352274c00b80b102c2006c267910f184e290439e8b15155a153c587809304462b3a058c1a913a60814567801b0352274c0589183161e024c734898304861db4608832f063606e403780e315d64c3496e40e3802e012c03781a913a6460c587809318220cbc73489831282076c1e59091221e49d458484cd162a44ec0e2818503d6172a049c0170352274c4a085250a362bac58483cb01264c72058c1a913a6038c58783491375005e0d489d31cd2260c00b8b0f003e006c121918308522c5c58481c50a422b3c94e876101620ee433a814109b9088e1998c10802f06a44e982050036038c00b8b09045e13740a085f306f217c43e5881f22ea2b3a0c2c1a913a606140ed84f701c6150c73489831282088c4a0856f190a17cc3ac837907722b3a117c69d01c5088e64584bf0955076e07180d78e7a1d146d640178352274c7348983030a250400b8e1d263a1304492822f03b61ae468484d509ae035c3448155086647cc1f580650b561c6c67c8adc840b06140b08255279a0062071c1a913a62c5c07185270a32006c1028b0881c7038c567929d2275038e111832f01c5088e0d489d304aa28b20d4c269161e088c1348b0f159e3a9c0d4865683ef45dc58741a984d22c3c0fb8add159e1db419a8983035201eca0086cb065e2ab49908a98866b09a45878acf22ee2d5c194c29f267507de2f086b125ca1ac49e08b1704d22c3c0fb873b1a5e2b3c584851918220cbc32b4281866a3f4a134c1f7159e092c9388429162a2c2419b8c5d104a211c42f826915ba02444c1849b09222bac57b914905b62a62134cd55162e10a458486e922a21cf4244849f09262bdc4c18aeb083e03ac28e850508de12bc14041f780360ca458b8acf253a09a45568331260e2c3c1f9894f103e233441288470f9a1484396850703ee19d425790a284d30ca458b801b159e253c4128847031e09a458a8c4b069909a61948b1700362b3c4a78825112609a419b8b0f0852290499b8b0887e710a4584434d94820fcc584432980360ca456786910ede0d34587841710b22c241978b62869b1a441a5891686532c541118b0f1c3e00fc567898301222b72111cb15257a06ce44b882727e62b3a071cc11159d021e5678ed9253a0de419780e3010e4c045568333162a1a442be4087865e250411681b313a6021c3fa41b3866e0ca2071cacf00362b740d98223045a038c4e98d4b06530cc458a8329155906ce5679301155a0cc419989d3069a2c52071cacf0eda39a44c18251128208b40ee8b090a3628246088891065e))) (q (q (ReplayFast.packedGroup 6 0x294430e89b90551024e08e80d7092e39a4243831f05b6024c40242a9950e2c0a062c2df002d027606b809d018a0cbc2438497023a0404151923513e109762e783c1079614ea062c0d708ca117c2218101005642248388ebd1eb21654621409d81ae119415484d300fe3af4840809d03da3c1204ec0d7053e421422184651d7a04047ac845f20e20274269811d212a03143d587e104e908ae2278e3881af002c115825d01ae0e3c60440d781ae08ac005811d08120fec08083271c82421c83080591ca50c9e115811d04ba0cd41938e44866b035c204822b04ba04043c79065064f1b14154425d81ae08ac005848d04ba0aa61c7807e84bb003c08e832f0dba145c16d827915a22a6c58892d915f108ae007822b1cd21a5c84d422b8236035c204800b023a040479a89f108ae14cc75d8dcf0f1e3aaa110c00f1cd2485415441af802e06bc71940d781ae04740a79287064d035e06b800f1cd210ba06bc00b05b6003c73482df0442516400b807f100a2abc3188a490ba6035c698861f1372006c543852515a244c489d42218016047416d82a3001e39a4080822109a6133c36e8a5d00fe2abc79a816d1479088616f800b023a046c16d82a3001e39a400b822114ba34dc26684c10dba01fc18a8aaf06f213d40d7908084430b7c00b800b023a046c0078e69020201fc18a8f3506f22c340d78cc881270a8c13c8e6905be005c31885df01da346c3fc87fd1606217c2b5400f84ba08ac049800f07420cd416d811b0922047473489eb04420a8c13c834d083a0c5e31887c90bbd097624f800f066a124491a8bd484570cd4049811b0a69024e00783a1066a127c248849b023a024c3bb83ef07b1024e734849b13920b7c115825d01262dda12ece69093608ac45489c907420cd416d849105be4a0458d8b6f16f203b418b87cf0ff108ae24d83a11cd2272416f8aed002e2b140e4cc3b1285003e24d8e6905be16ec110800f13922bb400b81c91589003e24f82210062126c248825d0456003c85a800b274908ae16f82210936002c2dd833505b6046c2488e6904560ebc478841d002e18c42ef8d0f03131dac0c48ad08457126c005837f07420cd416d811b0922047408083e11bce344c690822b25aa2a44571809d274d0f8616f849f0442126c2488e6911520ca45c943d981ea38d488886d4875f002c99c43a184420cd424f8e69100a01fa1bfc1bd00561a321b4d0d30d6600ac939434d9a324dda19bc30106290cd608d811d029e0c9e180830306290c5e19b8b7716e24be45b742c180f60cd2098c5850262188a153c59b0b620f82145c59b07c1076616083c503b1082e2f68a3e83a70e8441088d7149500b6016801a836319343bd41af9e8e18248bc8ad2825f1da4383870d0e1e15148bc888b11262b1c5508a8d21da04bc18b8d1a835b18f47668723159a4bec61d863c833339a441689c882ef22fc2e0858c827b3d7c2278e64826739b47b984551ed9048e1d792ea809302140d681af009206c4734829505c2048c8ec84aa824739a42b680fd18ca4552087c1af009206c4734856d172a11e45a140538bfe38c2017c5551cb500ae029841307f600bc15086970c96066414b802b1c323de4814900d202e40949c384510b1e43dc153850280bb187c6e2402b8d3a0a7c0298413005e0d542cc8697052e19d42dd802b05fa174402e810f064e4d3c350816d149e26e43638a4c821f166414f83550d2e0a5c0178053082600ac03f85d100ba0a2c1bf816d1365017617e807f28b65094099912d14ae1384454402b86aa0a8414f8697052e01fc017802b00a6104c1fd810f0d16516c298812313662d740f7820b1c7e3d5402e8f8c82471bfc868924702360acc951410f8b320a7c1aa802f0056192c14b805308260fec150830709ae04f495892451ab2043c86890512866074c08d915f0ade488c1b484a8821f26f41058b5c80a700bc08780530f320c52029c10f053e01fc34b864b005e0d54150819909ae014c4f0933f14f24aa49689381060e16440f7871325620d4440b4053821e0a7c34b864b0b320f842d0802f0542066414b8c6120a20c4434e945b024622c4029412389da4aa496893930fb242cc9c08f671c4a48e47be410f853e01fc34b8599006200bc0158355052e0bf489c8a48805f1a5c3258599052e0d5414f82fb005e4a640189139016100be09186970c960a5c1aa829f0b76104c017924500fe05dc2218497021d05de34b829f0c960a5c017924506aa01fc0918413033222a452b811b01ba12a4951838722d5043e1ec810f12c222a43b4848109fa03ac47b9173069900be01783ea82470a5c17d829f269e1a5c1aa829f0163292403f40539c3202c479881231ef100be32580170d2e0d5414f86750b76101c152802f14922abc14b82b90c620b6c8ff82eb27ee514c4ea8ad116061ccc30e917902ee139c0298af885731da430f8643117a4e2a029c37907a6516c8b5402f8d2e0d5414f8a49052e4d3c17d82fd0d2e0d545248297053e516c0c38407005e02a418a402f842a09ac34b82b9057e0b6c01882a10c961a5c0cc849308262564017805301ba50cc67944078c961a5c1aa8599080e102c16d8a4926660e5c9208d7d044e286a205c64b05c2101c3258697093e046c248849b1726002c52b44078c96005c34b83550b76101c3188aaf0c3e) (ReplayFast.packedGroup 6 0xcbc151832f1e160a140c382c30202008409782db058600848f4811d023504be5fc801594b63c2c19782c30042005208ec021023904b689b8dfc823b3c2c1978015900a0a140c381832402096c3a6811d002a233c9c6411da4021d3414281830976061c5fc811d1a2904060108a8f0202201208fc38728b504067858285065e150c0c1920109761d3408d8d150202047615f80310545040678592010e9a0cbc2a1811b18de044416d9321003a04040ea411b865e3c2c1428187022248043a682db2642022ca058bf906ae0752088c111100a2ec41bc81cd27864312088cf1b1009040669b83f70b6a466a078c5291d85035e142915e818f24fc062d36f0806369a05bc0e901d62c8a04ec6ef228901e62ca812c80b31a941f1402fa66a1c52007c2b119d5000e03c802f054a000c02c8e69001e26e416f8017016e02745688ac30b820b6c15c8a8c816f0b7c00b800f1cd22abc0d6409d8a12222c876805905be005c03c80031cd2003c4dc81ad00f200bc152800f1cd20b6c2b886311b6e02742ef8487213501e61a5802f00f209ac0fd409f9ea218fa017c079005e026e348834b226e49d2017c02f00060164734800f13720b7c00b8a49035900be0018079268a01641d1802f0136121c734800f13720b7c00b801b035a20142ef8aaf25fa187444b8a87104e2afc11b8ad0813701e49a2802f07460b6c00180591cd2003c4dc82df002e006c0d68805155e088c2e0913122f22b42017c90507bd000e02c800307f6125c04d85bb0bc2046c16d829f052e0dfc04f8003001e047408081e9176604cc9cd802e813f003c73482df002e088c00d409d80064e9204dc09d0526026c16d8497001e39a404f909b00b2026c13c848d001e39a416f801700362abc31885df0a4a45c47e4409f813a0a4c04d82db023e046c001807910f6125c246800f023a0ef420d81e9228a4b5c2db8feb1132063c04f409d80f2047434e85168137516403cc00f00b2026c74480791cd226e456682db0139026e03c80591cd2003c4dc80c50136031c24380b725662bea063c05900f2031404d8e69001e26e405b80c715de1494320861f05b62a72063c0591cd2003c4dc8079018a026c05b82db1dea290a05bc01b0a4e0e04238409b9cd2003c4dc809b14aa190430f8228813739a400789b9090e4acc5634079818a01e402c8e69001e026c56989d70472485c8bc80b71631026e02c801b013601e416d8e69001e26e4001811d0c1248cc445889710ae209c4a78a8d158a187c243938b255a16ec1e98e34813701e402c801b018e431404d91af1585031e02c801b00f2125c06386090a4e1f5456240c7892e066402c801b00f239a45698aef047214949289263182202de1a5837914da136c93e409b80b2003c8628b6c80f3003c16f925d092e2b6c06282df001e4974243849700b20b6c73489b90006047403c833d22ba3a2400d8a9703b62bd42f188250b76217c54f856b071a4c3c57f4079818a0b7c007925d090e016474482db1cd226e408080c700362a5c0ed8acd13a22aac5898af50bc6208441281750c0e17043e0885f120e01e40af91b080b3016408e809b0602053a02cc05901360de4110405980b2026e08d90d080b30de404d811b0ba6000c00782df00b2121c233841d05b602dc06b824d22f2153456393851519035e05b8acd152e2bd412588c90749031e7349210816f0fd456687610ed62fea04dc07f013604740b68cc8813b003c16f80170b522a5a04dc11b0ba6095c0078e6905be005c4e289d105b6094c4df83f30b51024e93e80878c12495202cc00f05be06ba001c003023a035c232814f09a60cda001c07f013a035c232845f00060b6c02c802b010e4d9c9fc807d013a035c243800f1cd20b7c0c29211025e49f203ed07321063afc1088f5a80b3000c32b80868007035c24b80b705b6024c2dd811d0d7e121c18f915d06220274232845f02021444001809b018e03b402c807d0f3e203c19d85091122230c47e8e6905be284423689db13b103b6755905d20be08447a440c781ae121c24b83bb001e39a416f89dd141e287c4fe80c71429026e06b846508be047424b8487063e024c35988a1016e166c04d825d189e0b6c2e783cd0df21444007819701da00ac14b83b31ab2136456180f102da1582078d17902da4312076c0d708ca117c08e8497090e0c7c04986b3114202dc2dd859b0136097462782db0b9e0f3437c8511032e067c001809d07760b7c07683f50a9a223c4458891108a21c442b88c3080a03c41c8811108da05c41ea83d716522cac28c823320da008c7aa41718d7e2c9c5978b2d0c3a1a5c28c871d21063d5475c865109c5044616f818481e3035c24382df01e22c845c1856b171903c604e80d708ca117c243810101e2187451d40f1970e2dfc28c906d19da3ae2076c0d7092e121c18f80b70b760b6c1dd800f05be03b40788b81163e2e2c063c61d018d03c616f800f0776035c2438497063e02dc2dd82db023a117c07684650a22065c07840ed96622fac5f88621018f03b406340f181ae125c243831f001e2bfc06b8487001e2a5c3b58a5115e902de32b809381ae125c734800f090e457418f846508be047416f80930b76166c94c8031054e0b6c8af913901e205c41168225046a201473482df05d20aec05b8aaf002e177c31881110ed2)) (q (ReplayFast.packedGroup 6 0x3ce2079d2e123ca04c2022c24f046d010e0798045008511c6648816d098a11c40ed82931922013c10f874b07a20f7439f9151045911c6648890f0bba0b7405c8349065e11c20c2c7892109000e0018184823f000c08f4077800601da08ec0030239099e00182668443000c29540d78442035a059c22101650ee600183b886e708841b9422f800608ba243c22117f111e600192c68413000c10441c58442071223bc0030acd11c6001856883ff000c0ff40978442025a237c003094511b60018e1281c3000c07041d5800607521dac003076904860018120889308842584433800613c2217c003254501561108054822b000c08a415180060542212c0030a3d0566001815880e7000c039441780061122139c00304e510360018d748817088467a43ed80060fb209cc0030271101e001895c880b000c31443f9844224c21fbc22114690fd61108a1287e7000c9b043ef800648ba1f5c00313810f8e00185da82ab08840aa43e1800610321acc00306b10f7e110901887bb000c9c143d9844232121ebc22119290bae00182ea879b000c4fa43cb844244e207bc22101ed0f061108db8877b000c66c43bb800647aa1d7c00324a50e8e00191fe81ab088406a43a1800632aa1bbc22106ed0e460018c72871f000c5b54387800648321bfc0031e490d5e0018af2869b088463a43418006323a19fc2210d6d0cee1108c68866f088463e433584421a4a193c00326510c961108e0083af08840eb41bb844206ea18fc22110a107f600181fc82d708840b542f1800612aa12fc00304bd0b86001898685bf000c4c042db8006257a15fc00312e90aee00189848573000c4b942b584421602154c00312dd0a9e001897a84d7000c4bb425d8006262a12bc0031339094e001897e849b000c4be4237800625b2119c003094d08b600184a88453000c4bc42238006267a110c0030ad9081e66e8d008287050c782417182e2245a0fdc4d3037107a605482bc83b7000c17041af816e2b7208cc4d326fd037608c82df0ba603720ccc29d067d065e37087ef094a13642b293ef1c2d046624a864b0bba121416e8443093211940cb8199246a06bc1518101023106be05c82df065e48349c8863d13ea0fe20ccc64b23e60d042f980b70e0a0b7c2b68199052a437c34441978c96119405b877108861c1416f856d0c6e1a7489b859f190a06bc0cb87710c961a7489b82df0ada11942cf8c85035e121491a81cda7460a8a0d7c64b05be147c14a829d0202437a0cfc29d021906663258637032f37ac3f88cfc830b0bac31e920d1d2627041ee8a2b257904460c1810d224d02de0cb87050bba2b0c08882df12ee2b7c1278c5d104a02dc0cc8e51030a006c0718ad48333007c76640b78bba2b7c561811105be25dc1278c5d104a224c4e392bd15b6123c24c82dd15aa02dc487817a832f1774561811105be065c24782dd0332126449180b792ee2b7c05b83e883333554570419795b62b0c2ee811122ed061624c8ece82e300ac07a4163800612b20a7c02b054504b60a093bc811b098c046411b823643fa089c4890225047e0b691a4820f22ec2ab4077809a01da080c06f01060434325812d0202047c16f82dd1aea006c08e810728822b149df8aec820f0b7c0a7898515a22a6c3b680e9020d053e29282df0c6e1d942a48891214a4b744b58c73277d04764c0891f159a2a5c6008b108203047c325812d07a6043404182df00de12140808d7505be0b740a7811d159a057e3b38b10829f0b7c31b814f1a8e25ac9df8984829f1ebc852885710463c549564101890a47542da92350c9604b404182df00de14ac080891e823f0a546ca410d89d6020c08680ff02c2095403f8f3d123d043627582df021a047c8ff807e823f0b7c275810d0c6e25ac0b0825522ee3cf4639410d89d6053c03f810d01060b7c037810185ba09440808971180e0ccc448909f1519043627580ff052a01bc8cd8d95023e043436591790eda0de466591f30f2245ac26f410d84a22b443b28c071996224456390a522d604340748a8c829f122c04a84eb00de01fc2e985df1ad6332a099c2512412414a096cd851a5503fe27582df05ba020c037807f05d62abc31891ff0a160402057c2dd010618dc03784248107127424c877905be02bc00591c30b3a454436e82951e364b1c8f4806101fe02c402584ef064a12ec89b82f9010503fe24c80af23860b7c24e8f1b23d2002c2ce86dd0ef245440258605149204b427740af8c960b7414a80af00de123c24c849d00fe0b7c104863711e22b545718ac504262a4444487af10ae15ac5728fd7248a5102057c2df093a192c16e80af01fe3c6c8f440ffa7fe0b7c3bc8499093a04cc247820900fe15b407f80b322a2483c5b58f4b02f64982057c2df0ef2126424e8133091e107410482dd0c9601fc2b681111e9602bc07f91511aea02cc31885df025e47fa059c08b04b6081a057c0af016647a412d801f02c6006c49d944082670bc415a412f8c161f943e4411d959a26044098af4822b04542a0411b984622e208ac16104e6045491e410195a2261458886cb153502d605f92028043000c00a811105c1005601082a1058604041978f0b004200c405a8015050a060c9008c6f09761d3415f9240816b3c2c142832f00420b6c99082c30222007443c811d252202d2010cf0b050a) (q (ReplayFast.packedGroup 6 0x2b2c87688570f96346c6db91b103f209e41528401156646ac1ce8e190e0207746d8401987f6000c22184a5057e0b745468ac70c9603746aa840d02f6480c3d7885723620f4c4f5400385ba123c0018019015e2b4c54682bf159a026c0748ad108f6174c1dd40af8006123c05b8b13015e174c00d40bb81ba397a05bc0b7015e000c00d85d305c102de2bd80af0036067c3b6800309160b742e98a9d01d245dc19786cb02b2288c05c88ec815f0064001848f05ba0c9c057876d0a4a498c608854906f20dec1978891214a02dc05f910903ea04b454e40b785c23b8c15c40af891e0b7c001848f1626123c04d815f091e0784057837912662d92057c485091e07841f682dd23222a5a00cc485091e2ba42428ac500062bbc75380bb05ba122c2478485016e02bc00c8ac50c9246ac1cd8d37046e1af4336836a81770b74245848f090a02dc0578019158a0d2408891ab25ae0e6a057c3bf1589000e24580b7090a123c16e8003158a0efc1a4800300321214562848b016e123c16e91ab073608dc088801b239e2ba200cc485053a02ba001c48b016e1214325848f00060064061829d033e040464880bb1e95030e00c8003090a192c31b80c3095206e423a8161192223c2061c3490033000c24580b70c960e5400c80c319fa1c4c06340c388ea000c16e848b072a006405b848f007223c49fe80b90bba100c1f5904d0c620e8c557870b082d006616e848b016e123c0654003891602dc24782dd000600641bc80c3036a032e17580cb151a0afc566911f1389032e3b09179074a0b7c54b89d1104a03a43db86ec8187000c242848f018500660018485091e0064061c01b0a523ae405dc01b07da473c1dd40198006122c05b864b033e00642678161017627ac66d845726ed02ee24580b7091e0b7423a8a5d045646ac19783ea80330834001c48b016e121424786490bba32449438cb1043e02ec0cf85651c2e131c00c8003149205b498240bb843e4a1c64882010406065a041c29d010500e6061864b210a02ec01c84430c6e17ac60d40bb8072192c065907908be192c06580bb20ad032e01c84430c9618dc06580db08c2045c22985ed117251143f18c791d49045e91b80390886192c6de8fa68197192c83a80390886192c0658dbd207d032e32580cb1dfe00e4221864b0c6e11942698eb5189a41ea065c64b0b2200e422186370082459460d892b0fc217947da87ab0c9600e422181e91d6a07b406580990579036e22f80388187192c7ab40bb894200e606d80c30072066405d40db818602e405d8039093a0512061c0c3017600e4197849d1d3d030e3258ebb0c96043406d40bb8c96030c64880bb022e0eec75d41178c96036c0618c9101760b743c4840d003600e41978117030a3aec43080bf104e2d1c1cf92df08de0de41a24185891e107475d80bf055249fc15341178c6e06bc01c810f865e0d241a58002817700e408b80bb158a0b7431b83b1035d02ee325848f0186006c562824519220b7401c80bb01b618dc0d7822915222b8c087807b022f0d244e4410f9bde182c5f78dd2818700e41a480bb01b618dc0d7864b121e1294061878908ea38d41ba810e818702ec31b81af0c962724720807b045102ee14e80398c6e030c05d91ab0072192c06d8789022e21d42544117822e192c1ba8eba822f192c842803908ae192c83f40c38c96421401c864b0186043e75d810d88ae41fa07fc9cb0f9226fa06dc64b2109030e01c80db094d02ee01c864b021a02ec20a81168177043464880390c960364041810d003603fc042808b094a13ac64880390c96043c0c289ff23863aec2c1821707da05ec05d83bb1812498c0618f02830b043464880390c964b6a08bd2db022e061201cc0af059a46ac01c82dd158a2a441e1822907f609e43258637246a2b8c67e8deb0f9218842f58c0320890f0e2478ac505ba00e49a983bf93920ec65488ae9232e08a21cdc6270c96123c166863719fa37ac1d8816100860e6c23f892b0ae233ea1d8c01b1922358c8a987dd15d2431c8e78552807312ac166864b076200e4733928b1d490ec6325905725163d8a01ccac505ba02dc24e84ab09160b34325863700723d0ca228a9115c608a41dc85eb025d00e601c864b0d1a18dc05083bf1bde20bc1d890c71e3215c41e18f4e895b3fbc795900901423a42255cc91016e12742ee909b1d3e0444a2044a9883638d40d744a7992204343258637094e06bc0c283751c69129e3258c91021a106c1ba8184828b192c1978ebb210a0dd43c48e9e801b07ac3de87ab001a051224fc49f0465128e04d8216893f020c252449b88ca1d2a225c44f1aad0f8e0c18c40845708ac6e88dcd08963752115c4bd0456420206cc7891d7603642269078859718ac30041c38b9e1abc36f41c181d2070c0e082ca8727178476f4345a78a0b82133c68f09ba002c1c9418f85e2058c22f872882ff0f8c133413f82fe04fa02ac18f00a9090e65f8f988203025408040b5848602d20c4c637031107161a281c4866f058419b44178a86105a24bcd79057d0e761bc894a80ab089402a426d84da0f2a0ead43b1b3d03be07781d4872b0a7407f412190ba1f4a02cc39500b10116193839d008a0482248cd991d191236800936320fd085e2378aec83eb07d410b931083bf097c0ef823e846f0b7496b4131a382) (ReplayFast.packedGroup 6 0x4222054c0db01520344067838d06ee0d941778397015d004e009801d010a06ea0bfc2c301b505f69d0879317fd05de233842d0195058e28a80bc82c3150c05e405d8c3a01720afcf451fa2327c8234003800605fa0aec003031d01260018048828f000c0bb4145800611da00bc003002d04f600183ce81c3000c07040ef800603ba099c0030769033e00180ce825f000c24b412d80061eb208ec003144d045e00183f28223000c488410f80060d62080c00307b903fe0018bf681eb000c63040e9800622fa06ec003289d036e00181da8197000c17840c3800608ca05fc003045902f600181628177000c5e940b78346090205ac2610b4a161497081470f7e1f62057c6010569028e07480e51b19020e69f838c80eb119464840458f7a1e8401cc001010100ce17082b906fa0afa016c367047d00661c491f08007000c16e8637003206bc24a849d00662b1c54682bf159a2b14128802d138a00e4448843d257a2b4c1c98ad0805b00cc31b8019035e1274566800305ba1254016864d0c9601141a491aa808b0afc1288ac5151a2b1c13c829300ea1f2468d8ad10ffa1d9444987b70a9211348db4033805a18dc00c81af092a000c16e8033008a45dc19791ab04f2451c04182a925b20a9a041c083214a1fec8db817b15c6346c548407589960d1c0e181fb052101160198637003206bc24e83b9092a000c16e8af505be2a5c574804500ea20943db885f016a480c8a4801b017240f458340458c6e00640d7849d092a2ba416e8a9705be000c57a802d065e46ac13c8d1b0ffa1edc05a801b0af2044448f40338c6e00640d7849d0772125400182dd008a006c0198af505be2a5c5748039104601d42e98aaf24222c4c0e28815157501d61dc83a718ba0e7c3b08b1106f24f1458940398c6e00e4852885d2406414c93f91b1017211340a3813c8067011400d802d0c6e00640d7849500060b7404187fb10ba00cc15482a71a3609e48d5832f045249fc20e914904a6057452982e08067020c852800305ba46dc3b68637003206bc24e83b9005a000c16e8033017a45dc19791ab04f201d4227844d0a92222c87680a30c62346c2ef40a38c6e006401c86bf0aa222b43f182751eb101d6016832f235609e400182dd062e03fc19891a727fe2c72019c045005a18dc00c81af092a000c16e803915c62a444e486210472154445587ab006604cc822832f04f246aa019c033234e4afc93f40458c6e00640d7849d092a000c16e864b008a02bc05b8075010642948db80bf1dbe426a03ac1e115ea24e454b893d15d20fb44e88621016a01d43d790ed10ae346c6db927f2362171c2fa80a3038210d205bc1e1016e2a5c58983ed1d1207ca05bc1e10eda473c5778a9d02f60c741e69310815f078431b8019035e12741dc800305ba351c8528823129e020c16e80031a8e1ebc8768637003206bc24a8c91005a127401c864b15ea2a5c57483ed0c16346c64c8dd508421834a1f408391221422022c2df04520b6c93191cf04720de417093c5057500b631b8019035e02541ca401980060b7401c864b003201bc14e8083033e0a541ca808b010a0404022801b005a2b1c54682bf159a04bc6a380b7083a4294565889103ae48cc8b48ad2805b0fec0168d470f5e429442b88911046253c057809b12020d1c44d40af815e2bd454b811d0ad6491457f40af8eda091a016c2a9054e0b7c3b68927049a491448082bb07224efa00cc00305ba192c00c802d05520a9c05791ab04f2346c3fe889310be15ac126807f0a120b7c48d80f5074502be1a4832f000600b415382dd0552006416d838704961264114834b057631746a58825049a217c8a4842904a500b600c800305ba00b454980eb015e0cbc1a489bf012201ec54d857301362a72057c07f00060b740168a9301d6006432580af017626fc23986ed152a429407a88910a122a5a05dd011015f0b740168019153618c41998a890222143c00d8a9722f2473c1bd8a9d1dc62a2a016c01900060f34057802d01760cbc2ee81b30bbe143c3658af4817715cc69c8afb01362be2016c0af000601ec4e58349000602bc05d8afb00f6272c01c84010032093c1fd91ab04f248d40618aa7005a2bc448d890115ea06cc8bb402d95f61d841e691ad0d5605f443988770ff6202c41382c906420e944a782a505c60de4016879081870444287801b239e2bd205dc0af000601ec4e583cd0032026c05d8af901860cbc0d991ab04f2143c57a926b22f2222c1bc904121da14e483540c3800645dc1f48af502f6126457140af8032093c01c80af080201ec8d888610ffe209c3dc8d1b221209e48d5832f11f2317408784990186355425140c38ec23a1c1a789d6815f188400183cd0032093c16e8d470c1641148528279104646ac19788f91a720e7c1bc810f093202bc2ee8e86815f026c1628aed083e2c2a00cc00305ba00e45638a8d057e00645628499159a09440618d47214a224405740c3857e094420091b110ae222c057cb51015d02de15f82510a3602dc82984010a8e46c205bc2bf214a224423580af95a6301c04d8ad080330afc16e8a8d00062b1c1fd8443094a150c00c83bb0aee17344e2807b0c16113c2268e4880330fec0018443094a19348a8801915a60fec0018443094a0afc16e8a8d158e00e4648840d0036480c1db87af0f62))))) (q (q (q (ReplayFast.packedGroup 6 0x17342e481fe80770acc33d400f817a003c232800f052a036c01d80470b3a1a74345879b02d60e5c16c831501b604241c64047801e00ec06d82950196132426c815d1b2a273a01dc0db001e0f840ae400f801e025c06d8295008e032c26480d50965003e16382a10d1a00ec84c87e1012e110c14a808b010a027c06584c900da0bec70d83790cea005c06d869d02ee06c41a6807f231200841c8891f071a103454290eb001e2b4435085c10d8d027e14a8097019613240d5810f1b2a04fa04bc097251e019406d80f10195025e04b82a10d1a110c01d90990fb242cc14a806f01b60bac00b82c3035a29241d18aaf062247f4073827d1b7a3df204bc8d102560a541508097008e4a3c21285f900ca0c3c0e180db0d0e44141468184812f1a5c14a830f0616099406580db099203f4685851508fd01b66de81c71d6501a639d91cc80ab415c0e08ea4805b3a5487e8f9c802b324402694390bee02ac0544011890233c2005c413053e16ec00580cb002e00b456d826b002209040349455151d004600a800b0056032c185830f1bea00141b0821500da07cc008400b85420054015830b061e06e42dd818d0f32002c241842f058601544e38ac30f2e025c6a74055861e0de418581b900aa1e5c6a78097057e01ec2884097802e0b8c1bc876b0496460404f881d104643f440888c30486190c13483610c3a0d6c55c4055802e271402a82da80db063423f80ca80d306343944055a7b2272a00ac297053e05b40b38799054201a42cd84cf085e101c00b818d02ba1ca40018055170a07fc1458031031216b403f8511002a292411085df02b22b241e582e900f622dc4da813c80d309042cd84d30b5e0f5c14f81f302ce133c0b68055031a00b419d920f03b24eba02ac4cf03c6120c05b926d044a089c150805507820a5c03640558b360a5c2e780cd00a3009c06d402d831a166c1fd829f0056032c02a830b06120144267815b02da0f7c07080f70b5e09041eb936703ee0c94300802d056e0e32016c16d02ce0f041c6806908da00b202ac3fb019606342cd8297053e00ac02a82410516044432380ef0b5a08d407d832b09ee158c1e084d880ab0fec065818d0b360a5c14f802b0b9e4d9c6fa805501de11fc11a80fb01ea07d41e081a280ab1e641fd80cb05a60a7c787802b26ce173c2dd818d01b2002c2cd829703e611f40fa850d034605040b38051026a0be40b6805503a2077c26440558d7e4d9c2348c1310b2025c02a875901320ad432782ef03b63cc4137867d0fb240c4072902083eb133c4e782cb0ce107ce2f0829705420ca4373806916b104c60f9870d0e2604c429741f3a62a1c3c7b08dbd20a907a632c928b2071078634684ad251619647f4401da51600720eed291197216ca0edc9bd149a0b041ab411b8c8618fc30c811a83af407481482111d2d07367648dd708063aa20e1c1c3061d071600b82e115a62c642728afa836f045c524416b84aa05ac1a481b6805f1d743048529005d070e9e38306838343f47d340d9888623c400580d8806b00d4012407d80fa42220ddc46508e106d622b8418834700ac26c419f9bbe100c77f419986260ce4406827e82c7058c06541978006032a09fc9cf09b104261fa829d05a20d8415886a70616121c266813e81ab007c06580bd0c6603f410280d502110556341815482c300244e440f18c6603f410240e5a19e109a071c4110b7100260048016805f038c46388e722fd0026004802f00062742017c0f101ca00bc16d801b1aa2275a078c0090c12274400189d681cb110c0178c9105b605ec00489b713ee000c07889fa812328940018a20805f00244e8802f24e22752017c0e50d7e00244e8800313ae182416d89c50b9a024474581370986459c01789ca826f0cbc09b8a488123024416d40e58d7e00244e8800313ae182416d8379012327142e6822f013e00be0968489138d002616d80090172065c128819913ae3684398843f06f24342004c2db04a2110c484819913ae3a3c304843d1206223c44689bf10e2215422e845b083a05841fd819f08d21ca41e983e5139a0c6c0178da10432039407385930e66186c30c84e90a960024048419f85b609440cc89d7087a224446186090ed2497c4e54161888605820ccc5d3032f0b6c221817b1922006c2928eb8826f045ca2d4101a22200ac9b34091896e47dc215403f9eb24a2c826402599ce015c5c8401d8dd63fa2001c69d000500664e4822915aa2bb40488ac480071dcc38f86f10afe000c00c803f026e002c20483c708160f6414480da80331dcc6aa8019067a000c2f982ff04ce030c38f86f70dc6460c08082a5003600740978ac2803b005c1af89c3156a2afc04882b880331dcc4598225226e460c93a80b1022e0caa008cb3f09b1000e3b98d550022120c0018025077a43d2001c01109ba065c2f982ff003a00443b9871f0032167c20586f307e20f6414a8002832f17cc17f8297092600440cb80310f4a00640b783f1124210ba0cbcd3b24e500762f98493090648d40089183032e00744688d0d0399065e24180110ee6355426e921b21e902ee62e92fb0175063e20a84dc830b1a5434393570569055e30983750cd1001600280da82173cbc13b40cf85321e3c12492f719be4a5461b80eb0d4642dc9ea810a80831c3402081570aba03e2057c7130e22) (ReplayFast.packedGroup 6 0x474c1c240238376008c058808d001e02c402080b588ae38fa058c00f1c850236011830100160bfc00790950dea1f84020808d1e0e4434725408d85fe003c0118041011a06d471f408d801e3782020c00f1b9d008e180800b05fe003c84a86f50fb242cc01180412109008e011830100160bfc00790950dea01e41498027011a3aec51b8743210e1f647c786550f1242cc68e8165058617b42b88fb8811b008c180800b05fe003c84a86f50fb242cc14980b108ae420c0138743089e195403e808d1f0e0d747c540b1852602da056c7d9011b42cc054407d875a02d2011c00b00464214011830100160bfc00790950dea1f648598041852602a47c840238602002c011908700460c0400582ff001e425437a807d011a010483f408d8fbe22ec00585571e1101f600580271dce01047f040238602002c17f800f212a1bd43ec90b306f20a4c1a4834b065e008c03e8ac513923e4c99781d319de01ec12b407d8602008c22f807c80470bfc180800b001e425437a87d921662004058837906920d2c0118323011a2b144e4817f19ce0304576408d8602002c17f800f212a1bd43ec80b1004601040938655052642cc05b8f8d011a117c83640238602002c37a87d910020bfc1bc829306920cbc0118ac51392092c1cf88210f8202b2011c6551dba169c22f80231df902de0548e7281630c0400582ff001e425437a87d921660a4c01380a91ed502b67838a690caa05d40b982e4815305fc673409f88121c82044c17f0111025e812845f03ad00ee1479078804f00ec013809f0152036c04b832f05ea0a4c1a58349009e02b412c905108ca0e82056c047078a0d0420283d08153027c03a8026813f00ec04b82f50629025e013800b010b0d8c00793ad00d30a8c0db807e80c73a1c1d3403b804e0bcc17d82f900fe003c0dc800b0dba06dc151402780c60a7c0428063005648a401380b1004e018c14b80db005602149e28df50bc200ec034920f254a3f9a01dc2ef00760c92034c063005637d404293c50d7e009c187813502821974335864f019a1d640348e8b00660b045824069801e386401b867d2055009e0318085005648a4031832905d20bb414b80db010a00ac18781410b76003c04b8069013e478c2ec8027264e05b40b78a6d263e0c7a04fcadf1586271c3ca8ad880d3003c1fd803100fe0e8c04f84f314f201a4065807b00063a2a04fc00f16b245bc033409785d207cc2f0836909e6032a04ad0e502b102267be885b2095018e03182f705ea1372031c0db010a018c17e80892452003c151828500fe483c2be8a488113018c17e80db001e0a8c14280852452003c4658a490d31018e06d800f05460a14042830f00c606e40078017012a271c4e282db02c2195c20d8a4909020f4c28989ca80c7003c151828500c6003c0dc406380c60c3c1fd81a90fc21ef4007868d1b12022404a89c502921a5c34e83810265025603f8697253d02260078e35008642643f088331de60fec0078dbd25da110c025819e80c7003c70c8eed204e4dfc0318f20810b0be417d84dc810706bc1358ad723462b0a039c3fb238101b62968dbc80cb3aa40208ea280c3003c6e48e2b1bba38b40da8e2680bf4b6c6de404785d6011a025c47501850066362807c801f003c0b3805f001e006420a82a1053a134c36e807f07c20a541398085093d006600c804b0912036c163805f02c20a7403f808900060a54150800f078205b4979800700c2512c017c01700360e8c09b81c510fa00ba00cc29d00be003c1f7815104e601948dd8295053a006424f80852671012e06d804b01120a5402f800f0782104405f8405015a455202fc05f0926017c1e2805f001e036c14e807f01120a5415083c102b605b4978800704be1044036912d07a21b84136839725d24d72036c0070cae2da403093c303622924003933328b609b438184b880c30be41e58a4880bf012c14a829d0542017c036807e80bf003c1f7805f022a09cc14a829d05424bc41b1846700fe036c524805301ad012e00780cb07de01941398295053a0a841b1808500fd003e14e800e808f06b400b400f801e10540078095001e012c0b082a1031e19d403f83fb052a10448e0904b0d1a01bc89f8ef3206641347be8047213232240cd863b05020ea2025c00f08220a541fd844325160a8434680db058644fc65391b2808f44fc2af90be801f0a84037800f0006011c025807f00e627fc32b8061003e26ec6fe817901b60a548aa808280c30a8402380730cae01fc1f08479052a01840618085949212ec08740738542003c023806f00fe01cc1f189bb003e195c2418083804206cc00b8391081a187407591870b920f54581407380fe0a54036c06d0cae2922036c8d100de01fc02592450462120c034c0210bbe005c1d181ff0c3a03ac2e685c8808f003c034825b003e011c00180db01160a5406180fd22aa05e404183070cce04e403640698542003c0238657041200641a180db0cae006414a82090006030c8aa806907b615d44784069818645546fe806928b629b488d8b8e80d3030c8aa838d06c20acc34f83ca808f003c034804680db0c1c14a80850116036c243806d038623d43a3878480db036c0c18073119e2482034c9bb04b6153c1fc8f3700d233ca023c00f237601bc14a8017090601fc2ef802114920e8c30e80eb248a)) (q (ReplayFast.packedGroup 6 0x9c8138f7521ca339c6808ae1058600447ce4029888600dc9c987dd218e1f7c45d87d92166003418182ff00460d2419782930052010c82c805b1f01010e00682ff060617cc011803727261f7486387df117616441a4834b0086042c38790ff0b824ec2021c40107f6003c0e6905506da02442a18162805317cc1fd8094801b008c19e83490696003c0219393001a012c014803b053e0c0470c805f0d3a01846de91c1088e003c71c83fb018611d4063405f894200a201dc02700760c32025c02300520a7c7b3805f094236f43c491c107f6012c06240618fba431c3f0883308a21c4c54189191392088c5a488d917ad017e4018028807712842384029853e0a4c007802300864e4c3ec90b30111003601d800f001a3d9c94d8dd0801b00ec014829f001e008c02193930fc220cc3d5805f00c2115405090f9204e07ac006807b019101867b3829f10063b0202fd29b1006396201dc03b0046003c6e48ddd004e380c09380291c3207ac46d403b80be0cbc011800f00864e4c3ec90b3219e1f844198029004e0c3433a829f052600ec014802300c2009c8078fcd02762b9a030c00f0046010c9c987e103da115c631405f8046003c02193930fb242cc14f82931d4a02a4738403b8b22009c7768ee51caa3bdc8f7803b0cb23b8416181691dde3334778847519e100f6007806c8053008c007829f007a00a4714929b1ba500a614f802300be0c0414f80610526003c011804327261f644008591004e3a947c089691f9e015c1a88127005240fc06d911b05860152030c0231dee4a6c72c403d80ca003c011852d00ca00f4180800f0046010c9c987e1106616240304065807a0a4c180800f0046010c9c987dd218e1f8441987d92166036c00b82c319ce019430180971ece115473a4097809e3dfc3c58e7080cb43e40328f7f036a3e12027cb9920a900f6149800f0046010c9c987e110661f6485980db058600ec6ee8f671bc500ee6738edb169a43e2011c293004600f401d8075009d0236013800f1c1a38ec62d8dfe80b3009c0078e3d1c0a082c6fb404f801e38640058027061a028c0278e4d1c8e164402c404f804e003c2c5804f1c1a14dc0d2404f8b16013c013800f0eae1f6486480591c1238e4157849b1bf501663ab87dd218e009c00787130e4e377c04b8e048077009c011803d001600dc02c9027011a0c0c896816d00f21bd486e87d90fba432486380a51f7e161c01d40a5804e02947f0908d04163ef2052c7890e2634043938fb4811b002c0118059204e023484240a38b3a013c013800f08c6437405586d7014a4144266837307ce14f2046c5910016009c7ed8f03012e41fa02cc05925c21f64864803d0046009c051912d02da40a486e808d1fb9028e01180592052009c2c58fdd1e0a025c840408d9f76316c8384059807a016403ac16d00e901660138023061a00f40518443099a013c3a580590b3a19d42c5832f0e9202340948ce081474b843ed8459007a009c011830d0b3a19d43f087a10fb24334864858b006e013c05c8293065e11947a9821b0d3a1d2c562811d07f64e2406781bf01463eb204bc1ef180902362c5865904363bea02cc03d004e008c186829300b200f42ce867525c21f6c22c87e10f421f64866858b006e02e4011832f08864a1c1fd821b019e405a02cc027061a4b843ed84590fc21e843ec90b30b1600dc2ce80b91ef211947a9821b0b4e339c56283fb271223fc2e1403d8046002c013800f00b2386401e8e0b1c9a16443ab87df117602341818b351c9d00f6007802300b20d241a5832f28a21f7c40c803d1baa025c0a083031c3239242f981f1015e0e141c18e8706a2069c7454097804e003c02c803d1c1a3754011858b1c3231fc6f2403d80460164a2887dd218e0cf41a4834b065e025c04681410606003c05a800f1c3200f4058863b016e117c28840b7958a272412580bb10421f040d0821902ea45ec12e409780460164013800f1b8651443ef88bb1ba2155c6eb8303012d02c6007810b1506392a04bc00f164901660058059210a002c02c8ebb021a002c02c8023204e00dc13787df11763aec2c887dd218e009c368808d06060a0c7e0807d08be29ba03ed08d042241ea02dc591006e43fc085870f0ab215742f385e9247219e43b1844480b30164046805b1d7a0c0c0a0829325c21f843d0802320521f7c40c87d9216600dc005832f004e003c8408f911fba422468c81f10e22335c519835d070a0c643618cdb12c6110202dc08d060601640118293016e113c22b80270e8641b4841835d0caa01f482f405980b24b843f087ab0fb242cc01b80230526009c75e902921023e4402d81cb19ce3eec058907080b30234181814125c21f7486387d92166008c149832f016e016404b40cd82d2333202cd2e10fba431c3ec90b30b1600dc1978027019a420c7c68fd921fe042c3878a3300ae335c2f385e90c7617043ce831900b22aa408287c4819b4b843ee858b006e1b4486387df10321f64859832f150608440f8871325a60e141c191d306a2339c7c5911b1ed1025e2f98037012e40948158f79158a315c485870d19ce474c11140b7a5c23a5c3ee90c70fb242cc2c580271d723afc73f8e7316c21c9c1058ce71d6239e4058c2c308be4272048c58b150607c4389863925a62b840f3807b0121023601183148083) (ReplayFast.packedGroup 6 0x3400782a3050a237416a82c300860064000802708362b54551801d060a015405c8205028a020c001837125490156000801900860034007841b154600741828675251600dc9c987e10f421f6486487dd0b220504013805503c200b402d80590da23e7a00ec00d001e0a8c20d8ac304f24a2c01383090dba0de40108adf1fde030400e40438032010c14b80db058636f401b93930fb242cc006802700bf01fc7be80611f95010e02f83fb003200dc9c987d9219200040068027001e0a8c0218875059e0b0c0328305023206442018fdb20de316c7dc406587f6017c006800f0546006402182c3059e0a1c1428875006e4e4c3ec90c90002009c18486dd00760194a1c80991b1a341a032ccf902aa36d40db812d1f35017e00c803727261f64859800d004e003c71a86771c1e036c161829723660ffc9c3805f1f0d018602b805f862609f202dc03705320f2497b40599cfa08ec73b404f8c76083c1fe404b8bd21c2407c4045915e06ba021c3fb001a009c00782a30e4238d201cc5911d5239dc751870d040d00660068027113a0064004800d001e002c151803727261f843d087d92192000418286dd00ea00e41e280db05860a1446e8043146e3aec14c8db5253e3e6a021c6dd15da51042488db51f3500e60008305001a002c00480190dba2b7c246803727261f7c45d8027092200e41088ad508be01f42ab8fd480330034013889d001a002c0008009006e0c1436e80190812010c22186810072005c30493930fbe22ec2c892f723ce0aec06e855b071619e40bd8eae8087000400480190812002c00683050dba0de41e2868115da124406d800d001e0a8c5768279006e4e4c3ec90c905860a1446e8db5154a510456280c10dd63e5a00cc00b001a0c1436e8adf00322b54340803880330034005848d08ca117c248821100323fda01cc49108ae1232004c00d001e002c15180010cae002406d8285050e237401d8075007100ee00b819300f64a7c09781c9057500e6269800b001a195c01c845f02ce058201cc00d001e05544ea8a49092235042464009801a002c32b80170b820aec03d816702590006006800f037200e46728009001a009c185803900760104000928b0056415a020c00f00563622000c00d001e06e401c8ce5001200dc006800f04de1f843d0803919ca00ec2dd8d89010220cc3de90f900023be201dc00d001e06e401c8ce50012003401c8ce5001e009c0dc803704de1f843de89c908ca3c147ee814317a100e6006800f037200ec0258009001a00ec025803704de1f843de87a10072009c006830b001e053c14b83fb001a003c0dc803b00962724013830b029e010c0228e3500fe01ac2db887510521c8478e8040808b00dc13787e10f7a009c005814b1fb5010e006803b0096003c0dc80270616053c2dd8009008601141fd8e350b6e21d4390812d11ba00f2022c00d0076012c0224043801a00ec025800f0372272423280430089012e0ce807e808b00dc13780450fc1010e006800f0b7600ec0dc80270616053c03f8401033a272422f80ed0b6e027c142804191ba292401ec9e7066900ee01d800d001e009c185814f052e3c0a01dc00d001e16ec77481b9004e0c2c0a7802386c606da008c91b14910036007800d002231e43ef88bb0082008c17f83031c324224013800f1c1a3924057832c804701040078023060238640068de5004e383400885970a6e3012011c0410022008c01d803c80830a7c0088c790fbe22ec006802300820bfc18191c1004e003c2018a711fc619fc8474041853e004402091c1060200442cb800d0046009c0078403167229c47f18c0503de422a020c29f002247040208443004e0c3423880110046100c96d40419b7a0046011800f001a38ac01b829f05261a3482b8f83015a4262006c04b0082003417f800f002238643ab87d9060644b40218443088e047c02c404b8022008c007852d008736f4020c00d05fe003c0088e190eae1f641818023004e380c716820b1be644b40078011004614b400780230022003417f8e190eae0c0c71685910fbe22ec38780271c06195433c8cad02161d8c0a0833d06920d2c1978043016d0046006801100960104221811f053e200c3c4404b853e0a4c008803727261f640068303004601042288455075600dc2c8802704c24b6c7408e751d8a100c2d386550f7e3222020cdbd00230a7c0084029817a000c0ac4011806e0034008816d143a0034181816d075e00a417f8023225a42b409880f880534e4c3ee90c7001a0c0c17f8023001e1aec014937e8023003c01180110082012c013827b001a0bfc01b93930fba431c3ec90b306061644197826105264b6c74d85f3009e082c387865501e628cc30185bd012e1f5c673939b23a62542025c3fb0186291481a404185260044562832f001a0d244e4834b049602ec025882311860bfc011803727261f7486387d9219e42cc181859109f6010482c90c30ed6046a020c141049602ec0258591004e01041738fdf1d5207a48f785ef1f55012e03d82131876095a020c591004e00a47ef8f851d52196482191ef019a339a014d0ff0bd640ea008c029001a0bfc011803727261f7486387df10321f6485983030b220cbc01382930022010c7ef8f8520aa3aa48f7939b0a5e07c482c8ce700823222021c44305cd004623385f30886))) (q (q (ReplayFast.packedGroup 6 0x4631980da801f00047ac400d80023c4a004c0011ead001614e8001000a0bd417f83031aba036c14982c31eae3d646f68f1f1e623d6c789870f00ae05f2002c001065e036c149834b06920cf4161800500123c4c7ab8f591bda4e6413185a719ce42ec0078017008e00ec31c800315860034570400f80020b0c6f68f571e26339c3f490b10fda20cc7ac93991daa0fec0078011088611946408f3e802300041fd82c31eae3c4c67387ed1066101405f83d102ae087c7a6883f1e7d003e00083fb1bda3d642498c9108e2044c7a685eb107e3cfc10f913301320ab478b4009800200141a4834b05260cbc84a800905d63c4c7ac8ded1daa398c0ca80470002036c1618ded1eae339c3f490b11b6a3c5c85988a50fda42e441985a7273232cc1fd91db043a1e342e281030c7618e479f84091e924c2c6e286a308d210e47aa8f4d09fe112a004c001000a036c161833d06920d2c1498003001204cc00b8f131eae3d646f6939904c6169c6738639007642ec561800d92522a8c56f826b0dca10da004c0010006425400280db05860d2c149832f07f63c4c7ab8f591bda32cc76a8e630b4e476c082810300e2339c0ca849309121fb43f4883321621e346da8f3f1e2e10e47d78f4d158a048c03181250845001600080db05860d24149800500120fec7898f571bda00d476a4009800205844e384651a45001600082c306920d2c84a8f131eae37b4096802480030044006800f00fe009c0028019029e00ac000801500d616dc6489147003a0c1c03b8009007a06da00ecc910ba6058400b86811992045c04940158002001400c802b001e007420d4001801a003c0028019029e0074008807f004e000439082851922005c8e485d3241e058493e80870081000600680050022009c00a8307009a05340028011004e003400a8307009a1d2c000800f1c320064015801d1c6a00a434682710fb24324019808c802b003c00280190056007471a801119220e2c0748014803b0064006800f00fe002c151801d09a61e04011401980220034013801906110076008800d004e227494380198d020c2a002c00f0002110c00c800507f64a2c715801d081e110c1fd928b002200040068027001e0a8c714945108c212043ec8e23013a432416182cf23f5007622183fb2516000400780271c06106c14b802b003a38b471381070fd5001600c8443002200040068027001e001415180290e420b3c0168037060e386402a80a701a20dbc34e8a6c806f003c0068005054601fc18281b9004500b6346800f001a09c43ec90c90546009c39082cf05860044000830b00aa02ac7b2400580220034013829700560c24185816d009a50ec0fe80db000a10cc3a3819703a900a600780011c6a4a2c712401988ca00460078019001600047128073001a009c00c802b06160a5c005800f000201fc01491590022030c0b3847516764982008c00d004e006414b802922b2003c03f802d090650b40b88010805b00a400c800b02c500a600c802b00160a5c0078cad037a42643ec90b3003a0004036401d801a003c000807f004e37c4701823d1c4100660068084802b003c7218001803200ac0004009809a02ac1fb80de8003002400c80150082470400480370002006400a83050052134400e4019801a0024013830900320004221868114ad00a600a800f00124b4447d401d8d1a42643ec8801001a003c15180271fa2404c0af904706a64f5c7d4831111ba4b5a004c0150002003400584d309f21b74004801d08122b7a00ec015001a0004269800b09f200dc37a87db08b201e48428cd520c5006600a8001006e00340138019005200b414b802b061206f40b6943b21320dfc3ec87e1000a42cc419801d209a34341fd8918805b00640148015001e362401f402980ea000200cc019002a36f4826401d801a009c00792d125163fc47e89037047a3e0a00cc00109a60034005801509f21b7400c83c515d90066006800b0dba005427c8027001e0a8c0008adf0576336c03d806b0e4248d44ea82cf08ea055200ac01d002a110c01b93930fc220cc3ec90c9000200b441f8451003201343a5883701b6026405582c31b1a3eca00cc00f0052006400a801d005a028401b939300020c14006814f002e180c3ec90c901b60b0c16780271cfe13ec1558e78805b005400c8001005a0134471829a805b036c00780290032000400a800d029e0c1401b93930fb2432401382c3059e00b402c8db508ae3e92014c01d238200a2019c443008a000c05e402981b6000400a8443002e1824013800d06121a0400c827b006e4e4c3ec90b321920b0c014829700bd00a6161800d001e237402d800d1d521244519401d87f600542218001002e18240b38028802b010c00c8015052e036c1618027001a00dc9c987d921664a2c02f401580864a2c00c803727261f6486790c900020034013800f0546005c06d82c311ba0a1416b88a3003a0f4c00a83050072013402a88e30132029c8568d8d06de03e47ce8fa71f2a3e84382804b0c72013c2138121006500e6021928b003200dc9c987d921921f742c88027005a01643688fa2802b0064006800f01b60b0c46e80432516000401b80270612167c01c816d0d02118400a90ad0e0a03e201cc0432516006401b93930fb2432401c805b9b6a3e8a01cd28b007101561fb921a803b) (ReplayFast.packedGroup 4 0x400385d1052e00ac2ec800b002a000c0108a49003a014424984dd0782008c0b0944b02da034c017402389ba0f0417c818a802b005403f40078042001c03440158042000401185bb036e0bac1fd8017155e00349c5840f00ba0052011c021036e001c15140219c5e000603f8021000e20140db8a490546002c0188001005245645ac803305d245ba010c07f004205c43bb80070cae002c01582970bae04041b48449241e000401186d503ba00dc2418ca311e24982010c07f002e0d8c005802b052e0084907838f2422026c3b4927d019602f4264803502820b044e291cf229a006a01ad14d02f1008614b81f307660ba408780ca800f46ec03f8a4900420a8414a801d030e023c00392f3006a014419f80e280430a540378017007a2b0c13589c7049646ec01088e510421f048cc8ad9248a0794551403d8542002400b85c1058e0aec0968ad1007a000c58c843b14920b1c01e8003002e170401481ff0906051c007403d802e170415d8ad1025a062407f82c1235245e405c837903d6434400d403b861606e489e8039830e347c6ca84870e9a03ba01bc05301b500d61cb80da8067019c06d402d8f0a036a014d32101b5009e0a980da800f001c06d40258732036a011cd5301b5007699980da80030004954401980023c7a00ac0011e91)) (q (ReplayFast.packedGroup 2 0x1241878389007500161b1800102fe0a54002808b002e0d2401381930362002c00d8181066e01fc004800f0df616fc2e08147019613240038431002212d469a400b802e002c03f891f001a1704004400d95a2473c58c400b95862b6c8e78ae0800f00340cc8018800b0d2401c400180020a7c002400180fe) (q (ReplayFast.packedGroup 1 0x22c059816704b63cdc0138f3d00060c3c18381c30cce00943a3802c8007007c001838d236a00b2002c001039e00041a493ad000a0a5400083490d3a) (ReplayFast.packedGroup 0 0x306aa0002001c00106924eb40008349000a096c0098027052a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30798 : (runProg 6 (evenMask 217) (s30798,get4 s30798 0) p30798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h90 h96 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R (R (R Z7678 u44 44) u108 108) u110 110),(R u1 Z3 1)⟩,⟨Z711,Z5023,Z711,Z711⟩,⟨Z1828,(R Z5887 u82 82),Z1828,Z1828⟩,⟨(R Z2750 u118 118),Z6807,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z165 u20 20),Z3745,(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z5185,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2057 104),(R (R Z6150 u44 44) u108 108),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6967 u110 110),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z353,Z4010,Z353,Z353⟩,⟨(R u90 Z1327 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2304,Z6428,Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R (R (R Z7163 u44 44) u108 108) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4795 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1516,(R Z5728 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R Z6624 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,Z7359,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,Z7711,(R u65 Z26 65)⟩,⟨(R u15 Z741 15),Z5052,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1874,Z5995,Z1874,Z1874⟩,⟨(R u63 Z2826 63),Z6839,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3773,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2075 104),(R Z6195 u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3018,(R (R Z6996 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z406,(R (R Z4266 u22 22) u86 86),Z406,Z406⟩,⟨Z1367,(R Z5461 u96 96),Z1367,Z1367⟩,⟨Z2358,Z6492,Z2358,Z2358⟩,⟨(R Z3225 u118 118),(R Z7227 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z586,Z4877,Z586,Z586⟩,⟨(R Z1628 u24 24),Z5757,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R (R (R Z6682 u44 44) u108 108) u118 118),Z2594,Z2594⟩,⟨Z3357,Z7445,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7746 u118 118),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),Z5092,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,Z6050,Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6875 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z265,Z3828,Z265,Z265⟩,⟨Z1075,(R (R Z5362 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u106 Z2110 106),(R Z6222 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3080,(R Z7031 u110 110),Z3080,Z3080⟩⟩,⟨⟨Z459,(R (R Z4302 u22 22) u86 86),Z459,Z459⟩,⟨(R u90 Z1424 90),(R Z5607 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6554 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7253 u82 82) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4939 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1736 u42 42),Z5804,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2664,(R Z6714 u82 82),Z2664,Z2664⟩,⟨Z3434,Z7487,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R (R Z7788 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5151,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1954 104),(R Z6096 u118 118),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2940 113),(R Z6911 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3868,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5381 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2203,Z6328,Z2203,Z2203⟩,⟨(R Z3123 u108 108),Z7072,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u106 Z498 106),Z4738,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1478,Z5701,Z1478,Z1478⟩,⟨(R u49 Z2522 49),(R Z6587 u110 110),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3268 63),(R (R Z7289 u82 82) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,Z4981,Z671,Z671⟩,⟨Z1789,Z5827,Z1789,Z1789⟩,⟨(R u84 Z2693 84),(R (R Z6743 u44 44) u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3495,(R Z7627 u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R Z7685 u118 118),(R u1 Z7 1)⟩,⟨(R Z720 u110 110),Z5028,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u104 Z1845 104),Z5954,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2767,(R Z6814 u110 110),Z2767,Z2767⟩⟩,⟨⟨(R u84 Z177 84),Z3756,(R (R (R Z7848 u44 44) u108 108) u118 118),(R u84 Z177 84)⟩,⟨(R u84 Z950 84),(R (R Z5314 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2061 104),(R Z6156 u110 110),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z2997 106),Z6974,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4057 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5409 u22 22) u86 86),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2319,(R Z6434 u110 110),Z2319,Z2319⟩,⟨Z3186,(R Z7167 u110 110),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z551 79),(R Z4827 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1533 90),(R Z5738 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2544 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z7368 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R (R Z7725 u44 44) u108 108) u118 118),(R u65 Z30 65)⟩,⟨(R u79 Z745 79),(R (R Z5075 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,(R (R Z6011 u44 44) u108 108),Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z6845,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3797,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1044 u22 22),(R (R Z5346 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2080 104),(R Z6203 u82 82),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u63 Z3031 63),Z7000,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4275 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z5483,Z1390,Z1390⟩,⟨Z2368,Z6532,Z2368,Z2368⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z7234 u82 82) u110 110),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R Z590 u44 44),Z4890,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,Z5764,Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R (R Z6687 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z7451 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R (R (R Z7759 u44 44) u108 108) u110 110),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z5125,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6879 u110 110) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z271 u22 22),Z3832,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1150 u24 24),(R (R (R Z5367 u22 22) u86 86) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2121,(R Z6232 u82 82),Z2121,Z2121⟩,⟨Z3093,Z7035,Z3093,Z3093⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4470 u96 96),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5624,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R Z2477 u44 44),Z6559,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4943 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1753 106),Z5808,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2673 u20 20),Z6721,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3445,(R Z7586 u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R Z7794 u118 118),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5157,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1262 90),(R (R Z5386 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2215,(R Z6335 u110 110),Z2215,Z2215⟩,⟨(R u63 Z3127 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4752 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1482,(R Z5713 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R Z6594 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R (R Z7302 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z687,Z4988,Z687,Z687⟩,⟨Z1799,Z5831,Z1799,Z1799⟩,⟨(R u49 Z2705 49),(R Z6754 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3501,Z7643,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7694,(R u1 Z18 1)⟩,⟨(R u15 Z727 15),Z5033,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1851 104),Z5960,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2777 u22 22),(R (R Z6824 u44 44) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u84 Z184 84),Z3761,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z969,(R (R Z5318 u22 22) u86 86),Z969,Z969⟩,⟨(R u104 Z2065 104),(R Z6174 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u90 Z3004 90),Z6979,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4125 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,(R (R Z5413 u22 22) u86 86),Z1341,Z1341⟩,⟨(R Z2344 u110 110),Z6454,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,(R Z7178 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z562,(R Z4855 u96 96),Z562,Z562⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5748 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6666 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R (R (R Z7390 u44 44) u108 108) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7732 u118 118),Z35⟩,⟨(R u79 Z749 79),(R (R Z5079 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1901,Z6018,Z1901,Z1901⟩,⟨(R u127 Z2850 127),(R Z6852 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,(R (R Z5351 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2095,(R Z6212 u82 82),Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4282 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5503,Z1400,Z1400⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z605,(R (R Z4905 u22 22) u86 86),Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5782,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6694 u110 110) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,(R (R Z7463 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R Z7763 u110 110),(R u65 Z70 65)⟩,⟨(R u15 Z767 15),Z5137,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1941,(R (R Z6082 u44 44) u108 108),Z1941,Z1941⟩,⟨(R u49 Z2914 49),(R Z6884 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z282,Z3849,Z282,Z282⟩,⟨(R u88 Z1158 88),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2172 106),(R (R Z6276 u44 44) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3106,(R Z7043 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z486,(R Z4551 u96 96),Z486,Z486⟩,⟨Z1447,Z5648,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6566,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4948 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1761,Z5813,Z1761,Z1761⟩,⟨(R u84 Z2683 84),(R Z6727 u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3463,(R Z7595 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3719,(R (R (R Z7810 u44 44) u108 108) u118 118),Z146⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5164,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2001 u40 40),Z6130,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),Z6922,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R (R Z5391 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2236 u108 108),Z6346,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),Z7129,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R Z4786 u22 22) u86 86),Z512,Z512⟩,⟨Z1495,(R Z5719 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7340,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,(R Z5002 u96 96),Z691,Z691⟩,⟨Z1812,Z5857,Z1812,Z1812⟩,⟨(R u49 Z2717 49),Z6769,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,(R Z7650 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,Z7702,(R u65 Z22 65)⟩,⟨(R u15 Z735 15),Z5047,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1863 104),Z5978,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2808 63),(R (R Z6834 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R u84 Z1004 84),(R (R Z5324 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2070 104),(R Z6184 u82 82),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u106 Z3008 106),(R Z6988 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4146 u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1355,(R (R Z5417 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2351,(R (R Z6474 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3201,(R Z7199 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z576,Z4871,Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5752 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R (R (R Z6676 u44 44) u108 108) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3341,(R (R Z7429 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7740,(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R (R Z5084 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1918,Z6030,Z1918,Z1918⟩,⟨Z2860,(R Z6859 u110 110),Z2860,Z2860⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R Z1070 u86 86),(R (R Z5355 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2104 u42 42),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),(R (R (R Z7027 u44 44) u108 108) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4297 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5599 u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7247 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4917,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5791,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6706,Z2645,Z2645⟩,⟨Z3399,(R (R Z7480 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z7767,(R u1 Z92 1)⟩,⟨(R u79 Z788 79),(R Z5144 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1947 u40 40),(R Z6087 u110 110),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2927 49),Z6898,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨Z1181,(R (R Z5376 u22 22) u86 86),Z1181,Z1181⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6312,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3119,(R (R Z7051 u82 82) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u106 Z492 106),Z4638,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1467,(R Z5659 u96 96),Z1467,Z1467⟩,⟨(R u49 Z2514 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4958,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,Z5823,Z1783,Z1783⟩,⟨(R u84 Z2689 84),(R Z6731 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3488,(R (R (R Z7623 u44 44) u108 108) u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z156,Z3733,(R Z7815 u118 118),Z156⟩,⟨Z917,Z5179,Z917,Z917⟩,⟨(R u104 Z2007 104),Z6138,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2987 u26 26),(R (R Z6941 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3986 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1320 90),(R (R Z5395 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,Z6412,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z7135 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4790 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1500,(R Z5723 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z6618,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R (R Z7348 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z695,(R Z5009 u96 96),Z695,Z695⟩,⟨Z1817,Z5869,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z7664,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,(R (R Z7679 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z714,Z5024,Z714,Z714⟩,⟨Z1834,Z5915,Z1834,Z1834⟩,⟨Z2756,Z6808,Z2756,Z2756⟩⟩,⟨⟨(R u84 Z173 84),Z3746,(R (R (R Z7845 u44 44) u108 108) u110 110),(R u84 Z173 84)⟩,⟨(R Z941 u20 20),Z5186,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2058 104),(R (R Z6151 u44 44) u108 108),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2992,Z6968,Z2992,Z2992⟩⟩,⟨⟨Z354,Z4018,Z354,Z354⟩,⟨(R u90 Z1330 90),(R (R Z5406 u22 22) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2314,(R (R Z6430 u44 44) u108 108),Z2314,Z2314⟩,⟨Z3175,(R (R Z7164 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4796 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5729 u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2541,Z6626,Z2541,Z2541⟩,⟨Z3320,(R Z7360 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z7718 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z742 79),Z5054,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,Z5998,Z1892,Z1892⟩,⟨(R u127 Z2834 127),Z6840,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5342 u22 22) u86 86),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2077 104),(R Z6196 u82 82),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u63 Z3024 63),(R Z6997 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4267 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5465,Z1369,Z1369⟩,⟨Z2362,Z6496,Z2362,Z2362⟩,⟨(R Z3226 u110 110),(R Z7228 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z587 u44 44),Z4878,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1629,Z5758,Z1629,Z1629⟩,⟨(R u49 Z2596 49),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R (R Z7448 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,Z7747,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),Z5101,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6876 u44 44) u108 108) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3829,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1129,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1129,Z1129⟩,⟨(R u106 Z2112 106),(R (R Z6226 u82 82) u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3082,(R (R Z7032 u110 110) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z460,(R (R Z4304 u22 22) u86 86),Z460,Z460⟩,⟨(R u84 Z1428 84),Z5615,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,(R Z6555 u110 110),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7254 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4940 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u42 42),Z5805,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2670 u20 20),Z6718,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3436,Z7567,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R (R (R Z7789 u44 44) u108 108) u118 118),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5152,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,⟨(R u113 Z2943 113),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1235,(R (R Z5382 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2204,(R (R Z6330 u44 44) u108 108),Z2204,Z2204⟩,⟨Z3124,(R (R Z7077 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z499 90),(R Z4740 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1479,Z5704,Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R Z6588 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,Z4982,Z676,Z676⟩,⟨Z1791,Z5828,Z1791,Z1791⟩,⟨Z2694,(R Z6744 u110 110),Z2694,Z2694⟩,⟨Z3496,(R Z7630 u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7688,(R u1 Z9 1)⟩,⟨(R Z721 u110 110),Z5030,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1847,Z5955,Z1847,Z1847⟩,⟨Z2774,Z6815,Z2774,Z2774⟩⟩,⟨⟨(R u84 Z181 84),Z3758,(R (R Z7849 u110 110) u118 118),(R u84 Z181 84)⟩,⟨(R u84 Z951 84),(R (R Z5315 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2062 104),Z6158,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6976,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4058 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5410 u22 22) u86 86),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2321,Z6438,Z2321,Z2321⟩,⟨Z3192,(R Z7170 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z555 79),Z4829,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1545 90),(R Z5739 u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2545 49),(R Z6659 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R (R Z7372 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R Z7726 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u79 Z746 79),(R (R Z5076 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,(R (R Z6012 u44 44) u108 108),Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6846 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1045 u22 22),(R (R Z5348 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2081 104),(R Z6204 u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3037 63),(R (R Z7004 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4276 u22 22) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,Z5487,Z1392,Z1392⟩,⟨(R Z2369 u42 42),Z6534,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3232 63),(R Z7235 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4891,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5774,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,Z7452,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R (R Z7760 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u15 Z764 15),Z5128,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,Z6070,Z1932,Z1932⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6880 u110 110),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z272 u22 22),Z3842,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1153 u24 24),(R (R (R Z5368 u22 22) u86 86) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z6256,Z2135,Z2135⟩,⟨(R Z3094 u44 44),(R Z7037 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4510,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5628,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2478 u40 40),(R Z6562 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),(R Z7262 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z643,(R (R Z4944 u22 22) u86 86),Z643,Z643⟩,⟨(R u106 Z1755 106),Z5809,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2678,Z6722,Z2678,Z2678⟩,⟨Z3452,(R (R Z7592 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,Z7795,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5159,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z6112,Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z6916 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),(R (R Z5387 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,(R Z6336 u110 110),Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z7115,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4757 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1490,(R Z5715 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6598,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R (R Z7327 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R Z4991 u96 96),Z688,Z688⟩,⟨Z1800,Z5832,Z1800,Z1800⟩,⟨(R u49 Z2706 49),(R Z6755 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3503,Z7644,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7695 u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z728 15),Z5034,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1856 104),(R Z5962 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2778 u22 22),(R Z6827 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u84 Z186 84),Z3762,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5319 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2067 104),(R Z6175 u82 82),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u106 Z3005 106),(R Z6980 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4126 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1343,(R (R Z5414 u22 22) u86 86),Z1343,Z1343⟩,⟨(R Z2345 u110 110),Z6456,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z565,(R Z4857 u96 96),Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6668 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R (R Z7391 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R Z7736 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R (R Z5080 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1905,Z6019,Z1905,Z1905⟩,⟨(R u127 Z2852 127),(R Z6854 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3813,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1064,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1064,Z1064⟩,⟨Z2096,(R (R (R Z6213 u44 44) u82 82) u108 108),Z2096,Z2096⟩,⟨(R u127 Z3051 127),(R Z7012 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4284 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,(R Z5587 u96 96),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6539,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7244 u82 82) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z612,Z4908,Z612,Z612⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5784,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3394,(R Z7464 u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3670,(R (R Z7764 u110 110) u118 118),(R Z87 u82 82)⟩,⟨(R u15 Z768 15),(R Z5138 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1942,(R (R Z6083 u44 44) u108 108),Z1942,Z1942⟩,⟨(R u49 Z2920 49),Z6885,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,⟨(R u88 Z1159 88),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2182 106),(R Z6280 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3108,(R Z7044 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z488 90),Z4574,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1452,Z5650,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6568,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z7281 u82 82) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4949 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z5814,Z1765,Z1765⟩,⟨Z2684,Z6728,Z2684,Z2684⟩,⟨Z3464,(R (R Z7600 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z150,Z3721,(R (R Z7811 u44 44) u108 108),Z150⟩,⟨(R (R Z887 u20 20) u22 22),Z5166,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2002 u40 40),Z6132,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,(R (R Z6927 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1315 90),(R (R Z5392 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2237 u108 108),Z6348,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4787 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1496,(R Z5720 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2532 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R Z7341 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z692,(R Z5003 u96 96),Z692,Z692⟩,⟨Z1813,Z5863,Z1813,Z1813⟩,⟨(R u49 Z2718 49),Z6783,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3519,(R (R Z7655 u44 44) u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7703 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z737 15),Z5049,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1868 u108 108),Z5990,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2811 63),(R Z6835 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1006 84),(R (R Z5325 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2071 104),(R Z6186 u82 82),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u90 Z3009 90),(R Z6990 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4186,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1356,(R Z5455 u96 96),Z1356,Z1356⟩,⟨Z2352,(R (R Z6476 u44 44) u108 108),Z2352,Z2352⟩,⟨Z3210,(R Z7216 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z577,Z4872,Z577,Z577⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5753,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,Z7431,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R (R Z7743 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R (R Z5085 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1919,(R Z6034 u82 82),Z1919,Z1919⟩,⟨Z2870,(R Z6861 u118 118),Z2870,Z2870⟩⟩,⟨⟨Z256,Z3823,Z256,Z256⟩,⟨(R Z1071 u86 86),(R (R Z5359 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2105 u42 42),(R (R Z6218 u82 82) u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4298 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1419 u20 20),(R Z5600 u96 96),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6550 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7248 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4919,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1712,Z5792,Z1712,Z1712⟩,⟨Z2647,(R Z6710 u118 118),Z2647,Z2647⟩,⟨Z3417,(R (R (R Z7481 u44 44) u108 108) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3683,(R Z7768 u118 118),(R u1 Z101 1)⟩,⟨(R u79 Z791 79),(R Z5146 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1948 u40 40),Z6090,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2929 49),(R Z6905 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3863,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5378 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6314,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3120 u108 108),Z7058,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4722,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1469,(R Z5661 u96 96),Z1469,Z1469⟩,⟨(R u49 Z2515 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4960,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1786,Z5824,Z1786,Z1786⟩,⟨Z2690,Z6737,Z2690,Z2690⟩,⟨Z3489,(R (R Z7624 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z7816,Z159⟩,⟨Z934,Z5180,Z934,Z934⟩,⟨(R u104 Z2009 104),Z6139,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6960,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3988 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1321 90),(R (R Z5396 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4791 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1503,(R Z5724 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6619,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u96 96),(R Z7351 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z702,(R Z5011 u96 96),Z702,Z702⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6789 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R Z7665 u118 118),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R (R (R Z7680 u44 44) u108 108) u118 118),(R u1 Z5 1)⟩,⟨Z718,Z5025,Z718,Z718⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5934 u44 44) u108 108),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2761,Z6810,Z2761,Z2761⟩⟩,⟨⟨(R u84 Z175 84),Z3747,(R (R (R Z7846 u44 44) u108 108) u118 118),(R u84 Z175 84)⟩,⟨(R u84 Z948 84),Z5189,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2059 104),(R (R Z6152 u44 44) u108 108),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u106 Z2994 106),Z6972,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z364,Z4038,Z364,Z364⟩,⟨(R u90 Z1333 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2316,(R (R Z6431 u44 44) u108 108),Z2316,Z2316⟩,⟨Z3177,(R (R (R Z7165 u44 44) u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4797 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5730 u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,Z7361,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R (R (R Z7723 u44 44) u108 108) u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z743 79),Z5056,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,Z6007,Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R (R Z6843 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R (R Z5343 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u104 Z2078 104),(R Z6198 u82 82),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u63 Z3025 63),Z6998,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨Z2363,Z6512,Z2363,Z2363⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7229 u82 82),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R Z588 u44 44),Z4879,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1630 u24 24),Z5762,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z7449 u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R (R Z7754 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u15 Z761 15),(R Z5116 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1929,Z6062,Z1929,Z1929⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6877 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨Z1141,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1141,Z1141⟩,⟨(R u106 Z2113 106),(R (R Z6228 u82 82) u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3086,(R Z7033 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4306 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u84 Z1429 84),Z5620,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6556 u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1749 106),Z5806,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2671 u20 20),Z6719,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3437,(R (R Z7573 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,(R (R Z7790 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5153,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1963 104),(R Z6102 u82 82),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2946 113),(R (R Z6913 u82 82) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3875,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1259 u26 26),(R (R Z5384 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2212 u44 44),(R (R Z6332 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),Z7097,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4747,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1480,Z5707,Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z6590,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z7291 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z677,Z4983,Z677,Z677⟩,⟨Z1796,Z5829,Z1796,Z1796⟩,⟨Z2700,(R Z6746 u118 118),Z2700,Z2700⟩,⟨Z3498,Z7633,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R (R Z7692 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R Z722 u110 110),Z5031,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R Z2775 u22 22),(R Z6816 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z182,Z3759,(R Z7850 u110 110),Z182⟩,⟨(R u84 Z952 84),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2063 104),(R Z6163 u118 118),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3002,(R (R Z6977 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4060 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5411 u22 22) u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2342 u110 110),(R Z6442 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,Z7171,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),Z4836,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5740 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),(R Z6660 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R (R Z7388 u44 44) u108 108) u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7728 u110 110) u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,(R Z6014 u110 110),Z1899,Z1899⟩,⟨(R u127 Z2847 127),Z6847,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),(R (R Z5349 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2082 104),(R Z6210 u82 82),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u127 Z3045 127),Z7006,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4278 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,Z5494,Z1393,Z1393⟩,⟨(R Z2370 u42 42),Z6535,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3234 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z593,Z4893,Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5775,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6690 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,(R (R Z7456 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R (R (R Z7761 u44 44) u108 108) u118 118),(R u65 Z66 65)⟩,⟨(R u15 Z765 15),Z5134,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,Z6072,Z1933,Z1933⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6881 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z273 u22 22),Z3847,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1154 u24 24),(R (R (R Z5369 u22 22) u86 86) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2170 106),(R (R Z6274 u44 44) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3096 u44 44),(R Z7038 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4542 u96 96),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1436 90),Z5630,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6563 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4946 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z1756 106),Z5810,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2681,Z6723,Z2681,Z2681⟩,⟨Z3456,(R Z7593 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3706,(R (R (R Z7808 u44 44) u108 108) u110 110),Z139⟩,⟨(R u113 (R u65 Z857 65) 113),Z5160,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,Z6120,Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z6920,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),(R (R Z5388 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2230,Z6338,Z2230,Z2230⟩,⟨(R u63 Z3138 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4764,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1491,(R Z5716 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6607,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),Z7333,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,Z5000,Z689,Z689⟩,⟨Z1808,Z5853,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R (R Z7647 u44 44) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7696,(R u65 Z20 65)⟩,⟨(R u15 Z730 15),Z5043,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1857 104),Z5970,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2779 u22 22),Z6829,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u84 Z187 84),Z3763,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5321 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2068 104),(R Z6176 u82 82),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u90 Z3006 90),Z6982,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z390,(R (R Z4127 u22 22) u86 86),Z390,Z390⟩,⟨Z1349,(R (R Z5415 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2347,Z6472,Z2347,Z2347⟩,⟨Z3198,(R Z7192 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z567,Z4859,Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5750 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R (R Z6674 u44 44) u108 108) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3331,Z7424,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7737 u110 110),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R (R Z5082 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1906,(R Z6022 u118 118),Z1906,Z1906⟩,⟨Z2855,Z6855,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3814,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1065,(R (R Z5353 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2099,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2099,Z2099⟩,⟨(R u127 Z3056 127),Z7013,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4290 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5596,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6540,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7245 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4909,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5785,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6700 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7465,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R Z7765 u110 110),Z88⟩,⟨(R u79 Z785 79),(R Z5139 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1943,(R (R Z6084 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u49 Z2921 49),Z6891,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z291,Z3858,Z291,Z291⟩,⟨(R u88 Z1161 88),(R (R Z5373 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6298,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3115,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z489 106),Z4601,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1456,(R Z5653 u96 96),Z1456,Z1456⟩,⟨(R u49 Z2511 49),Z6570,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4950 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,Z5815,Z1770,Z1770⟩,⟨Z2687,(R Z6729 u118 118),Z2687,Z2687⟩,⟨Z3465,Z7609,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3722,(R Z7812 u110 110),Z152⟩,⟨(R (R Z888 u20 20) u26 26),Z5167,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2004 104),Z6134,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,(R Z6928 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1317 90),(R (R Z5393 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2238 u108 108),Z6404,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7133 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,(R Z5721 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R Z6614 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),Z7343,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,(R Z5004 u96 96),Z693,Z693⟩,⟨Z1814,Z5864,Z1814,Z1814⟩,⟨(R u49 Z2719 49),Z6784,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7658 u118 118),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R (R Z7707 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z738 15),Z5050,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6836,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5326 u22 22) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2073 104),(R Z6192 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6992,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4254 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1364,(R Z5458 u96 96),Z1364,Z1364⟩,⟨Z2356,Z6482,Z2356,Z2356⟩,⟨Z3216,(R Z7217 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z579,Z4874,Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5755,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z7434,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7744 u110 110),(R u1 Z41 1)⟩,⟨(R u79 Z755 79),(R (R Z5086 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1920,(R Z6035 u82 82),Z1920,Z1920⟩,⟨(R Z2880 u40 40),Z6862,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z260,Z3826,Z260,Z260⟩,⟨(R Z1072 u86 86),(R (R Z5360 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2107 u42 42),(R (R Z6219 u82 82) u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4299 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5604 u96 96),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6551 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7249 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4920,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1733 u42 42),Z5802,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2652,(R Z6712 u118 118),Z2652,Z2652⟩,⟨Z3418,(R Z7483 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R (R Z7771 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u79 Z793 79),(R Z5147 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1950 u40 40),(R Z6094 u118 118),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6907 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3864,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5379 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6316,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3121 u108 108),(R (R Z7063 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z496,Z4733,Z496,Z496⟩,⟨Z1470,Z5671,Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z7287 u82 82) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4962,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1787,Z5825,Z1787,Z1787⟩,⟨(R u84 Z2691 84),Z6738,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3491,(R (R (R Z7625 u44 44) u108 108) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3739,(R (R (R Z7833 u44 44) u108 108) u110 110),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),Z5182,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2010 104),Z6140,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6961,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z3998,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),(R (R Z5403 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2300,Z6418,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4793 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,(R Z5726 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R Z6622 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R (R Z7357 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z705,Z5017,Z705,Z705⟩,⟨Z1821,Z5872,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6790,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R (R Z7673 u44 44) u108 108),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R (R Z7681 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R Z719 u110 110),Z5027,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5935 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2764,(R (R Z6813 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z176,Z3749,(R (R Z7847 u44 44) u108 108),Z176⟩,⟨(R u84 Z949 84),Z5192,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2060 104),(R Z6155 u110 110),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u90 Z2995 90),Z6973,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z375 u40 40),Z4042,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5408 u22 22) u86 86),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2318,(R (R Z6432 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3182,(R (R Z7166 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4798 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1532 90),(R Z5731 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2543 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3322,(R (R Z7365 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R (R Z7724 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z744 79),(R (R Z5073 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,(R (R Z6010 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u127 Z2840 127),(R Z6844 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1038,(R (R Z5344 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 Z2079 104),(R Z6202 u82 82),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u63 Z3030 63),(R Z6999 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4274 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z5482,Z1389,Z1389⟩,⟨Z2364,(R (R Z6514 u44 44) u108 108),Z2364,Z2364⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R Z589 u44 44),Z4889,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1631 u24 24),Z5763,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),(R (R Z6686 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,Z7450,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R Z7757 u118 118),(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z5122,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1930,Z6063,Z1930,Z1930⟩,⟨(R u88 Z2892 88),(R Z6878 u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z270 u22 22),Z3831,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1142,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1142,Z1142⟩,⟨(R u106 Z2115 106),(R Z6230 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3092 u44 44),(R Z7034 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4310 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1430,Z5623,Z1430,Z1430⟩,⟨(R (R Z2476 u40 40) u44 44),Z6558,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z7256 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4942 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z1752 106),Z5807,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2672 u20 20),Z6720,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3441,Z7585,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R Z7791 u110 110),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5156,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6103 u82 82),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u113 Z2947 113),(R Z6914 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3878,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1260 u26 26),(R (R Z5385 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2214 u44 44),(R Z6334 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),Z7104,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4749,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1481,(R Z5708 u96 96),Z1481,Z1481⟩,⟨(R u113 Z2526 113),Z6591,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z681,Z4987,Z681,Z681⟩,⟨Z1798,Z5830,Z1798,Z1798⟩,⟨(R u49 Z2701 49),(R Z6752 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R (R Z7638 u44 44) u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R Z7693 u110 110),(R u1 Z15 1)⟩,⟨(R Z723 u110 110),Z5032,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u104 Z1850 104),Z5959,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2776 u22 22),Z6819,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u84 Z183 84),Z3760,(R Z7852 u118 118),(R u84 Z183 84)⟩,⟨Z962,(R (R Z5317 u22 22) u86 86),Z962,Z962⟩,⟨(R u104 Z2064 104),(R Z6164 u118 118),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z3003 106),(R Z6978 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4110,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5412 u22 22) u86 86),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2343 u110 110),(R Z6444 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,(R Z7177 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),(R Z4850 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,(R Z5747 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z6663,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R Z7389 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7730 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),(R (R Z5078 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,(R Z6015 u110 110),Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R (R Z6851 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1048 u22 22),(R (R Z5350 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R Z6211 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3049 127),Z7008,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4280 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨(R Z2371 u42 42),Z6536,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3235 63),(R Z7238 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z602,Z4894,Z602,Z602⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5779,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6691 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,Z7458,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R (R Z7762 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u15 Z766 15),Z5136,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,Z6078,Z1934,Z1934⟩,⟨Z2912,Z6882,Z2912,Z2912⟩⟩,⟨⟨Z277,Z3848,Z277,Z277⟩,⟨(R u88 Z1156 88),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2171 106),(R (R Z6275 u44 44) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3099,(R Z7041 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4550 u96 96),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u84 Z1440 84),Z5643,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6564 u118 118),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3258 127),(R Z7269 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4947 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z1758 106),Z5812,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u84 Z2682 84),(R (R Z6726 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3460,Z7594,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R (R Z7809 u44 44) u108 108),Z141⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5161,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1999 u40 40),Z6128,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2956 113),Z6921,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1268 90),(R (R Z5389 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2235,(R Z6342 u118 118),Z2235,Z2235⟩,⟨(R u63 Z3140 63),Z7128,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R Z4784 u22 22) u86 86),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1494,(R Z5717 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,Z5001,Z690,Z690⟩,⟨Z1809,Z5856,Z1809,Z1809⟩,⟨(R u49 Z2713 49),(R Z6761 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3506,Z7649,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R (R Z7700 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z5044,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1860,Z5971,Z1860,Z1860⟩,⟨Z2806,Z6830,Z2806,Z2806⟩⟩,⟨⟨Z189,Z3764,Z189,Z189⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5323 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2069 104),(R Z6182 u82 82),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z6987 u44 44) u108 108),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4142,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1350,(R (R Z5416 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2350,(R (R Z6473 u44 44) u108 108),Z2350,Z2350⟩,⟨Z3200,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z573,Z4870,Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5751 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R (R (R Z6675 u44 44) u108 108) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3335,Z7425,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z7739 u118 118),(R u1 Z38 1)⟩,⟨(R u79 Z752 79),(R (R Z5083 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z6026,Z1911,Z1911⟩,⟨Z2859,(R (R Z6858 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨Z1069,(R (R Z5354 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2102,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2102,Z2102⟩,⟨(R u127 Z3057 127),(R Z7014 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4294 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z5598 u96 96),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6546,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7246 u82 82) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4910 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5790,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6702 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R (R (R Z7479 u44 44) u108 108) u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7766 u118 118),(R u1 Z91 1)⟩,⟨(R u79 Z786 79),(R Z5142 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,(R Z6086 u110 110),Z1944,Z1944⟩,⟨(R u49 Z2926 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3860,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1162 88),(R (R Z5374 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6310,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R Z3118 u108 108),(R Z7050 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4634,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1465,(R Z5657 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2512 49),Z6578,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4951 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1773,Z5816,Z1773,Z1773⟩,⟨(R u84 Z2688 84),Z6730,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3467,(R (R Z7618 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z154,Z3724,(R (R Z7813 u110 110) u118 118),Z154⟩,⟨(R (R Z889 u22 22) u26 26),Z5178,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2006 104),Z6136,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2986 u42 42),Z6936,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3974,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1318 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2240 u108 108),Z6410,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),Z7134,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4789 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,(R Z5722 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z6615 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z7344,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z694,(R Z5008 u96 96),Z694,Z694⟩,⟨Z1815,Z5865,Z1815,Z1815⟩,⟨(R u113 Z2738 113),Z6785,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R (R Z7662 u44 44) u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7708 u110 110),(R u65 Z25 65)⟩,⟨(R u15 Z739 15),Z5051,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1873,Z5994,Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R Z6837 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3771,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5340 u22 22) u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2074 104),(R Z6194 u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6993,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4262 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1366,(R Z5460 u96 96),Z1366,Z1366⟩,⟨Z2357,(R Z6486 u118 118),Z2357,Z2357⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z582,Z4875,Z582,Z582⟩,⟨(R Z1627 u24 24),Z5756,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6680 u44 44) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3355,Z7444,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7745,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),(R (R Z5087 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1922,Z6042,Z1922,Z1922⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6874 u44 44) u108 108) u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3827,Z262,Z262⟩,⟨(R Z1074 u86 86),(R (R Z5361 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2108 u42 42),(R (R Z6220 u82 82) u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,(R (R Z7030 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z455,(R (R Z4300 u22 22) u86 86),Z455,Z455⟩,⟨(R u90 Z1423 90),(R Z5605 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6552 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,(R (R Z4937 u22 22) u86 86),Z618,Z618⟩,⟨Z1735,Z5803,Z1735,Z1735⟩,⟨Z2653,Z6713,Z2653,Z2653⟩,⟨Z3420,(R Z7486 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R (R (R Z7787 u44 44) u108 108) u110 110),(R u65 Z115 65)⟩,⟨(R Z810 u96 96),Z5149,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 Z1951 104),(R Z6095 u118 118),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2932 49),(R Z6909 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3866,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5380 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2189,Z6318,Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R Z7066 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4735 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1471,Z5681,Z1471,Z1471⟩,⟨(R u49 Z2519 49),(R Z6586 u110 110),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3267 63),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4979,Z669,Z669⟩,⟨Z1788,Z5826,Z1788,Z1788⟩,⟨(R u84 Z2692 84),Z6740,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3493,(R (R Z7626 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3742,(R (R (R Z7843 u44 44) u108 108) u110 110),(R Z164 u20 20)⟩,⟨(R Z939 u20 20),Z5183,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2029,Z6148,Z2029,Z2029⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6966 u44 44) u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z349,(R Z4006 u96 96),Z349,Z349⟩,⟨(R u90 Z1326 90),(R (R Z5404 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2303,Z6426,Z2303,Z2303⟩,⟨(R u127 Z3165 127),Z7149,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4794 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1510,(R Z5727 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6623 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7358 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z708,Z5019,Z708,Z708⟩,⟨Z1822,Z5882,Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R Z6791 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z7674 u110 110),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30798 ok30798)
