import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s26995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 1319069) (lf 12214435894) (lf 1319069) (lf 1319069)) (node (lf 102158438002440724053245970) (lf 747672312719130632) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798647) (lf 950320) (lf 7986798647) (lf 7986798647))) (node (node (lf 40133852274697) (lf 119859854393420) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853629149350) (lf 963883575726948428) (lf 130853629149350) (lf 130853629149350)) (node (lf 51133398294605) (lf 765688905688498188) (lf 51133398294605) (lf 51133398294605)) (node (lf 909407) (lf 15838642284) (lf 909407) (lf 909407))) (node (node (lf 10035172900632860393480) (lf 138546786926616) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16845856947) (lf 747678908379611156) (lf 16845856947) (lf 16845856947)) (node (lf 1892547) (lf 101165002326036) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 85232590957988797898440714) (lf 8265123215508996046876) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1477220814650114056) (lf 1062972120760156228) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040960235) (lf 7748542328248197529636) (lf 16040960235) (lf 16040960235)) (lf 3490127))) (node (node (node (lf 1335435) (lf 107212853018652) (lf 1335435) (lf 1335435)) (node (lf 11074289796) (lf 117661166649416) (lf 11074289796) (lf 11074289796)) (node (lf 51132995510293) (lf 8707664918298619166728) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 129754318340146) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5033271307) (lf 702640709391581200) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376620322978) (lf 1135026961187029068) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 105181121531399715726983244) (lf 107761535320076) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 8658034801)) (node (node (lf 5570453523) (lf 116553870311448) (lf 5570453523) (lf 5570453523)) (node (lf 17181376672) (lf 14966489108) (lf 17181376672) (lf 17181376672)) (node (lf 7315693605) (lf 8707809040083765051412) (lf 7315693605) (lf 7315693605)) (lf 3195179)) (node (node (lf 10478164982626875818004) (lf 16912449576) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99739700883462732043010058) (lf 1004423677276291154) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788191944845590604) (lf 97867675353126) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 1597480) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 13825343566) (lf 26940786663461) (lf 26940786663461)) (node (lf 12618104422856248672278) (lf 120955406614536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 8707773037675025088580) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887580933094851559428) (lf 117657408552976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93694038668630720082395158) (lf 981902374027870294) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 1062926485658894348) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 5704491029) (lf 85769423487004) (lf 5704491029) (lf 5704491029)) (node (lf 97926681115943859833552900) (lf 1004410480183771174) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 8560036937906308562980) (lf 15638257863) (lf 15638257863)) (lf 3440955)) (node (node (lf 14832345237) (lf 123151745384488) (lf 14832345237) (lf 14832345237)) (node (lf 59929625468997) (lf 6567671468958578475016) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946281) (lf 801734199945347114) (lf 62129856946281) (lf 62129856946281)) (lf 3195235))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 16643981424) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 121510733439179) (lf 81373255860236) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050675347548) (lf 127556905664586) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5301739535) (lf 1116971880479064080) (lf 5301739535) (lf 5301739535)) (node (lf 8120639543) (lf 1062972116733624328) (lf 8120639543) (lf 8120639543)) (node (lf 1153045214564941984) (lf 747678909788897300) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522833)) (node (node (lf 14429642899) (lf 954848888547278876) (lf 14429642899) (lf 14429642899)) (node (lf 98530627489893313900199942) (lf 1826864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 7453286336677250744356) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342663)) (node (node (lf 1319055) (lf 1135030259721961512) (lf 1319055) (lf 1319055)) (node (lf 15101190345) (lf 8707529810309797806088) (lf 15101190345) (lf 15101190345)) (node (lf 16577880243) (lf 990899676335603760) (lf 16577880243) (lf 16577880243)) (lf 3539313)))) (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 1843361) (lf 123157516910646) (lf 1843361) (lf 1843361)) (node (lf 118211795902611) (lf 828737101985349640) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 127551134302256) (lf 16712130775) (lf 16712130775))) (node (node (lf 79791760605864921497911300) (lf 138551552344140) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189333009) (lf 981901273039798348) (lf 26941189333009) (lf 26941189333009)) (node (lf 51133398229021) (lf 909804095509233676) (lf 51133398229021) (lf 51133398229021)) (lf 2105583)) (node (node (lf 10035244966473436856328) (lf 13422362648) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 102816351084699) (lf 122605479002132) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 107762072190996) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 14698127515) (lf 11677319208) (lf 14698127515) (lf 14698127515)) (node (lf 128106595147973) (lf 14966898758) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 120957285662756) (lf 16040943819) (lf 16040943819)) (lf 3227987))) (node (node (node (lf 7158066364012550996100) (lf 107212853313564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509764628) (lf 828737106011947016) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775456441) (lf 1062947376379822130) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403029131) (lf 79169937801232) (lf 10403029131) (lf 10403029131)) (node (lf 3825623061) (lf 138546787516492) (lf 3825623061) (lf 3825623061)) (node (lf 123709890977949) (lf 7748542315054057996300) (lf 123709890977949) (lf 123709890977949)) (lf 17249050849)) (node (node (lf 14161191059) (lf 136347495530520) (lf 14161191059) (lf 14161191059)) (node (lf 614467) (lf 1062972117538930708) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 9933062164) (lf 15906709733) (lf 15906709733)) (lf 3178801)) (node (node (lf 86322065875085) (lf 963870381587218472) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 14967079004) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913375466) (lf 101166210285606) (lf 16913375466) (lf 16913375466)) (lf 3178845))) (node (node (node (lf 10000375941) (lf 123158389325864) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 136353669906516) (lf 57727649128487) (lf 57727649128487)) (node (lf 135804116164759) (lf 990866692597579784) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 129755526299716) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887797112474035109892) (lf 136349106503696) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957911) (lf 9150593986731289870426) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 6567779561946705330196) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 954848892909928580) (lf 102265050841116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182341) (lf 122606955397162) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781959) (lf 7305676355290286866468) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 270359) (lf 1135020364117164072) (lf 270359) (lf 270359)) (node (lf 12249052438445024641036) (lf 8707493781512778776584) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 70926084186161) (lf 127554758180906) (lf 70926084186161) (lf 70926084186161)) (lf 3178857))) (node (node (node (lf 11208417415) (lf 917571) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 1116988373153480750) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733373595) (lf 6125057699778824273932) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050861) (lf 1044946172009840714) (lf 17249050861) (lf 17249050861))) (node (node (lf 11745239183) (lf 85767007469592) (lf 11745239183) (lf 11745239183)) (node (lf 8120639529) (lf 738667311078342668) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 882786895388868628) (lf 942183) (lf 942183)) (lf 3473689)) (node (node (lf 963870385950048390) (lf 85769423781916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393167559) (lf 14966226992) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 7453313358275015016484) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490121)) (node (node (lf 1826971) (lf 102266258800686) (lf 1826971) (lf 1826971)) (node (lf 15034073288) (lf 6567779555349635563528) (lf 15034073288) (lf 15034073288)) (node (lf 1126035163082014898) (lf 13288128560) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 12482871354) (lf 417827) (lf 417827)) (node (lf 8929188018558074372242) (lf 1044909887320358920) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 108863597101106) (lf 16577781943) (lf 16577781943))) (node (node (lf 79174032212100) (lf 1117009268907638868) (lf 79174032212100) (lf 79174032212100)) (node (lf 1369121227842846736) (lf 1135023662652096588) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332555767837) (lf 1044912086343614476) (lf 53332555767837) (lf 53332555767837)) (lf 2056415)) (node (node (lf 9731940489) (lf 14362001432) (lf 9731940489) (lf 9731940489)) (node (lf 2072763) (lf 882786897200971796) (lf 2072763) (lf 2072763)) (node (lf 8929278100447367282850) (lf 108861583835156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 14698111115) (lf 622632) (lf 14698111115) (lf 14698111115)) (node (lf 15638012101) (lf 1004418179181199434) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 8707908128071660404772) (lf 15772246187) (lf 15772246187)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 963859940924637212) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 14630469708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510330671253) (lf 882780301540491272) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477880) (lf 115461069619256) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13624270987) (lf 1134986279256391696) (lf 13624270987) (lf 13624270987)) (node (lf 7852154901) (lf 8043744299713359953998) (lf 7852154901) (lf 7852154901)) (node (lf 139103322218709) (lf 909804098328018956) (lf 139103322218709) (lf 139103322218709)) (lf 2105569)) (node (node (lf 14161240211) (lf 10469310492) (lf 14161240211) (lf 14161240211)) (node (lf 1663171) (lf 909817291058266148) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1044916485195890708) (lf 15906676901) (lf 15906676901)) (lf 3391797)) (node (node (lf 14832345243) (lf 954873077803057192) (lf 14832345243) (lf 14832345243)) (node (lf 1053962173196812426) (lf 15839518828) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 8707773021182350671910) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 1335372) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 136353804124246) (lf 57727649128485) (lf 57727649128485)) (node (lf 1108007568553853078) (lf 6051198665889813790732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 1044942873474957380) (lf 16846119099) (lf 16846119099))) (node (node (lf 702640716170477700) (lf 7822320286348798918672) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669463) (lf 1004400582565707784) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 90169885884436) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 116558702747780) (lf 116558702215196) (lf 116558702747780) (lf 116558702747780)) (node (lf 8412670170696942895236) (lf 107758515421232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 801730896981262372) (lf 62129454243913) (lf 62129454243913)) (lf 3260741)) (node (node (lf 221199) (lf 1117009263874179112) (lf 221199) (lf 221199)) (node (lf 12322920488879339945998) (lf 6272559592575707807752) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242032) (lf 11945787440) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3178861))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 1008908577555447866) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956933029675162) (lf 6789140486433576091660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 14093811794) (lf 1056891) (lf 1056891))) (node (node (lf 11745222791) (lf 95660598951960) (lf 11745222791) (lf 11745222791)) (node (lf 16644513974) (lf 9396019212) (lf 16644513974) (lf 16644513974)) (node (lf 106994141370981130044981282) (lf 1044916484390125588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 10330428900450345598996) (lf 8265096193911231774748) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486430125394151096454) (lf 14966784056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093896) (lf 7453367401470543560740) (lf 136355080093896) (lf 136355080093896)) (lf 3244363)) (node (node (lf 1318945) (lf 116559910174766) (lf 1318945) (lf 1318945)) (node (lf 123159128375440) (lf 8560027915313891016712) (lf 123159128375440) (lf 123159128375440)) (node (lf 68727597867093) (lf 990902974870536240) (lf 68727597867093) (lf 68727597867093)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 107212852920344) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 136351925076026) (lf 1466531) (lf 1466531)) (node (lf 64327135158341) (lf 7231925392399170682888) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122665) (lf 8117477217419641045042) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 109960827576454) (lf 702640708586242064) (lf 109960827576454) (lf 109960827576454)) (node (lf 7718002739) (lf 1135024762163740748) (lf 7718002739) (lf 7718002739)) (node (lf 68725718556749) (lf 97865930522636) (lf 68725718556749) (lf 68725718556749)) (lf 1153058960071049438)) (node (node (lf 1204243) (lf 16643981336) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 1004413777510744084) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 111060607123476) (lf 7047258181) (lf 7047258181)) (lf 3375401)) (node (node (lf 51129237069837) (lf 14630469672) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663051) (lf 1062972121162809418) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 11140464678) (lf 68727060930637) (lf 68727060930637)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 1116999920441557020) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 16912449612) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117112082825364) (lf 8560199052099731406856) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056315) (lf 12348981304) (lf 2056315) (lf 2056315))) (node (node (lf 7453250302387237781643) (lf 109960827043856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852040213) (lf 8265123246295321624660) (lf 7852040213) (lf 7852040213)) (node (lf 9298167940976811344028) (lf 129751768203276) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3219847)) (node (node (lf 1946361877) (lf 954848888546983964) (lf 1946361877) (lf 1946361877)) (node (lf 97926681115943860034904130) (lf 11006631972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 6567788577942053109796) (lf 7047274535) (lf 7047274535)) (lf 3506487)) (node (node (lf 121506840682637) (lf 1135017065582231592) (lf 121506840682637) (lf 121506840682637)) (node (lf 42336231399437) (lf 129757338304620) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 8707908129171172032550) (lf 16040911055) (lf 16040911055)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 14228676692) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 138553095848026) (lf 31339370061833) (lf 31339370061833)) (node (lf 67626072694859) (lf 7231790286609372577804) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 127556637229126) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771370446980) (lf 9298113855443775946768) (lf 85771370446980) (lf 85771370446980)) (node (lf 1107986125593821334) (lf 14966390792) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12987084341976450695200) (lf 747678905225494548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408145)) (node (node (lf 3691192343) (lf 10469900316) (lf 3691192343) (lf 3691192343)) (node (lf 56630151028807) (lf 122609103093808) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642281) (lf 11006246948) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)) (node (node (lf 778255) (lf 1008926169741606952) (lf 778255) (lf 778255)) (node (lf 13893197967) (lf 7231790284410349322248) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 12348489776) (lf 7852679251) (lf 7852679251)) (lf 3441009))) (node (node (node (lf 13745036271621) (lf 963872585778118714) (lf 13745036271621) (lf 13745036271621)) (node (lf 91277957943850287122137102) (lf 963880278936961096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555817045) (lf 8707601870102859120652) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 129757136912476) (lf 1007735) (lf 1007735))) (node (node (lf 26939175854093) (lf 119852807553048) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957909018) (lf 1062926485121916940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 7453286327881157722132) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 1269787) (lf 8043744272225569259548) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 13154115652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 7453376408669798318116) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 2214797329) (lf 11677859886) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 6567788562548890320904) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389332) (lf 115456506216496) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 116560447045686) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020455122562727954) (lf 765686706665242632) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 1062970465587003440) (lf 7986667575) (lf 7986667575))) (node (node (lf 40134926016521) (lf 13087146060) (lf 40134926016521) (lf 40134926016521)) (node (lf 130853629149326) (lf 981897974504865868) (lf 130853629149326) (lf 130853629149326)) (node (lf 68725718605909) (lf 801717702841729036) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 1044956067614490716) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035244958226898321416) (lf 11677319192) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12550758555) (lf 1004393986301149204) (lf 12550758555) (lf 12550758555)) (node (lf 1892515) (lf 8560117993903508357140) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 10537361555) (lf 9150566931048665137180) (lf 10537361555) (lf 10537361555)) (node (lf 1477237857281687560) (lf 122608700784708) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846266603) (lf 111061680865316) (lf 16846266603) (lf 16846266603)) (lf 3539279))) (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (node (lf 15302172834) (lf 123158724870216) (lf 15302172834) (lf 15302172834)) (node (lf 64327672045589) (lf 801715508247674888) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543863466164280) (lf 11946328114) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5033385995) (lf 85771570872336) (lf 5033385995) (lf 5033385995)) (node (lf 1089971177395601554) (lf 123152819290188) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 105180088500219139439820828) (lf 8117450174931155845132) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 8658034785)) (node (node (lf 10134659219) (lf 119852807847960) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 990873288258060308) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 120956211920916) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 10478164982626875817996) (lf 1008901980485435432) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 99740291179273090748661770) (lf 1044950569250971730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817700) (lf 8560090982201348735014) (lf 138554371817700) (lf 138554371817700)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 13086851112) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 119860995244116) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104422856248573974) (lf 127552476479496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 115461874925636) (lf 16980599019) (lf 16980599019))) (node (node (lf 81000833945388945089052676) (lf 119856431841296) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407855638) (lf 9298140915524447191126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 6125057704176870785044) (lf 778331) (lf 778331)) (lf 3318163)) (node (node (lf 117108525670547) (lf 1116978477548240924) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377215173) (lf 14966636582) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 8707610890496253411364) (lf 15638257831) (lf 15638257831)) (lf 3506491)) (node (node (lf 14832345229) (lf 7516815400) (lf 14832345229) (lf 14832345229)) (node (lf 51132458639373) (lf 7231754255613330292744) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946225) (lf 101166478721066) (lf 62129856946225) (lf 62129856946225)) (lf 3228003))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 16912449648) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 138003542139091) (lf 8559955859918876213260) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498824900700) (lf 129755928952906) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5301985295) (lf 85764591550488) (lf 5301985295) (lf 5301985295)) (node (lf 31339772715033) (lf 74774575833096) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 765693303735009300) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 12282159239) (lf 963856087936237596) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 122610311200816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 97867541135396) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375433)) (node (node (lf 1826977) (lf 136347495825448) (lf 1826977) (lf 1826977)) (node (lf 13893181585) (lf 666607519426314248) (lf 13893181585) (lf 13893181585)) (node (lf 16846315731) (lf 1062957271447273520) (lf 16846315731) (lf 16846315731)) (lf 3309941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 12214730806) (lf 303139) (lf 303139)) (node (lf 120410953375891) (lf 909801896485978120) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 129750157590576) (lf 16712130743) (lf 16712130743))) (node (node (lf 79791760605869319544422404) (lf 954876381639639118) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62125695688745) (lf 1008922871206674508) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725718605853) (lf 945832893065068556) (lf 68725718605853) (lf 68725718605853)) (lf 2105567)) (node (node (lf 9731956877) (lf 622616) (lf 9731956877) (lf 9731956877)) (node (lf 138001260109979) (lf 801722103908155412) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 8560172037099036901396) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 12550627475) (lf 12214255656) (lf 12550627475) (lf 12550627475)) (node (lf 15638012103) (lf 1004423676470984774) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 127554355527716) (lf 16040943787) (lf 16040943787)) (lf 3277139))) (node (node (node (lf 1089541) (lf 927831143905607708) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 13825065036) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510330785989) (lf 7453367386077380771848) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956185273) (lf 107764488110136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11476770955) (lf 954842291477217296) (lf 11476770955) (lf 11476770955)) (node (lf 7852204083) (lf 1135043453861691468) (lf 7852204083) (lf 7852204083)) (node (lf 139103053766869) (lf 111060070252556) (lf 139103053766869) (lf 139103053766869)) (lf 2105597)) (node (node (lf 12013723795) (lf 138546787221528) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 122605479559188) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 8560280123490093989908) (lf 15638241477) (lf 15638241477)) (lf 3211569)) (node (node (lf 10537361557) (lf 1116992771199516712) (lf 10537361557) (lf 10537361557)) (node (lf 1053962173398212802) (lf 15570108511) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 107763280150566) (lf 138554371817700) (lf 138554371817700)) (lf 3244381))) (node (node (node (lf 11074117765) (lf 11678277678) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 138552693194836) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553951430) (lf 8707908112678497615880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 13154287684) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887797112474236461060) (lf 138548129792016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135802102669491) (lf 1117015860944175200) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 7231862348601457147924) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 116558702747794) (lf 109961632350236) (lf 116558702747794) (lf 116558702747794)) (node (lf 1026937276696404162) (lf 11409285162) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 7453250307880231714852) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 270351) (lf 963886874261880872) (lf 270351) (lf 270351)) (node (lf 12249124504285601153036) (lf 630578722407284744) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 70926084153393) (lf 11409457194) (lf 70926084153393) (lf 70926084153393)) (lf 3211625))) (node (node (node (lf 13355901063) (lf 1597552) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 954863182198439990) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003407790235) (lf 6272631652368769122316) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050845) (lf 120960372670546) (lf 17249050845) (lf 17249050845))) (node (node (lf 13892722831) (lf 85769423388696) (lf 13892722831) (lf 13892722831)) (node (lf 8120639513) (lf 1004400582834143244) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 891794094777827348) (lf 942187) (lf 942187)) (lf 3490073)) (node (node (lf 31337759285257) (lf 1116978477548535836) (lf 31337759285257) (lf 31337759285257)) (node (lf 118210990497927) (lf 14966734898) (lf 118210990497927) (lf 118210990497927)) (node (lf 136355080093924) (lf 101166076067876) (lf 136355080093924) (lf 136355080093924)) (lf 3539273)) (node (node (lf 1237135) (lf 109962840309806) (lf 1237135) (lf 1237135)) (node (lf 123159128375440) (lf 6789140484234552836104) (lf 123159128375440) (lf 123159128375440)) (node (lf 68727597867123) (lf 108859436351536) (lf 68727597867123) (lf 68727597867123)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 116560715481146) (lf 1351843) (lf 1351843)) (node (lf 8929206032956583854226) (lf 1062924286098276360) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 8117459203021131530290) (lf 16577650871) (lf 16577650871))) (node (node (lf 900799099506311300) (lf 1135023667417153620) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1369155862660497424) (lf 981902372551442508) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 68725987057741) (lf 1062926485121531916) (lf 68725987057741) (lf 68725987057741)) (lf 2023663)) (node (node (lf 10805715085) (lf 14630469656) (lf 10805715085) (lf 10805715085)) (node (lf 2072733) (lf 891794096455729172) (lf 2072733) (lf 2072733)) (node (lf 1876069) (lf 8560181044298291658772) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 14698373275) (lf 13825065000) (lf 14698373275) (lf 14698373275)) (node (lf 13490495625) (lf 13556768842) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1044925281288912932) (lf 1941613) (lf 1941613)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 963877533110681628) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 15033172044) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960574963908) (lf 108860778528776) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905708339384) (lf 120958627840056) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11476885643) (lf 95667175669776) (lf 11476885643) (lf 11476885643)) (node (lf 3825508373) (lf 8265105228598277226574) (lf 3825508373) (lf 3825508373)) (node (lf 123709890928797) (lf 115458116829196) (lf 123709890928797) (lf 123709890928797)) (lf 3162371)) (node (node (lf 14161436819) (lf 783712100156768284) (lf 14161436819) (lf 14161436819)) (node (lf 1728707) (lf 945846088077295652) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1062930883705405460) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 10805813397) (lf 981894675969933352) (lf 10805813397) (lf 10805813397)) (node (lf 8634058124478159274122) (lf 950367) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 127554489745446) (lf 7584210991) (lf 7584210991)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 1597516) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 123159932829786) (lf 31338833158153) (lf 31338833158153)) (node (lf 9076798001593970114710) (lf 6272559594774731063308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 7748542346939895201862) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 702640716170477700) (lf 963849490866470928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617327796375) (lf 882780300131205128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922204) (lf 8560027921910960783380) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3293453)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 122608700391472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 828752495148138532) (lf 66527500755017) (lf 66527500755017)) (lf 3293509)) (node (node (lf 188431) (lf 1135023662652096552) (lf 188431) (lf 188431)) (node (lf 12322920488879339913230) (lf 666607514862911496) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323209264) (lf 1044932977064558640) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 927841589735833654) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 954873077803089992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029609626) (lf 7231862344203410636812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 8707908153360427843666) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 100059182333976) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 14966423564) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1062930883168043028) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 10330428896601853558792) (lf 954848890426392604) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8486466154191170060422) (lf 1004411581708681284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136355080077512) (lf 107763145932836) (lf 136355080077512) (lf 136355080077512)) (lf 3260747)) (node (node (lf 2214830105) (lf 117659421818926) (lf 2214830105) (lf 2214830105)) (node (lf 15034024080) (lf 8707601867903835865096) (lf 15034024080) (lf 15034024080)) (node (lf 8389599349) (lf 1062960569982206000) (lf 8389599349) (lf 8389599349)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1335320) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (node (lf 46734814781461) (lf 7748434226463977652232) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 115460666966066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 109960827576452) (lf 79167521751056) (lf 109960827576452) (lf 109960827576452)) (node (lf 133603213631667) (lf 1008926169741606988) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995575837) (lf 8560090967907697573900) (lf 51132995575837) (lf 51132995575837)) (lf 8658067577)) (node (node (lf 1812111379) (lf 16912449560) (lf 1812111379) (lf 1812111379)) (node (lf 516143) (lf 945837291984273428) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 8707773011286746021908) (lf 7047258149) (lf 7047258149)) (lf 3424553)) (node (node (lf 51129237020685) (lf 15033172008) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081294923) (lf 14093639762) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 1044926379994775590) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3473751))) (node (node (node (lf 2483200005) (lf 327715) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 116562057658446) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990909030104334484) (lf 8707773004689676255240) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615707) (lf 108864805060676) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 9664299024) (lf 1155085) (lf 1155085)) (node (lf 1387172460663029780) (lf 1008922872280514644) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1135030266232520860) (lf 9396191244) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227907)) (node (node (lf 46731190542357) (lf 963856087935942684) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926090784102505085681668) (lf 14966620196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 7305658340891777351716) (lf 6912794663) (lf 6912794663)) (lf 3522871)) (node (node (lf 14832378013) (lf 116553870311464) (lf 14832378013) (lf 14832378013)) (node (lf 59929625469003) (lf 5460866824533992112136) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911023) (lf 1044926380800540710) (lf 16040911023) (lf 16040911023)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 57728186064937) (lf 15033303136) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033349713947) (lf 7305577262904345001996) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619436) (lf 129755660517446) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 85771571798148) (lf 8043744265628499492880) (lf 85771571798148) (lf 85771571798148)) (node (lf 1515577) (lf 990866691188293640) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922144) (lf 6567788569145960087572) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3440913)) (node (node (lf 5838675991) (lf 136349911810076) (lf 5838675991) (lf 5838675991)) (node (lf 56630687948871) (lf 115455096930352) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129453998121) (lf 1044925280483147812) (lf 62129453998121) (lf 62129453998121)) (lf 3227975)) (node (node (lf 86441664369572614215221262) (lf 1135026961187029032) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16040714439) (lf 7305577260705321746440) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 1044936275599491120) (lf 7852679219) (lf 7852679219)) (lf 3457393))) (node (node (node (lf 22541666164741) (lf 954873077803057187) (lf 22541666164741) (lf 22541666164741)) (node (lf 131403384971431) (lf 9298122893429356281928) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555817037) (lf 91268860657676) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 14764900444) (lf 1007727) (lf 1007727))) (node (node (lf 26939175854089) (lf 123151745089560) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104751532957843482) (lf 1062972117002059788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 97866467393556) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 3959660571) (lf 8265105201110486532124) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 14966882372) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 108862657576996) (lf 7315742763) (lf 7315742763)) (lf 3408207)) (node (node (lf 6509830169) (lf 136351119769646) (lf 6509830169) (lf 6509830169)) (node (lf 50033618214931) (lf 91268592222216) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 14764703792) (lf 2023543) (lf 2023543)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 1319057) (lf 117659958689846) (lf 1319057) (lf 1319057)) (node (lf 120410953392339) (lf 765686711228645384) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 120954064437296) (lf 16712130803) (lf 16712130803))) (node (node (lf 40134926082057) (lf 136352529055820) (lf 40134926082057) (lf 40134926082057)) (node (lf 130853629116558) (lf 1008919572671742028) (lf 130853629116558) (lf 130853629116558)) (node (lf 51133398294557) (lf 882782497342357516) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 1062970466124005468) (lf 2105595) (lf 2105595))) (node (node (lf 10035244966473436872716) (lf 12214255640) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16845856939) (lf 765693306889125908) (lf 16845856939) (lf 16845856939)) (node (lf 1990891) (lf 7305793440084505690132) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 10537361547) (lf 9150593952646429409308) (lf 10537361547) (lf 10537361547)) (node (lf 1477237857281671176) (lf 945864779774967878) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15906726091) (lf 8117477209723059650596) (lf 15906726091) (lf 15906726091)) (lf 3162451))) (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 13422690376) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327135043605) (lf 101164197019656) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417144) (lf 990889782341763122) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5033517067) (lf 7822122127965194256400) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376418857106) (lf 1117015860944044108) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709890978005) (lf 8707745985290935238668) (lf 123709890978005) (lf 123709890978005)) (lf 8657969249)) (node (node (lf 10403094675) (lf 123151745384472) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 1004423673115541524) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 127553281785876) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 10478164980977407000588) (lf 1116988373152940072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291233316286277107722) (lf 1062972121699680338) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817700) (lf 8707664934791293583398) (lf 138554371817700) (lf 138554371817700)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 116561319460904) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 123159530176596) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804116164807) (lf 129751499767816) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 120959433146436) (lf 16980599003) (lf 16980599003))) (node (node (lf 9887797105876965343236) (lf 123154966773776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407757334) (lf 1008923971792142422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 6272631656766815633428) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 117108525670533) (lf 95667980976156) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111478853765) (lf 1004423674323501094) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 6567806592340562624548) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 8117288054694580748428) (lf 136347495530536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928551661581) (lf 76974940848136) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 7748542331546732412970) (lf 62129856913457) (lf 62129856913457)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 917539) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 138555109113976) (lf 1400875) (lf 1400875)) (node (lf 121510733439131) (lf 8707529812508821061644) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599021) (lf 13556940874) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731956875) (lf 10469212184) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 122604674252808) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 6567806583544469602324) (lf 876645) (lf 876645)) (lf 3408153)) (node (node (lf 14429642887) (lf 981870486714155036) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 127550328922160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 8560090981101837107236) (lf 136904835915977) (lf 136904835915977)) (lf 3424585)) (node (node (lf 1269911) (lf 1135043453861691432) (lf 1269911) (lf 1269911)) (node (lf 15101190289) (lf 6125057697579801018376) (lf 15101190289) (lf 15101190289)) (node (lf 16846315699) (lf 107759924707376) (lf 16846315699) (lf 16846315699)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 136351656640566) (lf 319523) (lf 319523)) (node (lf 8929206034056162730178) (lf 945830694041813000) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 101167015591986) (lf 16577880247) (lf 16577880247))) (node (node (lf 110510650499207) (lf 963883580894396494) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695688721) (lf 116555749425228) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555767885) (lf 9395634188) (lf 53332555767885) (lf 53332555767885)) (lf 2056439)) (node (node (lf 9731956873) (lf 13825064984) (lf 9731956873) (lf 9731956873)) (node (lf 1126002723126591642) (lf 1004400583371014164) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990819) (lf 8707745989688981749780) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 14698111123) (lf 12482723880) (lf 14698111123) (lf 14698111123)) (node (lf 13490512009) (lf 1062972120894373958) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 129753378816036) (lf 16846250187) (lf 16846250187)) (lf 3293523))) (node (node (node (lf 872488965) (lf 954852741669879836) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 14227767372) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510330785941) (lf 107761266884616) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477928) (lf 108863999754296) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 13624254603) (lf 79172353720336) (lf 13624254603) (lf 13624254603)) (node (lf 3422855189) (lf 954876378217087054) (lf 3422855189) (lf 3422855189)) (node (lf 121510733455517) (lf 8117477196528920117260) (lf 121510733455517) (lf 121510733455517)) (lf 17249018081)) (node (node (lf 14161207443) (lf 1117009263874179096) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 765702102982148132) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 8707854076080038838292) (lf 15638241445) (lf 15638241445)) (lf 3244337)) (node (node (lf 10537361549) (lf 109956263641128) (lf 10537361549) (lf 10537361549)) (node (lf 981897982089117834) (lf 15571083368) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913375460) (lf 7748542329347709157414) (lf 16913375460) (lf 16913375460)) (lf 3277149))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 123159664394326) (lf 31339370061861) (lf 31339370061861)) (node (lf 999917328870719638) (lf 1044909888126124040) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 8560280149878373056580) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321394720907) (lf 783705505100316688) (lf 86321394720907) (lf 86321394720907)) (node (lf 101717107859607) (lf 129757338239039) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 7305649324896429572116) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 116558232961156) (lf 10469605404) (lf 116558232961156) (lf 116558232961156)) (node (lf 954873085387358340) (lf 14966669354) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 93469494558756) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 778273) (lf 1008922871206674472) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 6051198663690790535176) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 882803388063301680) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 1008906378532192310) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956933029675210) (lf 738667307924226060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980484317) (lf 127557442535506) (lf 16980484317) (lf 16980484317))) (node (node (lf 11745222795) (lf 1116978477548142616) (lf 11745222795) (lf 11745222795)) (node (lf 66524279021593) (lf 882782499154460684) (lf 66524279021593) (lf 66524279021593)) (node (lf 942147) (lf 9932505108) (lf 942147) (lf 942147)) (lf 3522841)) (node (node (lf 84626873552489231146975240) (lf 1134992876326453276) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466157489772093634) (lf 1062972119552196658) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108541542600) (lf 8560118002699601379364) (lf 128108541542600) (lf 128108541542600)) (lf 3162443)) (node (node (lf 1826959) (lf 11677564974) (lf 1826959) (lf 1826959)) (node (lf 13826064528) (lf 7231862342004387381256) (lf 13826064528) (lf 13826064528)) (node (lf 8121131123) (lf 945866977925742640) (lf 8121131123) (lf 8121131123)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 927831143100301328) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 123157785346106) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 74774575710216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 891810590539431986) (lf 2039929) (lf 2039929))) (node (node (lf 900799099506311300) (lf 117658683834454) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1008923970718318668) (lf 1466419) (lf 1466419)) (node (lf 53332555702301) (lf 76973598965772) (lf 53332555702301) (lf 53332555702301)) (lf 2023647)) (node (node (lf 10805715081) (lf 15033171992) (lf 10805715081) (lf 10805715081)) (node (lf 16912957596) (lf 1004411578487455764) (lf 16912957596) (lf 16912957596)) (node (lf 7315726437) (lf 891794097865015316) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 8043618171440365453450) (lf 14227767336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638012041) (lf 14966931530) (lf 15638012041) (lf 15638012041)) (node (lf 62129722712141) (lf 1062939679798427684) (lf 62129722712141) (lf 62129722712141)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 1008913529384468508) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 917580) (lf 127005875364007) (lf 127005875364007)) (node (lf 990909030104334484) (lf 891787500795248648) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 127555697705016) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13624369291) (lf 100065222246416) (lf 13624369291) (lf 13624369291)) (node (lf 7852204069) (lf 963886876006727764) (lf 7852204069) (lf 7852204069)) (node (lf 139103322218653) (lf 120955675049996) (lf 139103322218653) (lf 139103322218653)) (lf 3187075)) (node (node (lf 1220629) (lf 900805692213231644) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1004418176631062564) (lf 1613893) (lf 1613893)) (node (lf 1062977070777794724) (lf 6272640672762163413028) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359031)) (node (node (lf 121506840682645) (lf 1008916274136809512) (lf 121506840682645) (lf 121506840682645)) (node (lf 51132458688581) (lf 1826932) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 129753513033766) (lf 7449731119) (lf 7449731119)) (lf 3440993))) (node (node (node (lf 1105927) (lf 13825761358) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 14630649946) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794139) (lf 666609713886167052) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 115462009143366) (lf 2072701) (lf 2072701))) (node (node (lf 79174300680324) (lf 981863889644388368) (lf 79174300680324) (lf 79174300680324)) (node (lf 1107986675685277846) (lf 945830694914506760) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1585320401457348640) (lf 8707601874500905631764) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326221)) (node (node (lf 1677910035) (lf 119857237147676) (lf 1677910035) (lf 1677910035)) (node (lf 1630279) (lf 122608834625584) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 882795691481890852) (lf 66527500754985) (lf 66527500754985)) (lf 3342661)) (node (node (lf 778263) (lf 1008923970718318632) (lf 778263) (lf 778263)) (node (lf 13893198023) (lf 6567707497755597504520) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188991536) (lf 1062947375842476080) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3260781))) (node (node (node (lf 40133315338247) (lf 954863187500105782) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433647) (lf 963880277192048712) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 7453223273088327909388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 1044950570056351826) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 109955994943512) (lf 13892968591) (lf 13892968591)) (node (lf 11584834533905444192282) (lf 990868890211549196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925349) (lf 81371645476884) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 10330428900450345598984) (lf 9150539909450900865052) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486466157489704943750) (lf 1004413780731969604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8117450188125295378468) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 2214830097) (lf 119858445107246) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 738665113464373256) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 111058459639856) (lf 8121131093) (lf 8121131093)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 548888) (lf 1597575) (lf 1597575)) (node (lf 6778331173) (lf 13422395464) (lf 6778331173) (lf 6778331173)) (node (lf 64327135158293) (lf 97865662087176) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 120958225186866) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1138699) (lf 9663873040) (lf 1138699) (lf 1138699)) (node (lf 133603213598867) (lf 119854284357708) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718556701) (lf 101164465455116) (lf 68725718556701) (lf 68725718556701)) (lf 8658067569)) (node (node (lf 3422724115) (lf 1116992771199516696) (lf 3422724115) (lf 3422724115)) (node (lf 1515681) (lf 1004418175557320724) (lf 1515681) (lf 1515681)) (node (lf 7852630117) (lf 909808496374530068) (lf 7852630117) (lf 7852630117)) (lf 3457321)) (node (node (lf 10477894764999764770828) (lf 917544) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 58829040082955) (lf 14966997074) (lf 58829040082955) (lf 58829040082955)) (node (lf 13429788193594314408036) (lf 1062940778772693030) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 1335336) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 117661569302606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960574849172) (lf 909801899304763400) (lf 120960574849172) (lf 120960574849172)) (node (lf 8389615675) (lf 111063828348996) (lf 8389615675) (lf 8389615675))) (node (node (lf 42332338626571) (lf 113259361976336) (lf 42332338626571) (lf 42332338626571)) (node (lf 1387172460662915092) (lf 1117009263874408532) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1135030266232471708) (lf 8707854071681992327180) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3252619)) (node (node (lf 1677893637) (lf 981870486713860124) (lf 1677893637) (lf 1677893637)) (node (lf 97926681079912863791333380) (lf 990882084351082532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 7453232293481722200100) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 10537312397) (lf 117653516156968) (lf 10537312397) (lf 10537312397)) (node (lf 51132458688525) (lf 6051162634893771505672) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 11408900138) (lf 16040714415) (lf 16040714415)) (lf 3539297))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 136354475212896) (lf 57727649128457) (lf 57727649128457)) (node (lf 104576584825608357357961242) (lf 7453151215494289850380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 13288505414) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1171471) (lf 963849492611383312) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 1044909887320743944) (lf 3825655849) (lf 3825655849)) (node (lf 17248821469) (lf 91269397528596) (lf 17248821469) (lf 17248821469)) (lf 3457297)) (node (node (lf 5838921751) (lf 138548935098396) (lf 5838921751) (lf 5838921751)) (node (lf 47834057990151) (lf 122609640030256) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500509225) (lf 90167738499108) (lf 66527500509225) (lf 66527500509225)) (lf 3260743)) (node (node (lf 1319067) (lf 123152819290152) (lf 1319067) (lf 1319067)) (node (lf 13893165199) (lf 81372987424776) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 909834881834975280) (lf 7718199347) (lf 7718199347)) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 116553870311459) (lf 40133852209157) (lf 40133852209157)) (node (lf 131403384938639) (lf 8265123239698251857992) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057755) (lf 8560036924712169029644) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 129757942218856) (lf 974959) (lf 974959))) (node (node (lf 18143082815497) (lf 7516520472) (lf 18143082815497) (lf 18143082815497)) (node (lf 12550824107) (lf 122604942688268) (lf 12550824107) (lf 12550824107)) (node (lf 1925351) (lf 8560090972305744085012) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 6107144219) (lf 963856089681149980) (lf 6107144219) (lf 6107144219)) (node (lf 57729259986953) (lf 990899676537126980) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266859) (lf 8560181053094384680996) (lf 8255266859) (lf 8255266859)) (lf 3440975)) (node (node (lf 6509830161) (lf 138550143057966) (lf 6509830161) (lf 6509830161)) (node (lf 63228026183699) (lf 8560036922513145774088) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 15570108464) (lf 8121147479) (lf 8121147479)) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 119858981978166) (lf 15100813457) (lf 15100813457)) (node (lf 133605092925651) (lf 801715503818473480) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 1062977062656868400) (lf 16712130791) (lf 16712130791))) (node (node (lf 79790579942186610048679940) (lf 138546787221539) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071952929991475342) (lf 963886874261880908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68725718605901) (lf 891789696731316236) (lf 68725718605901) (lf 68725718605901)) (lf 2105591)) (node (node (lf 10035244966473436872712) (lf 12482723864) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16845856923) (lf 81370236190740) (lf 16845856923) (lf 16845856923)) (node (lf 1925315) (lf 7453367392674450538516) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 12550643867) (lf 1116978477548830748) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 13288333382) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 8707773020082839044132) (lf 15906726059) (lf 15906726059)) (lf 3195219))) (node (node (node (lf 1597587) (lf 878301993364799516) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 136352864600136) (lf 125355399856260) (lf 125355399856260)) (node (lf 12544308438262509879316) (lf 8560117987306438590472) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710125199416) (lf 1044932977870307378) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9597722763) (lf 9664004112) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 1135030259721961548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 108861046964236) (lf 139103322218715) (lf 139103322218715)) (lf 17249050873)) (node (node (lf 12013707411) (lf 7516815384) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 1062930883168428052) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 129752305074196) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 10478164982626875768844) (lf 900819985864507432) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291233317385788735498) (lf 14764728412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906717924) (lf 801732000922091558) (lf 15906717924) (lf 15906717924)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 117660831105064) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 14227996756) (lf 26940786663433) (lf 26940786663433)) (node (lf 118211661586583) (lf 9127755784) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 127556503011396) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887797112474236461066) (lf 9664593936) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 101717107957927) (lf 9298167937122211463254) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 738671705970737172) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 85771907383428) (lf 100066027552796) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907571875973) (lf 1062972118746890278) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 6789167521225479897124) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 270363) (lf 138546787221544) (lf 270363) (lf 270363)) (node (lf 59929625468941) (lf 8559919828922833928200) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722695729) (lf 111062083518506) (lf 62129722695729) (lf 62129722695729)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 1335408) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 95665028431918) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 138003542139083) (lf 666609718449569804) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599005) (lf 8707854105766852788298) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731956871) (lf 900805692213133336) (lf 9731956871) (lf 9731956871)) (node (lf 3825541145) (lf 1004384090159480844) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 765693308298412052) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 14429905047) (lf 1008892084881031196) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 129757338239024) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 7305739405685070168100) (lf 136904835899593) (lf 136904835899593)) (lf 3457353)) (node (node (lf 1269903) (lf 100067235512366) (lf 1269903) (lf 1269903)) (node (lf 15101141137) (lf 738665108900970504) (lf 15101141137) (lf 15101141137)) (node (lf 16309182643) (lf 945864778902454320) (lf 16309182643) (lf 16309182643)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 10939924496) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 138550679928886) (lf 352291) (lf 352291)) (node (lf 8043744303020015894674) (lf 9127198728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 107764085456946) (lf 16577781975) (lf 16577781975))) (node (node (lf 110510650499205) (lf 981901280086278228) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695639569) (lf 1117009263874179148) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057749) (lf 990868890009862156) (lf 68725987057749) (lf 68725987057749)) (lf 2056431)) (node (node (lf 88520417976457) (lf 14227767320) (lf 88520417976457) (lf 88520417976457)) (node (lf 1532061) (lf 828743701672427540) (lf 1532061) (lf 1532061)) (node (lf 1597603) (lf 7453376399873705295892) (lf 1597603) (lf 1597603)) (lf 3326245)) (node (node (lf 12550627467) (lf 13422362664) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147913) (lf 945866978798223434) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 11006804004) (lf 16846250155) (lf 16846250155)) (lf 3342675))) (node (node (node (lf 1409359877) (lf 954870333855924252) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 14362001484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117112149942421) (lf 8707745983091911983112) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315186360) (lf 111063023042616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11476787339) (lf 1116971880478474256) (lf 11476787339) (lf 11476787339)) (node (lf 7852154917) (lf 9298113889528636407886) (lf 7852154917) (lf 7852154917)) (node (lf 139103053766813) (lf 8707773006888699510796) (lf 139103053766813) (lf 139103053766813)) (lf 2105593)) (node (node (lf 12013756563) (lf 1008926169741606936) (lf 12013756563) (lf 12013756563)) (node (lf 1630403) (lf 90166329212964) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 990873289667346452) (lf 15906676933) (lf 15906676933)) (lf 3309873)) (node (node (lf 121506572230797) (lf 927851479636181032) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053955576127045770) (lf 15838576735) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 8560199068592405823526) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 14362214486) (lf 26940786647049) (lf 26940786647049)) (node (lf 1108007568553951382) (lf 1062924286635638792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 8707854102468317904964) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321394720901) (lf 9150368766067990708240) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669479) (lf 74773166424072) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 7453223277486374420500) (lf 1827023) (lf 1827023)) (lf 3178765)) (node (node (lf 954848892909928580) (lf 113260167282716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1026930679425286276) (lf 122607492284464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 765702104391434276) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 221207) (lf 116555749425192) (lf 221207) (lf 221207)) (node (lf 61028197556295) (lf 6124985639985762959368) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577312605488510992432) (lf 945853783786012720) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 8265123229802647207990) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8191345281055680184474) (lf 6567779557548658819084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 129756465823826) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13892706443) (lf 327704) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 909804095509356556) (lf 16711622839) (lf 16711622839)) (node (lf 942115) (lf 990873288056373268) (lf 942115) (lf 942115)) (lf 3244315)) (node (node (lf 10330320810210796666888) (lf 8043735265026314502172) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7896134315035445444742) (lf 97864320278578) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 8707691955289546227748) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195211)) (node (node (lf 999887088542466190) (lf 113261375242286) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15034073232) (lf 90169080578056) (lf 15034073232) (lf 15034073232)) (node (lf 8389566579) (lf 13556596784) (lf 8389566579) (lf 8389566579)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 954852740864573456) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 12483166266) (lf 1400995) (lf 1400995)) (node (lf 1744981) (lf 6789203534629336137736) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 111062620389426) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 109960357789828) (lf 1135043458626453624) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959873587) (lf 117655261069388) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057693) (lf 7453286323483111211020) (lf 68725987057693) (lf 68725987057693)) (lf 1958111)) (node (node (lf 720655664502898824) (lf 917528) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 909808494965243924) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 7748542319452104507412) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 1286173) (lf 14362001448) (lf 1286173) (lf 1286173)) (node (lf 1044945627757707400) (lf 990902975072010314) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722662989) (lf 891803990382477350) (lf 62129722662989) (lf 62129722662989)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 107212853608476) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 16643981388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960574963860) (lf 111059801817096) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754200363192) (lf 129754720993336) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (node (lf 7852204053) (lf 9298122900026426048596) (lf 7852204053) (lf 7852204053)) (node (lf 1008927827197329564) (lf 127552744914956) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195139)) (node (node (lf 1677893651) (lf 85767007567900) (lf 1677893651) (lf 1677893651)) (node (lf 46734412161093) (lf 11006369828) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 747687701318516772) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 10805813389) (lf 109958679560232) (lf 10805813389) (lf 10805813389)) (node (lf 59928551710789) (lf 1062972122370768988) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 11141021734) (lf 16040943791) (lf 16040943791)) (lf 3473761))) (node (node (node (lf 2617319431) (lf 13826023502) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 136354072559706) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133398278219) (lf 6567707499954620760076) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 120959567364166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85771571798154) (lf 79172354015248) (lf 85771571798154) (lf 85771571798154)) (node (lf 1107986675685179542) (lf 9127583752) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12987084341976450695200) (lf 738671710534139924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375377)) (node (node (lf 1677910023) (lf 123155772080156) (lf 1677910023) (lf 1677910023)) (node (lf 47834058006599) (lf 111057050353712) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 945846087204601892) (lf 66528037642313) (lf 66528037642313)) (lf 3162439)) (node (node (lf 516111) (lf 117655261069352) (lf 516111) (lf 516111)) (node (lf 16040714443) (lf 6789068426640514777096) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 97864319909936) (lf 1990771) (lf 1990771)) (lf 3285391))) (node (node (node (lf 40133852209159) (lf 927843788759089210) (lf 40133852209159) (lf 40133852209159)) (node (lf 26941189349415) (lf 981894675969966152) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 127558113624156) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 5100601368) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 1004423672578670604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 7305712375291212873748) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 10330428900450345582600) (lf 9298113862040845713436) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1646665) (lf 1004418178778546244) (lf 1646665) (lf 1646665)) (node (lf 8255283307) (lf 8707745998485074772004) (lf 8255283307) (lf 8255283307)) (lf 3391821)) (node (node (lf 6509830173) (lf 123156980039726) (lf 6509830173) (lf 6509830173)) (node (lf 50033618231379) (lf 747672308155727880) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566549) (lf 14093533232) (lf 8389566549) (lf 8389566549)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 1597464) (lf 1204363) (lf 1204363)) (node (lf 10773348921001831055364) (lf 116561655005256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672045637) (lf 8560090965708674318344) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943288) (lf 127555295051826) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2885787659) (lf 954842291477086224) (lf 2885787659) (lf 2885787659)) (node (lf 837769598262853778) (lf 1117012562409111628) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718491165) (lf 7453367388276404027404) (lf 68725718491165) (lf 68725718491165)) (lf 8658067553)) (node (node (lf 5570207763) (lf 954873077803057176) (lf 5570207763) (lf 5570207763)) (node (lf 2105529) (lf 9932890132) (lf 2105529) (lf 2105529)) (node (lf 7315693637) (lf 115458653700116) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 85837127537679366701088780) (lf 16643981352) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233317385855918146) (lf 990907373118521426) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429734148749317144652) (lf 91267250126886) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539287))) (node (node (node (lf 4630814725) (lf 548904) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 123159127523406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 115457848393736) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 8117477227315245695044) (lf 8255135803) (lf 8255135803))) (node (node (lf 42333143965709) (lf 116557896908816) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 8265123247394833252438) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1044912087149379596) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 5704458261) (lf 1008892084880736284) (lf 5704458261) (lf 5704458261)) (node (lf 97926681115941660810297348) (lf 1062972118612672548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 121506572181645) (lf 119852807847976) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551710733) (lf 630578717843881992) (lf 59928551710733) (lf 59928551710733)) (node (lf 1076488969238724782) (lf 97867943788586) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3162467))) (node (node (node (lf 10134560903) (lf 14631329882) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 138553498501216) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357895706) (lf 7748299120674179547148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 120959835799626) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3154255887) (lf 9298122862643030704144) (lf 3154255887) (lf 3154255887)) (node (lf 3825655833) (lf 1062924286098661384) (lf 3825655833) (lf 3825655833)) (node (lf 15101304993) (lf 8560036929110215540756) (lf 15101304993) (lf 15101304993)) (lf 3490065)) (node (node (lf 12282159251) (lf 7822320292945868685340) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768226848834) (lf 778288) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 7305712384087305895972) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293511)) (node (node (lf 1319063) (lf 1117015860944044072) (lf 1319063) (lf 1319063)) (node (lf 8781650092016033906830) (lf 8559955857719852957704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 13153894448) (lf 16577880275) (lf 16577880275)) (lf 3506545))) (node (node (node (lf 22541666230281) (lf 116561319460940) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218677297294) (lf 954876376337989708) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332555816989) (lf 8707610877302113878028) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 15570206824) (lf 974943) (lf 974943))) (node (node (lf 26939175837705) (lf 136347495235608) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550824091) (lf 738671709124853780) (lf 12550824091) (lf 12550824091)) (node (lf 1990887) (lf 801722105317441556) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 6107389979) (lf 9298122869240100470812) (lf 6107389979) (lf 6107389979)) (node (lf 57729259970569) (lf 1004423676336767044) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 8707755005684329529380) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 10805813393) (lf 102266795671606) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222141603906) (lf 8707610875103090622472) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 15838576688) (lf 8121147447) (lf 8121147447)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p26995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3447498d6a9dd70ca42bc84f09dd317642ed8e3102663832749c4fb09f20ae41578d011c1a010c09380288f1732741dc8e2e8233046438686c30ea61c1c35a8785064a38e428981270252383471885db0832100419f843f09f213cc1bb837906e638b2068c4fb008a088202ac4fb001a088406884fb09ea2dc46b58037193a01547748dc280ab03446b580611b52091410f8e37041a018c716853700aa376413b8e930f15087e298852f1ad600fc71540d189f613d45b880d11b86087c64e8ee984e6043e02f805d001a043c18181ee843f03446e18ee900c236a47758e2b043e35ac2988e3700c638b41bc8537064e015400c8513078a0cf43a586b50eae0d8c1e685311c6e0f141068e3909f213d477a8579075e38ba77ac513067a1d2c35a87bf09e2176c0dac1b51c193bce19e85a11de31d3c776c7e50fa5034677480611b523bac715821f1ad614c471b857b00c638b41bc820d064e144c0688c9d078a027c19e874b0d6a1c7c776826881a301846d4805f00ba00345b8810f03de06b4068808d1bb209244c7410f836e043c068421f80c236a41068513043d3bae10685130a6635ac10fc245043d3ba60318e2d00aa00647758e2b1dd23bbe2998d6a9dd301540318e2d0e0e1ad438880611b52083429b8245045e3ba46e18eed84ee3762775c70d0d861d4c38386b50eae14dc1938e390a2613e427b837906ca0cfc21f8417083210447184ee980c638b429b80611b521c1c35a871100aa0834122822f04ea13ec27a82709dcf0a8c706409586ee0252772c7530d861c3474482511bb13b8e1db83c51dc338bc0568c9c9dbf0ebc765c3cd07aa38b429b805906c53b1e71984611c6106ce2958e350a2613ec27c84f709e62dc415c8e891a02095c1228051024e30946d482a505460184169823b05fe00a407681ef0366051a760cd6b0b2600dc71c820b0a2613ec27b8325066a0f1429a8ec1057238346808127054a0bcc17e8dc3013e15ec135871f0d6a1d2c3e883410bee1682760c52d1ad617be1578e3886b30a54108851309f613e427985db09e214dc29c8e2d1b5201b41ba823d0c26059c16a41b589f613dc17e82a4812b02547178edf0ea61b0c386874f0d7a1b440568c9d1d8e144c04e8ec10189025676383250a2613cc04e8023002e06d43a5874f0d6a1af43b687bf0fa6025471a852d0a5235ac71b8e39041615e42d083a30bde0f34278837106b238b204acec7036a1d2c35a876d064a13cc04e8023002e0de47168371079a0e8c2bf8dc3015632743a786bd0da2027404a80c49d8f00e40198eca836b38e419285130682105c27b8023003e3b1c20f84191a0238cc7188413036a38b41bd8ee11d9730947658c9c836b008c27b801f0826064420884f3002e003c5b88371088e03bc0f781b5029d3b8622a8325013a0de41bd8e35184a3b3c29480f71c6e15e40628ebf07493b7e192851309ee008c00f80ad193a00e41a084171c72107c20c8e331dbb38c476dc461082502e604e85330a5a14c47158e351c6e0c942bd80b9193a02b47178edd067a1d2c35a876d1db53b761bf8ecb18493b4e3b687f30e9502e62968e350a6638ac2798023002e3b4c1bc8e2d06e20f5400b800f0a5a38d42998e2b1da613cc01183791c5a0dc41ee80bb064a38e4132801f1c5e3b741a08ec70172105c6808185029d3b4e2988e370af614cc71583250a5a38d419e874f0d7a1f4c769409581ee005c0078095184a03fc6ec4edd8e961ad43b6809d0afe3b6e1d18ed9879a0fb2760c0ad193a00e405b8dc3041e13cc01180171d82087c6b5852d1c6a3b5e1bc8e2d1dab0f541b84ec181ee005c0078083012a3092756c4f70042007c2998e391ad60abc1528e0c9d2b14bc71b85331ad60274011800f1d82340476a8c9d077e0d342978e370af20ca471c8513086210bc7198e310cae115c7568e9507493b562998d6b1d8234042978e370af20ca4105852b1c6a144c04e8023001e3b2c612834d0062095c218842f043e38cc71887070776115c35a876d07493b4e2cf8ed18b8e3762767c017001e024a766c039041e149c10f4ecb802e003c08880929d930c947638d01003e003c19c833d083e00e47198c9d037e0522763c523007a10941a04ec58c26059c2274ec383ee076c26b86fd100a1ec237fc1db0f461fec37f4ec1857238e275fc76d0fe61b3a75ec04d069d3aee0ad85fd1d7305d475bc6251d6b1bac3dd87f09d670c640ac85ff058a189439a88050fcd05463228470829714b4111409b82a200440a540998136003404c4eab86623aaa758c543059a01a411e4eaf8246051a756c57907761682755c591016e0eba091c125024607ba754c4cf0b7a0f7a38bc52d1ca11b1636287168ebf1ebc3af4ea7837a036a752c7f30ed93a8e35a87569a9715ec2bc8d4a9d431fcc38f476f8eb21dba3c5c003000215ec13446bf8d7e1e2a74fc53706c53a7635c87ca9d2314ac74847598d721d6274dc02d18ed3a663b887e50f113a5e2d08e958eda1fcc3e84e938e4208ba389c7f50e253a461968391069d1c8638987f50e413a3e3f98710844f084c11346dd8f6e16b63ee86dc8b5305840b2802882c716b427a85a882bf058c0af80289d1b01b411e4e8b824e0a8a619c37906fe30ca744c20b043d3a1e024814e9cf33a1c65c83c31cf13a1e1e283c11969) (q (ReplayFast.packedGroup 6 0x393a77ac0391dd53bbe10780a504d53bae28f83408ea71ebc3a94ee980960882773c053044d3b9627e84ff0ca5370e2a68dc29dc705040d04ee189821a9426c4edf9d421c1a76ec32f099e13341ba4edb8c5218ac34c4ed9814a09a276bca330b32297a112c213009e089276ac13308290b0e18c82c29da303443a64ecd8a5a089a765c03306793b1e197806701ea0dd2760c52d1d5b012c1134e95815a0eb2746c189030a0eb271bc4cd0b5200a40c181ee8e4f20143934cd9998e090c66c4e33898213640cf8e318f66190e3fd86f28c83190c320851081b711fc51840d781ae003c06d423b842a08ea717c0ad075d370e10a8e8c8fa71abc17783208f97074408247b982fa117a3c5c5b30516174a13cc5b3045609e23b6c0ad07611d5e294871f8b0a169a388c7bb0f711b26024812300511b0e31f817f05f11af626484b309c11ae626586510d311ad6028834e8c6f1594316463384120c822f5c5e702660a8a2cec0e9040a045a2b1c4f11d5a16822a9c53b00b60d92277c24309db3a241acc08902331c24068c7f50d9102e6024814680ab015471a852b1c5614b42948e371d8232746b58e3905720abc6808e0d024e13a202ac51309f613dc71c8055184a034405c8e2f06520d646b5820b04ae04646d4853900ae13b4715837f09de1ad43888231057e0ae41578d011d163832276c52f1c6e015461281191b52015c29c83591ad6095c10580d1017238bc71c851309f613dc74487070d6a1c443df82311dd60afc2ed8ee91dcd046602a8c2506b235ac12b80d10a2604642978e371d121c2c35e87d30e0e1ad43df80b91c5e15e4105854f09d638e46ec85c7133e16742f885eb132a3bac1a18553131d046602a8c2506b235ac12b8e3909f613dc715811905720abc6808e0d024e0a9417e8dc31d9a3274274c049037a051a08cc055184a38ac1bf80d1017238bc1948e390a261c343618753067a0cfc1dc83b5082e10942748c9d1c6634040368049037e04640a444e980aa3094715837f06b235ac12b80d1017238bc1948e390a2638b429b805909de1ad427480f701121b2436586b90d861d343e684ec89df1d2c3e484ed867e17d42b044e980aa309471680590a9e0e5c715837f01a202e471783290eae3b6474f435980aa30941ac84e889d718dc343863289d314c471b8e3900aa30942998e2b06fe034405c8e2f076e15e41948513067a1d3435c87cb0e9e1af43e98ed10a26158c2f9859a81a300cc0188eef1c5502e605c84f909ea03441938e2d07aa0eba068c0b900aa309428984f909ea034471585331ad60ebc12b8e890e0e1ad43ab8ecb07aa0df4716435984ba376210fc795100a1b8a068ce3901720154612837f01a21d2c35a875709f213d476f40d18a2613e427a833f083e106476383b0817301546128e390a26007c0568c9d005a02e4715832506fe03443b6833f1dae3b7471940d180aa30940568c9d005a144c3a986c30e1a034471b85311ad606ce12b8e8881a31d2c35a87bf0eae1c7c02a8c25017238ac1bf8325016e370c107809d003e38e42bd878b1c1a3b2c1ac40b980aa30940568c9d005a02dc6e1820f003e005c71c851309f213cc299852f1ad638dc12b857b1d121c1c38586b50d7a1efc3e980951c6602e4718832b0bb213c429b8e2d070e3b5205cc4f909ee10ac76d40958cae0f1c2d040559c72015405c85db1c1a025471585330a5e35ac71b821f1c5e02b464e803703661c1c35a871f01a1087e02a80951d2a38aa04ace39017213b402a851309d238cc20f8ed7012a0ce43a586b50e3e087c64e80ab09d6370a10fc0b909da38e42748e33083e144c02a8ed7012a0ce43a586b50e3e087c71784eb016e370a274ce39017217647188055003e13e427b84ef1c5e02b476e8461193a105401c843f1c721764718846109da13a428984f909ea0eac1e683d51c5a0de419f835f1d273a8c3a544ef80aa003c10f8c9d0222070c06d44eb9c7202e42ed8e0d09de13ac02a809d003e1e2e27d84f70f15087e71c80b90bb6383427784ed09d613a402a809d003e144c27d84f7077202543b6874b0d6a1c7c10f8dc30f1709ac17982a4843f00e477a40b980aa02e471b852f1c563a4c76b8e33043e370c05580b70f153b5e1e183b51dc1087e28980b91c6e087c2988d6b1bb206d438686c30ea614bc715832500aa007c00b8e3909f213cc7718e2f1dba0cfc1bb8ed69dc7144c05c8e37043e14c46b58dd9036a1c1c35a87bf1d2614bc71583250416015400b800f077215fc64e84f1022214dc716838d01253b7627c84f7082e106476e4ec98cda058a749c0b91c6e14bc71585311ad6087c02a8e390a260254772876c836b094474440b980aa027471c85131d2635ac2998e2b064a3b8c04a876d0e961d3c35a86bd0f7e06d43688e2f016e02b46e18c9d041e15ec01c80c509e203dc29b80b9071a38b23b6c3250672105c76441b58af201547498d6b0a6638ac7718325013a007c00b85130eda1efc1d183cd1dee38b429b81b509e13bde27c84f3071a0dc20dac20f042206d46e14e938b2601542a7821b0a6a3a4c74ac3931d293ab63e887f30f7d3a4e2a78593043614d402a8e391c5e02b464e803701a21c7c35a870703660abc70640d180aa38bc05b8dc30af6153c2c9821b0a6a082c04e826b05e63ab202ace3900aa) (ReplayFast.packedGroup 6 0x3d6e35f87509eb3197c7abc7c50f653d5636e81069ea7092c6ad46fd8ea61bf27a8c7250e013d1e0278ecc9e3f056c0b84f198d821ec2788c20106413c0e02e805f03dd3bd600586fc9de714a42b54eeb817e166434e81f51db304142e887e18dc21f82765c01701213b0e31d87a49d6703840834e9f808a0882727c69f092e3cf2721c7c70ba11d163a287bc9c671cf417c480b8266179c152480983ee3b0a403c3311e3d20161078f18821f005c0874803864a3bca3fdc2151e8d1fe610a8f108feb07dc71944ef806213ba3f9cd1f1c95135e35184d6812b147404a4279851609e23f6c2e51d651f962648e428323132c0c8445d898611723eec3bf1c9d1f6e1e28ef48faf00cc78147bb864a3baa3dcc3251d951ebe2bf8ed88f4b130c3dc4749864e3a7a31bc6070c6d06d628d81b484cf083c1334269841e09a21d3c329074d0d7e193835e86cb0c9c1b242c586320b12118c20d046108be106822e87470ca41d142c186320b0217bc31705ed0cf6192833c86730c9419c4341864a0d02200c32b08010d86193836086c70c9c1b14367864e0d9a1ffc32b07fd117e261845e87a3131c1e846f38e921bca3a2c7490e891cee3a4873a8ddb1d2437646e18e921b820edc7bb03b51e4e3dd87928df31eec37c47818f761e023b4c7bb0f491b7e3dd86de8e8f1eec3b446eb8f761baa387c7470e1d1b563a386d48d9b1d1c366400b8f5e002a369c7af0da51e363d7878c8f8f1f743ed477f8fba1dfa3b3c7dd0ecd1c763ee871c8f231fb43c847338fda1cca3ccc7ed0f311d963f687648f8b1fec3fc47a38ff61e8a3bbc7fb0eed1cfe3fd873e8e631fec39847bf900a1efa360c8050d811e8640287a08f2b20143ca4779900a1de239ec8050e791cd640287348f5b1f5c3d641818fca06023d5c7e50f551dc63f287708e5b1f9439646d18fca1b42395c7f50e551c0e3f987028d671fcc35947858fe61e12341c80b0d051f0e40386828f83202434147bf90061a0a278c7c309e11c163e084f08e071efc27847018f8e13c237ec7c509e1076e38181da8de71c140ed46ef8e02076a360c6fd03b50606377818080171b0400546bb8d76002a35bc6b700151ace359800a89b307dc26084d90f661fec379817b03421fe431e865d0f62201439e82b105f13d3e028843106a50bd618b82f485f30c5c17c42fb862e0bea220c4c50881110e262844287a7131c1e943a186520e821d2c32907490e7e194839e88070cac2014f3d8982135a269c4c109a5135626084d49e6f0cb479e4f2d865a3cb20a8c4cb02a132961048ca49e1b08547864f17865a3c5a78ac3331e293ba61098ee89dc307f47704eef8afe3bba746c3311d193a561988e949dab179c76a476d86621db235ec2030d793bde0318ef68d870c5c361414b8426052a717c3311c5d154e19385528d6b0cb435a4ebd865a3af238bc5330e2d088610982208447084c11143df899e0f7a136c21704d909c610b827084df085c1374351865a0d421a7c32d069d11b6265846c869b0cb41a64353865a0d4a1a5c32d06950ece19883b2875b0cc41d643ab86620eaa745c2191d151036199840c847b085411e4239842a08e211fc215047d09ce10b8272853f086414f42a384320a8a20ac3330829103e199840e846f085411b4373865e0dca229c4cd08a511462668450889f133422742a784320a9a150c21905410a9610c82a486eb0cbc1ba4371865e0dc21b6c32f06d90dbe197836e875f0cc41d743b186620ec2209c3330825112e266844a889b133422644e18992138223ac4cb08e911c6265847088df132c2374473899611ca78ec32f1e6d38ee10b8e3a8a1f143c78e4ec5899a3b122f5c2190bd53a460268e909d6308547584ec38982135c3d987fb0de60c5c0bd8ec30346037405d81169e9b08141904f4b82e23d263da86e78fda1b9a7a3c237047a151c1414f458252053a7a1c27f01e203a40484f4188ee10ca79fc03d067d1c6e3f6871a8f3b1eec3ce47378fda1cda3f1c7530fc51c9e39387189e7b14bc1a94f3b80c201b41cb4f398d3209f40f74f3780da15341ba4f3581e203b4014433f864a0cfa799c501003a08ea721c4b109c1347e68f841d0832342268fcd1f084a390a208c333082106460c880e503dd3cc60fb8f2f8f7a068437dc7490df511760bf863f07ee117226dc4c109b53cb602383508adf150c2b74f2b8f6a1fae3f687ea9e5313040fb849109ad3c9e2a1856a9e4b0184021809099630edc1e28cb09dcf14cc77344118bce1042791c333065a10e2790cde519ea106c6fc44118266104278fc39707aa0dd278ec501003a08f278dc06101213c662bd809f09e209a43e387258e8e1c9278bc05306a53c5609484129e27005400e80909e233c2c7864f0f80320242786c06104793c2e2a585470d313c2619984108f9b1f34365c7af0d953c1e10a854304713c1627882310d8a1f1a71dc591016e09ca65ec69b0be61972657c5190ac132b62dd85b70a210cee192833a84d7083c04f826a993b3274723837d1c7532761bf837b1cb105ae64e816b18c132963588320994732b46528ca3076e32f2652ccad195e0ed46524f0386fe146419f4caf877632b66578cad0782327a780c04f028d3bfe34686850c693bf654e8aa908fa2a8a77dcbff182609246254ef98d3a1972727c3bd0772))) (q (q (ReplayFast.packedGroup 6 0xcf2229c61308a5430e27a84f307aa0dc400b83ae9d2f02842bc83bf1d2e0e8a860c049217f053c85ec01f01b13c562308f148bbb04842ee8402a1770a3411750b98d8a1d5285bce8f045d42160209084a16b004400f80d2a1670d04858cef10b3d42be33685aa9db3166476c40958af60252856c0890f9a157a855c5370abd1dbe3b783a2a15306f406c50a780660cfc7688088a14b15fc7a88eeea14713cc75650a182b640fc84fceb502e142762c28e2ea137065c25e50999fc641da657c7091d3a32ba84bc5950e054256150829f09fe006411f5093813e0312848c5c70abd423e2bd8702a11b13f41d7508b8d7e1d7208cc1191d11422626380e303b5421e3c6870ca10b024c841c01701a50d7e29b835e8edb11843b6508180c60dca83fc0a1019141f6023834ea0f7171c2cf50798a623ab283bc09f01910d961be853700b20d92657c3790a6e32ba83ac1290299406e2d9901aa0e70c5c31e87be9f573eac7445071842e085414045e18bca178232fc63d0cbd41be05f81f5034541b67958626a0d7161c2d15069878a3422808c1fd01c2404426d506782b61a8c832c1fb20c705c437387b509b519460c9865108e141863538630a0031a7c800505f8d5a18c282ec1fb01023f2282dc0e501ce00a282cc4b30d5a3dba82bc63d05f1415630882d8a0a71a7c23e8f3ca0a307f426d504f8c0605741624ddb861e3eca6b6c15b0bfa11026a9c7370e811cfe39f87c2984f094c6ad4c099812309c6b6824f1bb5309e12e82571aa530266048c2704a22faa3dec7b50f6e1fac3e387bd0c4941363a28f3c8f7b19f42e6473b89b6411439d87bca09716a42285049810a3042364c0ab042e1b22823c0ab01b13b5e76b8a5a9c7f0b9471f504585ca05642ff82c49ed715647b5445382ce114a821c63b1f3141060fd8174a07f17f43104e6782b2056c5024e3f82b24062098cca30fba38fc1e28e66825b04c409681eea07b056c80c503b9cc632e41dc8e48a073166453250378ab60e0a81ac393008e025a819c405089539e673c8e44a0630e4c7ef502f872a15c24bbc493092a12344bb50198d463ede0fd8fb69fef003400b80d89fa303dc06b4187830e07ba3f1c0811fa117e63f185f89c9f05747fb4e4382fa12147714573893e166434e81f71c9e390c7cc45718ae213cc2b947cb83ea1b7c37c87ca9f5302fc0fa8e4f0dbb1b740824f1983fa3ea408346ef880a113a07dc4c102b63c6426d40f982f60c5c0fa80fb033a03e407f86ef0dce05b207dc6f50de21b9c36080fb02d93d6680c8f5914c140b602b82309ff716f47fd502b84fe07ac16c5029810205d27acca3720063d6423b849314ba409e35884e0a04b163c1394f598b3219547ac81631c0629742598a490bee382a80cd0191191408e0d081cf02d9408609c81f30341407e0fb8e4ea0334064530501d8c76197a80dc28d0ba140664ad8655146e166405f80d702c6400c649501782ea405637587388e8718f40bd82f90e860682809c2af1829136634f84d8a0230f44807c77f0f6d403614b86c2a017123c0fd90009fff05747ff500985761cc43725007824e0a7a802c16708a1400e147899ea0033cf47abcf570cb93ffe26283170c060a5c16186838e761a0a7ccc69f1f313ff6199833108dd3fee07a82849ff3074c0834ff78c060b0a7fac019028d34be2fb81411a5d3dce7b9819c9f773eec3be4ff38de61e0a37bc1070dee06827f8c6fb03451d0e37c87429fdf1b9c3774f598d3e3b847ac8e438f6e19ec72144d9892e13627aac07f1ea93fb618b873d0d820be40a9829505a93fae07f81a69fd310147624fe78e3609827b1c0f51ec53f960628fe38daa1d52005c00b0e453cde0268f369fc3010c78180289fbf011c1a64fdd87ea10e27e3c1f702763f1c7944fdb824e05327ecc0450a62089a7ebc7990f693f563ca87b109b53e1e3548f869c6f033c71b4fd3830606140144fd182b205d27e7c6e10ed53f363d1877a9f97156c0418f5c9f93136c7e3cf4902ed3f166478c85076a32227e1c3b91bc53f061cd85b507a117862f086989f7f3a743844df19be20f0c1de8ddc9be337841dc8df09f7b1a7c79e47678ece1eda7ddc79908853ee6040810685f703740e882fa9f6f136c7a481749eb31a947ac8ee09f6b01341a64fb384fe0a142db82729f6319b4354820909c13ebe37386da9f5b190c3d984d49f571c3c3aa4fa98dba136a7d3c4a709c13e9631f839b08bd3e8e07183d29f43194423a4f818b623e027cfc4f70545192e02480d2853b192c0c5829d061919d62cc869d093e05f431d839b0cbe19d422f48018f421bc237dc6fb10013e760d186f702093e6e030823a9f333d6479e47cb8f96068a7cbc54304753e56297834a9f2714c41114f91831211ca7c7c5b107a13e362a683729f0718ec22f46758ed21ffa2eac1f71f050bee17d82650505173e2ea86750b9d3e2e0fb8f3c9f1303a41414f87896a3dba7c2c045044d3e0e7708e3103453e0607083d09eff16b40834f7d834638c479e4f7b8c8a11ca7bcc5b106ae0f4a7bbc20709c13dd60228ecc9ee7190c3724f7185b60c827b7c20309c13db61ab83829ed716c42e94f699e7a3d9e38887de8f4f1b843d34f658fc2041a7b1c5bd05053d863bc83d29e43347c7904f5f8a560d2a7aec1070fc2174a37bc5ad0ded) (ReplayFast.packedGroup 6 0x248a5b9c4c909962a6a5b8cbb50c362dc25a0cff307a10fae26684cf0a7214dc5a08f1d16e503165bd8ba9175a1324267851900720f0c6b78cc90eaa1b545da80c51be22b64125805717162f541f54b8b95b22eb428c8377171537c60218df116760abc5b58ccf024e10cc0a64df180860882062cb95014200e45d684cd099e2d0c78e8df1072e3c9407b80c49be337ac5a18d7f15b237c412e8b609be301641bc85190992133c1f5c3eb01ee429a6f5c4cd099e2d0c78e8b889aff010c6bcc061012d35be20f8bb497a313342658bd09717132426790a701ee0fba5a2c4cd099e14e429b8b451e3a2e2a6b4c11707dd357e26484cb090a357a6b3c4571461357e2488a9a9a93049c15247c18c3a1fac3e04d479e5618926a1c5fd0c4a1fc43f3879d0f7e0f3c2214d3d9e963cf269dc2ed1d7534d62978f4e9a3b0ee41a04d19872641f268ac42f081d343e26684cb099e0eb41d5801f19af141420a43b38996133c05b85910765333e26684cb1775333601f8fab068133261e1834098e313342658a9308fa2a62637cc531e79316e3528ee118a73d9c2e9473f8c7e1cfc8064be98156161c0b1831104e52f561bb84cd099e2eb456c837f06fa2dec5c4836f06da0034279834e97a304a420a440f899a132c094840e97770ccc76a455f8abe42ec0444a738996133c43ec585075521ee031836e8f9f15e428f90b28f1f37c47e2478d892618847958f3c8f0f01b47c647598982123c2f884d71e5618823a4c25d21211c0602d822e8d8b150c63545dd8bba0abc1588bcc8bbb2f5415c8be88b2b15041b84087810e16522cfd08b07fd1656023805117b91546336906a8803191423643fd8b0e169a1d1c4ff04790d262c283ae810f021c15c804700a62fba1a3c27109fa08ea179c5910761021e0238c4680eb0134023805300a200ac007852f068e0d24295800900ea1074623800f005601d420e8cbb001e00ac03a841d010e363a106c25d1ab9021e007802b00ea021c20e8e80810f003c0158075083a39fc12b85131d121c1c3868ea30d961b4c20e84f5041a0ebc1e6872505e604fc0a08087000e0302179c0ff218637aa106ce651c0203fc090c0a1077e031203acd2517ba144c630807509ea144c6688d19075e095c74487071d460f3439283d51a2101d66938cd1077e028412b8e890e0e1c3475286d30e4603141e680f707d9002627b84f50a2613cc0158011001e003419583f5218e0834362800918ca3144633820b0bb201d43838ea11d461e140908c5d0af21c0c29b8c5b06e60abc62b83a318a63bbc76282f3054d0e8e27b801105fa3b14153412187620ebc22a83cd07fe1c9421f837318b501d612b85131d11002669384f709ea144c279812119a2095c74487071d46002403a8d1d075e0f541e687251a2901d612b8e890e163bb438686d30e0e3a94105832b014215e41df807508020ff41d2400984ae3a243848e9d0e163bb4383820b0656176400484010b2a0e8a200c579077e1c0c2cf855114e50e8e1fa8d0f06e63b1415140098bb2095c74487070f0a3a8c1d883af08aa0f3420183ff001210fc1b990c91a21048627a851309e61c0438381b319ae33242ec81210746333c1d883af07aa11541e68ccd0bba14dc1be80590f0e1d641b143a3814215e41df8a7306fa33341b88373079a10fc1d18e9908011c0627a84f306561e143808cd71992176410881210bba100422a843f07620dcc6678ccd0142016435947018a2613d438045958a6e0df43818a730b2a157a391c0a10af24332380c2571d121c34369820b19f61e1419581210bba01d422a83b11a311b161958be1179a2f8c5dd85d9041613dc28982af056a2f545eb82a3054a0b1c17982fd179e2f4429c857b1ea209aa106c011001e003476f820d05722fba106c4f70a26083436282b90bb2047c6c682b109ea13cc38087870f121d643b88723077e35841d783d5079a357c392c53706fa01641b1472389e629cc1be8d5f06e2430c1e68d61014215e41d147018802100c21f845506e60ec46af8c6f1ac11b1627982b90d8a097c12587011ade31ac6a147018bb2047c27b84f50a2613cc7cf82a50496097c380832b0e921c8c3c68401080610fc22a837307621c923a4cc71058e3022380c37d00b229cc1df870107620ebc22a83cd0806422c3a447019ad20b1c69e46c589e6144c15c85d9023e13dc27a832b056e0a8c15286c50ec21e3c3e78401080610fc22a837307621c9429b837d00b20d8c2af887b14e60e6c38085951b0d1c961798d671afe35e416382fd077e34ec6a4887d0a724292362c2f3057e1c943628c6918e20b1c6b7826b05fa351a638c2f31a8609ac17e8d3484d715ec1354c6f877e0df4539420d8bb20cac1068c6e98d70b1c11e4c698a7240b2106c2b9056e0a8c1528c7918e20afc16382fd18d231ac10685390496015c2bd8f0498df0ac415c8c6e9dbf3b7c65d45618a6e0df42b050d187ca0dc276fcedf1d01433e38986b69dbf13dc289802b0022433c5fa82ad184643441528c0105e60bf41228edf1809434615982a3058e30a2867c11f0a2600ac1958d8f0416095c74487070e1a1b4c867807581420efc35980c500ea29ca867ca1f06fa39948618e5ca19b0efc1d150cb858e0a8a864c37d0e91431e6928e7f0572362a76fc57b1d123b7c13550c5878a)) (q (ReplayFast.packedGroup 6 0x9c267ec28b1449332627b84f3058e31ac00c82a698d307ec7e440fb83f603ea401c51f10051d6634d87588f9f0edc3e747498a2a1d22613c47d20852f5634f900a8fc707e43f14bd1893a34ba36ec1fd0db9296623f8a58976f00dc7444ba5807234725d0c31b21112e660718fc0972305fc7d244d78982135a13cc31b04f12dfe2938b7e836700c40d94b8d8936357a5c5c24b18d11f6e35487e4864b0c943ed47d7864a1f5a3d7c20f0f5d030609a80c096ff00fc19e4b778a322e2a5bac5331d592dc62e3899c96cf3024126825b17e109b623083b0821f02ac02e8061021e3ecc1364b638c26401229fc53d0a7e1a625aec52b1d792d362568b4c96b317fc1614b558156029c1414b539e7a403c1e94b4d880a2d1a5a4c01f0022044c0dc80d2968f06242384b45810a0b8c8204b3f80d60dba59ac54506e1059634984cd02ca1144033c06703dd097e12c825f184d2cae20f84251a552ca65948e27057233f2594c2af055a34c2592c5e1054925d626780eb03dd23b6476813f12e92c762488d2285770a5c15d46dd851a037c36e8ee0963303842d883d2961b08248134b09816a11a41d84b03815609ca57bc6890d1e19ba573c6a70c591b0e0bd86a303ee11fc79e87b50f621ecc3f5873d0c86189c36182b103412b8623d8ee09543265403f88be94b305f44b5497b83ee06824b5c1f70345258e351903e910f1a8c0fd8fd51ad91f4626684cb092a11fc549470d89921334265896312f211ec4bd46fd9d2a2e5237bc7eb0c411b4614781068d9f106c5ce45c1837a192a2cdce8f0d8d158e02481bd03d913c626684cf10f513be2978ebc881f030459041ed87f20362060c0c103da06fc26484cb096e03040f6840f09de13c2207c1bf0096103c75680d909e6005c76e44f1899a133c5c490a306d913be06081ed06aa103c26484cf07d1103e21881bf072e04441f5d0b51e0107b60018af2818b083c28a908e81831a4434580c10cde030400180c51dd22bdc57d865715f903160f680c1018a2eb21d9c1e30d160c82062c22509ea13dc5e880c5176e2d8c2e38a62818b132426584cf0756031452c83b31dae171c23d8efc87672e6422b8ba4818b132c5ac8b6716ba0eec06241ed8182000c5d686910d16133426584cf15ce25ac5948b250a2a2cac33786571d2a2c6419485790776221c4448aa108ae2c7476a8b0d0bb613c4776859a8183000c06040c588ae2a82060d07915e5000e0018a731642030459d8bad1762000c06281ed081e0ecc5ce85d917690ece5bd83b3169a0c942078515041e15ec5ce8bb508321f6c3a5845b0e0507b61d98b4d018a2eb41f585d717a207b45da43eb818a2eb45bd83eb08b714e429b8dea87d714545d483c500720c942bd820f09e21c0c2b186d10e9641dc24e87da83db15ec107851503da0c940648b45174210642ec86fd0fb507b62bd820f0a2a2ddc1f58b7f06560f1c32b85d90ac50326192841f012a3bc43ed40c5817614cc0f684c903c6133c68c8d688183000c5d6845b0b82031459480c90182343c5d240c9899a133c29c853716e10306060851b0416132c26780c90aea0eaa060c09f006e146c26584cf0d9e1c1c74481b3048a2b845a380431e4a03dc0608197075a0fe600f814681930cac0648702818b03141fc8b0887f7015c27743f98b8215ec04f8003018a00dc5d6851b0416132c2678d0f075a0eac5ae801709fa13d476e8b550a6e0fe41e383c516c63d3c5a943f98656133426584cf146228ac51783fb06ba0fe477a46d38eaa1b5484945c180060ecc0628b4888b729cc00140c5818a000a1d2c37707d103262ec8bb8818b1a2c34a862d07661a5c5d680050e1a1b4c0f6828304a200dc26484cd0996133c1d6809d07de03dc060899f1336265c4cc8993131223bc35181f702fa0c6c07180fa80072eb40628b210006146c01b80c9000a116c3868753081e10c458140c9818a2c8400183a5006e2d645b385790382032404d43a5975a34d401b851b081e2c0c3aa870f000a2d820dac127028d001601b81b48007031459083a500721bdc5d680390056103c59f8003166a2e445bb40038056000c21885c11675000e28a8039000a000c5ba8b5307d615e41df907b0fa21c0c2ec8b82970314cc78b4b3f97022cfa1d2c3a5171a2ec25c0cb81172310c42e04b8d818a2c8426484cb038219b425d46f79a6a2dea2e0c53306a50e961d28b21018a116e26484cb038212da1d2c0c90af22e52064c0c5164210c420b8bad0a2a103c0648b9116b22dd419585c7078a42c43ed40c9818a2c842188417175a14542078477017607b426481e3099e02841df8b7b16061f3c37b874b0eaa171c2e080711d4a1b545ae81170e460e9409080c907e2116c07080fd072e06841aa8f610de11bde1df80a10a2a2c0c3e7874b0eaa171c75286d516ba1c8c1d281210192116c07081f50ded2e2e1bf87b896e714e402b824b045d06ce28d81b296e32e3478e8b46962b161c139440f885a103a581cb7b172a2ed45ce84191a39166e2cd85c7161103160628b2092d7133426785390a6e2c0c78e8b148c3325ac23f8aa4818b2ea40628b950c32345434586950c5a0ef42658b9d08ae2a7a30ccba9018a2e541de8d15175a13342658b71176a18645ce845716e62e2c54984db09962e2c16d87b50dce3c7c4914b8b83f6) (ReplayFast.packedGroup 6 0x389c58180ab0bda0c3c17e80d9009217722f6c2471a7d15de295831d0d1e1a5c34486931d62343c79c8d4b216600ac2f98d731b060edc40140c79232297451b903914a2031c189831102b611dc404445991de267c14889931336265c39484c7110e2cdc6c78d7320ce360c0ad8d430f0a176420c811f08b2100a03dd0a31b1a159c66f86a10a56153c1bb82db0a2616bc5f082f1071642ec5b185bd0bda0a3c4068811118222f426285fd166e2fbc6c78d731af6189403d85768bdb20ec41f88a7132e264c0fc84c50bfa3aec59b8d8f1ae635ec31280790aef17d42f6835b0fce0cfc3df874b0aee1c0a86cc995218f0a3c45f50bb89ea13cc2df83e31167431c145828f11653ab63ed809a9d4f0124753471585b6000427a84f321761c54038857105de02646c685c91d5a16fc86b83e52125435e481828b11dd424e858828b13ce424c4fb50b19316266c849c1591f6d3ab62b880990d1e1a2434b82ef0ff20c7407490d3001e010c7d98ddb062233443af81391d591d7e4a6859912b91c5685d80010a560c7427a84f30ae20bbc38a8d751b1a1d7c8498dc307b6042c2df8b3506da005c85881648ebf0c7427a84f3131e0a2c4f5875f1c4e2c0c18890c88ebf1a3c34b86890d263ac411e8f390e43003485947158a5613d427990992126370c1ed85bf01e32cd41b6801701e205947d9830304fd08be390822e8aa71c543af8552a1ab16f41f650d3812e1a5c00b8f03216342c471350cd859a08f2864ca290b322872863c8a7051a262285dc001214542ce05481ad01b142c61818fb2a14b1cdc82750a39b1a171c6c55099931e0a3c45c509397de35cc1bd8d7a8ec70d5c7b684430f2a1d8a317c9930c5e263a3b3c76709b5410e0178bec99370c0c0598fb2980b0c0c139462f86ae265a000c6890d2614b46028001193618bc530891705d638d278bc6a31e2d326e296831d193629844ce82211dd201146ba88c7051227e42de904300fe245a821cc4d0e2e0fba64dc52d09ee0bbc68e82211dd2003400880451aea326a38bc68f0d12410a000cc050a5a13dc3448693000218bc1908f4d04021c5a631c0ff18d11c5e1108ee919be004402780450e2e318c453889d11460ba409c8d0297c3227414788ee80032f846028000a1231a5c15182a105fe04ac0f7508f8382026a83dc0ab04fd400e0e1843c9d5b242c2cc891a9b4704e48314cbf89b604fc7a540018a5a13dc68e82211dd200340088045063a368c6ba80010e2f31345ef85f305623b5460f833986220a92000cee9044201146ba80110a5a13dc631889d09ee14b47748221002201146318d75114e0a2c45985bd010a00042fa85f3117e3ab476a40018a5a144c38b8cbf1a620f1409f813900023f8c19c4c63851e03fc65f8c630be60a946ddc3111341368e27b831d1aea337c1778c9b8546326c60f8c4d05622f7a66fd0031191326e27b84f3047a0a8c63180ff114e091c6dd8cdf0562368a631ccbf18c60ac464d4c0597c2171c60289170b8e14b434986890c5e2984816907b194a0c8452d82010d462564844c13918d141ee2e389170d1232941908f4d14b607c410088c70d46256407f90798272136c3da87b30dce190c0b881cf033941ae0a98174980b30145f050438bea17cc5238bff14c53f064ac830f142d30162e385331a3a26741108ee90492097401580451f82298418e8d75122e231c14489f90b7a30142fa85f3148e298c756c7db07dd30162898bcb180230c45f183c51a1e04fc09c8341213230125f0cbe11d5940b61758916a04f0bb448b4fc98d1e1a242f98fc914c5330634b81bd1d5d2f866608be10a5a1a4c344862f204e29825f0ccc109e62f826bacd75201707ac08b4f1f94c60c4c4ac4bff896219ba5f0cd1d133a0884124825d001a01146278bff1e3e2f82660c68919823d34296900aa04f0154807c61b1d01402e34986890c5e3f14453828d131216f4802cca507dd3fce19081b701ad3d665328f59119120264ad880914313f5652585f314913f263378f8d8386035a77dc12d0829330629684f31dd208840068045063a330411d8efb1f1933067e08ee904420034022831d0022003c27b84f50d1e1a24349859d1f8a330476a866f06260c4413982a51f923ecc0f582d905e13f262de868f0d2e1a24349827d0ff60b3479c8195094e0fba7e2c28f0ab22322660c99f114e17cc66080ff189d3f062968fa58d123e7e349862c9f1b13d427985bf13120a344538f6181d6045a77dc25d1df53c7e1588c6b18413c5e6a384da9e0b04fc4a84d85851e228a6bac4f509e62dcc08b897501d216fa065c5ff0c49031e0638d75077635c2063c3b707823612000c0cb0002031a768c0331da13c061c7859580c6165277bc39501313b460448ed10f713bc679584da9ddf17cc5304edf934216644c84dbb9b76091c6264edd8272245a76ac9a1051e232a756c52d1cf93a6635085ff1d1f173431287eb0fb1389e074827e9be30e6c4cc4d6f8f6e1f1c2e64c739ade35c41df8c729adf0f141db8c749adb02ac06a4b7383ba079c08b459b80660dfc02b8b730b3602226b4c1111abf010406a4d3587ae38ba697c15b1f6d1f3e01c87ce9a570f6c77b4d0f89ea13cc6874d1d809e088268ac1ff022d1b363f386208abf015c3a587550e9a3a3c3668e9d0abd343e13d823b002e)))) (q (q (q (ReplayFast.packedGroup 6 0x285c463868903f2194477c8a610be61a6c35e8a47027e05da77cc2ef20b2282c5238159052e17dc09f900902d9194646381f914b61a7c7f9906d14c107260f8824f049a1a2434981c90ca2329431890cc9b4f11dc5864651851e09441208d85049e09345f081390ca222d417790cd19be1a840bb85f30bea3b545ff88be8ca307cc09c815902da1b8c37287350f8a0b0482782c5055e0a5c4608679116e0c4476a8ef908ee122c24e88c3117e10143284cff855a307a0e4c1f106263b5434e828f0d120804190830f049e0904128824d09ee2f8486d8cff19be17cc6d381778c4e1fc4375817382ee07240b94da7827e1af445f4cff916e0bbc82c88b5054222fc14b85f7027e308c6d38f2519fd436e1898ed50d3a22cc46281fb1fe6337c836c5f320da136a7f9c5bd1fe5408e0fa8497203e38c43da87b301fe1b9c321902298c7073c0d041f18d12318c652832103e20804453899d126243847acc0bf1321318e4ce8f5918c5417633a899898c7361445381f505b61a4c477813920ba0bc44cf8c6321b617cc2fa8ed517fe265286dc99f0d4223bc850899702ce43a404d8b0d21a710b42274c638d4223bc09c88a703ea266c63190e0a0bb22cc2de90da9eb326741878313063a22cc2de868913263b544c6869d21c604d40e081ab1eb23dbc4cd4f598c7a23bc45382db20ba263c8698f590be64372871c3131daa1a7447788b30b7a229c187831d09ee1a2487190e51eb217cc87390e998ce34cc07f85c717c640bc69850e791de04fc35e8994a1cb2634177905913160a844ca82970bee04fc67f50e3931a18f445381f91326266c7f98f590be6400423b847d21ba06244cc4ff3a1a60fc2087c689021e3fca870c68f0d12229c4cd88ef027238c476a83110cde263423b90e2821f043c0004fc98d1e1a5c34486931b063ce2087d0e1049e090412888b31d4e086c87290e712b243a45308fc9021e245c09c8be2a1d3231c0fa82db05de282c087891702b204e40b68be30dc60abc39a82c0a1cf0c7475384f7062606b48748f591f92439a874c1ad061e0c7417782a1021e17746bd50e5a1c2093c120825109ee0a3c06b88b3063a086c189830f035a3b548728cdf0be6439e0878d7b989a35ec60050e5916e3a9c17788b50542043c14b85dd184543864ce90e101ad438e0bd85d49c63125c80f8e31034d43860e181ad061e0c4c45985bd114e264c76a898d0d3a18f486d8cdf0be62f8486e90df961a266a86ec1f90d1e16bc8089001073211f423989988c3f171c30f50db87da434e2b38fa4a19b36141478be119be231409c86a118d136166c28930916722cc4ce88c7051227e2841cf1d1d8e09fa83dceb700da16f459a502780d208f26a2c2b11a893cee2528b0c9b0f06140c783149aef35dc63c83b91b0d1c5634b8693012e0bc400c8f031a6a1c5278dc0e9063a35e4869410f80823c6c0874eb780da08ea5f2cbe504922fc26c1c069219935ee34786970d121a4c7588f388bdb17b45f74d738bfe3adc3f14d4b80ae3b426a1c0ed20f5326e2ee8bf497ff1a3c3448bfe986717d409f8d288d7717cc81f41db988630cc616418183ce326c13f413d8be61a6c07084c703f218843f887e70dd61e040ed90730f7e05c40ba83d10236028c31d8139027a01cc0c086ba9a73064c0c483149a6b0bfc1524d0f83f617fc0ac86a309b61ed466ac6e70e6e1fac5ac8171056218825f6cc9d188503c62de80f0857b342c5958d3080f704fc2fa82bc800301ec000899d10222984813805490231a2434986308ea71a24349863484cf1af452341559ffe293a005c69b0be61882000c15500f600043a9902f000201ec0aa800b09ea13cc408826705330f8c2df4267800201ec0aa800b01ee1d4c4ce827505260bc4394880d1d4209d4530899d10d2343c1638d8b1b1a35346b185550af6099c14c80c490231d4c530899d144a15746c547cf801e005c04b400b918e2674144875300162032087c697008202440878f42801716bc53089f90b7a2904463891705e20c7403882db10ca21a427a86971a1e018479282cd04fa02440f7800f008e01040058a5b161a28d41d781b118e6256409c8cd4801735cc0058d4c8ea70c744ce868f0d2e1a2417787f9122e204429585670132363407b87cf04ea03a414990d30e5e0104021875318ee33446b9813f0649204634786890d2e0bbc3fc899d101b362c1248d3e8f9f245c50584f709ea13cc34b85bf13f203ac11590911a720a5c50b830f12b204e466180431d5d1c56030805f05b1055603d800102aa0c744ce871514c2245c29584f50f9e35d451a8d351b0636341db8d728f9f16bc463807f05122fcc5fa8bed13f21c5c2fa8fc90b7a296c5de8a410d461f3c8084715933a159c38a891690131a8c3c2c1fb09b505567d28155122d1726006908286873cec11e4155933a29842e48a250f0a0d0a005c6a320324044634815502ae1ebc052803d00150d0e29a8bf5068617d4523478584ba362a38aca25010a2fba2e4c0850aba2fc203dc00100f61a247a68ca5214622cc2de83f10ace01542bbcbe105d6337a03dc0010e2a428c1ca807a818f2314147899a80f7428c18e84f500f635d41f383e3071642ec69a80c71b19116681c8a36818f172413a80f70ace14ac2a78377063a0b6c27a82f116c611640638d8f0aee) (ReplayFast.packedGroup 6 0xd5c718821f0f36072c3bf83d2843f056c718821f02e931f60fd8c7c9e4b026c619479f82b20d5c30184430f361e7c3bf86ed1ef2072c0ba4ef99a1234441bc8d249dbb0f4c75ac35516c538c60ad8e309d1f073c3fa446d82b22d620c6c47308da06347844e338d4636e269ac1391a6938c61ab85fd088536e60fd873a9b5f1a9426d4da582b205c26bdc6a509a535265948cd29a6b07cc7b981709a5b07dc681c4951ef932763508e8e83b732740ed46f58aae1bd267fcd431bb60362670c12302d133060248cc099b70c240f74cc98bfe0b943124c7d8d4a35bc26d4c498932198a61dca4b1873124c5164c379886171c6224c239fde05c2000c4fb0001300609781ee97f33ad40ba4bcf82b22f263528fb6978f312c61c83bf178d2dfe5bf8c3b07722f225bfc3b7186d0d9e29d836692d70edc3dd4359806206cc1be805906b11cb635181751d6a1882380c16705ad0fc665283f08deb1a843f64513a16e1c1a0e4c5f10c4d055614b88b681f300fc0e440478a761c02000c00101f205541028d75008e0e541c9821b0a69011e289824104a208146ba80710d123d3427a84f30dea289402385bf1f360f941eb8a3514b62dfc385c2db05de282c48b8159168a3edc37186730e6a0b12023c2051aea04343448f4d1e36010c0238a3512d613dc34786970d121c2a37ac513048209441028d7500e21a247a684f305161bd42de83e507ae27dc4f68f9b0d4a1cb45bfc5711b7231f41df8dae8e5b0b6c177909321ad1bd6289824104a208146ba810d0d123d3427a84f30d1e1a5c2df8f1b001e010c023872d12161bd43fc82ef12d715c4328472d89ea08146ba86891e9a13cc2df8f1b001e011c021810d04361cb417785710a691cb634484f70d1e1a5c3fc90911bb63ecc188872d0fef336c1578ce08e5b04e4156875f1b491bd67138fb305fa1bd2385c2ef0ff2424437accdd055a3682289c2051aea01c43448f4d05b603dc289899d0dea42ec1f38275133623bc14886a50e561c24744803b18d11bd64ce80710d123d3427b84f50a2613cc37a85bf1f360f944cd86a50e16267c477899b05b6081434990192162054c16c89750e2f04bc69a470b93361a9416d82ef212623ba37ac6891e9a03dc13a8f1b052200ac39587091d11194673e8cb7078a391a30fc12d082507267d58b7e834703340d681c8830f05f47f8901c83073114724837b1cb5055607c800109ea13cc0c182510482093c0aa83e50b7e061c34482051e9a13d4279865106222c0c30f81a71c4e0f9c00680491992068c11e4651830e1a241028f4d09e60c5430f83e7034e00340248651047a31ac0d1c2ef0ae2068a328ce27179e0bf41568bf8834f036485980ab1f92389a0c3c4f509e603340d681c9034d055605d818714b60554189831112b2285c0fb871702f63eb44b54155830e296c07c800103060934531869f02aa25640fb80bb1dba38c20aac20509f213d427985af061e033406781ad142e072431e85bf12ea057c2d481551415061e07c80010306093c05d828b030e0c4c1888651128a27dc4f689e90d4a07dc24a817b1ef9194627a8689040a0c4458183131e9a13cc30f8e271f9233248598049038f086c2ee8be3055a308a0d1ccff17bd061e0c1828b0002093c120825101f213cc2d78187034625144fe89f713da1a742cc8d6f203d068e34482051e9a02ec27985af0ca2187c0e38a5f14721a940fb84951e7a1ecc32181a3034a05e415c8d7a8c3f1a241028f4d0082036485980ab1f923d0a0e3c4f50b7a38bc279868f038e12f425d8d3908ea3f242168bcf057230020e3c4f51c5e187c0e38a33147e19d452941c78176125c0fb8e310572071a328c95712ba1d7c4a686a5092617343ef87111e7a07ec472461f9a7211ca0c3c30f019a06b40e181bd039227a44fe89f7030e27b20e4c2050d123d340748fc91bb5071e0888c48830703e43448f4d133a02ec07c800109ea13cc10281c9126219444cd818313420c4458181a701ee144c27982751c4e0a447e4872b21661c240158e888307267407b84f50a2613cc0c18e890e161cb41488275034f0f942df41838fee0b6c01d8183133e187c0d2c1a5038e069a30fc5f30d3a1bd437c87eb0ffe32f433186790c3d1fde24f8990830700ec018869d05b60bbc4c588ef03e605640b686e50c861f140c189908ca302ec000899d039224c435281f70ca20c444c6817b1efa1c5e347868908ee19ba328c0bb126226840fb88ef03e304e471841c9861e0c4c0e181bd131a26844c890df030f166434e863d09263e6432f8d2d038e1fdc1568e328307166424f86630572069a087c69702be061c0f78fb3030608cc01440f98002043c0e481f1049e0904128824d116616f427b86890d26231c52084c701c203e4652832114b6077c100891712b204e48118ef914c6282c18882d51a92340c5eb839507e103e60e481f1049e0904128824d0ca2256446388b30b7a29047928a5b098e245c09c80f914c21c5c7f9867302e63ad43114ff38e2e05da07cc13903ea0bbc505815902da03e437186e5142e1cd43e28311058a0b0453186730cf20abc6d3865c9e4b0384263891702723be450582ef14c21a8c6344ef983ea0c640ac816d0dc61ba437387350d8216b43da82c5020219cc0cc8f3c8ca322cc1278251049a0c3c1898a63122e)) (q (ReplayFast.packedGroup 6 0x3c7a21fcbe121b21a24349828f0c620b6c177843f02b222d239dc1fb0b7a1a244ce8993114e36bc3da87b10f661b9c3bc864316320d5460f899702b61cec1908201126204ec2488feb02dd307e344869308a2054c318873b85b61cea2bbd09914490a6e2db85bb0002046c14d828f10ce21ac656429b9026203c288411b907a2104656407997c216dc2dd85bd000216bc66f86a30236264c453807920222bdc2558df11321046e0fd8cdf1aea1ed43f586a305da046c871828f1f8a23042fe86248237337c0fd8d750f6a1a8c17689a905360a3c08d429b9026203c87088b480f32f840fd85bd19be35d43d887790d4613042db85bb04ea00042d78693107a26744c988a71082268458c851106aa1d644cb85fd20e626342bb888707ea1a3c2d7869300f20a6c2f44759880e112a0e4d0e517c200040e4831304462ad404d8d271a4a33442e382511339072606390d90d121a4c31681c8887f07ec21f473b83f6267421fc6a5197d07265f081fb19be1a8c6ba87b50fd610fc39d82ed0392293c53185f1207d1cee66f8be103f626744cb89a10bfa15dc3ac443f83f616f466f8d750f6a1fac35182750b5e10fc17689a90392282c4638a4114c62d8c070848f06aa2d4a0e4ced51f8a072221fc1fb1aea1ec43bc87b50f221a8c21f899d1326229c4d08b19091e17c41aa8c1f0e76262c22983f5027e109a872c5b70002169a871c8c7149e01fc81e411b90ce21ac08d90e18a2243762038ec497c32f8448b40c7818e296a66fccdf14c12d9e5b382591811436686c8a46a17717cc35190ba808f011c16250db8bee050421346cd8bfe1b3286ac5f50be6274a867c5f51fa905e634785af02f22d344cc50cd891a123c51c50bb89a642de3da87b30fd61f143108679197942c61e38ca0a12702bc1384aab8bea2aaa80ad01505852e665c88fcd173138c64c9899f1c62265a848c17b12f524e609f8938968b05645a2508983f605646a443d382ba0f4a836c63b02fa19743c9c6fb034110a624c8337027e17dc83584290f261ffa835c4990bee198a7bcc5f31ef10f4e1ab860307a5408e2f9878ca0132fbc1288c429fe705647f84bfd84a209045fe4ff18d3e3eda7f7ca2b043e28ba7d8c1f31d753e6e2ae83849e630974782c24f1b151e3634d849303f6400433c878c9a830974123824f1a81312634d85f118913a3e0fd87590be219e45ea44af895e3e426dcd09f0c411cfe2ff84c30e7d1bde37b87fc9aeb1a8c26d46cda0e61b326b2c7350e7a0b0413b82f69a933d2c26a4d4382720bac3518e8f20c534b60b382d89a5704e480f84970f6a1ecc373864302de073c4bd4c57849e334a0bcc9a1131a262c4cd89970c7a1a7c7ff400182f2000448b4acb82ba1102000cacb0001241e6a18fb2800305e4000852f18ae0c4c188866d122a242c47289070d4a07dc24a817b1e7a1ecc321897b1dc604d421e890e98af058c0004973827204fc4b94acb9e86000255ecc9b01fe31446338abb855e315a55ac1391e0905e6000816302f23ec400049a982b21b9c3f5817504ba032a08dc8c7141629844ce807f1c7d01e60fd86a509b61ec43bc84c1114e20ec41f898b2022038458c831902b238fc6dc86c1008e016c83180790236028c867498785be343a341c68316b11cfe18c873e8e2b3cc479e429993361a9426d87b50dce05c40ac815b135105e60bc88b30b7a0fbc0bcc71507ce1a247a680010a521a4c7cd871509ea13cc14c80e900021a24102871502c619b418883131e9a0bbc0bc82db0a5e14c429484f5130e35d46608b03087a389c1638c9b0b96278c61989ce930f1a5c038808f1a562d8c757843d156a2b2c4c38abd0efe2c7255acc331576056c55a4abb9866406455d4c7d8d46278a2e5c25d049e172a4a1ca031a1e29120bcc689000214a4349862d02f11fd659485cb9a9235946c941798e2a13d4279829901d200043448f4d05e2058c1028311062614c4294859309ea13cc2d78d2d1fde167405d8cc11606389c1638fc918fa326c0bc85cb04ba277c4a189c5092a04e43fa4fef9a5a1a247a682f105b601c46958b631f77297452886a51a5d34b607480010d1208147a682f102c619b418883130a5e14c4294859309ea13cc2d786a11f76167405d8cc11606389c1638fc902f231f42ac843d1866273449c8d2d1375326e0e38c9a98fb31f46a4813912ad3eee00086891e9a0bc40b1831305b6164c2d780711a562d8c3508fbb0ab2266c84489309f7731f464e85fd14993de632d86790c411c5638a8f7881e341ec0784fad8be6198a38ac0011e861c5400085290d261a247a68f9b8c5a0bc238ac715144a00043448f4d05de1c5416d81630626267452d8a6112b202147bec6a321111c5638a8f79a1aa22ca74cc5571d311c5600085290d261a2431687150002289c7a180010e2a164c2d7899f14ba156c63e47158d123d3430a82f100023d0c38a4d6585620ae46b247158e2a16f41f44f738be6297a38ac4f509e616fc5f683e50e292fb64c7828b13d51c5627a84f30b7e1a247a686a10c2a081416d80010b2613dc2d786930aae31f45f680710e2a3e6c00885cd02c61f6418983390dce255c16c81f320d52fb6297852907b62fb27a1cfb102c5307e2a9804697e30c4c0b1479b97e20abc60f477f827223b20eec1dd08e10f4e7dd83d2843f) (ReplayFast.packedGroup 6 0x156435081810d7a28847d8894a821f011c039898f121200042dd856d044601c414c859d0272068c4a540c78002011c14d8073109e32b42dd8689040a03c4512856d00563d34349862d121207ec352898f05b60bc451385591aea1ed43f586250bfa2884203845280e7011c1f3802b008e1a247a685bb0d2601cc48b899d14b6031c177810f0c5a10fc0d18959027217a2063c001053621ac65685d704ea03dc1498729122e07ec2de8a41098e267443488650d1208147a682db044603a42dd85af0ad60bc453086a3011e060408d8a4f04f617f40ad8ebb0e5a410428b855504a21b8c3818b371a9a15f43df408f933a245c00082230b7601c414c859d0272068c4ac40738056011c14d8689040a3d3416d8001044603a42dd8693018e023c40f8915195a1a9410e82ef120a18b4039843f1222068c660860302ba23941ad8391072a055c21c435b83ee091c162873912161c4424a8f3c843b000414d881f195a175c2de890d103a0b6c11180e90b7609d42d7856b05e224640c08559122217f408d8d8b193a09ec78e824f043a372472c8c4306b604444028cb6811f1a247a6808f05de043c00082230b76069c1ae85e9027215dc4ab435d8d123d3414d82db0d4a31a409a8f23195a01cc7338fb68537085c10a8e26834f1a3c34b868920121fe408dc29b1019043e34482050002088c7a685bb00e2091c127859d0346069c006823d1a7d023e34482051e9a0b6c000822301d216ec2b582f11e620604804808f023621844318a5d149a15643508ebb1b1607cc12089571b660c4c0878d871f91046e79886891e9a0b6c35281fb02363eec26d85590f6a362c3f582b9026d060634b816716c63b140f7832f080e060410a8cac82371a943448f4d05b631a2063c02b0d12011c7a682db01ee16ec2de8275000223bc4cd89930522046c0fd86a50e5e1b2c06382ef00e6399c7db906300e204e42ce81a31261031e47782db133e0bc406390dd132d031e0fd8d750f6a1e6437385fd02b6110c80c817106ba00bc044402b808e00ac06383e71449031e0158689008e3d3416d8001044616ec06383e70ada242450f813f053217747d28a268bbb04fc2ac86a102ef17d40bb4389956a243c0a088e4818f00ac02383e7131d00ae34480471e9a0b6c00082230b7600ac063856d121228945118a1f0d4a04fc14c8c68818f000411180c7122e296c523813f071217743448b191e990e2648b813f0d123d3416d8001044616ec2b58a6105323a3c3518fc71e3d055e2f58c9a818f0e2406380010446055c48a813f1f4a17742f4c39501d208142ce8cc117b9177610280e900e2093c2ce8cc119a10a6e128829a82af1a247a682ef0002088c3498fa502ae17a407482050d260e541c5859d188e112c66085eb0bb917a6123824f1a7e0e2c758845087131a247a680c705de243c5228a030d4a05641c44577834610fe1ca859c871307ec3448f4d05b616ec1c44299840a03a414c41578d4a1a247a682db0b6e16ec347869302ae1ed43cc8737087e206c40f890512221444301815d0882393c1fa82950bd110fe3448f4d05b616ec0fd8e6707133edc8318071156a068c2ce40c78d123d3400082230b7615ac17880c705b60e2448c8a5d027e1a947988c6887131a241028f4d0002088c2dd85591b1609046d98fc9058e387c1568d250356026a063c2db149215640638d8b058e0a6e1208db2853301c4127825d0b3a330466941c98d4215642fa81370fe21fa438886eb0e62055c48a813f00f6093c0b941579b5e35ec79481fb091e2394189891a818f243c5228a4903f61a8c2ac84db0f6a1fac09b8fd50fea028e189809a80571a2402382051e9a0b6c07480f704ea1a5c4ce88ef1336265414886a503f61cbc09f8c690d96418c038815302ae16740f78089005642ca023c5bd0d122f84023820901461f6c35e8b0d08ee129406381c9118e290451a8a6312b229540fc807f01c218ec05f839b0f4a1e9c08041c9851e3b546c288bd117619d446140c7933a264c4c889a120ba24c2051c04717c215dc14d800121b2028c5868f430446423c7c680c71f4a3bdc1c881c9118e01fc09f8c9b17c6179c68f41c9851e22ec09f81999a4e41a463040c78002088c5f0829b114e04fc7d28ef707222af42f38d1f1a51028e86c8047194a0b6c5f08cdf21ca028c06388c700fe17d409f81730dca1bac39887f100f6094409bc6270ce6188a063c0a317c216ec000856b051e3f145868e7d11763e342cc86511daa3d3c1898ab51a49028e66f8991133a43645f080a31daa0c4c79240a38be201e62cc8e80808f2f842bb829b0b7a1a2434980c7098207ec0e480790c5a18c416d82ef008e01cc0518e67118e2904505807f01c20c640ba8ff10dc61ba43738a630d8216b43da8313020213540cc8958814707ec352828f116a05644608daf1f6e1ed412390a480e71a3c34984070eb2113c2f48dc303d6058413f82fd053d011e5f080c703f616f414d82750b5e26744c988a7107620fc4c586a501c20c640ac8389132e0a6430180fb1b5e40447db8137005e028c3da80730d6e1e6439b8713008e110a1c4c5af0d26101c3ac835507123d045a940798392031c872807883932f8406385bb00021a2434990d9039215ac39d843f118e01fc3188b1983f60b6c1778a0b027e05646a48ff10922))) (q (q (ReplayFast.packedGroup 6 0x43c27f85050b7e0f940ce410f839200040878621141a1164189831112b6286451b86c103e62ffc0bd8a4915ee126c77184a70eb1116631086890c4e043c1028a650d3a15a451b84590d7a29944ad81f30272127c3118a5702fa1e4c80e4623894a13822b4c6270c4200045328683039228340878a490bee04fc2b48e8b01360c3c50c8459052e38a2310c10f0d12189c7a682db0392188c189830f0d7a1a8486786f902b217fc31086a10fce1fa439a87c516b20a5c50d8a131422166483546f980021a0c3138a03141e280409f84990b3215a40e08e848c47043c3448627040a188c3f280010c4e043c31186c106221a840e485af156a026c57b8569094e17d45018a130e7e290a311c10f0d12189c7a682db0392189c1f380010d061a842d7862302b21be40f981390e7605c42f986eb14521fc42ab80ca8df31d7c37c473b8bfe05643508db902721d7c74046f99d32252a311c0010d06283c50085f300f115a669985c71a620f9c2b4410f8d12189c7a682db039200ac34785af021e1be4189830f0542188c4fd8a5d141a299450c86a503f6056431e82971ffe359452887b1169a414c52b46238d12189c18783131e9a0b6c01585af0d42188c35086890c4e0c3c1898f4d05b61a3c0fd84db1a1e1ed4507873b0fd617cc5a6896314091cee50789ff140e17cc31e847d20011be608786890c4e3d3416d81c90002067452e895b141a04e437c831114321cec0bd8477095625ec3acca570de21cf480647478d4a0a6237cc95b027229743528a650d9b125c397440793ce0a2c4c5419d8d12189c1028f4d05b60724015840713ee255c50481f302b204e43668311142a05ec14b8b590e721be43758ba1033a05b451f80bb00e23d82366c1c90d12189c7a6840712ae04e450485ff02b207cc35082db1ee636e2341c5810b49101e34486271e9a0b6c20386890c4e1a847a682db02721cbc24a8a010d420a62203cd0f128d043e34486271e9a0b6c0e4802b0b5e043c189830f0542101c52e8a4914ca28642fb863d17a9101e35084070c4727dc50a8a0914be3dcc18d82970c7a05642ff8b6f0d05101e0fd84071496188c5074407898217cc7478a030d9a284a087c6890c4e3d3416d840714ba29244ad86a5021d101e35086890c4e3d3416d81c9080e07ec3a389510c46251a3a3c6890c4e1a847a682db021e250a203ca4512ae101c504462382b2188a365cf2b026d07260e4862700561a247a682db0d6e1b2c39483130e261af401585f30dd21e34398c991051627b2365c1c900561a243138f4d027207cc35b86a1040a000416d86930e8e1ba43608bff0e2617cc36590a10e62059c86984e08e8f04e40f986a10056000439687130e5e11dc39dc6c115ed1cc64f9828b132d1cbe0f98f3d0f6a1ecc373864318c605c2396c4970be61cae85b8f3c8e5324c414589448e27268414589fc8e071e8c3e141c98c4e00ac34482050c5e1adc0e486e9027e17d4365908f09c11b2e1f386ca8ad314f42b446e993360a2c4fb46cb97da15c42ab8d308d8316042d341c98d4a3d3416d862f021e072435bc9fb0516267a0e4c4d11d1e07244d083131261043e0fd8139021e124479481cf1e5d18be4f8828b1329189e01588b28c4717fc1ad45e98d3617c431045d785b632922e5cf4902dd16de00a802301b115f66848d1106f62f722bbcd270b8e34922aac5c71c9110fe8478b0c880f05642ff81f306b50d762fa8141017e319a1adc13f0bea36e214cc15903f60b7c6d1429386660cbc225429184320ccc2f3851084f7206c40f8510843f21844318510843b172c64d41a383f635d44d487b482ef0ac46b1410f83f604ec7a58f2881e338d41288d6a811f267c31780c71cb100ae00085bb00560ddc2b686890d2605dc7a68205053603c4087808f0c5a245c477855b0b7a243416d8001044616ec1bb856d05e2246410e86a112220d5c2fe8d7d0c4a093c3f887471ed9023e08785bb0d1205dc102802b06ee03c414d8f4d000215b434981a3011e18b42de8a4105b616bc1788a61043a087c52741a3821e16ec3448177040a00ac1bb80f10002088c14d8f4d0ada068c042827b005600040bb86891e9a0a6c2dd820506ee03c408781a3010a156c111856d05e2402408d8d8b058e35fc59441a38b760ddc2b686890d2618b416d85bd05e2267c10e80c70d42265c71885fd0f2a1f9c312410f8d1205dc7a682db0002088c2dd802b06ee15b40878917133a291c047813f02e61bac3f881a314c209ee17781a68347031c2fa8136821f00ac000810f0d1216ec1bb856d1f3d043e344817700563d3416d800101ee09d42d7810f0ab6068c48c890f0bea0a4c09b87f10e8e3e6c19b890a8347156c3448f4d05e216ec102837701e20b6c2b685b70b7a16bc04281a31e5a3c6c02085a716c619447f78a36834716ec2ce827b03462ad2087c8ef0522267c4ca872b018e1a842fa8709021e04dc03e87e90fde1cc43e3807b0b9a1484744429382ee000411185bb00560ddc2b68071053216740a081a311c909ee07482050b3a33045ef421d88a60ccc2038cac83032d8c4cb4177805616f40abc37707d9043e09f8176818f155c2ae899c80e73c140d3404786ea0e5a015c04701d208143448f4d0b760004349802b00e615b40638a23021e18b44c78a2512121a2416d82f1144e) (ReplayFast.packedGroup 6 0x1a624f2d0d513c90d46299835080c341c40148f3500c20a124f2c9d10bee279260fc215050d30067348e8308ae39d241fc6a1107d2ffe4ff8dde945328a46f08e05084a33ba5fec05106992fe62c683aa909f1a844274bed8d0a1a34316438f8a820e3c2b64be58a5213f42c18edb0ad52f8e02c85c70a2a097429b837d2159173635281f718dd117e1cd85b10d3a1664243863b0b9a1f7c3b4878108be2f860e883d093fb06fc4fe446d85ca11b25eec5b51f452ede2908bb6895f191425747018c261c025eac54d1d6d2d062638b4090c321846d745478a8e41ea5d0c3db166900862de833100421c0a54fce45196a0ee472f46d38da60cf22e5c1fb0b95186630c8a9e96df004400c809696b314f4295856c969b280c11589f0804300846564b378026006c04b4b298a7a16fa122cd591bfa09146cc4b1d8a52169a58ccd59157b380415c8cec957314bc83e4a8983ca11c2532c7ab0e9d29462448495157128a65148cf5083e33a2514c42308423792511c54704711ebe2bf8f510f5d28263528f690ba127a650489e88e572dcc389872a94431a946b78f3c943714f4296856c9433262c4cd88ef1c7e267a50ac1fb1a91283e29786c08b3709dc2cd4a099a822ff45f24a078a8e08ea502ce0b084a33ca2cdc24b0b3527fe700842519d927f6024842d1e8927a64fe8c1113d22f9a4fec9fd1ea634da4fec2570486366a12acc1104aa2f9a4f7c011217927a612b824517ed26a66078d99048635624bdcde91bbe0dec60749639bd2303c1be8dfc9287303c6fe824b1b3124b629e890d8a5215b2476cc0f1ab2095c6fe4869984a35ac1218da890cb392474084191cdd179e02c80571b2d04ce2f3813290c700ec5ec458b8b1616fa430c6a518a5216e23f8a88909f36bc2ab8c52907f155c2e9483b82fa11fc4bd481d991a377c6f78d59077203e629380f880fb01f40ba480d9bb237f430d8e00900b04ec58e47338dde12ea15dc73305751fd63518ef112c50be62c483d70755073e5ac81cf05f11fc6255866e8fbb07f43f84131994604c43ee83c7078639023f8c0bf1a0504f617585fd02b604f2118c05b04611fa60ad8bf9207d1f961fa8ec48cbf166432f47a789523e42213c48d084d01ee351807a8f2b0da45b141338266104a3c9c4a70cdd0d9e02d836682330104049408b8232022a3bfc12908651d9e009802101a51d7e2bd8ef48eb30c840ef82d68e8b1a5c0958c00834307cc0d043838ece0e0a160c15905811cfe2a283748e770ee4686470b8e1623b2396d0a30aee0ab439644ed806213b2398c2eb02f11cb670f85c71c411cae4ba83e88e531a94397471383be402a385c77f028224b2149c29320951c0e2c483ae8df702a405381ee8df304bc17f829e8d9b0a5c72740d98352036235bc5891c5d0a461488438834304e40d0456985ca15a2317c69b09263cf20d0c63b091605f40d046278be61a8c395435b82b617f4175835a8baf17f40ad909f0c4916e602f81688ad31a6c0f9813b07a717c42b442f589622c320e4c1f702f636bc3a282f4821f05642ff8cd480f735d42fe8d4680e7085c10a8219205500ae6c289588003189c0878073144a072448b802b13f201ec00086890d2626747a683d3148216e42b6862c87a70bbc505822b02b20214102831b0d1216bc26380e30e16296c82c84e1146a256425281f307a6295224fc311142d01ce31383e30056043c4fc899d00f61a243138f4d05de282c1158001044601ca1e9c39b02fa2d02039c0730a7a3c1c2df8d3f1b6e141415782b91b423a2c66e41c9821e245c52386270056043c4fc807b00021a247a682db05de26741118a0b0456072452d83e700e614f42b641c982b204fc0fd81710dc61b9c39a87b5058a0b0433982971e523f020d3c0e307a501ce039825d034d06761278bfa80f7067403d810f14c101ee0e48689093e1af40e485d7093e043c03d462389fe14142df407b948e0c4c1878a63142e18f409f8a35093232f43fe86e70e6605cc03d824f133918862638b910c7e1c0a24fc1c90d12082424f87e5093e0724104810f0d12256453181f30272138423b84a514aa05f431d81a183421bec65e456982b217fc6dc449f821e3c94523445986660cbc229885a8393043c48b810f03922982203c69f02721b320e4c10f14b6189c08786891e9a0b6c0e489590626298c2f9878d146907263448f4d05b61a8c09c872f092a28d20cec10f122d05e634d817882a307940a8410f8056043c86b417983ee1cb2087c10f0c4e00ac3448179033a1ca482c83130c5e1c4c398869d0b3210a424f419d840a3d341778407039218bc39884e1096212941f28713033a19d44fa828b1331072609c81f302b23d3416d817103921b8c339869d0e6a0b0c38982970622116224fc3e717d9072609c81f302b23d3416d81710dca190c3e281c90e260c44398849b034205ec22cc49f131907262fb849d0cc6166439841798056043c34486271e9a0bbc203815905b61ba435281fb03920c4c187871308b218bc39885990926309c7cc81790c7a127e14589e888b307ec09f848f1a79072601586e9021e00ac31386a50d123d3416d82ef080e0564394813920c906764c9828b13dd043e01586b70c4e00ac08784ff0a0a16fc1f286270056067434483131e9a0b6c374871320461cc20cec6270056)) (q (ReplayFast.packedGroup 6 0xf146588c5d0562325a2d0c5a11b622d344ca4d71861e1ae425d4c9f871a1abc6df862c98eb327c63a80391ae1327e01b803f193d36fe2a486092101368e5ea82449a630cdc1c04b538b02160c34c48f181c616d45a9489b91e20a3444d4cfb8a4e34c266dcd2919a20abc67d4587995a14442c3828285a70b4c66d48eb92e605044754da18c1641826b0cffb0e0635826cdcc79063e1a626b0ceab050110262048d5382c21d7a698c03f1f560cfa696d00f1cf926963578c00915f269414688ae9a1f182430982f099f3349c2128e80996732cc20c8cba99ef15243048374864b0c9401c8fe4983b1d7c1784c1b88c210e2137c58704dd242607580e5075d09be58a826f015e0a1212dc25b049a362a31ac6ad0c1218d245cc0e9050901d61a6807506951d7e304844e8b3f01542b58e348b2b36bc3da8765206d020e2ca8083114e021444e4083810602044774595931e22e403f890889cf184c69644679bae0ab467a413388c204ca20ec297201a354c72743638b3e0d92134c02d09cd083e2c684670761031605883d9075902f62338bf8816f0f542ca4009878a383c1e38009016e33ec5fe84311c3902de1df8e17001233ec1e38e1d07223d3c21884f509ee14cc78a8e1f07260e441078327077e14dc70d8e231ac6307405e85d9016e34c40628dbe841f00241df83c71c52083c01a8cf7023e384a107ce1919f2047e2188bfc806b430c1ea834f001a003c84683708013002471483bf04d2003c004834f1c2e430c708400984d2002401a83bf1c1610ac711841d1ac615e46d0811f07260d8c60d411f8a6e1474193809d023e176470b8393016e30746df8059041e1d7a134c009078e368c1348e1a86c7139c6e7426986c609a42ba8035077e0cac08f8d6100b2343c2bc8da11c2e145429b85911c4636fc2ec820f013e3bd26b0ce1104d20efc6cd82b91ac1366e27a84fd1c2a0e1c1a7800d06e20f5470b4d6189ea13f41c38579069e3584006845587aa0dc21b1c26909ea0d8a134c2690012382c2158e1a84d3366c13483639a323072134cdc906ee002408f8417077e38c402c8e231c2e36841d883af0a6e11541e68363211609a2718cdc91c530e1c7084dc98af2343a6d1c42b1c39366e2998d0f9ac6107615c8e228013002400883530a5613d41a6801f1b362e041df80bd9a1e387a004c41d1b4600246cd8b8107220e1c70f80351ac6386c05e8e108013366c0388b81026a164c05d8f5f06960d340048e1a9b47368c1df83c71b91382e1e38e1c9be30e447af441d9b460efc1e38dc91c36107471140bd841606cc195811f00b20d6438380bd0d65372670b8d971c39368e6cd8b810a0a13dc1a9834b001e0efc6d08d0f870e38446b18e17075e343c1e687249b430e4470f4d9ba06230726cbc4610825061e245818686b3095c1ac4d87882e026c51442ff8d3a3b6217bc26505ed072e21e826d0871042617f82a68207040c0e5810899c30ac46ae465f8d3a197a669c0570a320dfc85345bb81d2389c14181ef0b76409a30fc0f519aa187a600c2ef0c1618d2555c2e705d62712442ccd30bee2aaa441c55904c1220667081ee81873f8c06148439086221443f8883111222042ac85f11801361681c8a60983f13f427a856a97c7140427c856a9283140c27d856a8b47142427d85a28fcf085c60f47b996c62f5438045a19a4e392420d8e6e8af715ec2d0449792c22a4424b8a8a8af3014c2bc44e781fe2f8a272cfe50f71138e02490a88807047c20e82698bb2100a117c4e709ca138c117826889cf3a24289870709ce3a8413447418a36095c0d98fbf0ac1144e2898e88839f23f409c894080170b8414b85ff0c7a073c3f3800a839f1cd439e81ce85770aec3a04d3397aa03d4036448389061172400c4851c86200422e4bcb8c12112a3cbc7a30f2d2f0609f81fb02e12ef65e08bcb055e2ef23fec0411a65128e2ae84a28bd31ff43f585e89aff35345d34d7d96f2106420f8b9b08c22e9a1fcc00f07f135ce1728d729af7064c7d04d75880a12ac2004d378c92193428844a3810a0bb4251467f8a4634da251c67f039a075433b8eb88293004c012814883370e840cd87730f5a128a6b7cd3f167135362118b1e9a930ae459c4d47a10e0ffa19ec03907423b4c19e457f8e3e2e4a1d3c4c7098602942bf83a69a8313f42d347a9873e1ea42504d3f85722c7a69ec6ad19390e8626384c3074134ee20f8ba68943130c26084a09a6f106419f8f5b07ff130c26285d907fd34ce05680288f77130c26284190bb234cc3dd44a18cae1282699cf5b07fd15e6299834e873f131c2618579073d0d7e26384c506bd0e8605083a08f533a943d44d318e0e06ca687c7610e1e06ca221cdaf1fae110a3d7c20f0f5d343630586989a0717ec34982c504520a1266ec1f900fe34ea179c0b705e501b60368cdc99df141c27c85aa994f32846538379196d33762a68370848b046c1224c79860a409244bc5e10541224e6398c789123224444985f5112d22462fb85f3112133562f185df0d31334e54885f3151d33062158f94997f150c11e44d38d3e123c2fb863d1eae134a65ec6070c0a1442651c5b10ba13276304862c8243048475f872298df1abc7a64c6983f240a2320c5650c81319e35290508c83159c3204c638d4e19ba629cc0f1bfa0dfc6ef4c278a92) (ReplayFast.packedGroup 6 0xc3425a84e108ee1d9c349807303d603742d78503089e3b1c2da843b07ee016c1cd8873102a21dc415831902ba07d40bd86ff08b9016e1098215042e31d46f68ca91b8a36046d68e53013e090402d822e88771d9c416881710ea222c05f81f502ba10ea2dac87910622254446863f0b470e6c3c344b58d1213ec00986bd06a63dbc34787a7096a168c0e1885510ba00041cd853a82db07e403f816c8b57081c3ed45a58cc619c433040cb8d46032a2a4c0150d1a19045734547837e02b4325453b991237741e28df2867f148c19f450f8d4a41920d3c5b5034d14062f48c48890714043cb84828a0f0c5c35085068a171a842ab8d728a0f16c4310450187ee2b2a27cc1391075135e3558f4c8977331467282af19cd12e60fd862e88b30a3c7e544578f021da41cd8be11f0510ee0be839b15de2d0221ac0bf0db910061cd8ec2879f07a434c433199663282196c5230a3a3922011c5271999005600a80231ad2214c27c8507065a0cc41ad90af004f40ec0138e3d077e32821adca9f06b638f41de8ca0879717bc7064027876e009a1adc3b5078632aa013c3c5195500761dc8c8c802b13e400a8841004e303c00e82271ab1007600e850104a6090c6ec8d9906b631ac6e8435b855e3802013c84109f200540138f33044e06762f6824103390cce6ef80f91ab108c66ef83b71bdd087e2f98e0083131a343428630829f14ec118413d9a3e392c694841b1ce1034e1cd877b0eee0f2a013c0d3027a053c0138015028e0c5410f8333066235ec00e80e9050a140411e8653079e062427c850707ce16941ad43cf81d2087c14280151af206221adc32d066610e408884b91085087e1998331062a35ec10280e9003a13e419680150d2e1a0c75785b70b3a025c1f384bb086a04c42a3882917a222220a7c13d01a6009c0118507065a0054199831104e63e2410f84010956053c0008f2110b1087e18880230a0e09cc7c4869701d23ecc3558f4d040a009c28081951b0607ba0c4c5b70b3904f606980e90046376c287813d03120c4c0118507065a0ccc329830f04e63e242d580010876224422b413d827a03a401185071bb6087c7c4830f04e5087e0ff86930d121a5c3478f4d059a06c479c413d81d2008c2808ddb1e1a070c2ce40d38fe6034c09e835b1082087c25984b519de0cb4199887110d621644478864843f204c23b8549079e142c27c85070a02215c435821f01c216c414781fd1dc2316c3db82571efd0f3e0e184f9002a089c283832d0662169c05b885286b7204c28582bf004e0a8c41084f9002a089c01388191e26051c03f8c9a865f07e403f86d086471a84191413d81a604f43f9432381c216c414785591eb904f609e881e85ff0b3c11e427b83fa282209ec813027a0bfc7898323065e0bbc13d432f89f2005411380270626051c410807f05ce2f5c5f582b918510c8e189883885ff04f440981f908ee0cbc199827b08a60c4c419882105d6056c03f81750dce1ed426b8835096220dc2ee882e84f70c4c413413d9026152413d88711e26213434d82eb03f211dc197833308a604f403f8821108e0d6c31388450966212209ec5f309f20054113832f06622b8c61e8c3517ea082c191885708b20f3c09e427b90263c4c13d807f108109ee42082e709f20054113850b004e2094426886d05de2fac0e0830f17ae0a941568c1681a7034c409827b017e214a13dc84104f60a3c435427b8a92215c070887103ea21ac2d882ff10a5034e3f9881301a61524280850709f2142c10f886b03ea11dc420828f0a1613e4283850110ae21ac13d884101c23d5477040d3832e204c2a48023002a034c253833110ae217c3998852912705ec810487b83f6189a3f9c7f310f516ae27c8507065a0cc40de85aa911f16644294843865a0cc4199813117c6210a3f9c3130fe5115e1968331066628a46fa8e051bf2115c44747f389f2008c283832d002a0cc406a85ab8b561fca43dc023002a034c43d487f8d42156466e440186620ccc200487b89f2141c2d3832d06621fce09888528f0f3e3c7e687a48e670e6c05f8caa8a9316f4197833101ea0f7a0c4c1891ff9151e27c8507065a0cc43f9887e89e303d475442d585de182c16a81df0fa50b4e2cc8a08816f31cc6bb4063871a02dc03182d30e6603a404c42d385a60e3404c42d3871a02dc3c38dc302ce1524227806d09e234cc2a38f630f9e045416947339ff62cd414242d382ce1ccc169880a8e67366c16a44bd8e6612f2329c2050fa502de1c680b701310e0e1ea8348860f335420941539a720c1c77240b7871a194c05b815300e20d544c7899d133e23bc0fd838282a70e340318097008a054c6d145498a92184c8404653871a018c04b804502a62f5412286528fe7169c09846538ca60f944cd465393360e3403183710a9213fc43d80b700022dbc5ea84f10d62329434c82f109ce0c0415242d785ae18ae3438f4c87071a942ab8382891b07dc23f8714871f11ec24a848d12dd054e05b838d0ae102de6378c9f071e14ac296852909ee13d478083e5071a02dc6df8111021a04540318ba117aa13c403882db0c561f4c04b8b6f0546010c0a985a193da26441458a3482a71a6409886671ae20c5432981b108c612b40f781530b421fcc4878a47179229122d0c5a107720edc4498cb318fe09044ca45a18b42))))) (q (q (q (ReplayFast.packedGroup 6 0x1c16021848c8dfb0b3c16686b30df702cc0f746dd8ab20bb409b46d1a1922892367cd5d1c12095c60a46c9875e0eb42c684708bbb044c2ee406783de189c24640038006019a2a2c0030a89121e00184868d8f000c44b46c580062d4a183c003060d1ace0018d9a8d33000c44045bb800616ea34ac00316491a4600186fa8d17000c66a466f80062f922f4c0031a1914fe001853e8bc3000c2f045dd800617a2096c0030259176e00185dc8ad7000c781455f80063c2a266c0030ff1132e0018eda891b000c75741238006048a12fc0030d3107be00181ee84ab0b6c12f8b6704a911e60018cd51df5116e001806706e10ece27f84f70ad9078e3848e9d215503460be848c818313dc2b5400381823a7c00140c18006052c1d9800301821a2c34a8bad0c5a2d0c6f58f931dd20bc416380d081832d8400184791dce091c00181e3164200bc06084cd09962ed45b58b7b0a462eec22d814b175911e60018e9f15b1107648b8987141507a612481e881a3000c0f18b2101822b443638aeb04d22d3a001c0c116d6157c590812701a22ea40e085db15b22cec1d9908f099e02e420b843115e62dec00184790d8a2e245a1841d048633ea2edc0c101a22ea42af8b6b1642049c0e083b48abf2ed415c8b3a89930f1407c41e986fe157c3eb40c181820a543598e9f03d2030222dc45b06fe157c36787d683d30ac457284c9175a116c15882951dce3ba47c98b8315fa1b1c1bf83c516ee1d3474e81e88993052c2ed40c1964203042648f471675133e0068ff481830304264c2af176903060608b3a897f003411d4479899a133c2a08374883b2b641bd8b7a876b010c0a342258a8615b20f4c74916d1078e112852d018107164e3847d137d034606884c9146607a40cb81c5026a034434581e309961b2423f8a9d12461a947b8839c83d307a426480d1076a2a8c2678a850b62132c54d84cd152a071409a868b03c60c4c0b18ed7154e2b3434e81bd061e2bec53880030a9e11e419082db05de107453644798992132c54d863b099a2a5425f8aa50bfa17cc3e043b5876a034426484cb06263bf21dac6a5038a1a2c0f1832105b6132c068831318e204d4348839d82b641920f4c1c5026a03444b488e901a213244b386a50e1a056c23c9064838b034423b81e303d20e740e283b5129911e634581e31ee1103e0fd82eb0fe90ed626580d1076a11fc2078b20876b2c8423b81e903c60e740e280d10992259c09c8924873b2c841ce8477099211e4667866f076a3b5c36343b588ee0e7433784cb01a20ed2363cb6d05622ee2348c92b08fa248a337c6910d1619ba359cb6b0bb70ab459d447988f2132c26786fc88f32e7406884cb1acd103e09c8922876b28c423e8a38873b058c189811d08ee133426589ef082a10dc06884cb0da20846108849110b508464b2847912c1047628284f70b4d034606886dd1729034626484cf07d20ed45bd83910dba2e541da8b7b01a2132426783e9070e2e22068c4c9099e03441f4839315b103465d680d1081e133c26483ef01ee0d6459d40d1975a0df402c87270dba2e541de8477005e04d4194845b0992133c5798bb507de3cdc28b80f7086e2d84667825d16d6022410885db023a1b1c0688705073a1aca393c6dd172a0eec5d846dd94e61b7238ac52f0b4d1bfe4f085f313bd1b7626584cf1d2a2ec41e38af28da3132426586d112e2259c24089808da313242658b8d04822a2a364c7d10e19187e2de84cf0c3d180e3018aca8d07003c765467197aa2d8a109c3c71bc5057634e8599203502460be815c8037203c338801b0026024434182128ce319c4010469798da320c1578c948427086410984348d07206c03f883c8ce30a34433466383fa0412330c6a50ba510d65f39013180d01ae24a843480cf01ac03346598ace1594288464b8d4a3e2a320c0bf0f95121e2ee81c485770aec80641519fee045a06cc4050dde12ac0a840a98152036222bc4870b62115a2c3c4a509c2077c37742d389260b4a2a9c1f901023d9441f414f8aa6053a2a2c545184d005600a85868c7f00543fe4631802a34da030c01500c118be00a8e368c4f00547e94621802a19022f7c015197917b600a905a8bd3005436445e3802a32b22eec0151fc1057e00a815e8b5300542d44029802a00a2288c0150a2116de24385b10b321a7431d84570ffe19622dac4a91619118e2f18463082914366708d50896b084c10a824489171fdc661433b80720cea148c4f70521068e35181a28803121c200433d87720cf2241c6450fe10426097810886a3181457340ab815631e201ac3870069014e029835088bb005413a80211e69113e34d8f7883ef07dc38a429189fe0a4221dc48b20d9043e170810e87ef07dc695427983f6350a0d1c2e5034507c60f981f08483126c528422f85ca1f8a10bcf6321050576245902080e708ac13c872704c100864258215042e389c425807300420fba039c0f50b7a1f9a010c02110a1016e30184828043085c10a884b04fe41c40f080dd0d1216bc7fd829b0a1a13ec01084b509c2016c258807280b7212c14d82151ff6085c838868904fe078428684fb004212d427080dd0b5e016c253807390ce208c40780011dd621ba02dc50d004a104c42e84c3002613ec1a9884b053608547fd821720e21a24347827f03ce078428680210432) (q (ReplayFast.packedGroup 6 0x12d6164892488430ed40e08420812f24cc25a8b6f076a176c08a8043012e06ac2b547058246053234cc2f10d5e1c1464e8698896b176c1ca808d1266010c08a810d024600a425a883c92c30a8c0bb492194d62a344908bcf151516ee151829f0f2e1be431182fd0b7509b613685051b2d24ce74f8b18825f10e421e81cb08c2335a095c12f025607ba48ec2b91ab11c0e23284148bb7006c4958703076a08040d585da91370b7448e475f85ce0b7c4d547038e063bdc4958e9f0ebe226a450c7e11945226e17882b68ebf1abc4b447038e063bdc4d28099072625cc77b875e8f8337f44b989608e073f6458c42b7856e3762109c703190a084c6f047038e060f041e18c928e07380c1e28c8e8753072c21c85050752105229dc7030a75121e4cf82eb11dd073e0e7889b02722284146893288471f04147881280c31a0c495806088430ed41008486857b0af42108422923f247c09c895e93c3011476684ea90b71aac42d49d9983610f24b4cfa50f2e1e1a2c6c001101d16262c4858c92cb00043cb48d7882205da466c96511ae0a2c46644878356121a491c6ab04bd1c7e297871e8ebf248c6fe440b88161d7a493c92715462aa42038968856f0adc66382b519e926a64d48d5a8eb31abc3058758938b0b9c48749a999e20ae47044421857a2cac2108e8292ef1ab431647038e063f0c6494703876e25da107c703041e097a4bbc3bf190925ce6ef8c8d078a37fa4b7cf631c7613c24b3c03f12cd01860008061116525b627e84f50ad9238645d8991051e28d2060c4ff0181233e7008ddf083e37ea457c5290ada13f458e466f8cde2c72144c9eb19fa263a12dc289115d03c612d80f085130a24145828f119d0a26534828911c122be45789e292cf00e4636496585120a3c53344239ca2108c7264961951e26ec2ac8a8c927b13cc6a0492b80223c3a2a6c43d0872129420a421797aa153410b49259c0237441588cec924728d44c88559146d104620b841091d7046c4cf88ef133640f44cb401d9bde00746ef475985de1d6200ac29b0029127624e90da87a71a6c1e94881837a400a148c505052117962f2888091d30e4c55c429b8536006a452c461085613d41d8801f09ee104a272c03309c90f4e17283d28f7b1a843de489f8b0a072a44cc6a11ed51ebe34d8fac86530ca43d7466f8b0219ba44bc2b91c01225621c843d095a1052448cde51aaa0ae4674488f9e0a310a126c24d181d166e6e58c471cfe392c6db859b1c0122366b58cfb1c550d6673b8d891cae0d64620449189a225dc248446388c610f224bc12d060d124624b848f092225b2445c115021a07ba257c4af14a50cae09a832a8e8b1d1414f4889892a1352440c301054121ee05a83ac90f31c3411d485f90be376243bcf9710eb06744d44873905e2912438c25d04a22fba437c027146e28742ae8b63004e3964515835786ae28ba436c3010d2921ae7c9824490bf30941278d6a90bb3b9c4f4485b8c8a097a42cc55f04710db659f836c90af139c5ea845286db2f5482a836c904f3a3441346718ce2139a417d0cd18750cee08989ef105d030e01c80c306751fce23d849512791046208813c890b15ac3f9438f84222a6c545848512cd08461c7821090ab2764244893e84ab0954604485391ee27144e09067137921466aa8de5055e37323e8c1230a4f04b421c44bf89fa0dd2125c02d04961f42110c223044213cc25f42d18a4e090c6a5416985a205a2231c463087121362998ebc9097146428a8de28013320c0048dd4909301047658d5e908f1e5c0bb484583d63ac4142484381663012420cc6f0d5e18a441dc6c51639071647b89c7138a071443d48398d42189241bc2050e55201647a89b5126a20144d845ef8bde18b2317c0cd0c5d20d609587969067151422d481786d2205a418c70d046d20be4158691032920b6333864517f204c2335c6670cd520ae089810b03dd1846308825e85030a0414180650c9d20a6032823c887710ec4df436f80060dba37ec31d0df9189e0678626904f06c409847699b860e5a2a5c221044600342a540b993de02e2327c55f04790ab615682b91b8105de66d876902ee363a139c50504e514462128cba853b0a74186864f0a2105ae0b58bc4904b04b4784466b8cd6097a39dc73b1a35208662c8c65076e317240fc54506e10de61bc8d0b17be0dec6894379903e0dfc1bc8bda903f2f641be8d048c23184430685108d3306ac34c458d8b1a097a2e5c5cb0f09206e67c8e48903309bc14047fd8ffa3d3240bcb0d07dd205618180b31629204e4b988eb121d203e332866904bd1ff633481628a9713cc11e42ff8a960bfa313c23d0c4e057c0f747f9837206bc0f747f7998a35146a745dd97e2035a054c11300921774054870c8fe705a40f747f1824e1e5a3f3c3df07dd035602680d48fa3015c29c90ac847f157c11f47cb8d220352286c12700510cae195850c8f831f0409f814111311f0644f813911490ade15982b71ab91e9e15982b71b1d119e7008d59055e3742195c2b908cd069e4c98997034e2622193c3270656379a3cbc5e105451e1e6ac8ced055a37423b4ccdb05720ab4711418f831e062c014459583f602142ca40158a5e00523b3c21b0d9e093c1288c4c8e9b0bf440547338d523e9a393c25f00062e82386c06900ca07ba384c5231e7d) (ReplayFast.packedGroup 6 0x107c723410d842204341c7438d871e120424d898086d702fc08143238d0a1382170c2a10c461b1a16ec63108e90ade46280bf12ad0ab63518ef10d461872057c0af0df50a96093869480b7262c4d0898d132a266402d899683171444630409d955602741748928825f04bc0c541918872111c0c842a38d161032118c2311bfd0a7629786b4831300640c442918ab62982143c7db1329096e76f899c84b322ec4c8807f1215094e45d8a2f129a28c45168a1103ea200202acca500a909364dc8675136509162af887884831124412420f82560a8a0e7c311131901be1b5806e83771a94068419990be066442f82590375072e51588091ece22620cac5bd01ea0a1a0c8c439087a111425e4189802e0654386418180fe07e4191416d82463a1a0a7cfaf02d903e60c0898a80ab06240c982410312064c07c88ef1232245c2ac8055039e38d207cc1890326053c07c8c09133903e60a78189032606441bb8c25039638d460481b3133e266c3838ea3041e265c1b28e2d130e20241c3898b0f6a38ac762879101f233ec1fa85f5027e109a107c6a102b6419415c840e829f06240c9819106ee083c2a7899f133607ec02a859f1e4e15046d48e2d130e01ec0a742418436072a107c055039f3c9c43441cb80aa088c6b5418b831623fc17088f283170bac3af418989d6062c0a58d6b0312204471c83cb0572340409386af0bd21e5a0ddcc0f04a635620d8c70d1f2d06661268bee832306440cc81b100aa088c604856f10d106c64cf898f018e15c471a41998322064e24382e705d224620c8c18b09d6062402a856d0d5e14fa0c5c81103121abc2f48185830a0b9c16e8904830b23bc16f898a829304ac152412f85ce0ba444d411589760ab43fb410d848225c2084c8830ab21c743f7883881e306ec0d881ee811f10f43818438803b06f40a44005800a044400e408d83160a72033c1b7035a07ba030c2a50c461a52010c021107a0a2c4334045a1ae245a00ec849000b001400e8393008900760308395003901860028045966e1f3c5b78420803b00140218061008a007408681150e09018600289a5008a043408a808d0d3231ba00ec377025e3a7c0028045022a0434046801d00c61a64021806116c60b6c1f3807111d5018610a82cd00cd0116002804300c20072002c0050726026408a90350ad63b9c68c84f70e2e05da002c005022a01141f383e516de023c81786ad0ca616ec7ba8176811f3a7c02286b1000a0f9c5b787cf003a018c047896502ed023e58686b1194a0f941f3865316c63b24047886f048a0b3c10740978dfa22e2022c097008a3dd41ca83b316de2582022c097008a00147d286af0c5a18140788e9f02ed03c641a81091115025e02286530009011674f8005012e0bc400e8045205e135c0784097803a40bc0228005012e135c74f80f181e2064204bc01d205e018c5b180711d3e025a04ecaab11ed01160c980451eea0612022c09d008a00143568f77094a045408686ad08723e9464e8478832700143298044830b10e42f58176813b01143578005021a0074031809d0f9e2dbc1f4818512da072c00083de830b32747d28184813b001408a810d0a4e001402281150d5e0e54329809d021a12147d2843d0872119423c409d8d5e3272022c09d194a027400e8193008a00147a6868916de1f3c08680630331023e047898e83330fa40c2c3a907bd01160c987cf166e0274002801d00c60614022862b0525061600e806316c6027481780710309064e1bb809d025f40bc00e8e9f082e03c4243812e813b3a7c04e411b931e289c2ac8a24813b0bc400e806316c6001421c81770592202c5dd81931115025e17882db11d60b1c0bb4005803a018c77b8097013a066430a89e11dfe1d4c4d286af064213340f08201050a046c6848c611a2234940028cd08333027404b8ef7003a3a7c0788198832327940c88e388333337c4ca8c3311dd06463d38d28830b03c450c409d813a025c04c8ef7003a3a7c20b8377025e1e9c0cc88e0825f38d46b5814d1c55027604b8683003a018c44f8ca50139030e410873b077e0f1468340979d3e025c3578ef7134a24ac7d28846800b00141288cae812f025c04c801d00c63bdc495868300e23a7c061411b8846073a061c2f116c604bc1f08b0d0d62030c09e8f0900021a2a061c0c305e20b6c487817705960b1c107811b004e22ac4e889cb139e19b40fc86a121aa1fa20a6c25119f5030e06182f0825f0bc45b188d705e20b6c4878177058e046c4e889cd207a272a061c177058e104408d89ba812f10e41fa801d00c60bc45b1892b0d0604bc0618fd91f0a13dc2a683ef09e2096c013809681870bc45b1812f013a15341488176813b0fbc27888b2812f233447b89bd110e270200ec097003e003c00e814d082e0ed40cb86830f9e0ddc07b8017206a027406181c10719007600e8e9f056d007604b86830f9e005c0c2801f001e05341da8417032e0f8c1bb80f7206a0274061838d032200721c6c31302c6084a0c8c4ad10fa25ca061cc8d0186377a0c2c2db012e1a0c3e783e7072a045400b903501ca007c0388bff071a0bc4357862d0c0a18242dc8485032202d40c284150872248425b878e871b025c00b90350f9e2ffc341838d072a04543298b191fb23e1427b87c116c6007c21c8415096a06421d5c5890755))) (q (q (ReplayFast.packedGroup 6 0x4d416d83e71322266c24a88f1073a42241aa80f8826301241028043022e03745b9871312ea1674027800f001a0b6c8498347183e27a460f84fd001a010c024859d00a204d44cf88ef133a26244c986a10b6604c44cd880920ca0e743d88159132e1de476e898a82630f9c2c581db131d001e05b8061008601245b982050e2625d42ce800707ce031c0988a1d121616848248990826301440248650800f013c024809b082e0bc4021811700a20b6c3958377028a04c4216839708d63b1478e80068263010c0288049001e003409880c5075e3fa427e8046828b16840e54061828a02dc17881630136003c02180490b3a2dcc102871312ea014400886ab062219947648061048a139c16c860d06923dec219414580a2010c02480b716e608143898975001a1abc04d8841193a058c17a893d08e902de1898163009e012402881450626010c00682e1029221d45b98205022e16747cb887909fa242428083cf0a76093c05b45018b422214367414985c2012402180510d8e081408b8011001a0c7c0e0850105fe145c0a445018626096c1788b73040a1c4c4ba859d05b60c7c187806105b2267c4c889a10bf61402170c0490086013c02886c706262dcc102871312ea167435782ef061e0b8434181c10e06262c4c889a1131a12642fb82971c491c0e0ce88ce8d8f01240a2831300a2058c0e083c314591a562169074839728dc51a890b1322072c519468b933a266449881bb13350f0e1e18e788c470b6c63743c3878642c4724459b813201522c3c2ef0ac3001402a43c387860f0465c44558a820e2c22a44e5986e303a0eec4a5080a161c270868d03b90b2e12f82cb0d8d022e018808a881b374c60382571aa10f7e4728957128e38cc4ad436d859e08e20cfc1f5017e067a1acc70d05fd0cb65028de282a3039c0a8424b97aa0db2044c0890f9a15820f4c6a30c45069e1ac868b0d29015e64a83c51bc9001e07b859b065a001c4b9865104960f7c1e28bc503d231ea003c0f7124e001c6ef8c0f1b7a10346464007986e069c768800700ae139463d423f84be0b3c11f46fb8da237fa311c6a514c117be33e8f16859300043c340b3859202ca2edc4e702ce02ce05981ee8b170f9c86840ab8d1e02ac7c4458980b2396223dc47b0bb5155624a8604897f039c07584bf1211126e21e87f90b52126a023c3e3008d14d67d2862d0f2e006467b45178b122422095c2fd0255140e29a85ee89f715141b944b5816e093c1e7449189ce41541ba446f8aca162c265446b896a0e5a1efcc451b6a2194669424b994230b46d581a704950f3e5bf846e84e7148428b4213822e084c224878e816b0f7c05a8273079d0d462ab81368613140c27d856c852321cc2488351146509ce23583b0829304c44c840b381660c241398148834f1554723411b834e262a063c6230236031c148446988d221ea362c8ed10e2223a28bc5171b2214746c945178a36145c28a8d948d6b30845f982af189d1816529860514651a663cd8c4c8d2b387473d82af1b111a2e1e383bd1cc51a0e5b9859d1061188e4cf80c7131d09364d789b7126a09344d6447b89a211ec30c45e78e5a1e1a2cfc8a9115a166445845198d3e136a23ec999133611f44d0446f985e30ac207c3bf17850f7651b8a331216261c50043cb97a6167c60a43838bce429a1a8c82f0932297a1a1c6c908dd0436337810c82ef1e3c4dd410d821a3e4c0b186a706a230041a1831105420c4c0bb4343821a058c57386070d4e30041a186091f4a3e4c1bb8ec9062210f425d83131d4e133c1da8819100e22cc10b435b8bb2103a10bc875103906368638a46821b3d0c18f8f9305b60014764810d026a3a9c0b18313062219941fc83cb162a0e5c1c18005072e205c10b835a821b3b247a18005063e0c747c9843d02c60c4c33283cb072e0ddc08e83ef102e0f541ee818d104a043220dc991131226344c98b9913310d6665d8c99055e31da07fc0ff06b1053626084c5098e2aca086c10d029907a628c81e8829b37ec73b8e6b1c8a348c6c4841b029903fe6fd8c4101fe32d2286c25104ba2f32266c6a5073907a601981e88817172426642198d0a188a046c025011905860b0840a838b0864286409d813a0712313c1ff0c4d18fe0fa8f9c8c5706b441345398cca20b20f4c53903d1188e347886c8c3b2514146895886b727a41ad88528c0b12244ab45f9817e22fa2edc98509122b222ddc38b07bd11ee24a847b130504ae095829e8b730a8416586c48b3f0ae45f3454d8a9a0fca210cdc309e210822b7cbd319e20df4675454d870e1f9a293c0110a23432c27f8c6a8a0f0b2c180825e899b006c85a863e86df25d41b7436d89ce0db2219c4330976105225ecc31055e3062121cd5d1b3e090c60a44bb8efe10f225bc967081d08363b38d93041a2fd213ed0950d8e09f43a24177813605da10ec21d0f0d12d65ea89e8895b2f541cb449b8fa22252243c6a10ba1121635685ee89033d8c17984f0871b00cc01e8bcc8423377c67d8d58821b08441c6810c88f342e45c54475808e0fa21eec3dd072d11963b38bf504ba364a22ec45d05051126058834886170b24165830b079e07ba213c5ff0a0d10865ea8237144601941ef44118fe62152207c33f0a4617e2206c09f09c90f2e29f8ef2861707bc185814887530064635438f9cfe) (ReplayFast.packedGroup 6 0x2554399895d0d3a1664651407380c2208c03c895b0d5a18244ac807312960f9c1f088a3129e038412f854912ba1a744a6893100561664450832e80e7256403c895b0c121ab403080f911460f944a7825f1262156c082808500e504161038c6f01d20bbc142800501c702ac341407392622514071828b020a251c1718072820b0bbc3dc40ff8132303a07cc07912b6020407c894d01ee0ddc4ac86090d5a01841048b0d04be03fc07a89310132166c2ad82ef0cce25344ac895d02c6166462583b30296083c35a40ff80c201e44ad86ad0c12097c586808112b207e44a2861d01be041c36f87df02ba199c4ae40f981ee055a03cc95900f2252c1f388a307c2253c0c0893080f301e44ac85570d6203e40ee802b05ea25541f2895d129a117c4a740f992b2155c1bb8615013624c42b88005010a2ad45ef407980f203e410489591146020433e850b0b6616c44a38945129e03d449882ed021208a42ed819481f325642d883e5129d01e64ac883f0fb21b9c38d87eb12b2155c498808505da098c07f86dc80c3256407c800100c2256c2d78079129620fc3ec855711ca1c6c3738931010a0bb413180ff857205ca07cc00100c2256c2d78079129620fc3ec87eb11ca1b74498408d82b63db43b187650ce61f642e9406180f2252c03089511f4a00046f8894d066e377a030cfa50a9e256403089570d12023410383e51eee1f6c08d894e811b3e9447280791296228c04c808107da035c5ac892d07ae0f3c4a6406189a20184472407992b203e44a8808d01fe25742f8816300f2253207fc105114603fc4a6410591ca0f9c03040ff91ca01841f0894f12b2023400085af03f2038409287df090e164c07f8f810ef61e0c3d186e1020a0f1c098895517220c444a4413180c2129c57b40ff841203fa092c8e500c216bc1f0894f041203843c083d101ff0e6c399895481f3239403080f905ea257207cc8e500c20f844a7894d011a256435080010b5e16642e887df08ae03e2046c959011a03fa08dc4a5129a257422f895481ff3e944ad40f99e762552046c8e500c2023404ec3e1129d0236472893100c20f9c451807f03f2153c00085af01c23acc36b86df0ef21f7c1e885cf1dee0e4406b894d076e103a030c95703f600042d7806112b2256c498855910c101864ac86a503f600042d786931b5e1edc3e385d30a9e2b9c4ae82d31299016e249869f114607f479e87b30f8a166402d85a50be6256a02dc5990926013c45181fd1f3219ec015827a809f1a7c249820512b22394498859903f63cf43da87b70e6e1f1c63787d305b6251c0ac8f990cf219ec16285d104922882012c007040a06f40028d1d022e167407388770d89001e0038205000a158c08b87130b3a039407381c5009e04a401288571839013e0028205022e20f42f64025800a08142b1811701ca03ac5b980f9011a04d40948343004a13443454025800a08142b1811701d604a45b980e5011a03e401286c90686001c07381c50626347404e8163034d00960948025000a08142b1811701d603945b9808d05de0d0c027813106260c3c02d404f800a08142b1811701d604a45b980e5011a0b6c09a804f01f2134417780610686026c25d8ee7070e0e4407f87f3138624dc0dd89be81ff001407f40f9811a437a051c0a30d4a31f2051c9dd0d42277a046c04f211e07040038205091a03ac05180e901ba1a5423b813505b602341778ec5029a03e447f88fb11fa238c35090bb01a2240425588f881f303e44eb89e320ce277207cc47701f2268c49f89d513be0c6c0f9815b0d4217f46dc8c230dfe05f4255899881f32854394815b1275028e1f384a509620932046c0070382051c8478205024a06d41fc848d099e10c418f869508ee013c1788409000a03ac0748025131e18dc02386290ace004c28b82dd011a106a027c04f014620f4098404f814603e42188b0d085e0ddc0038135040a0b6c24681b5028e079c0f580e901d6046c22688ef009e265a08dc20504960dbc6a982f081f3028c1bb800701f20c242b882ef02620ddc2b88205091a051c07480eb0812046a07cc0050146001c629802101f204c60028007040a050c2f68563022d03e64ce8205126212340758993074a2c343ed84a5132241744d040a3814610fc003813505b623bc4ce89951342266c34e848f073a42244cb898b20ea3b1205bcf871d59018647a89b7134e26d40ac850e809f2674266899a802709c42c7846e800f010c024804f040a001c177868310ea02dc003809b040a1abc17780490086045c06e8b730e2625d42ce800d00260d5467b88ef1312264c498898b0636131c5ee81f302b21e0c379817d02f626644c686b90dde1cfa009c00705de02dc00983e711de2674498898b0e8e266a009c0b70136010c0248713040a01845b9897500a2004c10287db161a096c25281830499004e02480430e55001e030804300922dcc102871312ea045c2ce8051000e307c2b883e71212009c0a24007809e0124098804316e6081438989750b3a0144009800d01f227a45ea868310f2281c27984fd000e1aac30881db0a7205141f38a1c81f3012409880b700862dcc102871312ea16740288011001a267c477899d1312264c35080f9018e263c0ed835506e201b45ee84ff0efa1fac664898b09220ce400340f991de24c40f9899d0d42)) (q (ReplayFast.packedGroup 6 0x7c62d08a39121600ac519859d017607c2025c99111c200142d080e9040e416408b8fa50b423e2402586c485c3000451b88e10d4e168445c8005062608142ce865302a202ac32742dd9d6a2f7212ecc5717bd092600282279286089c12e82471b65089e621894304922fea039c073044d0b6617586ba820b041401542d38912168a167c39116b106e62d687b718cd04b60008f890b41012e0259046815b06e405684610eda04b40628505093502261be805901110b160a5862c851b0c44015898d027212548484281800a2f4a13bc271006a3962136c8a508560d4c007801104d909c673083bf196e39841db8e470502013413882771a4909c613882b91cfd0a0673083bb1ced09c61388e61076e391a13dc1110726017213bc431037e42fa138ce61077e32dc5ba8d8a828f04441c9814684971aa41254241891e0902137c2150c4d098e0ff862e8153042c054424d8a0a16e2125c6450f2509160e887dc848307ec7de419f81c205f41cd819f0de21de43d083d10cf61e92112c051085e3d12109c02b1eb2229a107c02307f907ae102800513d2078e2ce8b7310f1072e2c085be838b041c3f08660838327a44c7412d8eda118428280c508262d2409641bb94f229d42cc8a7a82630e4409841658996015208cc5331a3103e61ea909c80bf395461f837d1cd9017608c908500ba017c3fc40db805618142aa80da805300a400185a902ca03e20dac1bd07d5069e7c384ae83330ddc0028391082e066444641838ac2008c0c18005032a1b047c986690cca0c74188859d048a0b2c4f48115000e1e1a0cac66d032a14bc1a2871f0d8242cc08e8f7b0ac6158421b8313101e27bc6878414832b19b42b1843c83070014337805483030bfc0b78ff70b3901e62f0807882e704e449c416f8d1a1a1c2af836c82bb10943844157849e13b20a4c51b04ae06cc1be81e28117146c12b837d00b2022a0a3cecf0b8105163868cbe822b04541888146822b0c4400088ef028a2064137898909ae0c4c3558f930cca001c01581390596045413b848a828b00042b0858d040a1aac33282cf06b2051442c4147933a000445988a71032051c4cd86a5131a0c4c015817b0fba26420a3c6ab194a0824332880f06b20b3c0a2c8150501050e3658808826314ac1124125898a130c549411b94ca0d02084c00504a904162fc8a2c804714bc0118561021a3d0c1f940f988a21134343868d08e60c1a065c24103dd011e1da805480473b243fe820517e214bc29484f300462fb47d286af04be001430480cb02a2011a065c0230d5e14a45f68fa504be1824002820517e214bc29884f30196076c3628b0d000e10f440240cb82a20dca011c5290a6214bc5f88205161a0bc400284f30056032c01183e3072e058c0a883750c261632011c0c71cee391c6c586c5071e008c24a899a819714a4298852f000a314c46780cb0a5e0014586820517e214c41f181cb042602e458c40cb8d8a001c21e89b0813b11ec30c40798616083a039c4f709e60ea48654063837e05b202dc37700022cd44bd402b80562392027c39b1f0100ae4ac807312ae00ac4ae804f00b62532027c06312b600ac4ae807312ae013c4a64063805625744ac893100f21ed43f5806280f300ac4ae807312ae07ec28c40638be61b72030c1d31e3100ae498802b129601cc4ab81fb12b236bc3da86e7168a251c030895b05de3682030c07312ae07ec498802b1b5e252c3da86e7168a251c2ca835500f22d8c4a9402b813a256c03c895300c224c4176807312ae1a8c0fd84db0f6a1edc3f587c712b2156441c878b019619f44a2894710c22d8c01580630156167203cc93105da01cc4ab81fb00f615644ac4061800a01e404e8055045201cc03083df059e248a03cc09d12b624c403c807312ae018407c800513d234747738439072e0fd44438953088a248a07cc54f126202744ad82ed00e6255c35181fb00c2136c3da87eb0c4a17ec491409d926201e4039895700c2208c35385490bd2251c12f815905c617ec3048953013a1ce4162822901f2132c4ac80550d4a01c47db40f980c21a9c12f860912a624c42f4894705c6056403c807312ae041423b80f90f6a1b9c3cc90892082180c09a807107ea217421c410590d6318a07cc07312ae07ec26a409d82b207ec388879d0dd6180c0b883f5026a10dc23b84d480f301e4498408d82b20b7c5e0407980f2228c03f807312ae07ec4ac8c670f6a1edc37385ad065e074c55a816e80f3254403c895b156a24c4173807312ae25643528653128e05648324079926201cc4ab89590d4a07ec26d87b50fd617d436e407380e6254407c8f2512b501ce082894500e6254c0ad80791296023445181f901be020404e895b0c3a041c36d86e70eca1e64634816f05b604d4275905f0a9e17ec1c28441066a3f7204ec08d114604144a2895901be16cc1468552811b24c4082894512b216cc0398953010a156c14583e5011a253a03cc07907ce228a03cc93112b201e404e410580c20824358895901f2256c08288a301d20a14141832104521bf44a386f507ce252a082c95901f2256c039895310fe24c207cc0f9129e0f9449888a300fe00ac1f080fe81f324c44ac807312a601e445183e718de252c16d82ef010a1e7c4a34079841207e4147807f01c2041c36b86df0ef21f7c7c0894d0736) (ReplayFast.packedGroup 6 0x69c094819b022a2ecc0928b8f07fe1e243d58243172e047c2bc81bb84fe2c5a092cb79034e04a40cd811517661314260803504de04940ef81bb03aa2a541e38ba7098a130425582e083ab15e4226844b1a9207943468471023e2c7a0ddc03503aa06ea0efc4c51ebe3f7c03a8ba305262b520ead0330d0e07720ddc0f904960454094819b1766131c2628a3d0af213141f281bb03aa077c46988df0b3223720efc681039a076433b84c503be2a645438a970cae129422c8b9f167a351c5db41df817e25fc2cc897c83ab12a41018323168d049626384c3098a13040ea8125157e2ac41f28ac111b6166405f8ac3062625e20eac03503aa15e4226844b03be1a1c30784e1023e352457f8b13056a0a745878d83160109be2bc875d0d7e1eb41ff824304de2e7c15c811f1635075622985790986130453e8a6f17962b2449784a3170e07543b0875d0e1e1afc5db83ff1665075617281cd03aa19dc262829d0fda41141b2901685c32b1c2cc8ac484d32a442028a98844b09a454541a782522ecc0cd83bf022a08940d34269898613142608a95080a2a6a112c225023e34fc2bc8b38844b0efc26387230ee61eb425086bf07fe2e7c1128ee71679089626387230eea1b541df8037057241fc5918197044904a608a8bb3082e09a40948d3b1afe2ff45be4129833604545d982e1082e04a4029cb7900a6047c6b74129882e109458f8129078a00e419a851d098e0b8c26e85f71d2e2e4c23082f9060d0b8e20b851d098e130c2608a9b1afa2e4c39187750daa3a5c83f865521350b861708b7900722e6c1e287ba85c3105c03a8b9a8593012c5ad429d898e13141b3429386ca2e12134cbb3022a107c20b8d4d17fa2de208ac0f9022a2eba0cdc0f9175d045608a838707220e4c0cd4243878e12820cdcb8704d22eaa08acb79022a0e2c5c383770072090c3a58ea3022a0e5411a8ad6822b2eac1bb8b790072066c08a426f96622cf41368b3284d32b5c1348b5e822b2e1c08a824283b7131c26184c515022a0c2028a7e8337066c1bb8bb30a460cf40ed80f91766131c2618d3b175e2e4c23083c507aa2a0a0edcbb30a460cf401c80f9098e130c19f8751175e2e4c3d683c509420f545d384611505066e1bb8bb3007219fc5cd40f981f22bc40ed8bb304de2de4291819b06ee0cf45c9426f8a5e066c2bf8391070e0ddc5c3852f1a32131c262826f06be0d8402c8adc84df14bc3ad8771074e0ff45a541a780962d420cdc19b16f203e40d38af10772012c5af41a783b62e4a0cdc29d163e2ecc07c81db1f2a105c2bc84c3098209bc0d382b916622cf41de819a84df076c2bc8cc10a5e2ecc5cd826f04ff0ae4598426f8986100c3c4877105720e9c2a88b2c83b7161401185a6834f0ae4574419587720e847698ba4822b3a4c1af40f9834e04542c285a70a621d5c84e85dd02c6065426080f902220f8c1f28acf03b62d9459782571369069e08a85dd213a2fa42608f6307ca1ba452d41158bba058c0ca8115034e09bc8608389162109be2d584c3098a13045268d7514a5045613785dd02262ecc5f48163098209fc3ed83e91ec62d7c52d89f70516045213fc10b0226131c13f829307ca28ea149c4c1148909fe0218425163d09be2ee84c709820f9c1f18a3e832b3cdc0ca84ee834f130c26081a684c3107c2128b2284b300e4121c51f218908d626384c500b20dec1b04233876e0e7a116cf89047102861ca83f2813f027c0508dc682eb02040fc87b50f6e1b9c2d6817503a604b2115c67d107108760be863e80df08cc03740b384c63452012c025013501264f88205121e03a402180b3009208140748005022e1abc05587d3042b33fc85981738e1a193a024c20501d2001408b86af1dd202ac3e98043001a033c32788b904fe241c000820f0622012443a817280932f4c6798cd904b5010e38280430092045a059c21501d20814002811700aa0bc4774821d117209fc00080b30655087610280e9022e0b3411982350d2209bc1c4421581d208140028117042a135c35583110626241c07481171dd227bc0a880ab03021444164825e842b3f5469441f18ae20922057c0af18f1078e3778405151105b615a8d28825b07e47dc412b8bc63e22076c1f31b4901c609680ed132201c4093c14b10e903b64c8812d02960c74025800517ee049c0768a01045627b4095827e81db2644096814b00962fdc1218127140208ac11689ed01da3584605804b17ce149421a82b90bd62f4c60690070bb20bf41948c02824f052c4c8804b025a090c5f38759146e10d415c85f317a628e409380c1067104ae025812b086904b60a5854f05b6012c10a82290a862644096816d197e28046e18f071052003400b81e304c21c6439a904f145e242c0ac8d030525078e18e812d0296150c0b68f0d0d0609620b6c991063a012c1638005121610d403f81e3117504b6758814b063a012c34880a909c60b1c3c340a9997e1c840a24097909e155c2f7406d861e00aa00ac0150219012e2b0804b0c2a168417888e101d2000404b812c8097012c4708005146e1684637859d000204b43148b550d65012e51b82e111c226440548249000a1684074890b005607c410383e707ca012c08b8a1d00da28b40b68fb502760de2054c249000a168407481ff1a2a000409680a90d5e31bc77480790439)))) (q (q (q (ReplayFast.packedGroup 6 0x1a44fc8917002a298435181f3142e05ec18b8005040a045c06e80eb01f6290426d8067149e1ec43bc82dc80d3245c0028015000222e42ce8f8901d22c0c7748c1f00ce1bf40844067933a282c0d18a60805b00b4032c005024e089a016c00500aa152c00a86af063a0194187806900ce079c016878680cf1abc18e806680d3179437c817280cb0c742a580150d5e09f43c3831d0d5e005403281ab00cf05cc0a28bec80cb09f42a583150f0e133c65f82ff15cd00b626783f90c9e31e43fd40158d5e001400a802d049201942a582551b86000418e806712de08e4418816f09fa079c05a406788420c440338f63047220c40a9885880cf1644421830502e501964d2802d800a01540008065071615942b38015005a006c2658631090222ca032c02d00ca08241f940658d5e0c840168015000a00040b288b31ec62114057402d802a0014075865318de081408b83e3005a3b0426580ab1e0e067200ac12100ca18a40788205028e048c00a80050d5e012c03381170a2e0e4425a406782420bbc0788065029a081405440658d5e03c4102812105de00141248683024a019403480671fed03c60a38005033a005409082ef07de012c5868209028e00140788145026232fc31584690b9212d2078c14702420bbc1f78209161a22cc00d800502aa360c414823d03de03c40068019099e000422e81410606108c252818882ab13cc27e8484829b00140a3819c82431abc090414782963b9c0918005049226943b441418a1a0972094c13f0282239a092c64f015608da091c6af02460bbc092814b0a960922092c00510ea0fb4357831d05de000400286830216049412f80ab046e20c40d68150824b1a340b782ff001a085200ac6af024a0054090cf4d20090056177893d000204743378249047220a40908014824b0fa410487d307da083c457893d000208b412441239e9a0fc207fc07f01fd04861078f88823f0e2c2b840b98ff60922016c00116b200b429e800507d20f6c486897b01720c4c37d40b9823e02e450d8b18823f001401688368087026c0ff80428237105c412813c80b7009c025402d8236000410383e50a7a1a2400284e1005a2d7435b805b0462287208dc6890d2620ea02dc00112f6016c22d81af02a100b60008c0f040e0f9434786890d2603dc5b98713022e323439380e90a2e00b46f48451039637bc6ff83bf02420d5c50e41198d1a182427d41158be6050a089c03110c50446159816c821f012c6764061851e1a8c03f82ed00c2406207cc24f048e330a056c00319ed007600e8c22812b00747f64063803a1f0a02ec01d0f7d014e05f802a801722740fd815905ca014c3da800b11960c4c015813902e21b8c39a831102aa11b2005d01f00560c3c00588b680a71a8c0fd810e808317d46944033856e28ca017c1dd0d0e1a140f14029817a137412f401d80a62bc40178bb3003a00a420b8032805300740178bb3005200ce5c08d6e8053007401780f9176600a4215805d163e2ebc5d380331726010456b81191a9101060178035170e14dc07c8baf098e1c941be8ea30f921d245af4029805e3a440148bab003a00bc5d984c3098a2c7c5cd85d906c62e1c1c382b9109a2ce2014c01d086e00bc13d8ad6803b00bc0a3801d082e010456b401d9d4e044c0858123005e01341a6801d06a6430403183e307ce13d406681a9029a0ebc014404180ba3a9c01780f91766131c26184c5175e2d7c2e38095173617640208363170d025621781d507c62ab202ec02f1d222eaa020c02f01f22ecc1c38035023e2ff420b8b93174e2ebc019c3bb0f5100be5bc8033176634ec0178033174d00be07c8bb3005e00f402e402f805e025407c80ad167206d45938041160d02b607c8bb3007e01760568bae805f00bc019805300ba2bb458881130216048c274405d80ba066a056c523015901765d38b5f00830f04025402f808200cc5bc802f03360f045d3402f805e2ecc09a826101f22ebc5d9852306821d443d684a1174d010609a803301f22ecc0208261007a04540888acf00ba012a08acbb30a46014c07c8af915ea02b61e0811b0941017656d83c115bd01060298aed02222b4a019cb79012a2ecc0208ad70066045458f80ad00ba19fc0ae8b9b0e9611847518e95046a0f545c3405d86ee0dec1bf8b8700ba2eaa08acad7006603e45d78bb302520ddc1bd837f170e2eac2a089fd1736106408a8b930a8e0f54089812482532ecc33f89fd17350496234845a80bb0f5422a846907d2137c0014041812a0444020837700b902b607c8bb3175e2c7c5c9803d084a0452020c0951766010420c8425173627f458f404181f22ebc04a8111003601045d98125163e00f433f8115173602b45c94125808206fc0f640ad815a102a08ac2331da625aa04acaf100a72ecc0cd805300720f143dd82c91766066c0948053007214741e283410ea21eb41218ba71766066c08a812900a614741e28195012a012c5ab40958d02130c0e681d90cee130423081db153629dc1f28a9d11aa11644df4053824a2de4094819b022a2ecc2bc805303aa069c57f8b2304861eb43ea8095055e2c143a68b0a834f2ecc0d38b79022a15e4092805303aa06ec5d38129033603e45d984c50982195c1e382430f5a1f5415c8095165a0bcc134824b044907562178bfc80a710ac029412596f2) (ReplayFast.packedGroup 6 0x266c4c788ef133e26740fd809680f7158c4f783390f0d01de23c87d680db04a448f406980023762014c3e1005100f601f838c807700f401d9042805f129401740678d4e120a032c3910ae20e44295834f002215e483e82cf02ca000410c8466804700c4044401d9dce1c542c1857502c6083c1c38a0f11d21c7c1c88ec91e86019401183ef0a9a0f3427881e701de03cc7bd80d500ce000418982490426323c5df8c81191232446438411014a0072033c669047d008e03287150a1204740b1820f141e008c033812b02de203a033c0650e2a058c1c8824900020c443558007049a1e1a032c8e900a9017629f8545072d011627580a100a901060c4823c804b07f40e240218b8e09c200ec76f0e49002e04d8d2880030004033800b0d5e005447780211336082465287d305b6262c0ac801d061e0c440158163134207cc09c81710dca190c04889990d7218a42708577094a423a00ec00b002a00844cd82090fa6262c65282db11de263400e831320b226844ca813f0bee0aec2da8998803b002c00a898d11de00844cd82090fa6262c0ac8319194a0b6c002802b03e605ec69a81390176007410980dd022d008600580150d5e019c00080211316194c3e982d50bd222cc0f08201052a0c04141802b131a09940e440218016005447786af00020afc0c28025132e182412f8021061e191c020402180160afc00a88ef030a00844cc81fb00ce1a944c68045062600ac09c847f0e5d01164cc84d108fa4134806402580ce002c00a88ef03f6009439c82bf030a0112010c00b002a23bc0fd800500ce00844cb805505b60bbc4c580250e720116366898d061e0c44020c02b080e2682012c6a50e22136a010c0670016005447781fb0042263c6d787b50e6e1b9c3d880010c12216c4d081630d5e1ae44c6825f0c9218e4002805502c20b6c17782a713160b140ac82971fe6358c03e8e211aca0b0c16080770a42180428940218002002c30486af04be193432480210cb218b2005c00b008a26346dd800b008a263402080251336337c0c9817900d9011603380410016229c012899b19be1a84022863d13420c4c015817b00d10116022831700ce010400588a7004a266c63387b10e7a07f466f86a1116601742e185c50b620ab43de899305560bdc7b1404580ce010400588a7004a266c63387b10e7a337c45980010cf217f42ff899713160bec022817b02fe00ac4cc83131342134c7f48994808b002c033804119be17fc4c586790bf6229c012899b18ce1ecc3e287b50fd61ec40fe86a10002011418989a10be6196c04a8b7105b604da022c7b30c8600ac26c89a110b623bc27c899880170104033828f113a019c0208cdf05d2009414788c50ab21a8400081fb001622d402288cb06261aac01581390bae2304309825f10b6191c46186c3116d0116020802500ce0a3c4628cdf05d2156408a4041800a015416d802500ce000405490d7008208a4022828b13ee27ec0fd85591c66279c163807b0ce227ca022c001063e02a4020816f04be08a403390d7004a267c4cd8e3313160b1c03389890b660c6c012899b21ae267c051863910121ec402e85fd0ce2265a020c067000202a486b802500ca267c4cd82db10121ed43d987eb0c861f14025804106260a32020c9a104b6113a012c001194a00940228041015302a445c4041804a019c020828f113902a67c480e90dfa0bc2012c6b1004a1af405483e7018e15c40208ca5000a07c43588209000205440c0825f016a0b3416380af1f120a2411080850d3102d610480e3046d02a601280a900ce01041478cdf05ea17cc4654025815201040128cdf0bea0632012c00500ce01041458ca5009204fc05a83e7018e033c07380250281039e7738d1d0579033e8478d24816b0f9c2b840a980ce010414580a9016a01240c640b580ce010414786b1041202d42b883e7161a1f6c35e84a50096232c01588c307c219d445e40b5800a1ac42328d1d1a5204e435e802a8153105c05a4041933e01044d088ef015226542f880b5827e10fc69440a98082268403380b507ca0f9c4c980c70096117c05440b591de01044d08067133e1a8435888a703f21af40158b0d094a012c12d8053030e2662054cf3b13310106189802b194a267c10488ef027202a4453800700820a1a054c3130056012c10480f701ae1f6c4ca809b06b9019e4ce8001002a019c5308311061e298c01582e90be61a6c054831f122e068409c81f314aa428435c8d0f149d02a600a806714c20ba4187802b0622298c652817914b5019e033802b0ac202a446380b5000a245c03f8c46816b0c4c53180151ddd02a600a80a9019e033443382f102be06b441540a9922e001416d831314c6058c00a8a611a2a039c2f980a914b61ac41f38571018e28940f8804b010a0bfc28b8bc68153245c1898a630f1a012a034c7dd0095019e48b8067118e005466f82ed00fe231c66f88b3000202d414182851c7602a465286fd084229040708068816b337c06e806901533df452d4069942e05ec46381f5009602fc08086d90c86369c8374067832e00541028005122e019c52d86b1194a01a408b859d01ce0f9c2b880c7144a07c40258181010a08ec28b893d178d01a6002806714b6245c00a8ee907ce15c42b181390281019e48b801514c20bb435180670176245c0f9907880cf)) (q (ReplayFast.packedGroup 6 0xe2477081f70f6e07442d6832f132900960158a1300161a940bd8094802b080406580990146002c4ca830f0626029461c890f00fe005400586a5138a34bc55b80d90a9e00945578795005903664d2802c814b3b843d987c51496284c32f8a2c814702344e686af014a3c4204cc995121e005407f408d811a292c06c800b0d3a028c0468a2d02c603c404c83e10b6a28ec52184570fbe00046514099921e287c04080991889036610480cb8fa600b445540a38056243c09c8ca50136023400580cb11b222ac00a80a28197026c046890f0016025c4e98001014700740778cf2812f005404b408d921e3e1c65282db05de000408288bf011a2ad44ca8a03020605640a7409780fe0a0204ac7dd14590236550890e808f141c3f8401d9e8602341f9801d008d02360228088810b15c4608402581c216c4012407d933623bc4d0807d131d01ee0008bd3180e0ac460a407384b637fa037c54112f5011e0868045927a08145f88163000a3e4c00080450cda011c5b981eb022e0f8c00e81830892361c0bb404782c604745f88f93000201ea022c66f0ff900be039800d0a4d002e0178917001604ec20b81970136011c089400b922e002c037802f008e231c00582db122e07cc51a8001008a2894040836b0b5a1edc652888914b501160178197008e231c07d800b05b6291c000804514b60f845868a4108ee1294070821d14a901162688044808f002c48b804700df0bac53040478c46002e005802f032e028446380fb01ae0004646400b94b600bc51a84950016293c48b815b02722852017c02f008e2982017c02b005e296c7c38a63146a1ac4816806f0932099a037c02b005e296c7c38a630016293c2fe830f142e17cc31e8094805f040435189170016293c51a84b90f6a1fac16c400b922e002c463804714c200bc52d81fb000220243db85ad133a0bb403f8ff92031002e0178a5b00160214023802f014600140238a61005e296c005886702ce20243d88779011a0f8c52082dd13f203a40378262811b00142ce89f905ba0f8c5204085944a01f40804047800a049402a402f8d620214304862d00161ac435e8a471f0e298c04285f7008e16d41f086090756295451a8a4107360e544ce802f1879021600580470b6a29543588a3507c229041cd83e7118e1af45238f8714c629842f880851416184c1d58e64810b07e409f83d2808f289400585b5161a028446383ed010a037c4fc8047006e1202042c0a1118e02040fc800b0d621af45238a35066e000406581070a9e1b6c373876507020d545b18a0b0fc608bc16d863514c1011e05088c70102002c51a85b50d621af452382030c3e13c47628355141634c43b586ed05be1f8a017c08500fe28941f388c68017025c531802b008e023401782ef14c217cc0d08a551e76002a017ca0b005e048c530402f808e025c531802b0ad20684523802f14a90236652804794b60234523802b012e298c09c873114c2102408c8125008e3402046c02b012e298c12087b50dce1e44046849d0fca282a04bc02b012e026c09c800119d9025e08a802b0272046404b8a5b01b229540348121024b0bbc091c02d1339048623f81e90e5d025e30986091416298404b849e82330b9c4ce411585ea026c01581390142044e00088c701ae03ec62a41018626298a07dc053146903e66c28a3681e7291c078ca4b01df166451640ed81da0c4c23b8b0d1342124c4cd40ed81da369c4cd40ed892a00aa075c69f048a3ea2073c02b01ce26844cd899d005600042b9899081cf266c23b899d0c961ecc32188ef1126073a071c0011bfe21d412d40dd87de1e541f940cf9a5a01a2065c081025a3f3c1c2403f807e044a063cc010a6902f61028682817712240cf40b581f23362057c5df019502a602988c8814b0bbc0164091823218b2041cee71ab100de1ea83e908d202f426f84dd106500c60188e9b006200145f74031800a00c401b8bc480fb000434f80a900fa024405288a701060bbc46485f30aba050a041c37701061a7c05288a7015e1c0411488c70f0a156c7f387b4815f0ddc041869f1a5e2302048c377011201a203ec0a90d3e13441bb80af0f0a1ed437387eb016a028c0488a0d168a01f205ac377011231ba057c0a900021a7c05288b501520ddc0418ff281530b7c173898b05d60b9c054899f0ca6229a054c2e70d3e0004040905107ee1ec43db802b0e7a16b409681d103a6172c154830f20ae2632052c17520a1002e1c4800a8147296c20e8a60814332941f3808981123ba47c9808902963a7c2bc820501ee2dcc2ce872b07ca028405180010da239247038c131096052c68e822304422ffc279824908b60e0a051c0a101123a7c102872b0b3a052c2bc80011a3a08845ff82490fb626c2050c0891d3e052c2bc800118a5025e09c81590bfe0a5c80a80ec812b1a6c37b865c812317cc1a8408981120bbc01688ef133a262c048809513361a943c282990f6600ac3e28313061e26844c6863d04b6196a04ac09101120bbc016800711de263c04a802b027234a2048c20501121abc177802d000e23bc4c78001000a1e1c2f2809113360f9404a802b02a204e440f856f00ca15f204ac991133a0c4c82c89a104b6265434e842881230224177802d000223bc4c58159133a0b6c48e850e80fb000403e40898ae200040638dfc80fb) (ReplayFast.packedGroup 6 0x20a038cc0f010e0e4c68c802309ea137c584856b011d018610585370a2a06cc0a490970e0d011e03280471919015e0328dfc807f0194023803f1919011e00a80050106086c275880d04aa267a01fc3c71bf500ce04d800980020022018c139017500260048031194a00540198a3901122c34259808c806700240098dff0062329400d821f01f100c600480130ac20b6c0008dff1dae002c00d80f9006216642f9804303fa1fd451780cd07b900c66ff801b01f23b5c005808904b6018448d401b85de00b412d4009800202a417a83130126028432a8417004600cc04c86a7085a10c42b08d1d0c2a008c1bb80131bfe006c02b853b05f200c4023803f055e002200dc02306ee004c6ff807118023e9400d87f10aea21444b38802807f35546ae835b1aad00ce0548d1d05ea0c4c05380a901421954019803f00460ddc20b8dfd0016036c2ac8dfb0862084201fc02306ee024c20b803f013a32546458c8f0bb210c425b8c84806704d4015800b01b600cc01f805b14ae025452e40338a9e008c015800b01b61a84022838b090202b4019807714a627dc06f821c815b002c06885cd0b6627d2054c0ad1dce000405440ad80022c62054c2f50872029e0508313014e036c6fd40a7814210b44928bbb019a17aa050c0130d56120a003c2590e9e3bb43aa86d50e963a841e2851d0192001c13590770af603f43a1406f963202841bb80050a5a01bc2b640a1800a314a04fc0131bfd00661638018803f005c00f80b102d207ba04cc01318c602645f6409582fa1752026c5fd0886074c026408d80a63232023c047054901ce2de808c809b06e4331403f815228da00cc29f054200641d1403d921602540214025807a00fc01240158002024c00a8881003a024c0e18015037a28a418980f31bfd00560328093062600740398093035a06dc124870d04920134050809f015a029c16680b88007000c00a40cd80060372054c0030151006e00d85028067000c01940c780060412060c003042502f600d818e8167000c2cf40ad80061f2a055c00304a5028600180d4813f000c6b640998036188204bc0031f19024e00180d6811f000c049408b8006229a044c003119501de00188c480bb000c44e405b8006232202cc00311a1015600188b08093000c1f6404580060fba021c0031175006e001801a807701645164039817e257a011c00307e5004e0028044800f00e4369400380020014607800500aa001c02d80130116008c00280891dd20ddc1cb8003008626740008bd5062600ea001c31f000a008c0098089072e0f8c1028563021602ac02e800302a20dd403b8311009210e4223840506750126000827500462ffc0244077800a042c04483e30046004c1cb8003063e02ac02e82750ac6027c047804880070a6c10281ad000601da047c2050ac6008c050800502a206441ba4077819a376c0598f1c8087001c2b1809f00b6010c009808b00460bc40008bd504b60afc6f18e0700ee3672003c05b000a023c0038054811f08140028117011e022c0118099004e12fc02a8205000a045c072808f0e262dcc4ba83ad0b3a010c045802313b20bc433880971d89026610280a1000a0264395409f80b6022c011800104b60cb204cc01300460e5a047c99100b7004c124820500460284002805b02123ba4047872a80b7016c00982490112008c002808f8b3a12b202dc013000a3ba4362404398de004c10287d3000a008c04483971b860924003899d07c61abc04580c70c5a02b45b98ee90bcd004e00080130ac63b0458c4013808631bc04483e306ee18a435782050fa6022c011800501ee045c2ce80bd01ca145c009805b1bfe085c6468ddf1e8e027c4ff809880b7010c63786af0c52081400281170a2e022c011805a808703641028005011e2dcc2ce81b10ae20f8c60f8b290e26010c1bb8941023e008c5b182d701823b347a3852d0022118c18f86108183081400281171212008c0008216811f047c02180cf16c63b0408580c1040a022c01180050fa215842748439087a023c20a882b09560b3407140cf9d8215c4178812f0331010e2b883e3023e030460f80cf021638bc0218b6301b30bc409780688087010c102808b0046046c51680010461033e2b88377183e08140458023000a03dc5b981170b3a24240d88027009628b46cc8ddf181e2ffc1688f471ab1022e00e87fc80b304fc4854045803a0152011c065000a3b9c362800500ca03640228ee70046033c02c8d8b133a171c6ac405981b201140328ee7000a0e1c01180cf04e60ddc07b808b1886396402c81571bf9022e06c804500ca001404584e51339022e002806501b201141c38ee70046033c07480690c360bac0458e5c81d3001c4ce85c71579033e73e8c451d02033c6c682570572001c69340239dce03641c3804500ca00140118e7d188a396c3a08d8c804703640328045070e3b9c1bb800501ee09cc362899d09ca03a46fe8de900463562074d0a30b8e16240ab40e1921604e401540d981121582065c5570ab6267a052c5991bfd028e0258bfe81330f141924097878604cc0134015827a10e400a409580fe2642046c0f50b7500ee43a8dff1ab20ccc6078d990b2e25cc7e883fa804b00ec6654015802a026c45f808d121e00944b88139012e2732012c8bf00161a94046890f002a0094188802b0522))) (q (q (ReplayFast.packedGroup 5 0x9e0108b0d004612cc00b84a507c200ac23b899d004e01544e389db139202fc069804e804f00344cf8b0d004612cc00b84a500260f840158027009637fa013c99d132626642db863b0d4216c4200845f05a61e8c30b81d700c5008e006802113ca00047004017802e008403e40178002022c006800511de263c04080168043000c18980230042000c18980c111de267c4c8899b005603b413c40218006039c04c401f803e20243da88610fd608aa00fc1fd03f6017200dc5870059005e02b80848023242c0058011122a000c0b1891b0b3200046ff40118002004c00880a512350046189805d00a6024c00b801b0b32246c015891300d6125432589030f66190c3bb801f123200441cc83c9066a00842558cb48043004c48783c308c20cc200fc02b0026019c1c481a4803701740498053002632e200bc02b00ba2b843d9864300a62962008c4d100ba014c011804503fa13c4039835506d200840268910801f267435081f50be60044000800e8023038421d400f8c8216643ff87ae801b08243588321003a0004001801b1bfd000e58684df016e01640078b0d0006019425382f50d5204f400686931a1e0a8a006cb0d00060194007800d00260044051400f801a2c34001806500260bd43548f87145a003c00883111a521a3434982cb002a052c0638abb18a1004600a866b007e030a007cb0d000a0bd47c3890f012e031c0b5400d85ea3e1c1c44003961a129c17a86a91f0e000c007803b00da005c818834b00ea0d3427b800d0022104c02f806d1026004c1aa80910e16155c13b8e72802f0bd40018f87001e01b4586803b194a005402484a709be1aa4013803f07b2125c58682f51f0e00dc09e80c7194d003e58680130006329400a8049094e137c17a86a91f0e043c00780c3006e00fc1ec8d291df2125c68f800100723232007cb0d094e0bd41a58075069a13d427b800f00220ec42098d1718be0efc690400380b20bd401a8003014628b2001c03500060f8458684a709be11dc17a86a90cce0054013803f005211a475583ad018a02bc0078017003e01e409e80610c26020a01ac035070e2c3417a8003094e0bc45b1807080072c3425384df05ea3e1c4bb860b0c0e000c8188b81070e021c02583110082011a043c003006b000401a400385ea2c3425386a91f4a34f41518002804f004c01340838016280c51d8a491426109c52140598d5218ca01cc03900b101c67c38311015501a6088806880c302f4186403b896200ea02bc0cb1339011e12489630382264401a8396807f0f5c17c84a7008900d604f803f00ae011c1df8def1c0209b401a83271bee37a42ec807100c2) (ReplayFast.packedGroup 3 0x1410d8787049e071a003c007001e01440048fda801f001c0328005043600041e589a904ae0032003c007001e401c1878033000d003e002821b0ac20b1c43a800c800f001c00a8068800f086c002802500d2007400b8021001e000400e8295000a086c6ff88971c020f2c62a8007016a338c17e801880430004037400f801e33ea00bc21b00022242007c18b0992206a006c00d1336003c0768990801f022c00b800f133a3b843d987c500560c3c4c6865f1321005e01089a0801f00844d08991001a022c00080eb1335003600b802111de00344cf8b0d08ee008c25984a507c200ac01380b3001e271c4ed80311391)) (q (ReplayFast.packedGroup 2 0x16002800d0ac2002400080071a3a000403d8007005e052c124400f80360032004c07f0021001e5f38013001a003c0258007000a086c12782510012158c34c86b5177a01941e284bc801f001c002821b001a37fc0048563001e1a5c21a806510a20f1401e400f801a001c002821b081a0abc1064009800e) (ReplayFast.packedGroup 1 0x10006004c0058005011200246ff40038006001a004c5990085001e005800500ee0174007805b0002022c2ac82ed003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26995 : (runProg 6 (evenMask 217) (s26995,get4 s26995 0) p26995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h84 h86 h88 h90 h94 h96 h102 h104 h108 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2107,(R Z6778 u122 122),Z2107,Z2107⟩,⟨(R u63 Z3036 63),(R (R (R (R Z7560 u44 44) u88 88) u108 108) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z159,(R Z4604 u102 102),Z159,Z159⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5790 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2353,(R Z6932 u88 88),Z2353,Z2353⟩,⟨(R u63 Z3244 63),(R (R (R Z7848 u44 44) u108 108) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4936 u76 76) u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 Z1480 94),Z6107,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2532 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3463⟩,⟨⟨Z643,Z5183,Z643,Z643⟩,⟨(R (R Z1840 u40 40) u44 44),Z6564,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2727 113),Z7266,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5376 u22 22) u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2154,Z6816,Z2154,Z2154⟩,⟨(R Z3094 u44 44),(R (R Z7625 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4751 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),(R Z5810 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2369,(R (R Z6996 u44 44) u108 108),Z2369,Z2369⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5022 u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z6152 u44 44) u108 108),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2548 49),Z7161,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3519⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5207 u22 22) u84 84) u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1893,Z6660,Z1893,Z1893⟩,⟨(R Z2778 u22 22),(R (R Z7327 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R (R (R Z5394 u22 22) u86 86) u120 120),Z971,Z971⟩,⟨(R Z2212 u44 44),(R (R Z6874 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z7746,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4793 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1362,(R Z5854 u120 120),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7036 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3325⟩,⟨⟨(R u26 Z478 26),(R (R Z5070 u84 84) u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1737,Z6256,Z1737,Z1737⟩,⟨(R u113 Z2623 113),Z7185,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3593⟩,⟨⟨(R u94 Z716 94),(R (R Z5281 u84 84) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1941,Z6718,Z1941,Z1941⟩,⟨Z2860,(R Z7422 u122 122),Z2860,Z2860⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4298 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R (R (R Z5415 u22 22) u86 86) u120 120),Z995,Z995⟩,⟨Z2326,(R (R Z6896 u44 44) u108 108),Z2326,Z2326⟩,⟨(R Z3202 u30 30),(R (R Z7809 u44 44) u108 108),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4901 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1398 26),Z6024,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2503 u108 108),(R Z7067 u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3399⟩,⟨⟨(R u79 Z551 79),(R Z5158 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1787,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1787,Z1787⟩,⟨Z2671,Z7219,Z2671,Z2671⟩,Z3651⟩,⟨⟨(R u79 Z744 79),(R Z5309 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2061 104),Z6746,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2953 113),(R Z7527 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5348 u22 22) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2113,(R Z6794 u88 88),Z2113,Z2113⟩,⟨(R u127 Z3050 127),(R (R Z7565 u88 88) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z164,(R Z4620 u102 102),Z164,Z164⟩,⟨Z1188,(R Z5797 u102 102),Z1188,Z1188⟩,⟨Z2357,(R Z6951 u88 88),Z2357,Z2357⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z379 u40 40),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1490,(R Z6116 u88 88),Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1847,(R (R Z6584 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u113 Z2738 113),(R (R Z7283 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5381 u22 22) u86 86),Z917,Z917⟩,⟨(R Z2162 u44 44),(R Z6828 u122 122),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3106,(R Z7632 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4775 u84 84) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1291 26),(R (R Z5815 u102 102) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2378,Z7010,Z2378,Z2378⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5027 u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),(R (R (R Z7166 u44 44) u108 108) u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3545⟩,⟨⟨Z702,(R Z5241 u84 84),Z702,Z702⟩,⟨Z1911,(R (R Z6676 u44 44) u108 108),Z1911,Z1911⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7338 u44 44) u108 108),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,(R (R Z5401 u22 22) u86 86),Z977,Z977⟩,⟨Z2231,(R Z6880 u122 122),Z2231,Z2231⟩,⟨(R u127 Z3162 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4797 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1370,Z5864,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7040,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3352⟩,⟨⟨(R Z507 u76 76),(R (R Z5076 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1758,(R Z6296 u88 88),Z1758,Z1758⟩,⟨(R u113 Z2634 113),Z7193,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u15 Z727 15),(R Z5291 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1946 u40 40),Z6729,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2874,(R (R Z7480 u44 44) u108 108),Z2874,Z2874⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R Z5506 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2330,Z6901,Z2330,Z2330⟩,⟨(R u94 Z3218 94),(R Z7816 u122 122),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4912 u76 76) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1409 26),Z6035,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2515 49),(R Z7085 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3436⟩,⟨⟨(R Z562 u76 76),(R (R Z5162 u102 102) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1796,(R (R Z6400 u88 88) u122 122),Z1796,Z1796⟩,⟨(R Z2694 u120 120),Z7230,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3658⟩,⟨⟨(R u79 Z750 79),(R (R Z5315 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z6751,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R Z2961 u122 122),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3987 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2133,(R Z6803 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3062 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4668,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5801 u102 102),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2361,(R Z6956 u88 88),Z2361,Z2361⟩,(R u127 Z3255 127)⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6131,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2540 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1856 104),Z6608,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2745 113),Z7290,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4166,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R (R (R Z5385 u22 22) u86 86) u102 102),Z941,Z941⟩,⟨Z2180,(R Z6847 u122 122),Z2180,Z2180⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7673 u44 44) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4783 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1298 26),Z5823,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2386,(R Z7015 u122 122),Z2386,Z2386⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6203,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2574 113),(R Z7171 u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3564⟩,⟨⟨(R u94 Z707 94),(R Z5270 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1922 u102 102),(R (R Z6684 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z7375,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,(R (R Z5406 u22 22) u86 86),Z983,Z983⟩,⟨(R Z2240 u108 108),Z6884,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7767 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4861,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1377,Z5980,Z1377,Z1377⟩,⟨Z2454,(R (R Z7048 u44 44) u108 108),Z2454,Z2454⟩,Z3375⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5081 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1762,(R Z6363 u88 88),Z1762,Z1762⟩,⟨Z2653,(R Z7202 u88 88),Z2653,Z2653⟩,Z3637⟩,⟨⟨(R u15 Z732 15),(R Z5296 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2001 u40 40),Z6733,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2883 u40 40),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3810⟩⟩,⟨⟨⟨Z141,(R (R Z4312 u22 22) u86 86),Z141,Z141⟩,⟨(R Z1072 u86 86),(R Z5676 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2344,Z6905,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R (R (R Z7836 u44 44) u108 108) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4922 u76 76) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6083 u44 44) u108 108),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2524 49),(R Z7092 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨(R Z588 u44 44),Z5174,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1814,(R (R Z6476 u44 44) u108 108),Z1814,Z1814⟩,⟨(R (R Z2698 u84 84) u120 120),Z7249,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,Z3665⟩,⟨⟨Z758,(R (R Z5320 u22 22) u86 86),Z758,Z758⟩,⟨(R (R u104 Z2081 104) u120 120),Z6761,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z2977,(R Z7542 u88 88),Z2977,Z2977⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5361 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2144,Z6808,Z2144,Z2144⟩,⟨Z3082,Z7608,Z3082,Z3082⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4733 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u26 Z1242 26),(R Z5806 u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2365,(R (R Z6966 u44 44) u108 108),Z2365,Z2365⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z406,(R (R (R Z4950 u22 22) u76 76) u86 86),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6140,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z7147 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3508⟩,⟨⟨Z680,(R (R (R Z5203 u22 22) u84 84) u86 86),Z680,Z680⟩,⟨Z1871,Z6624,Z1871,Z1871⟩,⟨Z2767,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2767,Z2767⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4184,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z965 u84 84),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6860,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3124,(R (R (R Z7681 u44 44) u108 108) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z244,(R (R Z4789 u22 22) u86 86),Z244,Z244⟩,⟨(R u26 Z1308 26),Z5843,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2397,(R (R Z7029 u44 44) u108 108),Z2397,Z2397⟩,Z3320⟩,⟨⟨(R u26 Z471 26),(R Z5066 u84 84),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1733,(R (R Z6215 u44 44) u108 108),Z1733,Z1733⟩,⟨(R u49 Z2598 49),Z7175,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3578⟩,⟨⟨Z712,(R Z5276 u84 84),Z712,Z712⟩,⟨Z1931,(R Z6712 u122 122),Z1931,Z1931⟩,⟨(R u127 Z2849 127),Z7395,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4288 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z987,(R (R Z5411 u22 22) u86 86),Z987,Z987⟩,⟨Z2312,Z6891,Z2312,Z2312⟩,⟨Z3198,(R (R Z7788 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4888,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1393 u95 95),(R (R Z6012 u44 44) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2478 u40 40),(R Z7054 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3393⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1771,(R Z6372 u88 88),Z1771,Z1771⟩,⟨Z2665,(R (R (R Z7210 u44 44) u88 88) u108 108),Z2665,Z2665⟩,Z3644⟩,⟨⟨(R u15 Z739 15),(R Z5303 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2007 104),Z6738,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3828⟩⟩,⟨⟨⟨Z152,Z4490,Z152,Z152⟩,⟨Z1154,(R Z5776 u120 120),Z1154,Z1154⟩,⟨Z2349,Z6915,Z2349,Z2349⟩,⟨(R u63 Z3237 63),(R (R Z7844 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z356,(R (R Z4932 u76 76) u84 84),Z356,Z356⟩,⟨(R Z1470 u30 30),Z6095,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),Z7099,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨Z1821,(R (R Z6551 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u49 Z2706 49),Z7257,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,Z6766,Z2095,Z2095⟩,⟨Z2986,(R (R Z7556 u88 88) u122 122),Z2986,Z2986⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),(R (R Z5345 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2108,(R Z6779 u88 88),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z7562 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z160,(R (R Z4612 u102 102) u120 120),Z160,Z160⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5791 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2354,(R Z6946 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R Z7850 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z376 u40 40),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u94 Z1481 94),Z6108,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2533 113),Z7115,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨(R u79 Z645 79),Z5185,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6568 u122 122),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2731 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4126 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5378 u22 22) u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2155,(R Z6817 u122 122),Z2155,Z2155⟩,⟨(R Z3095 u44 44),(R (R (R Z7626 u44 44) u108 108) u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4752 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1285 u90 90),(R (R Z5811 u102 102) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2370,Z6997,Z2370,Z2370⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5024 u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1659,Z6155,Z1659,Z1659⟩,⟨(R u49 Z2549 49),(R (R Z7163 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R Z695 u30 30),(R Z5218 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1894,Z6663,Z1894,Z1894⟩,⟨(R (R Z2800 u102 102) u120 120),Z7329,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4220 u84 84) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R (R Z5398 u22 22) u86 86),Z973,Z973⟩,⟨(R Z2214 u44 44),(R (R Z6875 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z7754 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z269,(R (R Z4794 u22 22) u86 86),Z269,Z269⟩,⟨Z1364,Z5856,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7037,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3326⟩,⟨⟨Z492,(R Z5071 u84 84),Z492,Z492⟩,⟨Z1752,(R (R Z6276 u44 44) u108 108),Z1752,Z1752⟩,⟨(R u113 Z2624 113),Z7186,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3595⟩,⟨⟨(R u94 Z717 94),(R (R (R Z5282 u84 84) u102 102) u120 120),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1942,Z6721,Z1942,Z1942⟩,⟨Z2863,(R (R Z7429 u44 44) u108 108),Z2863,Z2863⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4300 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,(R (R (R Z5416 u22 22) u86 86) u120 120),Z996,Z996⟩,⟨Z2327,Z6898,Z2327,Z2327⟩,⟨(R Z3203 u30 30),(R (R Z7810 u44 44) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4904 u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1402,(R Z6025 u122 122),Z1402,Z1402⟩,⟨(R u49 Z2509 49),(R Z7068 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3432⟩,⟨⟨(R u79 Z555 79),(R Z5159 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,(R Z6388 u88 88),Z1788,Z1788⟩,⟨Z2673,(R (R Z7222 u44 44) u108 108),Z2673,Z2673⟩,Z3652⟩,⟨⟨(R u79 Z746 79),(R (R Z5310 u84 84) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2063 104),(R Z6747 u122 122),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2955 113),(R Z7529 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2122,(R Z6798 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R (R Z7566 u88 88) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z165,Z4622,Z165,Z165⟩,⟨Z1189,(R Z5798 u102 102),Z1189,Z1189⟩,⟨Z2358,(R Z6953 u88 88),Z2358,Z2358⟩,(R u127 Z3251 127)⟩,⟨⟨(R u104 Z383 104),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1492,Z6119,Z1492,Z1492⟩,⟨(R u113 Z2537 113),Z7134,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3491⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1850 104),Z6588,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2739 113),(R (R Z7284 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩⟩,⟨⟨⟨Z35,Z4158,Z35,Z35⟩,⟨Z922,(R (R (R Z5382 u22 22) u86 86) u102 102),Z922,Z922⟩,⟨Z2167,Z6840,Z2167,Z2167⟩,⟨Z3115,(R (R Z7647 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z226 65),(R Z4777 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1292 26),(R Z5816 u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2380,(R (R Z7011 u44 44) u108 108),Z2380,Z2380⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5028 u76 76) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6168 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),Z7167,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3546⟩,⟨⟨(R u94 Z703 94),(R Z5245 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1918 u102 102),(R (R Z6679 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7357 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4254 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,(R (R Z5402 u22 22) u86 86),Z980,Z980⟩,⟨(R Z2236 u108 108),Z6881,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z7762 u44 44) u108 108) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4798 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1371,(R Z5869 u120 120),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7043,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5078 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1759 u102 102),(R (R Z6331 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2635 113),Z7194,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u15 Z728 15),(R Z5292 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1948 u40 40),(R Z6730 u122 122),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2877,(R (R (R Z7482 u44 44) u108 108) u122 122),Z2877,Z2877⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),(R Z5618 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2341,Z6902,Z2341,Z2341⟩,⟨(R u94 Z3219 94),(R (R Z7833 u44 44) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4918 u76 76) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1410 26),Z6052,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2518 49),(R Z7086 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3437⟩,⟨⟨Z579,(R Z5163 u102 102),Z579,Z579⟩,⟨Z1800,(R (R Z6432 u44 44) u108 108),Z1800,Z1800⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z7233 u44 44) u108 108),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3660⟩,⟨⟨(R u79 Z751 79),(R (R Z5317 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6752,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2966,(R (R Z7538 u88 88) u122 122),Z2966,Z2966⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5356 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2134,(R Z6804 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3063 127),Z7601,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z189 u76 76),Z4672,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5802 u102 102),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2362,(R Z6957 u88 88),Z2362,Z2362⟩,(R u127 Z3257 127)⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6135,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2541,Z7142,Z2541,Z2541⟩,Z3500⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1857 104),(R (R Z6611 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2753,(R Z7291 u122 122),Z2753,Z2753⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R (R (R Z5386 u22 22) u86 86) u102 102),Z960,Z960⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6851 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7678 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4784 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1302 26),Z5824,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2387,(R (R Z7022 u44 44) u108 108),Z2387,Z2387⟩,Z3317⟩,⟨⟨(R u65 Z452 65),(R Z5058 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6211,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),(R Z7172 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3566⟩,⟨⟨(R u94 Z709 94),(R Z5272 u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1923,(R (R (R Z6687 u44 44) u108 108) u122 122),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R (R Z7389 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z984,(R (R Z5408 u22 22) u86 86),Z984,Z984⟩,⟨Z2241,Z6886,Z2241,Z2241⟩,⟨Z3175,Z7770,Z3175,Z3175⟩⟩,⟨⟨(R Z295 u102 102),(R Z4870 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1381,Z5991,Z1381,Z1381⟩,⟨(R (R Z2475 u40 40) u44 44),Z7050,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3378⟩,⟨⟨Z512,(R (R Z5082 u22 22) u86 86),Z512,Z512⟩,⟨(R Z1763 u102 102),(R Z6364 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2655,(R Z7203 u88 88),Z2655,Z2655⟩,Z3639⟩,⟨⟨(R u15 Z735 15),(R Z5297 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2002 u40 40),(R Z6734 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2884 u40 40),(R Z7498 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3813⟩⟩,⟨⟨⟨Z146,Z4438,Z146,Z146⟩,⟨(R Z1074 u86 86),(R Z5754 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2345,Z6907,Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z7840,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4924 u76 76) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,(R (R Z6084 u44 44) u108 108),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z7093 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨(R Z589 u44 44),(R Z5175 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1815,Z6536,Z1815,Z1815⟩,⟨(R (R Z2699 u84 84) u120 120),(R (R Z7252 u44 44) u108 108),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,Z3666⟩,⟨⟨(R u15 Z759 15),(R (R Z5321 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z6762,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u26 Z2978 26),(R Z7544 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5362 u22 22) u86 86),Z864,Z864⟩,⟨Z2145,Z6812,Z2145,Z2145⟩,⟨Z3086,(R (R Z7618 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4734 u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1274,(R Z5807 u102 102),Z1274,Z1274⟩,⟨Z2366,Z6968,Z2366,Z2366⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z7150,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3510⟩,⟨⟨Z689,(R (R (R Z5204 u22 22) u84 84) u86 86),Z689,Z689⟩,⟨Z1873,(R (R Z6655 u44 44) u108 108),Z1873,Z1873⟩,⟨Z2774,(R Z7317 u88 88),Z2774,Z2774⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z5390 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2187 u122 122),Z6861,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3127 63),(R (R Z7736 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,(R (R (R Z4790 u22 22) u86 86) u102 102),Z247,Z247⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5847 u120 120),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R Z2398 u102 102),(R (R (R Z7030 u44 44) u108 108) u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3321⟩,⟨⟨Z472,(R Z5067 u84 84),Z472,Z472⟩,⟨Z1734,(R (R Z6216 u44 44) u108 108),Z1734,Z1734⟩,⟨(R u49 Z2610 49),Z7179,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3579⟩,⟨⟨(R u94 Z713 94),(R (R Z5278 u84 84) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1932,Z6713,Z1932,Z1932⟩,⟨(R u127 Z2850 127),(R Z7396 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4292 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R (R (R Z5412 u22 22) u86 86) u120 120),Z988,Z988⟩,⟨Z2313,Z6892,Z2313,Z2313⟩,⟨(R Z3199 u30 30),(R (R Z7789 u44 44) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4889,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1394,Z6015,Z1394,Z1394⟩,⟨(R (R Z2479 u40 40) u44 44),Z7055,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3394⟩,⟨⟨(R u15 Z519 15),(R (R Z5086 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1782,(R Z6379 u88 88),Z1782,Z1782⟩,⟨Z2666,(R Z7212 u88 88),Z2666,Z2666⟩,Z3645⟩,⟨⟨(R u15 Z741 15),(R Z5306 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2009 104),Z6739,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R Z7509 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩⟩,⟨⟨⟨Z155,Z4561,Z155,Z155⟩,⟨Z1168,Z5778,Z1168,Z1168⟩,⟨Z2350,(R (R Z6927 u44 44) u108 108),Z2350,Z2350⟩,⟨(R u63 Z3238 63),(R (R (R Z7845 u44 44) u108 108) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z359,(R (R Z4933 u76 76) u84 84),Z359,Z359⟩,⟨(R Z1471 u30 30),Z6096,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨(R u15 Z621 15),Z5179,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1822,(R (R Z6552 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u49 Z2707 49),(R (R Z7260 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3682⟩,⟨⟨(R u15 Z765 15),(R (R Z5325 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2096,(R (R Z6774 u44 44) u108 108),Z2096,Z2096⟩,⟨Z3018,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3018,Z3018⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5346 u22 22) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2110,(R Z6792 u122 122),Z2110,Z2110⟩,⟨(R u127 Z3045 127),(R (R Z7563 u88 88) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z161,(R Z4616 u102 102),Z161,Z161⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5792 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2355,(R Z6949 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R Z7851 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u94 Z1482 94),Z6111,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2534 113),Z7128,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R u79 Z646 79),Z5188,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6579,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2732 113),Z7268,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5379 u22 22) u86 86) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2156,(R (R Z6824 u44 44) u108 108),Z2156,Z2156⟩,⟨(R Z3096 u44 44),(R Z7629 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),Z4761,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),(R Z5812 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2375,Z6999,Z2375,Z2375⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5025 u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z7164 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3525⟩,⟨⟨(R Z696 u30 30),(R Z5220 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1896,Z6668,Z1896,Z1896⟩,⟨(R (R Z2801 u86 86) u120 120),Z7330,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4228 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,(R (R Z5399 u22 22) u86 86),Z974,Z974⟩,⟨Z2229,(R (R Z6876 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4795 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1366,(R Z5857 u120 120),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7038,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3328⟩,⟨⟨Z503,(R (R Z5073 u22 22) u86 86),Z503,Z503⟩,⟨Z1753,Z6280,Z1753,Z1753⟩,⟨(R u113 Z2632 113),Z7189,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨Z719,(R (R Z5283 u84 84) u102 102),Z719,Z719⟩,⟨Z1943,(R (R Z6726 u44 44) u108 108),Z1943,Z1943⟩,⟨Z2866,Z7462,Z2866,Z2866⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4301 u22 22) u86 86) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z5417 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2328,Z6899,Z2328,Z2328⟩,⟨(R u94 Z3212 94),(R (R (R Z7811 u44 44) u108 108) u122 122),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,(R Z6028 u122 122),Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z7069,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3433⟩,⟨⟨(R u79 Z556 79),(R Z5160 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1789,(R Z6391 u88 88),Z1789,Z1789⟩,⟨Z2681,Z7224,Z2681,Z2681⟩,Z3654⟩,⟨⟨(R u79 Z747 79),(R Z5312 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2065 104),Z6748,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2956 113),(R (R Z7530 u88 88) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3985 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5350 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2130,(R Z6800 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3057 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z174,Z4626,Z174,Z174⟩,⟨Z1192,(R (R Z5799 u102 102) u120 120),Z1192,Z1192⟩,⟨Z2359,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2359,Z2359⟩,(R u127 Z3253 127)⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1499 u95 95),Z6120,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2538 113),Z7135,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3495⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z1851 104),Z6596,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2743 113),(R (R Z7285 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4162,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R (R Z5383 u22 22) u86 86) u102 102),Z926,Z926⟩,⟨Z2169,(R (R Z6843 u44 44) u108 108),Z2169,Z2169⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7655 u44 44) u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4781 u84 84) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1296 26),(R Z5820 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2381,Z7012,Z2381,Z2381⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z447 65),(R Z5040 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6175,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2571 113),Z7168,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3547⟩,⟨⟨(R u94 Z705 94),(R (R Z5268 u84 84) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1919 u102 102),(R (R Z6680 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7371,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4264 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z981,(R (R Z5404 u22 22) u86 86),Z981,Z981⟩,⟨(R Z2237 u108 108),(R Z6882 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),Z7763,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z275,(R Z4804 u102 102),Z275,Z275⟩,⟨Z1375,Z5946,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7044,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3359⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5079 u22 22) u86 86) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1760 u102 102),(R (R Z6332 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z7197 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u15 Z730 15),(R Z5294 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,Z6731,Z1977,Z1977⟩,⟨(R Z2880 u40 40),(R Z7491 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4308 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R Z5621 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2342,(R Z6903 u88 88),Z2342,Z2342⟩,⟨(R u94 Z3223 94),(R (R Z7834 u44 44) u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4919 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1414,Z6063,Z1414,Z1414⟩,⟨(R u49 Z2521 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3439⟩,⟨⟨Z586,(R Z5164 u102 102),Z586,Z586⟩,⟨Z1812,Z6444,Z1812,Z1812⟩,⟨(R (R Z2696 u84 84) u120 120),Z7235,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3661⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6754,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u26 Z2969 26),(R Z7540 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5359 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,(R (R Z6805 u88 88) u122 122),Z2135,Z2135⟩,⟨Z3071,(R Z7604 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R Z190 u84 84),(R Z4682 u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,(R Z5803 u102 102),Z1235,Z1235⟩,⟨Z2363,(R (R Z6958 u88 88) u122 122),Z2363,Z2363⟩,(R u127 Z3258 127)⟩,⟨⟨(R u104 Z397 104),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6136,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),(R Z7144 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3505⟩,⟨⟨Z669,(R (R (R Z5201 u22 22) u84 84) u86 86),Z669,Z669⟩,⟨(R u104 Z1863 104),(R (R Z6612 u44 44) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2756,(R Z7292 u122 122),Z2756,Z2756⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4176,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),Z961,Z961⟩,⟨(R Z2184 u108 108),(R Z6855 u122 122),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7679 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4786 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1303 26),(R Z5840 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2390,(R (R Z7027 u44 44) u108 108),Z2390,Z2390⟩,Z3318⟩,⟨⟨Z459,(R Z5063 u84 84),Z459,Z459⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨(R Z2593 u122 122),Z7173,(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3572⟩,⟨⟨Z710,(R Z5273 u84 84),Z710,Z710⟩,⟨Z1929,(R (R (R Z6688 u44 44) u108 108) u122 122),Z1929,Z1929⟩,⟨(R u63 Z2826 63),(R (R Z7390 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩⟩,⟨⟨⟨Z88,(R (R Z4282 u22 22) u86 86),Z88,Z88⟩,⟨Z985,(R (R (R Z5409 u22 22) u86 86) u120 120),Z985,Z985⟩,⟨Z2295,(R Z6887 u88 88),Z2295,Z2295⟩,⟨Z3177,(R (R Z7782 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4871 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1390 u95 95),Z6007,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2476 u40 40) u44 44),Z7051,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3380⟩,⟨⟨(R u15 Z513 15),(R (R Z5083 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1765,(R Z6368 u88 88),Z1765,Z1765⟩,⟨Z2656,(R Z7205 u88 88),Z2656,Z2656⟩,Z3641⟩,⟨⟨(R u15 Z737 15),(R Z5299 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2004 104),Z6735,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2885 u40 40),(R Z7499 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3814⟩⟩,⟨⟨⟨Z148,Z4442,Z148,Z148⟩,⟨Z1129,(R Z5755 u102 102),Z1129,Z1129⟩,⟨Z2347,Z6909,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z7841 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4927 u76 76) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1468 u30 30),Z6087,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2526 113),(R (R Z7094 u88 88) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3454⟩,⟨⟨(R Z590 u44 44),Z5176,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1817,Z6540,Z1817,Z1817⟩,⟨Z2700,Z7253,Z2700,Z2700⟩,Z3670⟩,⟨⟨(R u15 Z760 15),(R (R Z5322 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R Z6763 u122 122),Z2083,Z2083⟩,⟨(R u26 Z2981 26),(R (R Z7545 u88 88) u122 122),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z879 26),(R (R (R Z5373 u22 22) u86 86) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2146,(R (R Z6813 u44 44) u108 108),Z2146,Z2146⟩,⟨(R Z3092 u44 44),(R (R Z7623 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z194,(R (R (R Z4735 u22 22) u76 76) u86 86),Z194,Z194⟩,⟨Z1280,(R (R Z5808 u102 102) u120 120),Z1280,Z1280⟩,⟨Z2367,(R (R Z6977 u44 44) u108 108),Z2367,Z2367⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z414 1),(R Z4989 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6148,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2546 49),(R Z7151 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3512⟩,⟨⟨(R Z692 u30 30),(R (R (R (R Z5205 u22 22) u84 84) u86 86) u120 120),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1881,(R (R Z6656 u44 44) u108 108),Z1881,Z1881⟩,⟨(R Z2775 u22 22),(R Z7318 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5391 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6862 u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3128 63),(R (R Z7743 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z251,(R (R Z4791 u22 22) u86 86),Z251,Z251⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z5850 u120 120),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R Z2400 u102 102),Z7032,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3322⟩,⟨⟨(R u26 Z473 26),(R Z5068 u84 84),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1735,Z6219,Z1735,Z1735⟩,⟨(R u113 Z2621 113),Z7180,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3589⟩,⟨⟨(R u94 Z714 94),(R (R Z5279 u84 84) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1933,Z6714,Z1933,Z1933⟩,⟨(R u127 Z2852 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4294 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R (R Z5413 u22 22) u86 86),Z989,Z989⟩,⟨Z2318,Z6893,Z2318,Z2318⟩,⟨(R Z3200 u30 30),(R (R (R Z7790 u44 44) u108 108) u122 122),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z300,(R Z4891 u120 120),Z300,Z300⟩,⟨(R u26 Z1396 26),Z6019,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u104 Z2494 104),(R (R Z7063 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3395⟩,⟨⟨(R u15 Z531 15),(R (R Z5087 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1783,(R Z6380 u88 88),Z1783,Z1783⟩,⟨Z2667,(R (R Z7214 u88 88) u122 122),Z2667,Z2667⟩,Z3647⟩,⟨⟨(R u79 Z742 79),(R (R Z5307 u84 84) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2010 104),(R (R Z6743 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),(R Z7523 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩⟩,⟨⟨⟨Z156,(R Z4593 u102 102),Z156,Z156⟩,⟨Z1174,Z5779,Z1174,Z1174⟩,⟨Z2351,Z6929,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R (R Z7846 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z364,(R (R (R Z4934 u76 76) u84 84) u120 120),Z364,Z364⟩,⟨(R u94 Z1478 94),(R Z6100 u122 122),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2530 113),Z7104,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R u15 Z622 15),(R Z5180 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1828,Z6555,Z1828,Z1828⟩,⟨(R u49 Z2718 49),Z7262,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3683⟩,⟨⟨(R u15 Z767 15),(R (R Z5326 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2102,Z6776,Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R Z5347 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2112,(R Z6793 u88 88),Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R Z7564 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z162,(R Z4617 u102 102),Z162,Z162⟩,⟨(R Z1181 u95 95),(R Z5796 u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2356,(R Z6950 u88 88),Z2356,Z2356⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z378 u40 40),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u94 Z1483 94),(R Z6115 u88 88),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2535 113),Z7129,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩,⟨⟨(R u79 Z647 79),(R Z5190 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),(R (R Z6583 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2733 113),Z7270,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5380 u22 22) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2159 u44 44),Z6826,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3097 u44 44),(R Z7631 u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1287,(R Z5813 u102 102),Z1287,Z1287⟩,⟨Z2377,(R (R Z7004 u44 44) u108 108),Z2377,Z2377⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536⟩,⟨⟨(R Z697 u30 30),(R Z5237 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1897,(R (R Z6675 u44 44) u108 108),Z1897,Z1897⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z7331 u122 122),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4232 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R (R (R Z5400 u22 22) u86 86) u120 120),Z976,Z976⟩,⟨Z2230,(R (R (R Z6877 u44 44) u108 108) u122 122),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4796 u22 22) u86 86) u120 120),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1369,Z5859,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7039 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5075 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1754,Z6288,Z1754,Z1754⟩,⟨(R u113 Z2633 113),Z7190,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R u15 Z726 15),(R (R Z5284 u84 84) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1944,Z6728,Z1944,Z1944⟩,⟨Z2872,(R (R Z7463 u44 44) u108 108),Z2872,Z2872⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),(R (R Z5478 u102 102) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2329,(R Z6900 u122 122),Z2329,Z2329⟩,⟨(R u94 Z3213 94),Z7813,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4911 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1408 26),Z6032,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2514 49),(R Z7081 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3434⟩,⟨⟨(R u79 Z557 79),(R Z5161 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1791,(R Z6396 u88 88),Z1791,Z1791⟩,⟨Z2687,Z7229,Z2687,Z2687⟩,Z3656⟩,⟨⟨(R u79 Z748 79),(R (R Z5314 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2074 104),(R Z6750 u88 88),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2958 113),(R Z7533 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5351 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2131,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2131,Z2131⟩,⟨(R u127 Z3061 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z180,Z4656,Z180,Z180⟩,⟨Z1201,(R Z5800 u102 102),Z1201,Z1201⟩,⟨Z2360,(R Z6955 u88 88),Z2360,Z2360⟩,(R u127 Z3254 127)⟩,⟨⟨Z390,(R (R (R Z4945 u22 22) u76 76) u86 86),Z390,Z390⟩,⟨(R u96 (R u94 Z1529 94) 96),Z6123,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2539 113),Z7137,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3496⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5198 u22 22) u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1854,Z6607,Z1854,Z1854⟩,⟨(R u113 Z2744 113),(R (R (R Z7286 u44 44) u108 108) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4164,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R (R Z5384 u22 22) u86 86) u102 102),Z940,Z940⟩,⟨Z2171,Z6846,Z2171,Z2171⟩,⟨(R Z3119 u122 122),(R (R Z7662 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4782 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1297 26),Z5822,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2384,Z7014,Z2384,Z2384⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u65 Z449 65),(R Z5047 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6179 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R Z7169 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3550⟩,⟨⟨Z706,(R Z5269 u84 84),Z706,Z706⟩,⟨(R Z1920 u102 102),(R (R Z6683 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z7374,Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4276 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R (R Z5405 u22 22) u86 86) u120 120),Z982,Z982⟩,⟨(R Z2238 u108 108),(R Z6883 u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),Z7764,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z284,Z4811,Z284,Z284⟩,⟨Z1376,(R Z5975 u88 88),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7045,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3372⟩,⟨⟨(R Z510 u90 90),(R (R Z5080 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1761 u102 102),(R Z6352 u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2647,(R Z7201 u122 122),Z2647,Z2647⟩,Z3635⟩,⟨⟨(R u15 Z731 15),(R (R Z5295 u84 84) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1989,Z6732,Z1989,Z1989⟩,⟨(R Z2882 u40 40),(R Z7495 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R (R Z4310 u22 22) u86 86),Z139,Z139⟩,⟨(R Z1071 u86 86),Z5643,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2343,Z6904,Z2343,Z2343⟩,⟨(R Z3224 u122 122),(R (R Z7835 u44 44) u108 108),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1427 96),Z6069,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2522 49),(R Z7091 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3445⟩,⟨⟨(R Z587 u44 44),Z5173,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1813,(R Z6447 u122 122),Z1813,Z1813⟩,⟨(R Z2697 u84 84),Z7236,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3663⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5319 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z6759 u44 44) u108 108),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u26 Z2972 26),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4022,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2136,Z6806,Z2136,Z2136⟩,⟨Z3073,(R (R Z7607 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4732,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u26 Z1236 26),(R (R Z5804 u102 102) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2364,Z6963,Z2364,Z2364⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6139,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z7146,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3506⟩,⟨⟨Z671,(R (R (R Z5202 u22 22) u84 84) u86 86),Z671,Z671⟩,⟨(R Z1868 u108 108),Z6615,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2765,(R Z7311 u88 88),Z2765,Z2765⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4180 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6858 u44 44) u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7680 u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4787 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1304 26),Z5842,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2396 u102 102),(R (R Z7028 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3319⟩,⟨⟨(R u26 Z462 26),(R (R Z5064 u84 84) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1723,(R (R Z6213 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u49 Z2597 49),(R Z7174 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨(R u94 Z711 94),(R (R Z5274 u84 84) u120 120),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1930,Z6696,Z1930,Z1930⟩,⟨(R u127 Z2847 127),(R (R (R Z7391 u44 44) u108 108) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4284 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,(R (R Z5410 u22 22) u86 86),Z986,Z986⟩,⟨Z2300,Z6888,Z2300,Z2300⟩,⟨Z3194,(R (R Z7787 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4873 u102 102) u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1392 u95 95),(R (R Z6011 u44 44) u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2477 u44 44),(R Z7052 u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3392⟩,⟨⟨(R u15 Z517 15),(R (R Z5084 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1770,(R Z6371 u88 88),Z1770,Z1770⟩,⟨Z2664,(R Z7209 u88 88),Z2664,Z2664⟩,Z3642⟩,⟨⟨(R u15 Z738 15),(R (R Z5300 u84 84) u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z2006 104),Z6736,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,(R (R Z7500 u88 88) u122 122),Z2912,Z2912⟩,Z3823⟩⟩,⟨⟨⟨Z150,Z4482,Z150,Z150⟩,⟨Z1130,(R Z5756 u102 102),Z1130,Z1130⟩,⟨Z2348,(R (R Z6912 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R (R Z7843 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,(R (R (R Z4928 u76 76) u84 84) u102 102),Z353,Z353⟩,⟨(R Z1469 u30 30),Z6088,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2527 113),Z7098,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3455⟩,⟨⟨(R Z591 u44 44),Z5177,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1818,Z6548,Z1818,Z1818⟩,⟨(R u49 Z2705 49),Z7255,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3672⟩,⟨⟨(R u15 Z762 15),(R (R Z5323 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2084,(R Z6765 u88 88),Z2084,Z2084⟩,⟨(R u26 Z2984 26),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u22 22),(R (R Z5375 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2153,Z6815,Z2153,Z2153⟩,⟨Z3093,(R (R Z7624 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z200 1),(R Z4744 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),(R Z5809 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2368,Z6993,Z2368,Z2368⟩,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z415 1),(R Z5014 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R Z6151 u44 44) u108 108),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2547 49),(R (R Z7158 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3517⟩,⟨⟨Z693,(R (R (R Z5206 u22 22) u84 84) u86 86),Z693,Z693⟩,⟨Z1892,Z6659,Z1892,Z1892⟩,⟨(R Z2776 u22 22),(R (R Z7319 u88 88) u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5393 u22 22) u86 86),Z969,Z969⟩,⟨Z2189,(R (R Z6869 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z7744,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z262,(R (R Z4792 u22 22) u86 86),Z262,Z262⟩,⟨Z1341,Z5853,Z1341,Z1341⟩,⟨Z2401,(R Z7035 u122 122),Z2401,Z2401⟩,Z3324⟩,⟨⟨(R u26 Z475 26),(R Z5069 u84 84),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1736,Z6228,Z1736,Z1736⟩,⟨(R u113 Z2622 113),(R (R Z7183 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3591⟩,⟨⟨Z715,(R (R Z5280 u84 84) u102 102),Z715,Z715⟩,⟨Z1934,(R Z6717 u88 88),Z1934,Z1934⟩,⟨(R Z2855 u120 120),(R (R Z7418 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4296 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R Z5414 u22 22) u86 86),Z990,Z990⟩,⟨Z2319,Z6895,Z2319,Z2319⟩,⟨(R Z3201 u30 30),(R (R Z7808 u44 44) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z308 15),Z4893,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1397 26),Z6023,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u104 Z2495 104),Z7065,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3397⟩,⟨⟨(R u79 Z550 79),Z5150,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1786,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1786,Z1786⟩,⟨Z2670,Z7218,Z2670,Z2670⟩,Z3649⟩,⟨⟨(R u79 Z743 79),(R Z5308 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2029,Z6745,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3831⟩⟩,⟨⟨⟨Z158,(R Z4596 u102 102),Z158,Z158⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5789 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2352,Z6930,Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R (R (R Z7847 u44 44) u108 108) u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z365,(R (R Z4935 u76 76) u84 84),Z365,Z365⟩,⟨(R u94 Z1479 94),Z6103,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2531 113),(R Z7106 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3462⟩,⟨⟨(R u15 Z634 15),Z5182,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1834,Z6556,Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z7263,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩,⟨⟨(R u79 Z786 79),(R (R Z5340 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2104,Z6777,Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26995 ok26995)
