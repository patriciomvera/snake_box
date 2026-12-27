import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35916 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424597) (lf 666609717912698892) (lf 90119)) (node (lf 10773348921001831055364) (lf 7084333429808762830864) (lf 120959835930698) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 1135002771931267118) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255332403) (lf 114362028441638) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 107214597963811) (lf 990895282047123476) (lf 13624254603)) (node (lf 855780147877691534) (lf 819750793317302296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134471) (lf 1135012667535720512) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 114362364190788) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013723795) (lf 981877088682983464) (lf 936856485773213734) (lf 12013723795)) (node (lf 16711688361) (lf 8855220867485170778140) (lf 16711688361) (lf 16711688361)) (node (lf 106994141370981130044981282) (lf 9127583780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 14967079020) (lf 2023615) (lf 2023615))) (node (node (lf 10478020865789331144716) (lf 1135012670153392192) (lf 1044949474705473586) (lf 10478020865789331144716)) (node (lf 17248559293) (lf 864783493874843688) (lf 17248559293) (lf 17248559293)) (node (lf 136904835915945) (lf 1098955282677751820) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457321) (lf 107761266884656) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3490145) (lf 9002812825677532119052) (lf 1597587)) (node (lf 6715398561535624495238) (lf 8855274904083629555728) (lf 120960372801618) (lf 6715398561535624495238)) (node (lf 16107839632) (lf 864791190456238134) (lf 16107839632) (lf 16107839632)) (node (lf 68727597867093) (lf 891817740988891178) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279629) (lf 1080971122617221136) (lf 1044949472692207636) (lf 10537279629)) (node (lf 11216124826914795094032) (lf 864793387331960856) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 67626072694859) (lf 9150666030031676768320) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 909835989198389318) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670533) (lf 927848737299611694) (lf 1044949474168602666) (lf 117108525670533)) (node (lf 138001260109995) (lf 7822284264148849655836) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 111059801989194) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 114358605643788) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615939724) (lf 1080983770423492698) (lf 8560199080687033729084) (lf 8117414157133615939724)) (node (lf 116561454579844) (lf 9150539916047970631720) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943787) (lf 114359142178836) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 1098976174741028914) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1105927) (lf 3441009) (lf 990907376138338316) (lf 1105927)) (node (lf 127554691580040) (lf 954842292282884112) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056162730178) (lf 9150666024534118629430) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443547861) (lf 14765514800) (lf 16443547861) (lf 16443547861))) (node (node (lf 13892706439) (lf 117660831105048) (lf 120958224842788) (lf 13892706439)) (node (lf 1466517) (lf 131948912115736) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029675162) (lf 1117005965339394126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 120959835824202) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 963870385950048390) (lf 100066497658934) (lf 114362497417264) (lf 963870385950048390)) (node (lf 12953559227) (lf 9150666010240467468316) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 134149546344511) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 945837294735736852) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 864770297587499024) (lf 8560199085085080240196) (lf 1269903)) (node (lf 963883583311200390) (lf 7822239238048180518958) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 105014769303588) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 1098986070345678916) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 6936741465019331723284) (lf 92918464454791)) (node (lf 1392780) (lf 85766739034136) (lf 1392780) (lf 1392780)) (node (lf 121510330785989) (lf 8855392020763685584954) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 1098983324385181746) (lf 16577880247) (lf 16577880247))) (node (node (lf 114909770817673) (lf 927848736091652124) (lf 1044946171204288548) (lf 114909770817673)) (node (lf 11437512784544503480342) (lf 1135043453861691416) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778327) (lf 1135039055815114848) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 13960208492) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 107215269199936) (lf 134148204101680) (lf 14698111123)) (node (lf 16980091037) (lf 7896026211044618059816) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 882782499154460684) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 127552476479524) (lf 3490077) (lf 3490077))) (node (node (lf 6509830161) (lf 8855139796094808195088) (lf 936859786455629894) (lf 6509830161)) (node (lf 1053955576127045770) (lf 8855301942174068244526) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242032) (lf 14764728356) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3424585) (lf 120960373030994) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 909804095509135372) (lf 1106053)) (node (lf 30239724199943) (lf 783705506442493968) (lf 1098989367538319434) (lf 30239724199943)) (node (lf 113813078204559) (lf 7084387493895012302902) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 1004418176765280294) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 756694357259911184) (lf 936856484565254164) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 954858784151683096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430036119) (lf 9298086860234290741312) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283625) (lf 945863680263340100) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 1080956280485314600) (lf 1044949473900167206) (lf 14161436819)) (node (lf 67624059232307) (lf 7084369465202851627036) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876163) (lf 122606687682598) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 127556167499880) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730843) (lf 13087014984) (lf 9002956961756329164850) (lf 121508719730843)) (node (lf 581699) (lf 927833887450136616) (lf 581699) (lf 581699)) (node (lf 136905372803241) (lf 860280997248581652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244331) (lf 115457848393776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 990899679556829196) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 7822284257551779889168) (lf 127558113656936) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 963870381587365942) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316500) (lf 120959098241066) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154255887) (lf 1135014318145765392) (lf 1044956069761974292) (lf 3154255887)) (node (lf 63225878470707) (lf 1116994970222805016) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 1080980466318344264) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 945864779774967878) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 1080971124630487086) (lf 1098976173398310960) (lf 1237015)) (node (lf 9224227824150620029082) (lf 9298023790048298139676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 115461539823698) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 76974941634572) (lf 17248952513) (lf 17248952513))) (node (node (lf 270351) (lf 136350381572192) (lf 114361826639932) (lf 270351)) (node (lf 1630279) (lf 981877084186689576) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 120959098060820) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424567) (lf 114361826869308) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 1098999264753647628) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 9150566924451595370512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 7600923351756606799930) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 134153237332016) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035244966473436872716) (lf 131954482479128) (lf 1044938474622779428) (lf 10035244966473436872716)) (node (lf 16443138197) (lf 1117005965339246616) (lf 16443138197) (lf 16443138197)) (node (lf 121510733455517) (lf 1080980466318442580) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025498824900668) (lf 111057922941002) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 153933775577108) (lf 1135014320695902262) (lf 111057922768944) (lf 153933775577108)) (node (lf 12685107357) (lf 6862972514117985091624) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 860268902083624972) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 1098959682066612244) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 981863889643962384) (lf 1044949475913433156) (lf 1564823)) (node (lf 57729259987013) (lf 9297978763947629002798) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 105015977410596) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 1098987169857306694) (lf 3522881) (lf 3522881)))) (node (node (node (lf 756683911430455428) (lf 3416479) (lf 114359141793812) (lf 756683911430455428)) (node (lf 26941189349415) (lf 1116978477548142616) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832804037) (lf 1080966172667281466) (lf 14832804037) (lf 14832804037)) (node (lf 9150697582724241866934) (lf 114361826533436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 936836693155233928) (lf 107212853477404) (lf 13959528484) (lf 936836693155233928)) (node (lf 12282290327) (lf 7084306414808068325404) (lf 12282290327) (lf 12282290327)) (node (lf 1827023) (lf 12818571300) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 120960373481554) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 963877535526600768) (lf 7748515314347014651954) (lf 8043618171440365453450)) (node (lf 516151) (lf 9297978760649094119464) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 909804096918732812) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490079) (lf 882796795557085222) (lf 3490079) (lf 3490079))) (node (node (lf 12953329809) (lf 6715371526736136437776) (lf 1098992671576195142) (lf 12953329809)) (node (lf 5033730061) (lf 95663954657326) (lf 5033730061) (lf 5033730061)) (node (lf 141303419314385) (lf 12818677796) (lf 141303419314385) (lf 141303419314385)) (node (lf 3457357) (lf 127558113886312) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 76973061996556) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 7084369458605781860368) (lf 1098993771758911570) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 8855274924974350483510) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 1044926379995160614) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946263563) (lf 864780748316999696) (lf 9002893894868871446548) (lf 1946263563)) (node (lf 35737416622097) (lf 1135002771930857496) (lf 35737416622097) (lf 35737416622097)) (node (lf 16711868629) (lf 9298113881832055013440) (lf 16711868629) (lf 16711868629)) (node (lf 2040053) (lf 122610312052804) (lf 2040053) (lf 2040053))) (node (node (lf 15944596496389) (lf 1134999476013858856) (lf 7231925411090868355114) (lf 15944596496389)) (node (lf 94905178124558541550665770) (lf 9297978754052024352796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892547) (lf 97865662455858) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 134153237332076) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719763613) (lf 113262784675918) (lf 1098976173398786098) (lf 121508719763613)) (node (lf 1630403) (lf 1116985074618269736) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 882810540257738772) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440943) (lf 134149546344496) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 7748542315054057996300) (lf 4630814725)) (node (lf 57727649128487) (lf 9298023783451228373008) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020456222074355730) (lf 1135007169977581622) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549875) (lf 105015306240048) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 107214061027352) (lf 9003056024455457079316) (lf 5301985295)) (node (lf 12550856883) (lf 963875879145439256) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 131948912312392) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 108864469827654) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 120958896013360) (lf 5838675991)) (node (lf 35738222026781) (lf 1134992876326420508) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 14765514888) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 765693309640589332) (lf 3219847) (lf 3219847))) (node (node (lf 516119) (lf 1117024659922944112) (lf 120958896406588) (lf 516119)) (node (lf 56630687883271) (lf 1080956277062631464) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314408036) (lf 1044916484390510612) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 103363220701244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 846758097832935444) (lf 11208302727)) (node (lf 15772016811) (lf 9150666003643397701648) (lf 15772016811) (lf 15772016811)) (node (lf 64327135158293) (lf 9150449853951027707962) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798679) (lf 114362028539954) (lf 7986798679) (lf 7986798679))) (node (node (lf 1225005489071464462) (lf 138551552344088) (lf 120959432949796) (lf 1225005489071464462)) (node (lf 16443220117) (lf 1135024762163740696) (lf 16443220117) (lf 16443220117)) (node (lf 121510666338460) (lf 9298239993616737894484) (lf 121510666338460) (lf 121510666338460)) (node (lf 141304224522429) (lf 115462680338514) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 963877535123947578) (lf 13959528496) (lf 6107144219)) (node (lf 12953559197) (lf 7895990182247599030312) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 860278797688422412) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 97865662087204) (lf 3375385) (lf 3375385))) (node (node (lf 2214830105) (lf 1134986279256260624) (lf 8560235113882099269700) (lf 2214830105)) (node (lf 1663051) (lf 837765194645454894) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 122608834625572) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 1044946173352017994) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 3539325) (lf 7231925398996240449556) (lf 1138699)) (node (lf 61026184060967) (lf 837761893560287256) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295802005) (lf 9298239979323086733370) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259515496) (lf 122610311987260) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 127550597431332) (lf 5570207763)) (node (lf 1499305) (lf 8855193845887406506012) (lf 1499305) (lf 1499305)) (node (lf 1585337444088922144) (lf 105012756807692) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105583) (lf 115461539594322) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025421) (lf 105559559266368) (lf 990900781618610226) (lf 33537051025421)) (node (lf 1564855) (lf 837761896110571560) (lf 1564855) (lf 1564855)) (node (lf 62129453998121) (lf 945832893937762316) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227941) (lf 91268592795686) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 7822176171160722800656) (lf 120960239353930) (lf 352291)) (node (lf 182526178525196) (lf 927837187193028654) (lf 182526178525196) (lf 182526178525196)) (node (lf 1153054011731804368) (lf 105014500917286) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3457359) (lf 1099005861554978920) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 120955674689548) (lf 1597575)) (node (lf 100616656707719) (lf 9150404794865009737744) (lf 127557308350568) (lf 100616656707719)) (node (lf 14027440272) (lf 7600923349557583544374) (lf 14027440272) (lf 14027440272)) (node (lf 2007157) (lf 105014769352746) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 963877532305375248) (lf 8560199058696801173524) (lf 9887580933094851559428)) (node (lf 62126769446953) (lf 100062001020952) (lf 62126769446953) (lf 62126769446953)) (node (lf 16644751572) (lf 9298140903429819285568) (lf 16644751572) (lf 16644751572)) (node (lf 2040041) (lf 122608700719172) (lf 2040041) (lf 2040041))) (node (node (lf 10537312403) (lf 864786796906020910) (lf 936856486041649194) (lf 10537312403)) (node (lf 103916399648939) (lf 837755299040804892) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 108864470057030) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 76974941143052) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730829) (lf 1117010368419266646) (lf 8560172059089269456956) (lf 121508719730829)) (node (lf 5704851525) (lf 9150512894450206359592) (lf 5704851525) (lf 5704851525)) (node (lf 7315742795) (lf 909832138022010900) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 114361155780658) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 945870280353005580) (lf 10000375941)) (node (lf 11342766217) (lf 1116971880478736400) (lf 11342766217) (lf 11342766217)) (node (lf 120410819158163) (lf 8855401025763917086774) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582645) (lf 13959159856) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892722831) (lf 107215269134360) (lf 114360618139684) (lf 13892722831)) (node (lf 16308986035) (lf 1135012667535654936) (lf 16308986035) (lf 16308986035)) (node (lf 138003407855771) (lf 1135039055815114824) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 114362766057546) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 107214598111286) (lf 945863679390810160) (lf 14429642899)) (node (lf 1423172670715281436) (lf 9150548916650155622428) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16443580645) (lf 127552476479583) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 882786899952435220) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 756683904919994384) (lf 9002902928456405270596) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 9298239969427482083368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 122605479493652) (lf 7584210991) (lf 7584210991)) (node (lf 3178813) (lf 945863683014803524) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 1044916484390027284) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 783712100156669976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804051) (lf 1116994970222919738) (lf 14832804051) (lf 14832804051)) (node (lf 16712130791) (lf 122610311905330) (lf 16712130791) (lf 16712130791))) (node (node (lf 114908697059465) (lf 878297595318222876) (lf 114362497417252) (lf 114908697059465)) (node (lf 65424633258023) (lf 136347495694360) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553297895580) (lf 1080983764853325914) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345000124) (lf 127557308317759) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361547) (lf 107214866743354) (lf 127558113624112) (lf 10537361547)) (node (lf 139101174472861) (lf 9297942731852075089960) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 860285394758287372) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 111059801817124) (lf 3522841) (lf 3522841))) (node (node (lf 2214797329) (lf 7084252365015470014480) (lf 1098999268511744068) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 864786790799114286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722695729) (lf 13959421988) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211591) (lf 14765654152) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033517067) (lf 3441023) (lf 7231970434992514236436) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 92365419511832) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002017000365523092) (lf 981890277923422272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693423836756623464) (lf 891820484734795844) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10134659219) (lf 878307491728326696) (lf 114360349753382) (lf 10134659219)) (node (lf 16711606441) (lf 7084333436405832597532) (lf 16711606441) (lf 16711606441)) (node (lf 942181) (lf 105013293678612) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 127558114336872) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 1080971125838446656) (lf 8560199075189475590194) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 864783492264230952) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807456308923179341512744) (lf 1044940126306500620) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162407) (lf 120957688676394) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 9150341744470226436112) (lf 990907380299087946) (lf 1466531)) (node (lf 12322920488879339945998) (lf 9150539919346505515054) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 1004410480183771174) (lf 7852679219) (lf 7852679219)) (node (lf 3227987) (lf 7453151215494289850380) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 9002677717688710758412) (lf 155655)) (node (lf 1315106069256880132) (lf 783705504831881232) (lf 1098999268914397258) (lf 1315106069256880132)) (node (lf 131405666967751) (lf 9150666020136072118318) (lf 131405666967751) (lf 131405666967751)) (node (lf 7718199347) (lf 114360350138406) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 107212047581200) (lf 8560136008302017871892) (lf 11476787339)) (node (lf 1071961176664260774) (lf 837765192095219736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650899) (lf 927847082797678656) (lf 16577650899) (lf 16577650899)) (node (lf 16712130793) (lf 114362363404356) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 981891932425502760) (lf 936857585284857894) (lf 14161207443)) (node (lf 136352328237224) (lf 9150368772665060474908) (lf 136352328237224) (lf 136352328237224)) (node (lf 1892581) (lf 14966390820) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 134155184103540) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 1135012667535679552) (lf 114361155551282) (lf 86322065875085)) (node (lf 1153027620231151776) (lf 8855301938875533361192) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803301) (lf 105013292859412) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506473) (lf 108860778528816) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8560136003903971360780) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 9297996761853464100880) (lf 1098999269451268178) (lf 8486322024707362447522)) (node (lf 1728595) (lf 8855301946572114755638) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 909832139498405930) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 1116982327450206224) (lf 114359142285332) (lf 10537246853)) (node (lf 11216124835161333678096) (lf 102259413696536) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 50033349713947) (lf 9298239982621621616704) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 114362497622086) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295474325) (lf 963877534318641198) (lf 114360618680362) (lf 14295474325)) (node (lf 138001260044443) (lf 864776896805077020) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 122609103601738) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 945832896689225740) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414155484147122316) (lf 1117012567442522202) (lf 909830486070214716) (lf 8117414155484147122316)) (node (lf 125357547602052) (lf 9298113868637915480104) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 122609506353172) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 882808890184990780) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 945832894810177548) (lf 2617368583)) (node (lf 1400875) (lf 8855391997673941401616) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 9298239977124063477814) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 14967078960) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 119859854393368) (lf 1098976173398310948) (lf 13892968591)) (node (lf 2007219) (lf 136347495497752) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029609626) (lf 1135020364117311566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 122610312101962) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1261025489527685140) (lf 107214598307894) (lf 120959567183920) (lf 1261025489527685140)) (node (lf 1548475) (lf 9298239962830412316700) (lf 1548475) (lf 1548475)) (node (lf 7449944167) (lf 134153237495924) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 120956212281364) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 79169669234704) (lf 9002920942854914785348) (lf 1564827)) (node (lf 1035941177349128326) (lf 819750796135940142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 12818186276) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 114362497957958) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 936842190913880084) (lf 92918464454789)) (node (lf 12617859212) (lf 927827290380009496) (lf 12617859212) (lf 12617859212)) (node (lf 134705007206611) (lf 9298113878533520130106) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 882810542942093372) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 963877533110681628) (lf 111057922768932) (lf 720655664502898824)) (node (lf 12282388647) (lf 6420223628153316507676) (lf 12282388647) (lf 12282388647)) (node (lf 778319) (lf 1135043453861691488) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 13959528543) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 7305793456577180106802) (lf 12550627467)) (node (lf 1564735) (lf 819747497601056808) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 1004410478438940684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 9127690276) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 9150287701274697891856) (lf 120960239321158) (lf 6510092321)) (node (lf 1053962173196812426) (lf 9150449847353957941294) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323209264) (lf 14967078948) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3457353) (lf 1044950571398529106) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 114358604824588) (lf 1138821)) (node (lf 56628540203047) (lf 8855220860888101011472) (lf 120960373620818) (lf 56628540203047)) (node (lf 8781650092566125297862) (lf 837769591081353270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 120959098208294) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 878297594512916496) (lf 990899680093700116) (lf 13624500363)) (node (lf 35737416622121) (lf 95663954444312) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577650839) (lf 954868680561950784) (lf 16577650839) (lf 16577650839)) (node (lf 17249018101) (lf 1004418178778546244) (lf 17249018101) (lf 17249018101))) (node (node (lf 7748434236364146507923) (lf 1080956277062393896) (lf 114360350244902) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 819740900531290140) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 105014770073642) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 127550597431391) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 131952334995528) (lf 1044956071775240242) (lf 88521223348365)) (node (lf 614467) (lf 981877083783888936) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 105013292957716) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 14765064240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 8560172032700990390284) (lf 4630618117)) (node (lf 1384489) (lf 864770299735310352) (lf 1099005867192123496) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 100062001168438) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936101522781798484) (lf 122610311839786) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301739535) (lf 107212852920344) (lf 120956212051988) (lf 5301739535)) (node (lf 11289668611578869858322) (lf 1135009369000722456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139091) (lf 1135023662652096584) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 1004418178912763974) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 1116988376039227438) (lf 882808885621522480) (lf 1677910035)) (node (lf 9224227824150619963546) (lf 954848888547246108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 115457848500306) (lf 7047258149) (lf 7047258149)) (node (lf 1157563659344281792) (lf 1098955284020101132) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221207) (lf 136352529055840) (lf 990907379359563836) (lf 221207)) (node (lf 47834058006599) (lf 8855419032465845207080) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194667) (lf 120956211945492) (lf 7584194667) (lf 7584194667)) (node (lf 3506487) (lf 945859284968292412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9666409167489918418951) (lf 3178869) (lf 1044912086612508684) (lf 9666409167489918418951)) (node (lf 10994736881380117200906) (lf 1080943082923098128) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1744981) (lf 7822284280641524072506) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 882810542271004722) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 136350381572120) (lf 909834881834975268) (lf 1224996691971784716)) (node (lf 1548437) (lf 1135020364117164056) (lf 1548437) (lf 1548437)) (node (lf 139103053766813) (lf 1117009263874277460) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 1098989372571549770) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 864793393975787578) (lf 115462680231984) (lf 1269787)) (node (lf 16980091067) (lf 7084333443002902364200) (lf 16980091067) (lf 16980091067)) (node (lf 7449927719) (lf 666609717040283660) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 91268592222244) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 79171279847440) (lf 114362363510852) (lf 1564815)) (node (lf 180324806475844) (lf 7084387489496965791790) (lf 180324806475844) (lf 180324806475844)) (node (lf 16040911055) (lf 107764957872164) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 114362766393418) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92368171745412) (lf 3441021) (lf 945837291111579668) (lf 92368171745412)) (node (lf 26941189349391) (lf 1134992876326060056) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443482325) (lf 1116994970223116346) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 122609506680892) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155217544) (lf 1080971123422527516) (lf 120960372588580) (lf 936836693155217544)) (node (lf 16577388711) (lf 756690504137375772) (lf 16577388711) (lf 16577388711)) (node (lf 193522637217886) (lf 105014501302310) (lf 193522637217886) (lf 193522637217886)) (node (lf 115457138689183988937637950) (lf 120960372695122) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 981890282822516800) (lf 990899682106966066) (lf 1286173)) (node (lf 516143) (lf 7084387486198430908456) (lf 516143) (lf 516143)) (node (lf 57731273269289) (lf 114362028228620) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522847) (lf 114360350474278) (lf 3522847) (lf 3522847))) (node (node (lf 105563922071696) (lf 6862945479326081286160) (lf 1044956073117417542) (lf 105563922071696)) (node (lf 7315480589) (lf 1080959575597318190) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541480) (lf 134153237332004) (lf 140753663541480) (lf 140753663541480)) (node (lf 3359055) (lf 14765064300) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 882782497342357516) (lf 1138823)) (node (lf 100617059377319) (lf 819734301850910736) (lf 127558114476136) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 9150422830154240180278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 105014501408806) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957189) (lf 878307490117713936) (lf 936857584076898324) (lf 1140957189)) (node (lf 62126769446959) (lf 837769590141796376) (lf 62126769446959) (lf 62126769446959)) (node (lf 16644751572) (lf 9298122889031309770816) (lf 16644751572) (lf 16644751572)) (node (lf 17249018089) (lf 1044942878508122180) (lf 17249018089) (lf 17249018089))) (node (node (lf 46731190542357) (lf 878301994572759086) (lf 936846590436851754) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 7084387479601361141788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 107764958429252) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 134148204101727) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386137229) (lf 1117005970372755534) (lf 7453367414664683094076) (lf 103914386137229)) (node (lf 1663171) (lf 1134999473396187176) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465768) (lf 882786897200971796) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522863) (lf 882803392626851890) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 990902978091761676) (lf 9463472261)) (node (lf 57727649128485) (lf 954842291477479440) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410953392339) (lf 927841585239539766) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662549) (lf 107764957872176) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956875) (lf 107214597963800) (lf 1098959680724369428) (lf 9731956875)) (node (lf 12282388627) (lf 105559559241752) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139035) (lf 136347495694408) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 108858899685446) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659591) (lf 878304194132918326) (lf 103361341259824) (lf 5838659591)) (node (lf 68723839311931) (lf 954848889352650780) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 14765064287) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 81372987654164) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614215221262) (lf 1117024662070427760) (lf 1044938474891575356) (lf 86441664369572614215221262)) (node (lf 98531217821735768226848834) (lf 1116985074618466344) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1957999) (lf 1044957719029415956) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 1098981672299167804) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 882786895388770324) (lf 13355786375)) (node (lf 12550758539) (lf 9298239956233342550032) (lf 12550758539) (lf 12550758539)) (node (lf 64327135043605) (lf 9298023806540972556346) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 114361155444786) (lf 7986798647) (lf 7986798647))) (node (node (lf 1225005489071464460) (lf 756694358065217564) (lf 1044942872669356068) (lf 1225005489071464460)) (node (lf 134153036513428) (lf 119853210615832) (lf 134153036513428) (lf 134153036513428)) (node (lf 1135028616763703452) (lf 9298276022413756923988) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 14765654207) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959644171) (lf 981891933633462330) (lf 134154378182704) (lf 3959644171)) (node (lf 16980123837) (lf 783718700582027304) (lf 16980123837) (lf 16980123837)) (node (lf 16577798375) (lf 860280996711710732) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 103363220308004) (lf 3424537) (lf 3424537))) (node (node (lf 2214830097) (lf 6198808649475800924176) (lf 945863681135755332) (lf 2214830097)) (node (lf 6107553867) (lf 8855274920576303972398) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 111063492804644) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 111059802095690) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 936846588960456724) (lf 2885787659)) (node (lf 25841409253391) (lf 864783491727163416) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443416725) (lf 9298276008120105762874) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515496) (lf 1044940129527726140) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422773267) (lf 878301994170105896) (lf 1099005860212703268) (lf 3422773267)) (node (lf 2039991) (lf 9150341751067296202780) (lf 2039991) (lf 2039991)) (node (lf 1585337444088922144) (lf 76974941528076) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 115455969452114) (lf 2105567) (lf 2105567))) (node (node (lf 18143888187405) (lf 107215269396544) (lf 9002902918560800620594) (lf 18143888187405)) (node (lf 1564847) (lf 8855274917277769089064) (lf 1564847) (lf 1564847)) (node (lf 66527500509225) (lf 120959097995276) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260709) (lf 1098969577671262246) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 7895963147455695224848) (lf 1044949476316086346) (lf 417827)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 140753663492304) (lf 860285396503117862) (lf 140753663492304) (lf 140753663492304)) (node (lf 3490127) (lf 134149546344556) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 76973062094860) (lf 1204363)) (node (lf 127004935774343) (lf 7084387473004291375120) (lf 1099005866386817128) (lf 127004935774343)) (node (lf 131955422773392) (lf 7822284278442500816950) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867123) (lf 860285396771553322) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731940491) (lf 981891930814890000) (lf 909808495837659156) (lf 9731940491)) (node (lf 62125695639569) (lf 1080963973643681816) (lf 62125695639569) (lf 62125695639569)) (node (lf 2031830) (lf 1080969471202164800) (lf 2031830) (lf 2031830)) (node (lf 2056315) (lf 1098986074036666436) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 864786790463569966) (lf 936857585553293354) (lf 117108525670547)) (node (lf 103916399583387) (lf 8855274910680699322396) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 108860778733638) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 882782501905924108) (lf 8657969217) (lf 8657969217))) (node (node (lf 6936696433977169445004) (lf 1135024766928781398) (lf 882808888305942588) (lf 6936696433977169445004)) (node (lf 97926681115941660810297348) (lf 9298086847040151207976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 909808494965243924) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 945853787410153522) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 120960238845964) (lf 13221601413)) (node (lf 15637749927) (lf 1134986279256653840) (lf 15637749927) (lf 15637749927)) (node (lf 133605361377491) (lf 9298122883533751631926) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114389) (lf 13960208432) (lf 16712114389) (lf 16712114389))) (node (node (lf 11745222795) (lf 13086818328) (lf 103358119936036) (lf 11745222795)) (node (lf 16308920467) (lf 117653516124184) (lf 16308920467) (lf 16308920467)) (node (lf 138003407790235) (lf 1135043453861691464) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019261) (lf 945866985240674378) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159239) (lf 927848737836482614) (lf 120959432949808) (lf 12282159239)) (node (lf 1423205656265465914) (lf 1080949679992864796) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638241477) (lf 12818907244) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 891794099207192596) (lf 3482023) (lf 3482023))) (node (node (lf 1564833) (lf 783705503086870544) (lf 936859786321412164) (lf 1564833)) (node (lf 127008023109831) (lf 9298275998224501112872) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 1098983322371915796) (lf 7449927727) (lf 7449927727)) (node (lf 3277117) (lf 120959433506884) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 1098959680723779604) (lf 13355901063)) (node (lf 12684976269) (lf 819740897712504856) (lf 12684976269) (lf 12684976269)) (node (lf 14295916741) (lf 1135009369000837178) (lf 14295916741) (lf 14295916741)) (node (lf 16712130775) (lf 1044940128856637490) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520417976457) (lf 878301993364799516) (lf 120959567183908) (lf 88520417976457)) (node (lf 11437260579116744491030) (lf 138546787385368) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 1117012562409160794) (lf 1826911) (lf 1826911)) (node (lf 1153060609606779068) (lf 127557309030504) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 14764834864) (lf 12550643867)) (node (lf 1548445) (lf 6863008542915004121128) (lf 1548445) (lf 1548445)) (node (lf 16040911015) (lf 801717705861644300) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 13959757860) (lf 3375389) (lf 3375389))) (node (node (lf 4362346521) (lf 702640711539064848) (lf 1044942872938086468) (lf 4362346521)) (node (lf 129207314800843) (lf 7822284274044454305838) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186161) (lf 115461539381284) (lf 70926084186161) (lf 70926084186161)) (node (lf 3260743) (lf 127557308579944) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597722763) (lf 3473791) (lf 7305757411287486660628) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1080956277062172696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 105559559307328) (lf 1761367) (lf 1761367)) (node (lf 1693423836756607080) (lf 1004411581708681284) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10403094675) (lf 107213658587176) (lf 7231925408891845099558) (lf 10403094675)) (node (lf 1581225) (lf 783712101901647900) (lf 1581225) (lf 1581225)) (node (lf 876647) (lf 81372988039188) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 127558113624159) (lf 2056415) (lf 2056415))) (node (node (lf 10477894764999764770828) (lf 1116998271643877440) (lf 9002920932959310135346) (lf 10477894764999764770828)) (node (lf 96718788228421268288176160) (lf 7600923341861002149928) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 108807751456828358694338600) (lf 105012756578316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211559) (lf 1044928581165973546) (lf 3211559) (lf 3211559))) (node (node (lf 1315073083908046852) (lf 9297915697060171284496) (lf 8560235117180634153034) (lf 1315073083908046852)) (node (lf 12322920488879339913230) (lf 9298113871936450363438) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 891817740720455718) (lf 7986896979) (lf 7986896979)) (node (lf 3277139) (lf 936830095748923404) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 882782497342259212) (lf 155659)) (node (lf 1368103) (lf 7822203192758487072784) (lf 1044946171472969802) (lf 1368103)) (node (lf 114912858267791) (lf 9298239972726016966702) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 945860936248999974) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 734172510832263184) (lf 846758101054357524) (lf 13624270987)) (node (lf 1071961176664260750) (lf 864786790262095896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134423) (lf 8855365002464456196160) (lf 14430134423) (lf 14430134423)) (node (lf 16712130793) (lf 122609506746436) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013756563) (lf 92369916264488) (lf 936859784308146214) (lf 12013756563)) (node (lf 1531963) (lf 9297942725255005323292) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 105014501638182) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 134155183489119) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 1135014321366990912) (lf 1098992670234017842) (lf 121506572230805)) (node (lf 1597507) (lf 9150449844055423057960) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 860278798225293332) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 111059801817136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3539297) (lf 7453367388276404027404) (lf 1089541)) (node (lf 8486285992611741450374) (lf 864770298124697616) (lf 1044950569519480914) (lf 8486285992611741450374)) (node (lf 50033618231379) (lf 9150449851752004452406) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681444) (lf 114362028474410) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702640716170477700) (lf 1116999919636250640) (lf 1098992668220751892) (lf 702640716170477700)) (node (lf 11216124835161333628944) (lf 102261024309272) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 12765696389844703002650) (lf 9298276011418640646208) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599019) (lf 122609506762822) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408773) (lf 95668451147822) (lf 882803388063301680) (lf 14295408773)) (node (lf 7010609527555859234970) (lf 8855301932278463594524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 13959757919) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 120955675410444) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615890572) (lf 131952334995552) (lf 120960239239228) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 963862685677174824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250155) (lf 945860935041040404) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 891816089439748156) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 1044956069225103372) (lf 4764852231)) (node (lf 58827831894059) (lf 9298113855443775946768) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929188018558074372242) (lf 9298276005921082507318) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 127556167467056) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 10939531288) (lf 882808885621522468) (lf 7600842263877932630150)) (node (lf 12685041813) (lf 138546787188760) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 981901273442500692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 1044946177043005514) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 153933305790484) (lf 1080971125167358006) (lf 114362765885488) (lf 153933305790484)) (node (lf 12685107357) (lf 9298275991627431346204) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 134149546344543) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 1044916486538067988) (lf 3490065) (lf 3490065))) (node (node (lf 1826971) (lf 927820693310210064) (lf 945870284111102020) (lf 1826971)) (node (lf 1035945575395639430) (lf 8855256906177794457646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 105015306240036) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 120959567724614) (lf 3473729) (lf 3473729)))) (node (node (node (lf 756683911430455428) (lf 3375485) (lf 846758097833033748) (lf 756683911430455428)) (node (lf 1540236) (lf 85768349646872) (lf 1540236) (lf 1540236)) (node (lf 121510330785941) (lf 981886979791339578) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 882808887433527356) (lf 16577781943) (lf 16577781943))) (node (node (lf 936828446616682632) (lf 981891931620196380) (lf 14765654052) (lf 936828446616682632)) (node (lf 12282388631) (lf 6715371533333206204444) (lf 12282388631) (lf 12282388631)) (node (lf 1827035) (lf 9298276037806919712880) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 134154378797172) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 954868679756505152) (lf 7453367409167124955186) (lf 14698111115)) (node (lf 532543) (lf 8855256902879259574312) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 891817738975625228) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 134149546344484) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 9297861653864642740240) (lf 1044949476047650886) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 9298023799943902789678) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132188991536) (lf 127556167467044) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3162443) (lf 115457848606802) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 120955674591244) (lf 1204357)) (node (lf 56628003266567) (lf 9150368766067990708240) (lf 1044950576230367314) (lf 56628003266567)) (node (lf 8191291231262545068174) (lf 7822257256844736544822) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 120957419905062) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 878301992559493136) (lf 8560172037099036901396) (lf 1155085)) (node (lf 26941189333009) (lf 1080959575597105176) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211661586583) (lf 8855392024062220468288) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114409) (lf 120959433957444) (lf 16712114409) (lf 16712114409))) (node (node (lf 1220629) (lf 1116985077504344104) (lf 1044926380263669798) (lf 1220629)) (node (lf 67623924949035) (lf 8855256896282189807644) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 12818907184) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 1099005865245966440) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682645) (lf 131954482479176) (lf 1098999267303784498) (lf 121506840682645)) (node (lf 680003) (lf 92365419773992) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 860285395295158292) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326251) (lf 127552476479536) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 9002893890470824935436) (lf 2483200005)) (node (lf 26940786663461) (lf 8855301925681393827856) (lf 134155183489132) (lf 26940786663461)) (node (lf 102158438002440724053245970) (lf 1080963973643829302) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250566740) (lf 105014769844266) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3154239499) (lf 92369915805720) (lf 1098999265290518548) (lf 3154239499)) (node (lf 11289920813158002606098) (lf 105557948629016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 117654187327560) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 120959567388742) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910023) (lf 1116999921649516590) (lf 909830483788398640) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 85768350007324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 122609640472658) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 81372987555860) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 138549404860512) (lf 8560235109484052758588) (lf 221199)) (node (lf 47833655336967) (lf 9150566937645734903848) (lf 47833655336967) (lf 47833655336967)) (node (lf 8389501035) (lf 122610311659540) (lf 8389501035) (lf 8389501035)) (node (lf 3522871) (lf 120958896635964) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3228021) (lf 9003056020057410568204) (lf 9597689991)) (node (lf 12550791339) (lf 1116971880478933008) (lf 12550791339) (lf 12550791339)) (node (lf 64327135158341) (lf 864793389479493690) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 1004410480989077554) (lf 8121147447) (lf 8121147447))) (node (node (lf 1225005488064806924) (lf 136347495456792) (lf 114362363183140) (lf 1225005488064806924)) (node (lf 2007229) (lf 116554675683352) (lf 2007229) (lf 2007229)) (node (lf 139103053717661) (lf 1135023662652194900) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 1098989367538212938) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378251) (lf 878307492936286266) (lf 14765654064) (lf 1946378251)) (node (lf 139100906021021) (lf 783718698971414568) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 105012755988492) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 93467615510564) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 1080943082922508304) (lf 1098992671441977412) (lf 8191210140627507527822)) (node (lf 180326886875206) (lf 837765193034842158) (lf 180326886875206) (lf 180326886875206)) (node (lf 16040911023) (lf 107758515421220) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 945866981549686858) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92368641532038) (lf 3473789) (lf 120956211560468) (lf 92368641532038)) (node (lf 61026184060971) (lf 783718697226534936) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832803989) (lf 1135009369001033786) (lf 14832803989) (lf 14832803989)) (node (lf 66528440393833) (lf 945860937725395004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 1116982328255512604) (lf 127558113624100) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7822176177757792567324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818464) (lf 107764958093380) (lf 193520556818464) (lf 193520556818464)) (node (lf 2105595) (lf 122610312167506) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 981891934036115520) (lf 8560172053591711318066) (lf 15944730714125)) (node (lf 1581247) (lf 837761894499958824) (lf 1581247) (lf 1581247)) (node (lf 66528037642313) (lf 114358605307916) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 120957420240934) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 7084306408210998558736) (lf 120959567495238) (lf 303139)) (node (lf 7315431437) (lf 1116988373153153070) (lf 7315431437) (lf 7315431437)) (node (lf 132507124957392) (lf 134148203995172) (lf 132507124957392) (lf 132507124957392)) (node (lf 3408207) (lf 134155183652980) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 909804095509233676) (lf 1204359)) (node (lf 96218610196615) (lf 819734303461523472) (lf 14765654124) (lf 96218610196615)) (node (lf 132505178595473) (lf 9297996782744185028662) (lf 132505178595473) (lf 132505178595473)) (node (lf 16309182643) (lf 1098983323579875366) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 107212047974416) (lf 9002902902068126203924) (lf 1946296333)) (node (lf 62125695688721) (lf 864791188308672536) (lf 62125695688721) (lf 62125695688721)) (node (lf 1753300) (lf 981890278326222912) (lf 1753300) (lf 1753300)) (node (lf 17249018089) (lf 107764958199876) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182981044251920580612) (lf 837765199141748782) (lf 990889785965297706) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 837755297430192156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 107761267105860) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 666609719791747084) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 1135020368882270286) (lf 936856487249608764) (lf 121506572181645)) (node (lf 1728707) (lf 927833888658145320) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449384) (lf 1004410478975811604) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178801) (lf 891810591881609266) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 8560199054298754662412) (lf 10000343173)) (node (lf 1333122667058085924) (lf 79171280240656) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 133605092925651) (lf 8855392018564662329398) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028069) (lf 107758515421232) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 107214866432024) (lf 114360349671460) (lf 9731956871)) (node (lf 16308953267) (lf 1080969471201902616) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855819) (lf 138546787385416) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 1098987173548294214) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 864791194952532022) (lf 909834881834975280) (lf 5838921751)) (node (lf 68723570860061) (lf 8855392004271011168284) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 14967079048) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 801722106659618836) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 1135043458626453624) (lf 9003056046445689634876) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1134999473396383784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 105013293449236) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 909834885995774020) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 114359141695508) (lf 11208351879)) (node (lf 15772115115) (lf 9298275985030361579536) (lf 15772115115) (lf 15772115115)) (node (lf 1531270608053633044) (lf 102261024423994) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 945860937054306354) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724190736521) (lf 878294296783290396) (lf 107759387836452) (lf 79724190736521)) (node (lf 1499191) (lf 1117012562409111576) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 1135024762163822678) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975708) (lf 14765654111) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389979) (lf 102265520914490) (lf 120960372588592) (lf 6107389979)) (node (lf 12953559197) (lf 8855220874082240544808) (lf 12953559197) (lf 12953559197)) (node (lf 15638257863) (lf 765688908842614796) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 107761266884644) (lf 3473689) (lf 3473689))) (node (node (lf 4362346525) (lf 6420169578360718196752) (lf 1044956072983199812) (lf 4362346525)) (node (lf 7181393995) (lf 9150422825756193669166) (lf 7181393995) (lf 7181393995)) (node (lf 62129856946281) (lf 111057050353700) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 1098989368880562250) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033271307) (lf 3383707) (lf 990889784488902676) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 92363808899096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007206597) (lf 927847081589669952) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836756623476) (lf 1098983325056270396) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570256915) (lf 878304193193394216) (lf 134148204101668) (lf 5570256915)) (node (lf 12953510057) (lf 9297915703657241051164) (lf 12953510057) (lf 12953510057)) (node (lf 843877) (lf 122604942852108) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 1098993770618060882) (lf 2105535) (lf 2105535))) (node (node (lf 33537319477269) (lf 1080969474624847936) (lf 7748542335944778924082) (lf 33537319477269)) (node (lf 1581121) (lf 9150422822457658785832) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820872) (lf 120955675074572) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 882798994580340778) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 756683908678221840) (lf 114362766164042) (lf 1368227)) (node (lf 61028197556295) (lf 954858784957300782) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 860290894061338662) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 666609713080860684) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 7453286323483111211020) (lf 1335435)) (node (lf 100617059360903) (lf 837748700360425488) (lf 134154378182764) (lf 100617059360903)) (node (lf 131955422773392) (lf 7896071254737473241142) (lf 131955422773392) (lf 131955422773392)) (node (lf 66528306159701) (lf 882810541734133802) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537246859) (lf 89619862126608) (lf 945870280889876500) (lf 10537246859)) (node (lf 62126769446929) (lf 1116992771199516696) (lf 62126769446929) (lf 62126769446929)) (node (lf 2031828) (lf 1116998268757999680) (lf 2031828) (lf 2031828)) (node (lf 8389615707) (lf 1098986069003329604) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295408787) (lf 878307492130979886) (lf 945870282366271530) (lf 14295408787)) (node (lf 138001394393259) (lf 9150422815860589019164) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 122608835166278) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 891789701160681484) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117288054694580748428) (lf 119857706958938) (lf 936857586761252924) (lf 8117288054694580748428)) (node (lf 125908377182341) (lf 954855486422417448) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181262891) (lf 1004413777510744084) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 120958225547314) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 114358605414412) (lf 13221666949)) (node (lf 128104447402121) (lf 927820694518611984) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953375891) (lf 1080963973644025910) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 13959422000) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 113262784528408) (lf 13959036964) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 119852807815192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 8855392031758801862734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 945866978798223434) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 107759387836464) (lf 14429642887)) (node (lf 1423205656265465884) (lf 1116978477548699676) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16443547845) (lf 9127690335) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 909808497716707348) (lf 3383707) (lf 3383707))) (node (node (lf 1826977) (lf 819734300642705424) (lf 7748542345840383574084) (lf 1826977)) (node (lf 118211393151111) (lf 7084369475098456277038) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 105014500835364) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 1044942874817134660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 6936723450620822208532) (lf 13356032135)) (node (lf 12617859212) (lf 837755296490422296) (lf 12617859212) (lf 12617859212)) (node (lf 16443416787) (lf 927843784262795322) (lf 16443416787) (lf 16443416787)) (node (lf 16712130743) (lf 1044932977064927282) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697043081) (lf 864780749122306076) (lf 114362765885476) (lf 114908697043081)) (node (lf 11437512784544503578662) (lf 1117024657037197336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794719) (lf 1135026961187078234) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 127557308317791) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 134155183489072) (lf 14698127515)) (node (lf 2072765) (lf 7084369471799921393704) (lf 2072765) (lf 2072765)) (node (lf 16577781959) (lf 846753702135431180) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 115457848393764) (lf 3391773) (lf 3391773))) (node (node (lf 6509830169) (lf 7822122127965194256400) (lf 9003056050843736145988) (lf 6509830169)) (node (lf 1053962173398212802) (lf 7896071250339426730030) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 115455096930340) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293511) (lf 13959757932) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10403029131) (lf 3506559) (lf 7453331363877431509012) (lf 10403029131)) (node (lf 96218744414351) (lf 1116985074618007576) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 1080969471201968192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554793) (lf 909834889686761540) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 927848736896958504) (lf 936846590168416294) (lf 12013707411)) (node (lf 2040001) (lf 7822203199355556839452) (lf 2040001) (lf 2040001)) (node (lf 942183) (lf 122605479723028) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 14765514860) (lf 2056383) (lf 2056383))) (node (node (lf 10478020867438799962132) (lf 1116999922857476160) (lf 945870282903142450) (lf 10478020867438799962132)) (node (lf 11806492703664705503264) (lf 7822284270745919422504) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 136905372803303) (lf 76973062479884) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375401) (lf 93467616051242) (lf 3375401) (lf 3375401))) (node (node (lf 1315106069458231330) (lf 6715398548333900709904) (lf 945866979670638666) (lf 1315106069458231330)) (node (lf 114912858300615) (lf 1080959575597514798) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896947) (lf 1004411579695415334) (lf 7986896947) (lf 7986896947)) (node (lf 3293523) (lf 990873291277369356) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 891789696731217932) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 7895990169053459496976) (lf 9003056054142271029322) (lf 30239724216359)) (node (lf 131405532717255) (lf 9298276001523035996206) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 945847187588923430) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 878287698908119056) (lf 7453367392674450538516) (lf 11476885643)) (node (lf 1071961176664227982) (lf 95662343831576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650887) (lf 9150512907644345892928) (lf 16577650887) (lf 16577650887)) (node (lf 2040055) (lf 945863686705791044) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 107213658783784) (lf 945870282097836070) (lf 14161240211)) (node (lf 33539064487979) (lf 6863008536317934354460) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 91268592689190) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 134155385667700) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230797) (lf 113262784528456) (lf 990907378688475186) (lf 121506572230797)) (node (lf 565315) (lf 9298023796645367906344) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 747678908379611156) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195179) (lf 13959757872) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 936856484028383244) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 7600923328666862616592) (lf 9003056058540317540434) (lf 8486322021408760414342)) (node (lf 63227757764691) (lf 9298023804341949300790) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936103172250681428) (lf 945860936517435434) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1171471) (lf 1134996725959720976) (lf 990907376675209236) (lf 1171471)) (node (lf 1466419) (lf 1080966172666970136) (lf 1466419) (lf 1466419)) (node (lf 12765696389844702937114) (lf 116554675683400) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599003) (lf 945864786217418822) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848892909928580) (lf 107214061436974) (lf 114361155076144) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 9150449837458353291292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 14966980744) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 1044912088491556876) (lf 17249018049) (lf 17249018049))) (node (node (lf 270359) (lf 131954482479200) (lf 1044949475376562236) (lf 270359)) (node (lf 1026937276495052932) (lf 8855401018067335692328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 945837291984273428) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 909830487949262908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3506545) (lf 120955675181068) (lf 4764917767)) (node (lf 10994736881380318601250) (lf 981863890047156240) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206032956583854226) (lf 864793387868880954) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147507) (lf 12818677808) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187857) (lf 13087014936) (lf 891816085010481188) (lf 1187857)) (node (lf 16443220147) (lf 113256140750872) (lf 16443220147) (lf 16443220147)) (node (lf 139103053766869) (lf 8855419056655101018196) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025499227553852) (lf 111063493083210) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 153933775577110) (lf 1116999922186387510) (lf 120959835652144) (lf 153933775577110)) (node (lf 16980091067) (lf 6715398561528040243240) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 134155384979572) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 81372988145684) (lf 3522833) (lf 3522833))) (node (node (lf 1237135) (lf 954842291477086224) (lf 120960239304772) (lf 1237135)) (node (lf 8486466157489704943750) (lf 9150404811357684154414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 97862910623780) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 108860778840134) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 882786895388868628) (lf 79174032212100)) (node (lf 1433647) (lf 1080949679992307736) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 8855419042361449857082) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 1004410481660166204) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155233932) (lf 89620667432988) (lf 127557308317732) (lf 936836693155233932)) (node (lf 16577388723) (lf 6862945485923151052828) (lf 16577388723) (lf 16577388723)) (node (lf 1827031) (lf 105013293342740) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 134154378182751) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 954870336271843392) (lf 936856486578520114) (lf 14698373275)) (node (lf 516155) (lf 9150404808059149271080) (lf 516155) (lf 516155)) (node (lf 66527500755017) (lf 909832137485139980) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408159) (lf 91268592304166) (lf 3408159) (lf 3408159))) (node (node (lf 12953329821) (lf 6420223621556246741008) (lf 114362497728582) (lf 12953329821)) (node (lf 7315480645) (lf 954858784151896110) (lf 7315480645) (lf 7315480645)) (node (lf 132507192074449) (lf 127550328922148) (lf 132507192074449) (lf 132507192074449)) (node (lf 3391821) (lf 1098993766927073362) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1044912086343516172) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 9297942718657935556624) (lf 115462680445010) (lf 88859811120685952419553314)) (node (lf 8781650092566125297806) (lf 837769592691966006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 1044940128051331110) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957195) (lf 878304191582781456) (lf 882786898073387028) (lf 1140957195)) (node (lf 62125695688745) (lf 1116988373152940056) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 9150539929242110165056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 120959433171012) (lf 16712114409) (lf 16712114409))) (node (node (lf 15944596496403) (lf 1116999921246863400) (lf 114360618188842) (lf 15944596496403)) (node (lf 67623924949019) (lf 9150404801462079504412) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990887) (lf 105015306944562) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 1099005867393450088) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682637) (lf 113260637192270) (lf 9003056040948131495986) (lf 121506840682637)) (node (lf 1614019) (lf 1080956277062434856) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461608) (lf 860290892853379092) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 9127690288) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 936859782563315724) (lf 4630683653)) (node (lf 57727112241189) (lf 9150449830861283524624) (lf 1099005860212736104) (lf 57727112241189)) (node (lf 102158438020455122562727954) (lf 1116992771199664182) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 1098983323848310826) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154239495) (lf 107213658325016) (lf 1044916484659019796) (lf 3154239495)) (node (lf 11289920815357025861650) (lf 927847081589604376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 119853210615880) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 122610312069190) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 1135002774548742190) (lf 114361826246704) (lf 3691192343)) (node (lf 1548349) (lf 1080949679992668188) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 14765064255) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 747678911131074580) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 138551552344160) (lf 1044956072446328892) (lf 188431)) (node (lf 47834057990151) (lf 9298140890235679752232) (lf 47834057990151) (lf 47834057990151)) (node (lf 8389533805) (lf 1044940126843371540) (lf 8389533805) (lf 8389533805)) (node (lf 3359035) (lf 1044938476770623548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 1098955282677858316) (lf 10134560903)) (node (lf 11745452171) (lf 1134986279256850448) (lf 11745452171) (lf 11745452171)) (node (lf 46734814781461) (lf 8855301948771138011194) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 891817741525762098) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035244966473436872716) (lf 136352529055768) (lf 945863679390810148) (lf 10035244966473436872716)) (node (lf 2007189) (lf 1080980466318344216) (lf 2007189) (lf 2007189)) (node (lf 138553297944788) (lf 9150666041026793046100) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304224719069) (lf 115462681124946) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 927848738104918074) (lf 127557308317744) (lf 3959660571)) (node (lf 1581245) (lf 7822203205952626606120) (lf 1581245) (lf 1581245)) (node (lf 6912794663) (lf 76972189581324) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 9127198756) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 1116971880478343184) (lf 990907379896434756) (lf 1318945)) (node (lf 180326886875204) (lf 7822257252446690033710) (lf 180326886875204) (lf 180326886875204)) (node (lf 16040714415) (lf 108864469516324) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 120959836160074) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92368641532036) (lf 3506557) (lf 1098959680723877908) (lf 92368641532036)) (node (lf 26941189316623) (lf 819747494782369816) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416773) (lf 9150666026733141884986) (lf 16443416773) (lf 16443416773)) (node (lf 70926621122665) (lf 120959098388540) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 14764834852) (lf 3422724115)) (node (lf 1581239) (lf 756690505747988508) (lf 1581239) (lf 1581239)) (node (lf 1585337444088922144) (lf 14967078975) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105591) (lf 1044950575089516626) (lf 2105591) (lf 2105591))) (node (node (lf 33537051025429) (lf 105564055797824) (lf 9002893911361545863218) (lf 33537051025429)) (node (lf 1564859) (lf 7822257249148155150376) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 945860934504169484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 1044926382142717990) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 756683907067609104) (lf 945870284513755210) (lf 319523)) (node (lf 182523896823820) (lf 1135002771931070510) (lf 182523896823820) (lf 182523896823820)) (node (lf 140753663541456) (lf 860280998456541222) (lf 140753663541456) (lf 140753663541456)) (node (lf 3440975) (lf 127552476512360) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 114358604922892) (lf 1335431)) (node (lf 127005338443943) (lf 8855256889685120040976) (lf 134155184242804) (lf 127005338443943)) (node (lf 16107839694) (lf 864791188845625398) (lf 16107839694) (lf 16107839694)) (node (lf 9224480056519836713138) (lf 1099000915765919782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946263557) (lf 927848735286345744) (lf 990902978628632596) (lf 1946263557)) (node (lf 35737416572945) (lf 100060390408216) (lf 35737416572945) (lf 35737416572945)) (node (lf 16644751572) (lf 9150566950839874437184) (lf 16644751572) (lf 16644751572)) (node (lf 2105593) (lf 107759388057668) (lf 2105593) (lf 2105593))) (node (node (lf 10182981046450943836164) (lf 878304193596047406) (lf 9002812842170206535722) (lf 10182981046450943836164)) (node (lf 94905178124557991190806554) (lf 7822257242551085383708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925315) (lf 122608700948548) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 76974941044748) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730837) (lf 117660831187030) (lf 990899682778054716) (lf 121508719730837)) (node (lf 1613893) (lf 8855364989270316662824) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 891817739512496148) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 909824990391124018) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 9002920912068589207564) (lf 13221568645)) (node (lf 1333122667527872550) (lf 1080943082922901520) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 118211795902611) (lf 963870382258569270) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 111063492804656) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745239183) (lf 105564055535640) (lf 891806189405683748) (lf 11745239183)) (node (lf 12550824083) (lf 1116998268757737496) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1117024657037197384) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 1099000917913403462) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 878307492667850806) (lf 114362363183152) (lf 12282159251)) (node (lf 68723839311901) (lf 9150539909450900865052) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 127556167729256) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 846758102933405716) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 702640708586242064) (lf 936857587298123844) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 9150666016837537234984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 81371108990996) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 114362363740228) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 120956211462164) (lf 13355835527)) (node (lf 102816082649227) (lf 756690501989793816) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531287650685190164) (lf 1080966172667084858) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712130803) (lf 120959098306610) (lf 16712130803) (lf 16712130803))) (node (node (lf 114908697059469) (lf 783715955829489692) (lf 1098986069003108388) (lf 114908697059469)) (node (lf 30239992635415) (lf 131948912312344) (lf 30239992635415) (lf 30239992635415)) (node (lf 1135028616763703452) (lf 9298276023513268551766) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975676) (lf 14967079120) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361555) (lf 102261024383034) (lf 1098993765584617520) (lf 10537361555)) (node (lf 16980123837) (lf 9150368779262130241576) (lf 16980123837) (lf 16980123837)) (node (lf 15638257831) (lf 105012756086796) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 108860778528804) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 6862891436130552741904) (lf 120959433277508) (lf 6509830173)) (node (lf 6107521035) (lf 9297996778346138517550) (lf 6107521035) (lf 6107521035)) (node (lf 70926084186217) (lf 13960208420) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162439) (lf 115462680674386) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885804043) (lf 3408255) (lf 9002812830075578630164) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 954855485616750616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330671253) (lf 954868679756546112) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583272) (lf 891820491177246788) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570453523) (lf 864783498371137576) (lf 936842192121839654) (lf 5570453523)) (node (lf 16711688375) (lf 6862972507520915324956) (lf 16711688375) (lf 16711688375)) (node (lf 876645) (lf 81372987777044) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 1098993765584724050) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 1080969471201927232) (lf 990902980641898546) (lf 33537050976269)) (node (lf 11806492703664705601584) (lf 9297996775047603634216) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 108807751488355205487820840) (lf 122610311593996) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 891806193835098154) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 8855193839290336739344) (lf 1098992671844630602) (lf 1400995)) (node (lf 12322848423038629232654) (lf 8855392014166615818286) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 882810541465698342) (lf 7852679251) (lf 7852679251)) (node (lf 3195219) (lf 7231790286609372577804) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 7748434228663000907788) (lf 1597579)) (node (lf 127005875364007) (lf 837748701971038224) (lf 1044956073922723922) (lf 127005875364007)) (node (lf 131955422773392) (lf 8043645207327418089526) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867109) (lf 882798991828877354) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940485) (lf 107212048171024) (lf 120960238911508) (lf 9731940485)) (node (lf 11216124835161333678120) (lf 1135007169977434136) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1794139) (lf 1135012667535917120) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 1099000917779185732) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 107214061240366) (lf 120960239091754) (lf 10537312389)) (node (lf 102816351084699) (lf 864776895194464284) (lf 102816351084699) (lf 102816351084699)) (node (lf 1597603) (lf 111063493312586) (lf 1597603) (lf 1597603)) (node (lf 17249050873) (lf 909804099670196236) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939732) (lf 119859854442586) (lf 990902981312987196) (lf 8117414157133615939732)) (node (lf 125358554259650) (lf 8855392010868080934952) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943819) (lf 114362028294164) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 1044932979212484658) (lf 3227955) (lf 3227955)))) (node (node (node (lf 882786900221427845) (lf 3375473) (lf 1098992667683880972) (lf 882786900221427845)) (node (lf 15637749897) (lf 9150512881256066826256) (lf 15637749897) (lf 15637749897)) (node (lf 133605092909203) (lf 1135007169977778230) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549845) (lf 115461539381296) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745222791) (lf 117658683621400) (lf 882803388063301668) (lf 11745222791)) (node (lf 1548467) (lf 6443040792) (lf 1548467) (lf 1548467)) (node (lf 8191345281055680184474) (lf 1080977167783559246) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558077) (lf 120959836610634) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429905047) (lf 981891933365026870) (lf 1098986069003108400) (lf 14429905047)) (node (lf 12953559227) (lf 1134992876326617116) (lf 12953559227) (lf 12953559227)) (node (lf 134155989721284) (lf 14966390892) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457287) (lf 114359142514708) (lf 3457287) (lf 3457287))) (node (node (lf 1269911) (lf 837748699420622864) (lf 990902981849858116) (lf 1269911)) (node (lf 1035945575865442498) (lf 819750794525327406) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 122606686879780) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 107761267212356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 936839991890591764) (lf 7305658333200028598407)) (node (lf 1540266) (lf 864776894657298456) (lf 1540266) (lf 1540266)) (node (lf 14295916693) (lf 954865382027067450) (lf 14295916693) (lf 14295916693)) (node (lf 16577880279) (lf 105015306715186) (lf 16577880279) (lf 16577880279))) (node (node (lf 114909770817677) (lf 878307490923020316) (lf 120959835652132) (lf 114909770817677)) (node (lf 11437512784544503578646) (lf 1135039055815114776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778331) (lf 1117024657037197408) (lf 778331) (lf 778331)) (node (lf 1153060609204125884) (lf 127558315802728) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550627475) (lf 105564055601216) (lf 127550597431344) (lf 12550627475)) (node (lf 16980091037) (lf 819747495990444072) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 882810539720867852) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 14765064228) (lf 3440925) (lf 3440925))) (node (node (lf 4362346513) (lf 702640713149677584) (lf 1098986069003436100) (lf 4362346513)) (node (lf 981897982089117834) (lf 864786792409727022) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577312605488510992432) (lf 14765514788) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342663) (lf 134154378346612) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11476770955) (lf 3539327) (lf 936852086518677524) (lf 11476770955)) (node (lf 131403384971431) (lf 1134999473395925016) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 1116998268757803072) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130805) (lf 909834883244310596) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161191059) (lf 963877533915988008) (lf 9002812839971183280166) (lf 14161191059)) (node (lf 2039977) (lf 783712103512260636) (lf 2039977) (lf 2039977)) (node (lf 942187) (lf 12818907172) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 14764834911) (lf 2023663) (lf 2023663))) (node (node (lf 10478020867438799962124) (lf 1135012667535654947) (lf 120960239157298) (lf 10478020867438799962124)) (node (lf 12953559201) (lf 7896071247040891846696) (lf 12953559201) (lf 12953559201)) (node (lf 132506789404841) (lf 1098983321835044876) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424553) (lf 103363220308016) (lf 3424553) (lf 3424553))) (node (node (lf 10773348921001831055364) (lf 6862972500923845558288) (lf 1044956073385853002) (lf 10773348921001831055364)) (node (lf 131405666967755) (lf 1116988373153349678) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255332435) (lf 909832139229970470) (lf 8255332435) (lf 8255332435)) (node (lf 3342675) (lf 8559955859918876213260) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p35916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1cf43e587260f921efc39307bd0f761c983dc881b13a4206440b89d2102a208c4e908210bb61b882ec88830e54220432d86de0cb2193c36f064d0c961b78324844f07d4113422383ea088a114c1f5045111261ca844888870e54221422183ea08821e2c3910789123e273848e857b07e415e425983ee09621e1c39107850efe1c883be87830e441e043e187260f821f1c39307c5111e1ca8446898b139426244c189ca130225fc4e5097d130e27284c2878f0e441e352eb872a4baa97bc51f25ed4b060f392c0a66700ec1d145f383ea17ca998c143265f20743a9c85b0ea5019614080bf016e01923b3c76703654cb6017839aa597045c965839a8eff216c3bf47a990b61ea2995c5c50bd54ca61268324a64f18a41cd87d310a14c960f38382a6471d3442843c780ba15841e3532183f21aa435182bca63f02fc05d802287370e1c1cd531d8a220064112531b89ba1c7427753178e3a044c983929b262d4c661b980b724ad4c5e0ea8331262b053c0be51cf88a2473a8e8c45308a24742989c0b303994c4638a930703ae20940be87638f961d8a97ec1e325f9415e82b90d089e7137427943a5806e0e92987c5570b214c362e085bf0a414c2e0eb867189ba1c5427786712613207442cc85b10b14c1e26e81d709dd4c1605081a2a6073eb47a181771e4916362ab858ca4470f9c1f69036a3b342b48ec844f24454bee97d88eea2af1c8436b513fa27e41bc2279156a60302544e752ff956e0cc455452fd89ba1c74277928d06f54bee4be833112b54be61c985a70a414bde2888019044d0ca61b78328a5eb166c0398501049220bc3c6c7bd0f194bce07f8446a5e3004400c8064a5df139c24b52ed80a2089a975c4e509ce1102974c55f0ab61c1a973c24d064d0ab60f982aca5cb0a545f14445872a03fc22251ab889e46aa875c6a90651415e82b844f21d54b8e1ca8444a5c300d403552df872215541e152dd83ea155c111432b86de0caa96dc36f0d520caa96cc1e50142039a143c373050d15ee294857aa08f0a0c819c5cd0b921482125c1f100e6092a814d03320520f9c82352d797da31fc1488a38a5ab1c3436252d387d2475a968c1f100f2092a3e9c8170fa54b3e078802d08a24994966c74b02291d3640b874ca5971f543a7c7bd0e9d4b267f084511fd94b1e286850f0d694b1628285070d69208638e833106ce208441187c7246121962b08864a58707840548743903e21143a180d084ef16e41b58295015209da960c359257f1c8c1c152bd8e220de2278c4dd0e3213c295dc1e907054ae6298859b03e201cc9378249256f1e143b6479b80f20922075c8610f35039607581b901c94ad6147829914014ace95985350a62477a959d0d50a5a435a958c10908910b7e1b482dea50b0d9494252af85c62192956c08107bd4aae27392470046055c0e6478f90ea1e3a954c4dd09e205ec94dc81b0ebb21a43ae51f58d4a1a8c290422583ea08928a2c08107c121960fa8864a07b45441f39144a05f40bc8e5929b237540be81783e907ce40f2817d1f507da40ba953cfb7254b3f741f38fcaa54714e4347858ca54306b4067529f8d4e132c36d529d82a2129a94dc3eb07ce409a94cc5b9051e178a207c4e90186103a94bc08107c54a561b086dca5273edc7ee83ed1e414a4681d921507da471a947c4dd03c64a14278928d8f8e4a2e4118820a5130da4942528783d203a2942c1e306f94a0e1b482070b7209e40d782e0a50300e43fd8022a4ff0dbc35885bf0e0d06960f480e28347068c0da81a4a4fb114c0778116840314ac10043b78a9e01241db527b810e144c288850d04b2057c01152798b8a17ba93bc0dd014949d60f6876d04011f3639787cca4e708cc0ff52718a12140c1e1526f83da00a4101526d83da080a41bc853106d49ae360862aa4d30374033526788a203c408b52658a6a080a931c1d7036613bc3b288751031498608b874b8ee61a2641e874a8cfb19f43448706a4bf04c4325925d828e496e33c92598eae208c42e52578b8a0a1a349c369025e1934170867900df1e9c43a885480db01bc004806c8d071a0c349870690670e4c41945f38aae08ec1748059044d17b62f686f10be520ce2d3808b07c11fee07d80f90399103e2e7840e850b0dcc14246df89d2173c20946dd8dba1bb436f47e589d2103a3eec8170fb91f5e43087e48e5f1cbc3eb47e9908a1fa23c2c8610f091cd639a87fa876b151c1da47318e6220ca3d0c7350f411f6639887d88f3b0e3c23883a08ef71dec431879ca4ab218c3bd43a3871e14ec1d1428186e60a02929c77b10c61e1a928c38f0749403e802853b201d1de64308778a49f0e3c1d1478990a61e22926c0d32497207c924c8450e85491e09c813d0045491609d813700450e0e1b68382a4871a9c0ae84c0a48302a414880d090cb0174113473d8f5e21d4432437b86ca0dea39dc5b90e32137c05481e109e2206440f873d0e76202c3a18843094e033c1f585e0a34701840318022a33706dc0df81a0a3270e4c1c7919b23460fb48c9519b87d60fa48cd523f83ea00642888228a47b06e40e081a083ff07b40ff523b8dea1bb40ad8328a46f24a44bc8893052a2472494d23712520a44450523985260a744ff523785260a74445523580aa01640e6523385260a7450643a780760e9a918c1e306f1) (ReplayFast.packedGroup 6 0x93c142540b8682502aa13c24d269b030c9a653e786de4f9aa12c035259e008aa11d32909e550860e080e8a83f00dc1d0541d8ea61f0c1be53f583ae044c9fa9306a8371d740bf503da07a44daa0cc11302f5505e406881aa82b0deca09c17f28231d843e3540f8156033a3eac7d5073550363909278a8174f1c1268383036a06e49e154098df24e32a03c803103213ca96dc729257505660ab815923451e8612692da8e6704b409582ad0f421ccaa02c10d0285500e12193bf829e4efaa00c15702b2008a9dfc335277d4ffe0978146a7fb07a495f47ed901a1fb29fdc15b25b54fe60ab811b033d4fde27993f5a65e05229f9c6ef0dee1b6a9f8c15b10f24f140cf80fd263d4fbe1f4913ca7db197c38353eb87a64fa62de83f8a7cf1ab4194860f8c1e1c1a9f2c1e727c71ca41c153e18e621dba9efc12f05c14f763788286a78b056c9e253db80a6019a9ecc5a504b14f5e358832aa7ab1db493653d3829e0cc40bf53d1866e1c441bd53cf83a64f3694e9395866a4e529e5d249103e13b29e4c0a90522033a9e3c24d0dda1bc419581c127194b0e14a92c2a78b09349e1d38d0df20caa9e0c14f277f1a7c18a53bd8d8e4eee42787c0a773030c20c53b7900a11fa9dac1e1276713cc9978146a76300ec1d053af829e4eb60bf875d103613b29d5c1ff0fab1ddc3ea53a9a49613ca9d3c6a107a6129a9d2c063013e03929d1c37926a74d4c0a353a181620fea9cfc6b309894e760898142a737027c04d8022a7331314261843309b14e5e32a813508fd4e560a781d710361d7404a817e8b6b03ac3b582ad0ca616d44145393807202929c8c4e301621ce29c5c5b905264e2a9c7c0b7271b0934142538ba6d24e2642485e0a6df16bc38681510d3a0f4c363936f094d4e1e36388718ec621c29c2c1550d420c529c1c155094d4e0612c8260a6ff02dc96c537d80a20892950d2a102fd4dee2ab8224a6f304c40a3537782ba130a9bac5b707f14dce2b083c4a6e31a74253536f8f7a21ba9b6d3550bc14dae0b386b3098520563ac88148bcb0c5412182848bbf179437185dea6d307549b3c71b06f54d963a287c6a6c702dc1425361816e4d3a9afd28d09e54d7629c8590a6b7210c2f1535982fe4a6c27953578b6e0eac1fd48498f9221229aac84709e54d4e3ab87c6908f4a2c4235351816e09349a7c5c505094d362e78284a69716f413c53498aae4bb29a3c5550b214d161219343811a09829a0cf811f22114c799533f8a760e7a3a3c0d10e8e178a3e8c7350fa14cf634e84a4a67713cc3639329909e206a97ac7c725164c6a973c7d30ec94b4e4148818a59f013402781cca49b493499b52bd836620b23a3c74710914ad62e18410a5531a7442d529d8e1e13ca833c44d20cd4a3e79684511ec94a263da870f251613ca941c5c5050549f618a92758f6e2092939c6c50a5a1b1a932c53324e9498e0f892f4a4831374931504786e6411a918c1d7255121fe147928289df1c54277487d8a6a49aa43dc365251d21e61b7932890ef0fac969487586e64b9a434c29b2569219e1b292bc90c707b4967479b8b3a1e6a430c7290bdd216e26f929c876b0e241da4853805a4992100c1ed0401211638e9288904700bc93e48178a5649ca155c1f3055507ee0f681fa86fb0d941be424783e2091a124c1f104910f661c583d89027077c92043b387120eca170c36905c1083e0f7820e842307bc108427986d609e216ec36905b90b6e1b482da86230d9c188427b86d609ea13ac36b04e907f60f681fc855f07cc15747cb86ca48c21bcc36506f10dde1b28376885b0e3421643b987120ee2214c38d085110c61c6843088570e3421544a789be129a1fcc4e307f11cfe3e5873e8f931f2c3e447b78f961eda3d6c7cb0f591e4e3e587928eb31f2c3ac47478f961d1a0d9c82303651d8641187608fe7208c3f947bd9046204a3a2c8230e891d5e4118756800f1ef400347778f7a1dda3d2c7bd0f491cde40b87368e83205c3a047fd902e1ff2025c8450095210e42288428fe321143f847e3908a1f8a3c0c8450f01200642d8800900b216c40247e190b61f82427c86910cd2036434880c8fcf21a43f347b190d21ec2414c87510511ce643a8738901721d4405480390ea200a3f5c8750fd51ebe43a87ae8f4f21d43d3483d907a213a3ddc83d0f751e6642987988f2f218c3cb476b90c21daa396c8610e591fd643087f48dd721ec375487390fe1baa417c8770dd520b643e86ea905721e4375482990e61baa280c82b0a01209e41485008ed7209c2804769905e14023b2c82d0a0106ce3b481b28e7f1dac0d947398eca06ca025c73f0095001e39c80068e6f1cdc00347338e66001a396c72d000d080e0f6852d04054ce601e847724a10c5e1b3831686270d9c189431586ce0c52252c4df094911f6270847c88ff138423f43f789c60fda1fdc4e307f510be1c6842e89d7137427544ed89ba13b298dc1e326350e961c783a4a5db07d497643a7871e0e9a97cc1f725f143ae1b790eaa5e70e5497952af8ac24aba99bc1e109e14a1638e9284a5a3167496852ad87264ab2958c61525614a5e1c99296a4df14c49375145872645121dbc389076d495e1b99256a66b00ec92752438996490a3cec03d0f390a0e1b9828285130dcc144441389d2104a25ec4e509790e861c783a0873f)) (q (ReplayFast.packedGroup 6 0xe92a55c39f1bed52a693694a78c52529641e8772a94700dc92754a18bf218a2a4fc2331be152761b8837300a2088295ac4152569526e1b3869f105152663d387be887f143c1e1843ea92707dc0fa8282887f10fc24746138e4a16242f5460f8c26183aa47c69f0d8d50a6011931f2851523601681fa8e770a5439d548b812a074c0bf54898a7a4cd2a41c285050e094410b8520a7d302c49f4547b8e6a1402a30c6ef0dfe17aaa1fc64b026211faa1cc1670d661302a07c70f28714fde0ee93f6a6cb02cc05a8022a6534d941be414d812205340bf52a3829e1a7c1894c458cca0bb2609c3d323e1303e38e8a7096730d541c14aa783c2503a538c1e109e519ce32a813505c10b760f480b705ba522414245958262192c23e42dd83d20bf443b945f016e090c17d948b040a49d416e86730142096ca0583830e120bbc2ca8cdf19c22cec6348ad714e230f22cac5950b5e338a2cac5af0b2929c619a93c12902296e3d487b28b2b2b6c2ca8bb48ce7296c16e927510ee517c04681e90142096ca058383167633846348ad70e1219ca52dc2dd03d20bf493a80b710ee522c17d808d28be0db4050825b28160e0c38486ed0de60bbc97b886514b629c406e92ed182651642ab94610ade3112538d45f10ee023417d82dd0142502c12d81e907061c2452d80b729160bbc17e9275040a3ec45538a71066a2b6c2ca8ce2954f303c6354a7196162994a3d8b3c94b72ed453c8aef16e219ce0e893868b2b15bca4142dd83d20bf493a80b710ee522c13f82fb011a517c59c8a5b03ae0b7453f8a7b0e1e16bc9c3938d14e116363bb876885bb16342ca871914b6075c17781e905fa2ce405b887729160814046945f04b6502c2d78ae1153e2aac2b7864d029e13cc918881d021a1ea442c82dd0ce6298e153861905a5165652d81d705fa2ce493a824310ee0234a2f8adf28161654553458d94b6075c0f482fd167249d405b8877291609fc046945f0b1a2b7456f8715270e4e34553458d94b6075c0b581e9016e21dca4582fb05de219497b82fd167249d4046945f06da1c641a783830dda1bcca058a630ade31142c685f30aae4a8c28381cd044e052c00a82bd05a604349184c45a45213547f78c1383ee02dc06e805128b24e6c419810302c21312531cae1270e2aa252dc2ef03d20bf459c9275016e21dca4582fb28be304ca338a5b014229aa52dc70910ca02845348a5b06d2193453385af14d215bc26e940b14ba1a7c62285b714c6516406e85931fdd31162ee88430dd5304e17e8b3910ee0bec0508a5696b74ca43644b3996b6311438781dd03d202dc43b807f2916081417d824303ee02341b692750142027c12d940b07061bbc37982ef25ee21946098b41163a2c3c34f85af025e13cc40e881b0f52213c16d82e10d860a9c32a861916720b4c923848f0ff631be22f81269827077463785af182516560a783350b29304e38781dd270e335c6095387866a4e1a637cc6f066a50fa2cac595278150fe5a08c6f2782053c2ca4b5ba4ea5234622870f03ba07a405b88772916081417d8243011a0bbc6088b5b03d202dca45827f271949d61a792da98230774a474b5b8e1e30445ad8ae516ca0cd4a1f4c11a4ea524c58683351821524e2b7870f0b5e13cca48c81d103e216442194910cf149d693a856f2925525e2d794958d3e4ceaa49c70f09e6207440d8859109e19e437285af0d8d49d63878b0d18224f0493a84f2a9231ba42ee548d814221da622c877291a0284622548f89e652043d6c7ad104952360f4870928cd31160f480b7291608141778c44a9170a1ca44c6f128cd521615b832899af04bc9d94c4585f602dc0f4834f07061bc4143886525ee1c9c37793e303ba21dc03f824303ee0234a2f809f281652145a28c4518e604bc0a784f32462207408681130f52334c16d82e1054e19541698cd7248e521e22e848ea90b0774279881d10321ea442c87af29022da460a8c431622053c2b7867b0cf248c430c86e5021a0b4c1538316a50301fc0fb9280a9071a4c61f547983ae05449ac4c0f98aa31a45529479181d49f634f927ca90304bc32682e0a8c331ac6718b3d066a5182a3fc14f066a1a7ca15547d8ae61a4aa3dc56f0d2551e62b68692a8ef04fc24754758d3a4cea900c1dd028d46fe3258674a05304bca314877869e0992083d02910ee46fc1f692008207041c08181cca8e72dcc5dc93c115e151c62b883cca8df10cc24d546d806e01aaa35c413082d51a6091819aa8cf0d3c1c154658016004c03554638e2a4ece0ee93b298cf1a7c34e8c66a8c3330466f8ce319b64dbc59e545f86a64ff2a2ec15b068a066aa2dc6ed0bdd51662e780c3082150be09a942ea8af0c54a2ac7b10f814fee1a693faa8571ebc18a53838d424e0a2cad42b02fd164e2c985030b294a860e987450ec24a82a29c09503a64a74a28d24b019d1e860ad87a0a89f02fc10e8286a89b0784a25d3a901a150c62e79430a8930a040e382eca88f075c94e54458d3a1b1aa21c14728831d5c3d5543f8b5e4e1aa1ec03500cd50ee3f8881e8237055c08d819ca87313cc99486c4a86f1eb44394bf3815602a45f9533b8e1e4ceaa1ad31f050d50ce1ca8393097d50c60618286a85f195416f53b7a76e1fbaa16c161039921c6438817ea8571d843da5387829e1a7c9c3817ea853) (q (ReplayFast.packedGroup 6 0x37dc135846d092a123ca658309015a361423680ff25e633ac2548dfe861302b46c289651bee36f4018853724da11b43b9883d0dfa1c042fa83091c2a185c07f8ceb1bfe12a426786b70c4a37be335849c8613072438086090d1a123c249426b815a3614184846504d50c262228e0f0dfa070c6f792df07fa37fc26283089bdf02b46c284451c1e25946fb85551c0a36f4018853724da1db43fa86fd0386004c6f884c51a0a37bc2268e1505a2097a6f8c3091bfe0ff41ef4def86de0dc41fe83c3077e004c00a847b07be0f8424f851508560af407b8df292cb14ec99c4309815a3614236879d09a237dc0ca8308888b02b46c28dbd0a561114702846d0f3a37dc018926d0eea1f4c4b2844d059e38526a8c639093934161fe883292cb36f4018852b015a36141cd8d05079237ec24e805305fe4b82222cdbd0a5602b46c28965267237dc018926d0eda1cbc23280ff088a33ac6ff84a925e6110c28a847b09020f746fd83f30f27151c1d94445815a36141e48dfb1a0a1114287879299d702b46c283e91aa200e460dc195024d25960568d8508ca1c140e5850725e612a46ff879d1bee11142098d0508320374184c3e91aa102b6056844b0612385422994b91bed213625492968f270f246fd866d890217f602983c488eb14f41cf43098d2202b4155c44b093909ae2408494815b53346de802d1c1609ac3b687750ee603ac3a6883d022e0454184866d1c2a02b46fa86d308e902b63c994cd1c1609ac3b680eb0ee620f46de802d0eea1d3408b8115061219b470a8e1329761dc441b80ad19d60dbc1b1837306620cdc2d8871b058637cc15586030c0217f40978e0505c2118c3d48bcf0b7220aa3c9d4cd04d61db40758773107a36f401687750e9a045c08a83090cda385405682cd1bea0cc415782c31be519b605681d5298a18ac31483370e2237d41bc87c3057e1ea46f99481055911d6a668dbd005a382c13587750e9a045c0b5833988d61362184c4751b7909ae6de802d08ea49b2056ce0b0cda213405693b11bed02b619c8e15298a21343368dbd015a383c2958309005a49b43b9883d0eea1d34a66879308a618ac1358114909b19b46de80ad1c1e14ac184802d24da1dd43e9844b08d237dc1cd8d05079200cc6fd8e010f77014c934466d8cda37dc705846929710ce619c94d08cdb19b46a84793815a383c6de83391bea14ac184802d24da1dd43a694cd022e114c1668e148cdb0fb47094339865e09944268df30cda38541b7837306720c1c6f7807f04b2384c2d38dff07ce1e4a19cc309109a37cc3368e151b7a02b4707852b005a49b43b987bb0eda03aca66836f06da0abc19c86031c0a382c2318c4b02262a82426c66d058638523c9cdf71c161afe29e94ce8cdb0cbc6de80ad1c1e14ac184802d24da1dcc41e810d0c32531416994cb1c0a114443e8e12861336f40568e0f0a56361416582c11bea37cc35f822b03fa1dcc3dd884d0cda0c1c1848dee8cdb0dbc1b8836d18122a8419c9481025e07443d5875702850c266c282cf1c2a02b4707884d0cde19b46de852b0d7e08ac0fe8771106e0b046f982cb1bea33ac37e86f506c60dcc1b682431c261b5ca6194bb0d822f9418485b10bb21e4a426cdbd015a383c29586bf045607f43b9883d1b0a0b3c70a94c5059637d431286c11c251afe6c282cf059652f40568e0f293e36f2056cdbd015a11d62988e12867b11d41cf40ad9b7a2134016926d0eea1dcc3dd86bf1c2a14e46f880ad2956259419e835d1be92596225816b12ca37d40bb8d511c160e9c7098df707ce113c6ff8e05095213424b2c6d31c1502b63a694cd1b7a00b40f68ceb06de0d8c1b8837306da045408b81d129aa32446258bdb1836259431c814f025e323c0569480a9ab1d346de802d299a045c08a81d103da33ac1b7836306e20dcc1b6863b0c7e32944c18c53184e2f94a40814f025e02b63d581b3015e02b439b4df18d6e37c4a55c84d0d7e52ac70a54d38c12190aa55c44b0a721a3432186091c0a113ca554df18d7e38546de884d005a49b43ba874d299a045408b8e0b1be235440bb94d1859a37d26f8c46b04d702340e88ceb06de0d8c1b8837306da312c5ed8c1b066a053c0978df502fe096c3ad8def1be209ac39c54cf88ea0e9aa62c5f9298a37caa66c0f101de3814a658df28d7f36f4426802d24da1dcc41e87750e9a1db407586bf1be603bc2fc82ad299e533431554cf8896114c99f8df6a99b36f401685650c52045438586928d7f36f4426802d24da1dcc41e87750e9a15941b7837106da0afca6294cb1bea3814933845110c618ac31486bf066a1a4c60454cb86de0dc4a64c1090c2a0af2a63c53b294553161b783710bea17dc15e81091c0921366c282cb109906063ad8180909b21341608df2a977166ca5d8deea987384c6fa86fd06de1bd41b68e150dae1b04629484d9b7a384c2988df51a0a1bf437a837106e60db46f882cf047e385436b94bd060617e4360866b17ca189412f828f109a52eca60c8370b611e4e2dc82750f2621caa5fc41501d152f67098df50dfa1bd41b68e150dae1b045c354bb86de0dcc2cb859904b2022c6ff54a7a94e07fa3a5c1150e960802a5cd41f1a0952de01681150e9607faa5ac3c90a8e15ea222c481088952ce24094b18aaa0f12a57c60301ee10b2a56c53d08de) (ReplayFast.packedGroup 6 0xe6c1e48d9f0f76365a40ad49d00620e1c0568549045e532c0f782010eda1dd43b9874d0fa620f475d845307360f2467888151a523b3c7538d6580661eea40ac7f501e217dc93381150ed610b4217862b03a204c41ea869d10b620540a34cf18fea02b40f78d6f19e235ac6b280f10bee014c3b5842d085e11ec1ea83c107fa359a75dcebb058635fa75dc031015a08bc10087750e9a532ca6794d7293e3aec22794d49d773aec1f38ef0a9ab0dbc1b8837300fe096428a82bd01da003408b816b29a9535ea65836f06e2389c71780f1089e182c08b82bd02d6342c006801b014a037471254cf806202b411782012996533c1618ef4a99f1dd43a680ad0a920dbc1b880f1089e045c0b594cf057a003400d94d5814a0b0ca68cd4301ba3b92a67c5f50c160e1c05681ef0eda1dac2cd8f10a93b02b411781fd0ee620f474a949d299b0b0c74d54bd818e019aa5dce1d296b09a4719549da9963a1c2fb82bf0582398c6c8845110f9354e6a9949f1acd4bce2a385789d270144a1e461d852a0a7454240ad815a3a4c30e52e7832a0992934c51504b13c262988e949df31a342c54edb88d61272758c0ef01e23714a658dda9d4311b40934e9386e20dcc11d92dc9ce71a3424e4e5f88ba4b8a6fbc0910e5918766fb861d1cbe14ac2948dca9cbf3a4c29b8de48c3b37dc30e80ac9c43123c24d4e19806649a2707c77703f935e61b7837101fa0af269bd2590285347e14e829517b5346623d849899d712a4220461d8c3a3a82413d3e10aed187668c8ceb1a6e17e4979861d1b9e33ac75883e7104e347c2cd949f1c41187630e8e191a751876979861d1c3233fa30ec5f906de0dc41b9861d04560884111949d104e004c286859b04b2342a69bcd191cbe37947848e5b0062532c7078eef045617dc22681ff0ee620f41f6887d07ce35e47398d371db63be4762803301ba02040cc80a49cbf0e1c6758e5f1b9e393c75881ed0062532c7078ea7045617dc22681ff0eda1dcc41e862b297a3ad62d6876a9cbf0f2472f94cb1c1e08ac75a8de91de200c422692658faa07fa75ace0f0456532c1e48547070e0dbc1b883730c3a376c2fb844d1d6a08a4286850f057a006c07e82591b06370401781f10b364b9c1cd4eb580a233fa707c36f06e20dcc1108223002a383a30ec03103da0f242a3838703fe49943ba876f0fa61cc41cd94b50af218746abc5ab0ed534661b783711aae52ec75a8e5f1a32005402882bd0c16350a68cce5f06e20dcc11082290456150468c8dcb1d2a07f43b787310af217647194d1986de0dc41b982290a1e0af407e82210456532c67594cf1a32373c75394cd1b2d533e6f48ef11b6a53360188201089e1f5268cc36f06e20dcc114850f057a03f400d85410a1a088411594cb1a32376c6c1844f005e0e6c3e787310af217646e14d19870e07b401882010eda1dd43b7872f0fa61cc41f3839b0af2347c2d583e11a321dac1f984270765397e675837106e6392c7278dc51cbe00c4a6682210456080411585470ede1cc42bc85d91c6153360288d0e9d6b0dbc1b883731d6a3a6c725860b057a0b1c00d801504521434a62c25904bd3ad667583c91b9e393c75a8eb107ce0b1c68f94c3a93e097aa5dcf0d0586396a6abcd571d264bce9798d36a97301fc12c52f39e121c1437a85eb07da35e476d92e181ba10826abd4bb1aae3a866898e19847252726abcceb06e20dcc0188d571a763c44758949d00a20f2411582290a06143428782010eea1dbc3e98731073652d4225866b0c863a8470c86d304bd3a861b7837304b20d7403f82649c331bf437a835d0db5355e01894bd19d60f9c68f949f1aae166c685949d1c32176471083c904564b849364d5787ce347c41385f50c06355a68fc031297a33ac68f8ea1293a0f2411592f29aaf0dc41b98d1904560884111949d0026143469483e3095234c268cc03119d60dc41b98d571a3234a41e481ff0eea1f4c1cd83ed089634c4a5c8cf09aaf00c4a5e8ceb06e20dcc02882290a0614340ff87710ede20dc39894c30bb238fc1f68e41109a355aa61c5790aee16c41e4866b0d6e3ad4753845d0c85209e1f38031070e52f40f988270ed21f643bb94c304560802a61cceb06e20dcc1108223293a0104009850d1a32347c1f083c907e60ed2a5ecceb06e20dcc2a085470452014468c54bb99d60dc41b98dcb19fe373c6f58de90792527402885470456370c11485d90a1e15e441894bb07ce374aa5dc38703e6527c6e0859b0ed6180c6ed837106e60fb46ef8d4d08c652e62548081088e0f8c00a94ab8a1a08a2a4fc36f06e64ce62d3808b04b14bce0ff876f1c6e1cc42ec85789bef02b46758df70a4614ec29e837306e2140c111822b045201441b78505002609642838015057a350c69d8d191a6e33fc6858d0f0b360e242a381ed0bf21dac3b681fca5c34f842bc4e158b361daa709c50d07c1383e28782bc9bef0e7c6fb924e9c1703c42fb842c9c0b1cd43ed473b82aa1a8439d4e018a6a07fa6ffc71d10f537ee27180b103651d2e077874a9bef00dc6fac4691a6137ce3b687750e5a1d3404881169be310bc6dec7fd0ee9361639b877499d70dc41b989658ac20174114462580ce111600980a4815b02b470543098eee49b2056c0ad1c0109ae01e8477074102b60568d8503921c042228e0f12ca)))) (q (q (ReplayFast.packedGroup 6 0x18ac12281d118de2f6a2cec45303030b346bf4079830201e46c68453059a398203cc181160e303403c8453059a3c347788d4280f302b46d482cd1b7601e41168d8a80f311346d28537006202b40ff859d0eda13ec2a0854f0fae365c24083bf078a0fcc00a8443093e12a46cc807907b13036056822f0a9230346d4859d059a36ea2cec53700620e1c05681ef0bf211340ff8da50eda1dac2cb859d109a3662606c453015a08bc29b803103fe1db43bc87850eee0e1c6064d0b83aa5052606c0ad0a9207bc1668f111c92166c1348769048e0aa41074b0784b6362422982cd1c5d060612d8537006202b40c08e1b1b1203bc583822f03fe1dd43a6811702d6342c6068e24960f096c70d80ef0a6e00c419780ad24da38b43b687750ee603ac3a6883d022e38a46878b071c5d343e2fc82ad055e18ac31482d927821af433c88590f6506060c08ce91cb6343c71880ad06e608b4134823f169d33a629b8031015a08bc0ff87750fa60e6c1e48d0f1ca235947274181859a14dc0188387015a07bc0c080ef19d208bc2a4874b03fe1db43ba877301d61d3441e811702d6074469d85f90c5618a43b582af0e16166c9c34d3b9a8653447534ce9859a06041978c631e1a0b3405683731c9208b41348b4f047e350a637c2af061605fca08886698c714dc01880ad03de214c60dc5f901de1db43ba877301d61d3441e82ad055e208c08a862b0c520b6418581d10e1605fc33c88590ebd060629b8031070e0cbc05681ef06de0d8c1b98ce71b7617e49368db51b161dcc3bb859b04d220f43b48bcf06b618ac2a6854b06160c3457e86bd105206023ddc5370f75303606e8ea6952703dc5494b178a6e00c49364b0783321b4c26c4a938c0610ba42fcdfb105920e66a9820b87ce35ea104c0ad03de0dbc1b9820b04121da4396859700e209623cfc50105a61a4424e47898e0a1bd42b285eb1a764b8477041538f92217a03bc5011b96353403b8dc502a6360c41c82cf1bd61e7c29980391b921bf41b786f5060e1e2407680f71bb62a4c637819502461b646314a9386de0db46ef819508ca2c5c19b8c4a8f130c1c2fc82af01d6212c3c4479f8072112c60d47898c561b046f441539b8a06ec0e1810d05a6054c0cf81758d223b6a0a9c6191b92054c3488175107109ce056836304de09c495e4175815a0dbc1b8837306da0c1c0ba8af7160e2c4c58e826905b21c5c33a885f0f9229740ed837c82eb0c1c1b78373022605d40b78a8319d202b41b7837104d209cc54980ad06de0d8c1b682d703661f1c5508aa90c471c5c1be41539b9202b41b783730c46370418381530c06376c6e18269179e118c6ef41539b9203bc3118dc1060e0e1c05681ef06de0dc41b982af0f3e1e943c4815325a2376c6e98ddf0952118c94b8c0d179e37a42cb820b0a5e1da20a9c6fd0dea1ffc217849f02a618fc26886da82a7377c23584d680ef14046e583871a9a33a46e280ad03de0cbc6bc81531bb6180c07b82cb059a360c6f5802f0a66096c6f48dc11b86166c13480770ffe1da421685410a9e0f9c23d8dcf1bae374c1fe83be82a735e416582cd1b0637ac2fc8533005e0cbc1c38d4d19d202b40f7825b1bd237046e1859b04d2377c03b87690a9e0f9c6e78dd71ba60ff404084a907bd01de07780ad06c61d3c3c687a5000e092412382ad022e04540a9812f03a21ce43ad817e800f07bc03b8043000d35e616582cd1b06114c6f54cf181fe049a60dc44d1bb6377c07f8c1a902b083c27e82ac8a03205428082c31bd5140640a8dcb0a0220e66e08623a93e33c2280c8151bd22054a658ddb1dde35346e586231af2360c1b78371057a03b400a85011ade20e2678cdd307ce37a2280c44d0bee0e1c05681ef109620f43c287f5085a10bc23d849f0a024a5c6e9926b0f35140605681ef0b2e143428083c50a9e373a311cde90a2a33c46e094cb1bb611342fb80ad0b36188c0028eb11b060b146e486c10c56212c3c2926b0491188e28a8cf11b82166c283850f2996376c22685f71bca360c1628dc90d8252743114de58a2a532c6ed844d0bee530c4288de50c55530e2fb94c29bcb1b0441cc2bf1b91188e1c380ad03de20e442887650b62188c2a485d30cd6162c6f254c3889e52763fe842f093e0f9c94b8dd2a4d709a46e14f098ef20842777c8151b9614bc6f44815902a14dc7844ea7806618926c7c00d003602926b5c47b1a5319ac24d48159ad60b0440a8ea70062532c6c78eef293a49ac694549d85863c441f38ecb057e530a777cd8f0062532c1618ef11dde3c34935cd9f03fd3bc611f8ecf86e20db475dc6990605363ea658da5058636ec2fb844d006236d40ff8773107a21f415f8d8e9d4f02b41168d8b015a08b475382c31c913a9e056822d0062532c9368d9f1c7d35ae1608d5f1ad63642731c22d1c65367e2fb845101e21db43ba87730fea1d3441e842d24ce0454314862b03a21c2c92f4d6b805a532c74380ad1c6608b40ff8773107a35ac70e825b1cc63a54a668d6f88a217dc9354d6b815a38cc116802d29963a1c0ff8773107a1dd43a6876d0fea03c41218d6b08a217dc933862b085e05ac35b849f09aa3a326b5ce9b058e097a67cc269053d33c61b7837329712056160949d299620546d28d490f7611341618dba8f7733e40198031015a08bc10087750fa6) (ReplayFast.packedGroup 6 0x94025850d0bee112c01b8009071a1fd4216847b078a02bc39683b101eb11a47e240af80ea3d640488b06809734ec05782a7004a00f401b844b0b4e165c2fb838d03da14d4025926d01e203d43b6877319f633dc7a38f310f0a1dac41e887d2572092c31586290b761a7c3858649105e1ec418940af806e00f469d804b01ee03c479a404b889614d40048025006e17dc2d3926d0ee620f4314862b0e1607b42cb838d0eda1dac3fa850d085e10b426f847b0d3a0f146a0804b08d23de2025c65103da01cc95c872d06d616ec09980af041a0ec402586ea9a833df47e3807307621cb269dc0371a1f11a47af4ced806e33b43a045ff8bfe180c1894ced88d23fb2583d26124dd1d263fa87488f470f1479d479f95261ff43d1474181320e7a2ebc6a70979109e0bb926124d90ece2868224875b169c1f14099807600dc01e80250016108c29185050a7a0e7429d83ad076611445838ff325924a3c6a28d471e5635046a1926f0eda1dd43b8872f0e8220dc3cf84ff09fa17ec21385ff1fbe0fac7ea83e307c212bc1fe83ff07e63f241dc8001008e011404c816b02e605b426c81b30d6e175a04cc099018e306c210479fa4de1db43fa80f107d63f541f1849f0f3d33a61b0826499cf174c21045d78b62175c2ea882c98df1764150826718c70984132834304b12c1e915922f209a486c58383eb240d2c1e7868f0f0a0a002c1f183e1095e0ffc24e86b90d2e1c1a1d9c505160e42bc85890591ffe49bc854876d0eea1d041f5909907c60f84257849f1ffe42a41f590990fea17dc6d78db321420ffc1d98c1b893a1ae43928706876736bc6d9842107fe031c24a86b908f60eca583c38d1e8e3cb47a48f1503da17dc937876d0ede1cc46318b0707d6306c79e4b0787d62c1c79e4c6384663cca60dc5231e7e09cc79d85471aad2c1e2918f3f04e63cec2a38b06876710c4383800507653036267815d09b12fee26784d9179f05742624b079bde15da3cfc79f08611ae624e865b09290ece04c816b09b21c7c24e43ad80161ae41d685051e8e3cb47a48f150bee49bc3b687730fea20f443e8f37057e3cd4549849f07c60fac79e43ad875a148c1d94afd8c5219ac57e48519ade05dc428874d24cd2bf62fb80f11a3210b248dc2e3044d0ece2fb80f107661fd44258def0c510eb679583ad1fe50ece3cf842c875b140c012800b00120ecc0788f6524de1dd43a681171fda05dc7d9816b0eda1fd40f6838d1be60d7426b849f085611ec1d683c51f910ece078850507d63f547ef83e307c209cc24f83f31f92151c3cf83b31c0a10aa41cc2ff093920562d78ca88d7b0afc13246b98a461ae435e922f21e641349378dbd01e2009493787750e9a045c0bb91b5092a11ec2168603057e463a35ec0250a461af23ddc1ed0ffe1d3e3bb88528d7b1af42fb80f10f3e10b43ff87f50e9e212c933862b02d61adc26c90ec8f3f11ec24a46bd8bee03c40f688530eda1dcc3fa883d085a1af431446b9a15e42c482c8fff0bee49bc3b9883d0c521ae435ec66b1a311ae62fb926f0eda1dcc3fa883d085218ac24f86b7099e42a22dac63d0dad0aa6333947684e7141428183fd0786091600983e0841303dc15782a924d9060611681fe80f301dc2808079048a0604169820908d639ba104c0310a6e49b43ba874d0eda1ddc139820908d636a2104c63f01d60e1c225837306da03bc08b846b08ba3ba430182af055a0c1c19a83311c5208245f2454d855e208c19a862a84e711ac72b418180ee091403c844b0a0209cc6ac8d4903020cbc29b8031015a16d46bd427380ee091403c850104e50d8e38b837902a619d2139c25b0a6e00c41c3844b015a07bc1b182cd04e636346738d891b6a36ec2cd85f924da1eec3b687730ed620f42a6854b0c5618a435c86bd10521e2642a867884e70b3429b8031089609cc077878924da1dd43a6811702d634ea3c4c25b065e14dc01880ad0f3e38b4936878918351e7e1978537006202b42dad26d0bf203bc1c381ef0eda1dd43b980eb0e9a20f4411862b0b5a1dac2a48c1b1a1d09ce29b8031089602b40f78e6119d2214c6cf8e5508b2395a122c079089601dc28080ad1c96364412282d705b21e7c40a8e95107200b42808e4b01de357c12d8e1d24da1dd43a68117022a07443b887990ee620f43b680eb0b360cbc67680ad03de0d8c1b9836d0bf20abc315830b061a1af4637817f1c6609cc48d875b045a16d414f48158a6a20e23cfce8d08d60b4a122c0ad1cc603bc016859d1d3607ec077876d01d60ab43018e8708c63a3203cc79f00f209146c8459d8a6a17e40ff82ad055303ac3b6420f85521db40ff84f909ea0ab43bd820e85531de40758814848b01dc1228d5f0552167441cc2cd1d351676056825b1c3a07bc2288e871d1a214c74a8e330eda166c11687850ef21e6c1248e7d0002213425482110a2a11042a784811ced0aa60568d5f04b652ea122cd5f0b3a140472580ad1abe091412d8e1d01de0cbc0f7836f06e60db45e78bdb059a0aa474d835b06ba214c57e8bfb0eda07540758c6e8b3b096c70e94b50159091612d8e1d015a0dc41b994b5178101e63cf80770a0201e46a485011ab220e4077853700620e1c19780ad03de0dcc1b6859d059a35fc2fc8c63045e15243a581ff0eda1dd43b980eb0ed61d3441e82af022e)) (q (ReplayFast.packedGroup 6 0x1f0aa3cc1db26bd51de08081cca8b7078c6c85451838e038a3e5d31b251a1f2a9afc71d26be1f2aa16c3ff106550a6a0384f2a82b193433c50d1a1a20f9c86f5407903a19346a153eb8582066a9eac05325bd4f4e0ad832890831c4c32685dd0cf2216442053d1816e0a029e4c81f108617729e2c6990b254f0605b81e501d14eae9d590cb07d640129d5c3ed07ce4022904c01300cd477e0da81c101c5413e8ef920907d2413a9d3c1e503354e2e1ff9144a6e7014c1e14de981de376a48dc5070a060b8c48d8015057937062288dc08413180c1044b0780522c1a057cde9015d4d6ea499428a65b40cca4153278df2516a2b4c0310ad1109e014842682e71c2c0b948518a5a21423a5c02d0e954c8e0ec93fea5df1c6c9c54e5b83c2396a975c02903fd4b2601681fe9ba714a46e952b781624faa95ac34927894ac60aa93a6a547077c9e444ef89ba13ba8cfc7150d2535fe11e919e9183199c46046bf8d7e35fa947c33525451e861a587a0a4ef07549e8485383da214a43fc64d10fd1f2e38e87caa4df02e495a524389ca490a935d12104d24422932c1b50382039a881c5470a92440a930c00f00224c326fec4511bf9493603991e98b3609228dfc4a907c5467e29c868d261d465e2a885530e0d2ce60f38b38a09b132482650f38c9a0b7a86cc24d0e9d4166279943b07f541362198f7c96b71c642d78b5b288d3ffe00d800d01be063c0524f7d82ba130279ac6ff0df2185c9864f318a2214242c54f0f80b60f0221fc015027210fa786c55907853bbe02b81cc9dd3114c8544ea59d4a3eda770c2f305fe088a76fc3c921b13ade8f483c924353ac60778dbe9d5715241084ea59fb60f247e14e9b815a08b46864e8789d202e40e648c188ba51da45fc8bf1182148273dc1d503be076c4db4e7783c6076c56c4e63a32e0f9c8cf4e618b4e022c26583e29cbf171c2904e5b852a02a4a2893369caf022425883e29c9f1bc437c86d49c971394a1645e5829607042f24e3382a23892714c1d702f938960eb817e9c3b07549e94e1b8e2a46fa70bd31b0532385641287c9250937f60168dc09bb717e415645958e2a0774a0385949ba70f249964dcb853603426dfc02d24c207fa6ddc4e91b75124e24984e7092a11ac7484d7b9006215268ec71528f11e6e0f68853256e1e6a684c19b0dae134a1d3c53d074d33de019807f24ed21ae2288628878f151c2a48541078e376c68e8dfd1a1215ae01b8dd2892711bc6bd43c78a8e1524249856b0896114c2278dcb19ee0f1a2b5c5470a9215ac31d8dca8ad7124c0178dbf0ad313d427e85688927151c2a484f509fa15946d18dbf10d6124c01883c71b9611342b4c56b264e0e6c2b493aa8ad713d427e85670ad6529a704d4a503fd0f1e27384e91c120f1c7554d1d89ce13a41df4d0989ce13a468e83c71a11381601892649b7f139c2748dbe9bf707c4134879a89271a4427384730925368e6d98da29bf30654272846d09a137ce0f0924c9bd707c42928e149bd3117467b4d9d88c633da439c76310e50f966ce83e5268536b601488169b3b36b46ce8de588da367a6e8c19709a1349e1e48ea51af2349a6dfc5490a8e36fc1e38dd09b730f241cd4d9d9b3a0fac6dc4dc988d213426d6cdc91b59377e3a881469bb7139c27485490a8e37e41e38e7a9baf00d46e9c2391b9f01440354dcb89ce13a470b83c71d6d37267618d9f08e20fa47484dc589ce126a31dcd9f09ce18ec24d4dc18bee35049334dbb81ba10626dacdb31dbd35fe2348d7e9b671c0c37984e90bd6105a6d7c3dd0a0a528a6d4c4e708d212526d2c44b1b3f139c24a4d9983ba365e38a8d9189e6363698486789aaf05ac6ab4d898bf218aa6c1d33109e521ae22f886a9aff1bec37984e5099e13440cc86d69af71a449774d7989ce13a43d14d5988d20e7a1d2c45b07490f9627284e90116169c1f24d578d6e13526a9c46b0dad35361af86d69a93139427483df07ba002c28292509a87216433c47bd89ce13943de4d41a64618aa423c84709e534ee99a80e29a1f343c1be4d2f8e324cdc423c8470bc5343e9ad87c490d7139c272886a99ef18249754ced83361342435c0ff08851ef61ca92b08f47014c1e046c98e1e1b223a7c6b302ce0caa375c337066a2a82300c6010d3e0aba328c6750b774c24279430980ba4dca0b9c4dd0c4213bc984867481eb0d1c87540af8206397a025c7411a76012c676874101ea02bc2fb844b006e002c937876d0fea10bc24f83e308d20fac7e740af804a03d467685350e82112c057842703da17dc01b838d10a6218c3b687750ee61fd43a6883d085e10b4933862b0c52137c098817302da1c2c34e864b0d8e21ac43788050f7a11fc25380750e6e01140d984691a5d092e0248210815f1d0401b803d015d083618487fe8267163c2c885c30d0503d63a0803d006e03d2025c741006e00f402580f581e202be2348f4280971d04676804b0bee112c01b803d004a00240578f2d1e7a07b429a807527aa14342cb838d0fea1dac396842d08f60ec43d140af99da1d0401b80af026634ec3a78d3b0a6a00dc05781330b2e17dc2258025071a1ffc3b4842d01ea0ec46f9885281eb0024286847b078a00dc07a413383da3d8a057c037015e07b468740af8a5a165c2fb838d026602bc3b54133806e1db44298d0e815f) (q (ReplayFast.packedGroup 6 0x25ec68e896aabcf578c24d559b836e566aaf1c6ff091e1b841ca930ca94f561491f85850b8616fc04d85c107223c341df80170a421274ac482b9057e531291fc09b013e126ca53824103ea48fc0fa849b05d20aa41ca95e2a47f48fc92395e2a94f17b42e085c3294d579655981d116455616aed80e50bce1bfc24d95e501c606dcac295db0bce17042e194a72bc7127424d86ff0dc2521caf1848eabcb127424d85c10b861bfc0e395c50dc2521c24783952bc7116c29f930cabb707dc13045d18ba25754aed55cd98f6573465855e18e2e1c6c65b55df965e0a4c57d4c7598ea31f2aeec26306520962aedc55b048157665f68293196d575e58182931681574eae98b3aaa5b326c63d856d2a59575638286f90e061bc48cb95910a0a174264ccc9f1652347464c55d385262bfaacbc5112b2d570638286f90e061bc4ae055d18b3e0f8263acc8118ea2c7aae7ccdf193a0a4c5ff55cd85262fa2ae5c4d508f1572637c86f122ae11ac36d55c780fa01ec0e655c580ae0f0aae1c573170557069748228a84306d4a1055bf8b3e4512a90d521093556f615c9588a90f521c24d4b0f968a2c3cab68b3cab7717042e180e526e61bfc986843f0dc24d940db80e6ab730d4496d55b78e1613ca6a6c1130e1e35326c1c1b71b051cf639e948e98eb31d49b78c78ab6b1c2c0e881132b3f1884acf539d83a24e72370c6e1091d56ce035803301cd42362e2908ca663075c279881d10361ea43ae82e103563892988d33103564c429e9c2b927a556c615c8616a623044c9884d8d89de192c6c6544983ee07d40fc9448ab5f07e417655ad8fe61f1aab8c11303b213b4aa9881b035655c2ad5d30d2b53005c1e155a78876185a3c4c7170f1156960989566ab470cdc9d1480d89c64ac4350880c82fb07440be8378ab43044c0ed833710ce05f63e187c70ea61d840be559f825e193469b559da9361efaacdc1c701d1360e0e380e682df1c540ee84dd09de1f2c6c1881902de1ce2accc1b5070505ee086817aab2f145c2e8532fa65e13caacac15b068a564e1588328a6134c2433b4d4d83a213cc40e881b0ea61d740bec17d028520be37c86f11a992036406882eab2315442c54e5f8b96397aac7c2b90651554e0899552ab1b17641f8558b82b603d23c4c7892a71562637c86ff086a18cc30b55878072049a3bdc77b055d56161ca8391091d560e019806aa66307740899331260d1e2632588030f111b8621a849c8cf707dc0fa93d08cef19ec3708676ab03192c33c557f8e1e13aaabed5590bd955ee1168f72aaf350ec95b47eda5621fb495b5577898a06fc2475575825e4802ab9c1dd025e554aab8c75d1c514ede0588135276d0c4634f8310a76f0eac32a93b6aadf1164262555f8936557c24e556d825e55a27b7c233045a3dbaab5c1312ad31c3c9d95567866e53b2ab2c0f11b7d529ea5393730481558e22d848eaabb1bfca53822900b2123aaadd55b2ab955862b983ceaabf10cc154555da1ce08b4884555b846608c485a54a59d4a5294120537789964dda69bcd370ce955662e18418aaaf10642f65555a796032aaa9d33109d9554609f82ecaa9f131422c84d8a8470d449f246c983a21c2ca1186c8aa9b025481d447d826a11f2aa5c753028d2d86097813116c121062b68840aa931d5c42e9414a86f0da432a94370ce5551e15882d2a76f4edc1fd547782be51dc1945545825e549a76fcedf21cd550e0f28e86a6af0cdc3e5480983ba4f22403c399079d1d6609783ab0caa11fc40388090fe21d649ab81a9028d446e88d83c922313ade75b91cc9dbf3b7c8665539826254e2aa0c2b101e954fe0d59230aa7b3f6c1198f5aaa7704bc8794c118e2a3042a9cc3ab0c9611faa9bc12f02851a4e2b68692aa6b105c75255338ada4f22a98d51525e554be3fd8140aa5b32744208c20a7931c649e484f2aa57190429f55298e224e8aa93c71d2765549608281cca4bb1934097925caa471c649d9546fa8de1272a90c45f091d547e2a783b8aa3b059c0af8446aa3711a43ce845b215203c490f55198e2a545e0a392590ce9545641887790495544e134910aaa231d5c0a3550f88b60e82349c7130d25543601881fe9e133c243b6550b802a019aa60d4c10ee154260f0924b89e6492c065424b8a9e092aa83c7a705c154163cb876f03fd540e0ea9501866e219aa7fc41701c953f640687c0a9771a64a5d487390164ac22dac4dd10e638920a4c6f90de216d20a2c149034e05120bec1ab02f953ee1b3814f0d3e5352a7cc3c3017e0a02a7bd4e300ba173c78654f5898a134aa79c47b093553c624e849b08b2123aa77c15f234553b638b93a2a9d7016411353a383b64e8aa74c4690741539e17f849aa1c700dc0335011a1aa40441f490e2a9cb013c24750d1a1a243baa71c05d044953867a582311ec1530e02c94c2a4b7193492d9322a9331c5c0ed9498a9bf076c6a154dd956a1f2c56b41738c9a05ca7e4cfc91fe20f247e054db80b612241e254d98bb2472a846c5cf082d3ba68468ee92161535e85185d921415356326812f25795346028804f05d9533e38a94cd83ba13ca929c7f310b908469298210a9870ba411354bb8d2214faa4ed49d21d152d623493b0a94f100ca52c05d078552762ec90e6a413002c9045499a90252641bc548388b60aa26a1c3791a86) (ReplayFast.packedGroup 6 0x1f2495b837915aa0cbc97f8167247d239e4d688e711d24e424d6c9ad2bc64e4409489732ace26ba4d6c96f135a0cdc989475585f62c3c07e80610166170c78693a32bb61d542848c3728e91d5607e80b3161e4e8caed94290bda170c9d18c2501c2099419785b304c20d741a18e5f0252518c3aa93eb8e16327a612d3a3184a17b407093ea986f30dca3bc32f04c930dea3c94ed025204bc09895e3186d4fae1308265065e0d0c72f812929d930960ed87172bb6018c2b285e70b0a309492f82652b7604bc1979479186d4e8e03085c31e1a03742f685650b0a4e8ca3a849b0a3e578c24e812927d551d649b902912e54fae38b81db29da051c19787572b922174a0a88db066e25229d1c0dd0bda16142e180d501b6026c0308f0d00c651dc197849b27224c4c49a902912dd4c4ea76812f28f22502587c0fd01664c4c5874c2584ca0cbc9d14b0fa7d6576c0318b0f01c217b42c295bb09352c3e9f585c328ea0cbc1ae834304c22c3c72f812903a2051c3a88753184a1f0c3e5886719c551d69f58264a85301842e18f0d0bce16146c195e6a7d701842e18f0d00c6026c06d80dd01aa17b42c2931328ee0cbc24d939112f651e44d45391a48e578a989c97d135655144a35287899a127291fc329247e0caa612cc2517c631446438369029e4e4293ec15b27d60ca263ccc8128ea31e291fc1f904a60adc8d145b58e0a1c0c080952481670bec2da80b324370d6c1324e5f8e0a1c0cae98975262531d60b194ee98cf1c6c1bc49b184720bb24bac0872ba5217e76d86da816716d4132835d065e02cc4d894dd10be04bc178960a90bf58149d994ed19351d56a3194ed16462f7c64f8c4d1842320c0e8836b029e1a7c32684e310bd02ce2da826104ca0d0cae980b31362021c99c835d065e03f411586f90b6608fc17882cb059a0afc24d939909aa1d544ba8c748eab1d5463340b3936216d413082650686574c04380b306ba0cbc07e87050e0616cc07081cd0252319c64cc13f0935319e3898c67247e31d4ae595f10ada50a2633d46329da57bca9649b18b6a09941a1835d065e098412195cf2be2529c94395f50e3257cca918ca518a206ac93e84f28b6b0bec2da49758ada484a476c5af2a651f8e0ee95188b6b03f404d80dd2b2e23b4b0c81bf01b60354a3b832f2c2a0284046822b0dfe08e4176835d05960b341a1849b093a5624afe85b50fc626c445b47e38fc61d56095812f0ea91f8ea76961b12e916d622595972c3206fc0a5822b0e0a1c0c2d986ff234603b40818161091e13541d4855926e611e472f83970a461d542da94dd293a52dca6b45b5825e16d23aad60b2bae5274a6b856d005a486c2ce91808b6b53b464c870b0eaa582c64d8b2518ce0da432685b48eab5274a6b8dbf03a2051c9ac87552b9a1f8c1e555fdabfa57d2b0cc1f9020a468a476c70501fa035438180db039a04a404d80dd2b2e51dc19780a100c6126c923835d11da58644ba88b72c37548c4b75619a9da26c63e588c491db23b44d8547784be51dc0fb91a2ac2f1c5c1bc55978722565ab0ac23f01f951de38286f90e06097ca3b95d2ac272c8c6268335193d0b6e09782da962b0ccc58a561185262fd2b07d1a90bb2469a847c3e9211d5806b0084c4ac1b16bc99d560b9846310c5869357187958267ed85d91fb957f6ae795f12b9e529c38c95f32bfa3142acbc3932b2e581e05c840cabeb57d465056058e2a1c5c64d4d438e2e350ab01c29303b6075452c5601898610e426c55ff816a017aafec14f26b123b6ae7897b2be623b2afdc6f904b60ca4ae954df8e2e537aafcc0592b8157de37c825f290a574aafad5cf294e4d5c67255f385264d5c60355f183c6075c0ee8a5eabdf16bc64f55d38b420962ac8d5d31645174637c86f106ba174412f81490dae07dcac886311a3a006472f55ed8a725642af5c1e50142038aaf4c559077d51460db9450827702d409d805ea50f4a1c56e4219802e004c0048219248a017a2e8c35d0ba2168412f55d7982e0a4c5df55cb952a0a4c540555d99462c9419a8c4ea94f575c5935287956e0a4c5474c75955a0a4c543480d83aa076c533829314b103f637f849b093a529c04d8c750b8e02e407e880d2b361034247843307c5203607e8c750b96529c04d809f0142127424d880d0e0a037c943848508ba10dc219845f1d0e05a41a194a584be521e18f82d2a50f0aa437f848f2aba0904ac88f310a16491a07ecc750b8e529c04d809f0142127424d880d0df20e442038403077a1204a1084c51a3a564499985390a16008c07e835d023a572a07ec6f90de2097c36b825909aa0ca407e84789a3b090417895c098eb529c04d809f0142127424d880d0df21bfcacb95d50ba2105cae882410a1a141428c85a12b365084102933504be52941979585290e53c42478e4f098610dc9cd936504324a1c68e8c74ab0b017478646e18dfe1b82a53c49d0936203437f80e504c216842e880b908060ffc07181b729e2123c22d8106a47f2b5c91f8ab28dc3123c37083951cbd48fe1498a8a9a3b1f2c6158abf293232ca614c131025e30a24cec35d0c62455a406c2fb2b0a0284046923f0bce1614a53959b0b8616cc37f849b093a579c24781f703ea07e4219825f05da0cbc1a18d1d0f960d944d4898f128226744aa87170c9a203268ec96f11ba))))) (q (q (q (ReplayFast.packedGroup 6 0x206492080eb281e1ebcaa5812b1bb64a3a5ead33904c128665188a2313ca278e1989478914702cca5389e311462864aa294472b460a449ca8bd4ab474e546285545803a56724f1c0b314aa278c51783372a8956761a18264ab2f11b424e47b38f66562600e921aaa4b0cccaab5475a72a56daa08c14f066a522a3d9c2f10f65500e3d7940293af275c4ec833514351ece17d87b2a72316bca4747b38f6602cc919861d11165494197834306ba4e44a6e941128ea313c5f0814f2a961d6ca45541185222c0404a9410a723076414e871328ea4f4c04a9390aa971e9c3d7948104d24efa39ec73d277d1ece0599525065e0d7445383430c3a54cc919888b003a555c4ec8a1b04c204bc12193bf2a961ecaaabc12f29d9549600e826491cf18c4169488b9116239a51eca9105222ae250fcab32a4a272a3c4d3eb145628f45278a15143e076c271864d0666526c3df9616803b02cc3c485c3003a555a9f5c71727d555de05580a917e1546661082911785529ea8c8a4c983f00cc05249d786660cdc4eb4789983e02cc3c486f1167250a268fcd1f294e3232a99c1db03a22762a6ed3d305223012a53c29117ed347668e8a28983f02cc00e8c1e9a3b290c1498a04983f11147538d1c98330d0c1954bf383c213ba524cbbd18324adc60f492b83c613ca3c4c2f10f12170c2e0801d0166106421f892b135a4dcc00b804f2bcd24ae21f892b0481229ea538a308f130bec059861d0f120234a7782f1016618743c4902911cd222e445829d2a6516d62da802291472c9c1488b028f1302cc17d878929ba273a3c4c8a305f602cc9198789114e561450c870f0b862fcc0ee8a3f811a492a50ccc0705223292451c0b305f648cc50688a5114656142e18a3f01620bec517871d06d607742df84dd0df20bc450c812f2aee02741f084f310321fac39c92b70296292426184c90939561637c899d24c24c32abbc9e326ae29526c6c7151b19552614989d4aa3f0424223488b9116308a989d31304bd51d6592945b852a2be29c8c29527224e1c5e5541183b20a741488c0516022f4c19b8e1d2822585a9e9cca3052a2f926a1c64d1a854e4614a9474a4c30d740a452538092547a4d6c03300cd24ae2e181f52b0a57e4af348e794224e4450b488b852a2ef200ec2fb00391746387905882df07846cb401d82de00742e885bf0b0a154404686f927a6146c1c8888b052222e449589729117146c1c888b11256249a442c71728b505be2e885bf0b8600748a285850aa2159405986f905e24f4c1ca839102de225c4468893111622944d687171136505492992b68f1325f4148892c82df226444b8893114a22543c48882803b17442e185850aa20234059849d093605bc19782f1057e0d744429589003a0e44ad5401d8936552400e88c7118a4c3200ed51924c20074986801f11cd007600e88e6aa9324acaa49567261955263e588b6925724acaf3930d025253bcaa4492ba9de229e4bd82911255221619782bf06ba56244538885261a224ca3c8882914f227444f930c910b229c44293571121551651787cb149905be2e8849b093a161404680b30dfe572412f807f2a8a0e541c880110552123c0b781292a92239cab3c8b9052222c2473d4ef11cd5526a6e95192a4e25f2aa2c5bf297207dc2c295bd261905be2df94b900fe07dc24d85c30b0a579c09481bf027e57ec15c930d113e225c446889311162294443888301620da40b7525b8e2e1c4c51645d1847608fc2a895d51e62162c285925b0ba154ce1488bc4a7230a4c4fe525b813a028c2e3835b04be52e40ad95f70046126c0609247101b0ef402f45d185f6159411f95ed101a02cc91982f10ba2187492d82950522328c9c88c22a9df1c549da81af2a11203617d80b3101a18729e9c35b27a6097aa53ca0f0526294a9e9c1f729724f4c2905391a6461c2caa44e5fa722397aa3ac5af17c9496e05992330ba2496c5f08bc51602301438b812f2b45496e14e871324b62ef2406c0b325ca48cc17885d129de529c5168a1713c2294c4069474a94f0a4c38989d9142228c40e8812f0d265054134885d10aa1d5c3d387af028654ec9df810d054e529c50d54ef9402282c4ea89fd141e580ca3ac64d066e350a972ca2525ca28daa14d47528520a74a775475a8ea292aa96cab32a4b0a44545551997fe0a4464e54dd956e0a44547542999360a445fe52e58526280a919d429246632841488c02a46748cc9725429a852294230ed4dd0c3a270414989baa9df0a545ef54dd956a27341488a8ca94f0d0c169547594120a4c5155429a46628ba9d1c25f070601fc0da95faa7230a7414a8bd8a62701fc05252f3801e0074052523f97d20a4451a44458012111272fcbeb052231f2059c0b3184b028490d4a9986b604640cd49ad8df21bfcabb475587924bca059c2f1016510fe2c285ec81670bec05940fd81ba0982059c0fd01661d544d68c25118a2994463843f0bda170c56384e3156607542d980dd15321934559871704ca30dc197834315b6585cace8aa4887f01842e180630dfe179c2c2930d093610fc9cd95ba984b03f40598755047e17b44d680dd184a30de1ae8264984b57c438a84f310321ebc1328261065e090c1a187cb161f2a8452f93bf157126b62e186f915b229a45478ac905f6075c4678ab70e3a13cc40c88250fd6) (ReplayFast.packedGroup 6 0x48d691a82289ec315841e14f579ec23d541e48f56ad2f14342828590a95314d4a54569583b2497ab49c22724ad5a46419968907c15a3e8ad968da28e0fac80c460d8c221834383568b8cbe1c1c308848ead1302ec142568785f601b2a82d2df0aaa571402e9256853f541414f56858c0e18143835683847201b2b40c23b261d59fe08c811f263d4d2e058934a90f71c6c43d46598cb2195c290567d83be5074991532983be0a5c99480d0acf70a748355355a6aa4a62b3cc1d9028d59de37485e2ace70d6496d448d891a016c1e24d418a66208c2fc8d409a3f59cc5aa89f705222e0a68ecd1f1a3959d62ae8706a5cb465c2c54e5f9cbe4b92b39d673053a0a4c4f3567396960a544f651d186120a1c2e795e8a273524c011931f00a20a1a774d13923a23ba2b38cb8513f20a745db428983ea0a22b37d329019d424e84990a0acdb182422051dd8a1e162a89cd13923b956a628995a8a2bb143cae2506da2764574229906cacd701a40268053082159a60dc81c101424e9c54c811f26c900f601e83a0accf168c1ee5665899a1b72b31c6f90dda17aab30c6392cbf0d7436e565d8b0615f48fa565b8afe16148fa53898e364e241bb56598a6e113c07894b6acaf15542c74d859b0a07eab2acae315e20a4c574565381e203bc8b456518aa23be2b27c33315cd424e84483c92125591e1c89646ac9b2db4575833116f152160459339290a008ab09cae9170e0cd45b54b4386662d0a636cc6d2c25592e38c870f1945578eaf395e2a2b3114c3ea5143a2b2450c1e4913aac1732d463d8337165937f629a8dfc9adf14b46b74851804e2142b02c5372c1557de0ca95f6a7d71c549f5553383b254caa7bc7132c092676351899ca74316f49d052eb8a624baa9bbc6a726ed538e2b094e2a717167c9c553f186924fc2328c70b0ca104ce27481328e6704bc39954e580a653922adc55b29ed59262018f0cac8f1564290564581ba17b2b21c00d002a01aab20c03729d11dfe06e8264846f08dc3bf87c2ac7f167c1ee5637aab658dab1ec00f002e01aab1dc0531e195756a9195271705489eaea922717d60a2c63e5227851e0a645ec513f837e130289cd227089e42c2833d13920ce44fab1cc28b05322fdab1bd0bd229e08bc87c563586a64b6ab19c5e701c958c61ae9156ac5f02dc07155ef86ba1be437895eeabeb156c1114c1d82623072af3d5e705160a645fe536d8e324db27b7cf6f2be9578eaf18b80ac5b29ec539829314d958ae5ae8b4705262d922f0c5e120d558a6092803eabcb57945c1562785860bb2aa9c1d72aa558960f181d715d13c7678e83c91e4d588e2b9857115b9178642485e0ac433db47af822f1fd153860fb825e9edf3dbca70561f969e2df41498b9e8fab2c5c29b80310fa95876181961b85c60b4a8b0c53522c15856295922eac1714bc29490f0ac0714ac298853723b5580687483e721b957f622f8cf0abf317dc2fc8f9a9e8357e479c8f41089a3d22afcd5f908a6113c7f355f99f8211447dc55f78072119467855f59f1a57d47a75139a27e11442299138abeb08bc7b355f38bee18aaaf7cd510dad4eb60eb93acabdb0a3c54255e799360a3c5ef55e596e60cc457855e397620a4c5a94d518c7e3542aebc2a909353e0e7c68f8307923e02aeacb4d16f20a4c5c741498df21bc436b81490c624c32ac4c3312b11211e38c8846ab9f0c0c15f9550ab97171c94b96068b6b07e42da551f8c2a547aae4c02d1e7156f629881feab7714bc95955ab8c7a14faaa2d13722820f248a75475a8ea5512ad1c1d7275d50eea1d93e8ab13053c6855577893a552eab1849aaa8b57c4af241538e2e054c1be552d8206110aa8cc1e303b62afaa6ed0a7089a422a835c71b06f9178638d85e0a0cf419c835541983a25062a6ac6e50629529e127809b04c151d6af881db03aa2992636cc6d06660cdc58c4c6d98da0cc459f53d3893a10dc24d52d3849a056c1a4832aa51309341a5825e992f023412e4c73857a0b4a5f8c24d0686097a5ebd2b1192d2d161ae86f90de21b5c930863120652c760b0960095ef2bdc199833716392bde5a2833118e52a0e1b0929e8b771c542dd8e1a947b275c5184a198b3e0ffc1ee49758e0a1c0c2d0825912ea020c0e649e3a9ba0a749e946d5898e1b52059c1e10165228e0eb9289277d0076ac4801c8f674adc3c4d43b09d902ce04a9358803b007461b80b282a7054c33b40b385f602cc3c4952d01661e2450c87b30b8655dc45193eb003a56742d981d913c631345918c8306ce053c34f84e329aa0bc4a8c49e383b255dc1b2829115fe2f445f88337029e138c43387c7036604bc1788bc28f13007445180b32b3a1c54af88789147a278c1488a5f279e2a824f1ca5915064e542794789abe2228c38a801d0f6602ccace89e30f1257c457b85b305e20dac38a84dd17ae2c4c584869f0c9a4b4c5384bd7ab6e40a4582d39518112bde57c947517951e2626e85c31912314c59480ab14e20d9c0a788190e7204bc178878893c70a444f1935715ee289e199947893c72c144f18bd69433327c1488c008f13309c1488bc88167228c3d985c3016616ccaa28a1913960bc43c44a19aa8a228c3d985c3016657c450c89c1136e4d5c4e84a198e2a174c1158a1913ae51e44ec8a01054a289c50d95b706d61e54058814f0d3e)) (q (ReplayFast.packedGroup 6 0x4e3c61b80a114d24bfc3e546a386b20dcc2f286a30c761b5c54ec35d0bc918ee31d96849533139c9f6499da8561d6a327c5e50e424cac327835d133a155c1328a99156e4b04b1a844505de089a54cc64f14fa3a3455485e50e424cac4ce8557153218f4b1886a715aa0554a06869b052e273c20a8ad91cee2b2438e8e2a933b17941ae864f14fa4c6492b899d139d2a662f2864f0e421644995499d852e06e49f18ab6919b143c28385908c9f1794390932b0b0a233c465864f133a4cb2408c35727c5193e2f2940d016e4ee22f2cae115b2193c55b85e5102229a419b944710361d749808e709023193c55b8ae1102217944e780c30c9e2adc73b8ae1083239aa408cad906b24e3455487f186661f2a2f2c7f114d22b8456c864f156e204473b870f09e620643d781e506b202dc142824306e6233c465938f049e0284af58aa90d3e0c542f2815515aa13941ad8a99284a4e9a408c35906664e3c55447f195c22b641ac80b71d5e0a12327c64f05ba273a327cae115b2502c554864f1032206c3d7875d1d0229a419a814f277e3894121808d069e098a327cad90c9e3a04534464fa88e2b821accad906b2193c1978e91069e2ada1acc5c515ba1c6437887f109e6207c41292490f920d644088ab686b30d64570864f0b8a2b7437c936724ee0ccc53492d3155120461ac8ae10c9e173c56486f116724aec53489cf1d5e325c55347f183ae078c5349325156d0d664668a6906b2171456e85cf15921c6437885b3253e2b5425387a11551129e1e986a102aa4ac4253881103521fc41fc4359919a29a4327832f06b23a4455b48cd83ae193c2e28add0e321be437888cf119613cc41287c9119a2adc9b3832f25fe21d436b860b24c240ca466c5c515ba173c56481d70e3213cc40f92490c9e517c1ab89cf154e0234132464f8c9e57bc570464f8b8a2b7473e85c515ba193c53e829905ba2ada327c5c515ba173c5648e9514d23abc9e89447104a1f2440d884f0eba20640eb871909c616cc13388cd04262a743278aa92816540455b4ec386860972327c7af0d3e053c9df83352936523c9398e250c9e194c9314eaf848609344518aa89d2b171456e86f116722adc14e8c25139d39f64e7829d053639f455b4e91a5fa2b62746d40b156e0a6414b8add26a2273a735cac915b21c3c2798819101639ac55b8e8183ce0d549f18add053639f617d8a7c9cd70a741488add151e39f41ad85c506e63a045548333256239ac56a84c924f21bb460d4e81a64e4b4a73ec5c5119e232c73e8aa9271a0d240dc923d01464fc273ec33306b64692738ce1d1c662aa456a80d386864362066c0cd0352034a72cc7130f861f1442c88432cee19e2721c369025e1cfa685c71102a2342a715c3d3094f13cca0b84a69bc70f9c89d4daf86624da40a794569b4b1b941894d918d5a563a6bbc70d2721357e05b93d1050a07342e694ea9a6b081ca3e4cf799ee40fa689d51f055105160a281db28390ab607b82ac99ef47341f6921c99df54bc0e64c5d8a26142c2c547bd87da43a23d8c50307891eae28685050b150a260fb828889f714ec9a344dba61a17aa213c42704be136c165807889b74d0c213c4271abe0dcc1b793391cfa0fac74a4427811a01e47468e81032a33dc68943e58d1a4d721d7c1db03be272a0d3c5bd276d05b638a8573040e50546c88855034e541a022c0451bc5011e0f880730e59011602284e9082e3b5a022c4fb008e3a449998044808f011427284e9255a3b0c1f38f00808b35dc02296df1d21011669a8045298e390a022cd3509ca13a4b708e91008a36bc76140459a6a5b8474880450a6a52b478340459aee34d4b708e911af23abc1f28da5295a3c1cb6e802903fe1dcc41e87750e9a1db43fa878500ea0e240f68cef09b613a4b6d8737084e52dc08b862b2952012402380451ce207440b687390ece06cc40c87b10f5656dca40859d1cb24a3c3de92d11dda38ac2168319075e3172b70cd772dbf0fb47804e098a6a3824af956db81e203bcb6d4e439b6a08cc72156dd8bf217dcb6dce590f7a3bb227dc7030de617aa27bc0f108a213d62fb842e82c30584085421189f613dc27a8211049113ee0ff8f090eda13ec3c282489e133c240ff56d98e5217aab6bd4e301863d82b6ac1d7281d4a3699b928d2cf55b4e1b985cd0e0d5b460f280a103415b3e0eb9358ad8b59a496c416582ca5b12b4fc0332d3d21c643886c4a7771b149dd961686f74eec1bd440b88165b0c3f256cd812a342ab5dd6bb082152362358cc4a59b523401680ef25995b2e30386091ef95b260b386b306515b1e779844f1d2d32ae29c8642902b205465556c582c2008ab61c1c1081213129ded3bd06f15b06b2e8706ad7f0d4c1c156bd8816103437f96bb838e123ab5cc1c109895ade35384c4a73f059c9cf406fa82a01bca9d56b58d561abc29056b3817210423e8c5330fa15ac604483e2ad5f02e496c56ad8aa6197c29044418902116425491bf0a2a1102b55c05313595aa601d808101495a9e22d8d2aad4b005409355c5881257123e8c44d07361f44b51c4df09c217dc21447498e92499ab50c0db1d0d5a7e04080228f27138c2708792ad3b137c27080f108550ab630182ac830314dc0c0569b8d8214b42d8465d86e2197438343ad81160eb2b4cc415016e495c7b0c05d1ec1) (q (ReplayFast.packedGroup 6 0x4ce41a194848c6b580cb0290d50a4a434a317c62f0c6a148273bd4d923913936b388e4d05360a645174e4d94a20a5c6504df1948637c45cf4e05a86220ca6f8c297191937ae14d829d16f936b65ab829513f12c76134859b1d56000412444f5893e13d2583d63917b60a3c6464a05940a0a341458a28940b2f6c14b8a0495ab2c7426a43dd8a2a0f72434c869160e2b5268cc1b9050d2c1e146828b14592b56505829717c12ade2fc82ae9553171400e4a19825a1cb23c6c26500fe097a3c5c5371c091e1e05b82868e831d041d047378172170c20a87e48d5713c440e87e128e11a0e2b8871926a91976390932a8bcb15b4ae145838cce55422bbc4a92a3d0f761289046810b040c25484592a5a2b242428515010904ce2318ad480e72adc1f69125026643ec03983dd1b5a42fa1eec073046217642a4852507da2adc8b383eb22ca1db43b787850e5e1cc42f28577222219ac4198d0507e6458c02494f3077104ce039852507d60fb455b916522ce45ac89285d91f2608e485f91251b5a08cc09943b3839a038403641ef87c608441d94133a24a08648b185470ee21dbc3cc87310aee19ac0289683018e126c24e82a108b2099c1548220810b395c0e64073956e0fb41f5916522ce01cc87d916b22da19740428557011a08ec099801301160894355828482670fb455b916d00e643ec1f5916522ce08ec8b584271c9a07bc0998e7707ba1a0c224c5a3095e0f8a1eed6970b2610541f041ef87da2adc8b6865d00e643ec1f5916522ce08ec8b580850aae07d41c984271c9a02341128227042212a425881ef0be605840e6802301c200fa10cc3fd1ec104ce55b83ed00e643ec8b6823b02662adc1f6807321f601041f5916522d6459c8b6865d0aae07d48388393084e39341118211095212bc20c916907fe0f6c21085e90e0e08642c88aa9217e114458342198b061962108c3ad269a0f7a099cab707da01cc87d805d00a20fac8b2916b22ce45b432e80850aae0e4c213821903de0f7c1f185050b4604ca0f7c3ed156e0fac8b2916b22ce45b403990fb084e3934257841907fe10842f482eb0e0d02160fa8393011a07040e38055010a10044ce84a90216008c20c80d9007d01ce1f68ab722da1e348b18049042201cc88883eb22ca45ac1d684af22ce0ffc1f9854f084e393489290bf045a4bac3b6872f077211ec341849a80e70fb455b916707d6459410883ff07e61e348b180490a9e0e240f7865d20e2009c8b684271c9a45ac03984490bd244942f2878b0fba1cdc1dc80ed2ca611ec25483dc889301cc1f68ab722ce0fac8b2821107fe0fcc3c691630092153c1c481ef0cba41c4013916d084e39348b591250bca09a43c587870fba1cdc92a83b901da594c125847b095208ac22485930d2a18321eec60d089108461f68ab722ce1e348b183dd08360fac8b28833222201cc024838903de1974838802722da109c726916b011a4494a7f85e504221e2c2c987372ca612a450c96670d050f7655b83ed07d64594419911100e601241c481ef0cba41c4013916d22ce109c726916b0bce44942f282690f161e1c39b92552ca6092c254822b07ba599c34196968f1b2adc1f6916707d645941fe8e7c8cbb0fb455b916d0cba1e324cec08508020f7a3c6cab707da43ec8b384271c9a45ac1f591651be212bc73b868307da2adc8b583eb22ca43ec6f884af1bd626748b38e7d07e60ff420091630a9e012468c83b90fbe1e343bb8e810b2608ac97590be9d032adc1f690fb22d60fac8b29257224a1794888933906520d241a584d89cfb0fb455b916707d645944198417083244442e980c7224a09a42f287870f2e0a8411690be9cef179c1ff84169cd7143c283858a9be32adc1f683eb22ca0eb488883ed156e449485f8269257119761f68ab70cba45b24cec4b1030a134232ecab707da0fac8b2916b1c9a109c8b385571bd608ec24e865d156e52ea355d42d04c119762c785e90bce1aac2d185a70cba089c96e805505091aae2f385e90aae07d41c986590a42267438386ab099d37ae1f68ab708da45aa108c073045608f487d90bf009209a40148210956f37ac1f58ab70f3a11a483a427384e60ff492780090016384c1e14deb87d639ac6f8800b1bd6493c2348e7722fd37ae73584691cd637ac237918c9bd737c41f59177011644541c48e6b1d0214ec860918b10a6151c3b68deb0bee39f26f8cdf10a0a39ac2348e81a9463e726f8ce6b08d237c47358e7d88b6461a6f8ce6b0896108c0788e7d08de37c273ec4691cd539de8bb827322e12c1e078838d004e07b44298b071bee1db26f8c3eb22ee43048c6918707c617dc429849f1be139c629d8d589cd70fac55b4ad58c122b262548446956f0e7ca0f83a10a0a3e747cb800b013246fc7cd4aa98a7214ec8b74aa782fe1d6ca01825e82ff053c19a817e953b170c1de8410933b1c7c2f396c09197002c01993808d470e64279881d10361f843f3958d079d193e32789fb053a2e1a327c299053628c22f2c26924990d663278add1cfa1a8c3278add0bca233c46580b7153a4ff41ac8ab7053229f431e932c86b30d6405b828504862a9c2f293fd0dae2adc34d86a90d4e2aa456a815504ca02340508a6925fe267470e4aa78c9e2b742f28359154d1a8e3278add0bca0d643518aa78e462adc56c829d139e) (ReplayFast.packedGroup 6 0x495c995823b05de4bda393c16b003e00440528726910f0e441ca812f026220b64a182a9132d1c9e3c1838f0726107481742f7913e00642888391072a402444381d70e4e2284394932b0aca20b4454835727c606e492b823b044e0aa417b88991b1a2292416d40b111e228c121934f069e06e49f14727a012221c0eb8783112e16dc38c84f32516466c45287270f06225c2718391072a502c4478367113620b4322834f05ee0e0c44681b70caa123c44c519b8e32402444381d70f06225c279928b0b6e138c1c883952816223c1b3889b105a1934325888d0552226244dc393072a1a6c34f86a11152226c39183572b321312804c783112e138c177888d06d20bf445287150c9a508c45085b721f6206441490092816223a87dc71509d540261c983950d361a845e7889a9f873f0c4d5871913653f0e3898715134d2c6648389ab134e231c4cb856f2d2921ce90a91c70dc70f9c8f845d791b60aa447145d187260e542eb43f986ae09921fac3f50b8a2c621fac97311261e0c4b1851b0a120e3c1c88393072a0784804887312da4e7c4a683f90dc62614387869f09e6206c3ae884f0ba20fd47e1897d2022237c26489670c86188436183e72371404604a817e9f870fe43c189630ba20fd458c801900220e448088589083201a47e1501196321c943c184190be11746449878312c60784371898501561744808896907562582808c89303c21b8c4c2870f09e620743a98391072a0aa449b957511711e261c883950c9a192c49b82a912d11b8e3c18b19083250321fcc89303c21e0c4b180ab20221b8c3c483f8a023224c3c18963015607849258783071e0e4c046901090e71e0c1c7839310e6404620c902e90e7224c0f087831632007c00880a510e6106493c50098f06258c20c900890e71e0c4b187090dda13cc969881910e62532804c893003e00441c98c1312da057446f80a52a99376e09184789af3093412e4b1992f2224c3c1896301560e3c1c98973083a078438c8a3f205d255e19a948e8f07173c3c147ad929a1a749cf896c8f070e441c980c308251e060df81b7033d1b7e28d802105a60bcc15e457d892a0e441ca849d0cb6123c8cd86df0af91df61c883930b86104a36fc01900220284033415d82ba50ca2bec399071e3eea2aec38f0726041a2adc0c30dbd0f36281850f0afa136a0abc1570232067a1d9c1e706a2067a188c5af26d90a8e0ee95b70f5a54ea11ac865286107ee9d5901082fb322c14b8a40829b07ec80483b324aa5b5c9a7824310ca43ec16a8f61271a08142ad826700a60ea403680c72d32449496c85ef281a21840359583261e1c240128265065e148ca3a85650ba6157411a81ed24da1db43b880eb0f320a8c3e583790f861efc3e087e10f5e213c0a68311079a32d20a6c3790f8e1d843e187530f962a9458c895702fa05340a343118d3e0c4418a86c501e6376a2aec7830efa1e0494587af0f8a13cc1bc8b23193e4efc62641fba0120ecc87d81fb0bde5a6403641fba0120ecc92a855d21f6156c2e9837304ce35e4029806d00d6560c0639699006a00dc15087950f2e1fd43b780251ec21bb4892930f0a7207ec930844b1835498623d84810f7a414c86b8e0b219d1ef63de900aa4ab40241d9931900d948469df87a3a8aa540a2aec30928621e8a2adc06d0e4a5a6493c43b3876640249ea943126920bcc2c943b3a0120dcc6bc8053072201b4035958328ca590cb1e80b705ba00dc8e88f0d1ec215842ad88650aba04fc179938d04ca486c61b82cd0e5614fc38396b502d20ecc0f787e4a40b0a745c04f0da8623c34143518b8e0e12d48b85187859a099239ec3350e79415e25981689dd3415c1198ee8a01340240365177851e280a8b8c60d088d41c65bc8291169928668388bb0829b043c0a68a18a2db0ac41765165890211e22aec55d0cce17f2892c4150bd94026029958310ee014cac1900929c6126c18186672b9e09920b6c64d02d942fe852844f242140de199948ea04b0fb41f48ec6a03b075c99d5009a01242fc06e869704c2014c035803528da45c403c83e9084d4026029912522ca45b48b290bf01ba40243358d6700a601aca368035204a3fe43488697206e45c422994a90bf2407415f825ca2db45b4029946d22ee1a5c8b85177884e0fb47635171a8ca45c485f80dd00a659246bc8707063a09928b8c55d0cb617f218ec5a5063a09628b6c0fd217d45ae1f69204a2cb42fc02983fd078614348b1d46507c14496012806aa223014ca3643cb8fc20e641e550bfa17e1c9487d85eea17f014c88880b9224a42fcb2b850500d6560cace88caa24b07a4ad95115896a11e285fd4e32ab64444b5795e305e6014cac18c372c5a58ac85f812f2a454446a7193d505fa578cb1b962d2baa04bc179962aa1f7170cb1d50bfacaa42fc86cd357170543060ee9058a17f2d645dc8293170d41c64fa829516a5416605885bd20b140fe9ab89d29f3729b414a89b89f2f34641c14f07836e071c9ee83829d033a0414d829913813c065c28b7506662eea776ca53052e328a761c24d1d853b5e14c8a289d1b0d6c0d14c719d1a29ea5a1cb35191a33249ab8cd0963755745a18b1b066e31c25a1c33116853a46a1895d11d213abe4f0829116013a561ad82d29d2320cc1414e8d939a0a5c55a4e81937229cc14e8a7a9cfb)))) (q (q (ReplayFast.packedGroup 6 0x4eba251c55d05ef079c4c28893003e0044052836105ee259c26683f58c7e1b7217bc2f712fa1e241c981e7130a4ddc4b6872101a224744b9871503c213cc40c87eb256e258c2e185eb079f15940b742f783ce2614068891d071e0e54b308639032a20bc30988f9051a419a0f3c0d1123a0e4c1ca81e711be25cc38783cf05ee1b04251857d179e132437c89670c4216bc275897d12f2207c309835b249223e48c986df07ea224c05481e1051a033a36fc1e72436237a2bec3cf072215f436f896324de1d0a36fc96d01a21cfc48e457d92da25cc38780d1123a224c0f084f310321fac2be92b712c515f6393857d0dbd1c9e3a183ce8dbf128c0f388df0d6e1df40e081b9099e1a8e1ad94688afb25cc387889303c20344351891c85ef25cc38781e711be0bdc36f89670e4e15741fa889303c213cc40d884f0d8a0cbc2be89608e4f1b7c4b9870f05ee1adc068801f0a2e0e4c1ca872711260784279881b109e1b1419784cf273e53123a1c5af12f11c9e1fa86df12e61c3c17b86b701a2007c28b8393072a133c9cf872704b2206c131884f065e1b1236fc3cf03ce237c068891d0726128c264896d0b5e25e436f88930e6e258c39fd5790e4d1b7e1e781e711be128c2d78979099225b44b9870f05ee034448e81e109e6206440d87eb109e4adc3628963065e1df40e081b928d225cc068891d0e1e0784351c0a9147d128e4b9870f01a224742ae808d07ea165444943cf92e60f3c4bc870f03ce237c17b80d1123a0e44251815d12da1c9c40c881b0fd6213c95b86c712c60cbc937877d1126029c91e81e1147d128e35b84a3093e133c35186df0e4f55fc4b946df92e60f3c4bc870f03ce237c17b80d1123a206440d87eb109e4adc3638963065e1df40e081b928d11a8e0f388df011a1a8c05088928d4725cc38780d1123a16560549508894725cc38781e711be0bdc1c9839512da4e7c2648967094613cc99d881b065e213c36186190c4225f413281950dbd128e4b981dd11710f3e0f388df243625cc1e783f583ce028446f43cf81a224742dc85d3112648dc0f0936c85ef0e4c1ca869f0f59079e1c882f7079e079c9378978879f25cc0eb870f01a224741c9839512c613cc40c881b0fd61d7442792b727d225b49cf894d02fe0fac4ab42f792e6075c387816b0d6e007c1c7801107260e5444980a5020e13cc26a881b273e1d74808894c83cf25cc0eb870f02d61adc068891d071e0e441c983950b7216bc27893c91036213c4b08957129a4e7c26a91ed0792475a068c0d103ce0bdc16e88df130a0f3c4bc83f50946253434f85af203a25ca251c3f505ee03440f382dd130a0f3c4bc878312c6237c1c98395273e4dbc4b643f581a2079c17b82dd130a237c19a8bf112990f3e0f380d105ee0b7446f897326c2090c4c288a326a2253217bc0d105ba0bda1a8c4950d72123a17bc0d105aa25340f388df12e6075c3c18963071e0e4c4b084ed1032202c958896d0ba2131c4b3835112f2105c17b808d205d0d460f388df03ae034416a894d0f06258c276881910164ac44b6835d2bde1a9c27283730e424cac8ab87070aca186433e8645261625f217bc3990ba61c6420b86a3226d0b56af7938e83cf034416e80b7256a25341c982d526ee25b43c1896301421574958880f0fc213344b3937f12c2105c1cc872103cd0b5606882dd130a0b549bf8783082d0b5606882dd016e4ad44a6878312c60e4c1ca897312c255fc40e88190fc2202c958896d02ba2f3c26486ed12ce0e640f3c3cf0aca4caa068c3f50e4e1cfc16a81e701a2508c47888e90e1e335c45540d185aa079c17b87830e860d4447088f111d61c3417d80d111a90d4617b835105fa04bc0ec836905aa1e0c00c851107220e4c1ca93251f860bec37786ed0de2089c5e78f07050e123c0538b1909ba13cc40c881f0fd61ce492484a3205226ca251c74711fa23fc481890f26ea128c2ca474783b2372a3a1c2f70f060bf445e88c9119e16dc46382fb115e0a6c45441e78e864b040f388aa8e870d4c39180190a220e0c17d81b92d25079e17b878306a61c8c1c182fb03cd1cfe39383f505ee22843a182ef0e7d1d0e177895c81a302ac0ec829b01a24ea43a382fd1355079e0ec81e711c2235447488eb01561c643a184f292bb07643c188db127625240f382fd06a2251c38582fb11e61d1c9f189448e8f02ac2db829b0ade1d1a450c8a1116522a62b78d2e91430bbc1fa489b85d6089a447d2c111dd1cfe96088da8e4f0fd417b87270e7e223c1778948911f223c1a7889b05de250a44dc1d3288e228c40d82430eba098c44bc08d02fd223ea0582ef12651d0e14d87428e7f1cfca0582f703a61e0c00c851107260e5416a8369025e0d3c4478897129e256427180ab288e206439c814b02a2254c26286ed0df20bec1c182271a31225e0e98783112e4f344c84897829e04bc1b481d309c602ac39c81b30eb61ed40bf93bf011a090c12e488f83a626544ae89af09c602ac0a78e43104a533c17e89b48e7f0bdc3c1873f015622f239fc2f70e7e1ede17788b28e7f1e0c3db940b0e7e053c45a47b789c622f239fc73f104a2344a2388c68e7f0da416a940b03a6146c00c85090a2e14441c883950f6e1cfc094813505f6089c46888b5117e4efc24782430dfe0a0a393c3f50e460d5c1c181b90e4e) (ReplayFast.packedGroup 6 0x233c26e839107260e5424d82a909d622cc40c881f0c9a492441485b30826029c0e081b9038e02e424788830dde078417b80cf1672559a17bc08d0d4506c6163870f07220e540ee81b109e620743a994f313320aa4aba894683630774163870f265e0b1c0648391072a575c0ee870f09ba112c1c2838f07220e541d9847909e6207440c8859101655d40a388db110204a40d581b1026204ac264893d127e123c34e9371267a191441483d505ee19d433c8543085a187ca3d43b3821a048c0a1812f11b50bde2fd861b0ce90b1e46881dd136a1c54279881d0ea60e441ca849b055255d44a440c98c32032446889b503ba1c54279881d10b21c541c883950cea386c32682f6819318641d9846b019203440f182c726ae175c32842c787260e54477833711c61a6c34e84bd1345032616383b308d61c3c30c8393072a1d1c25e80c903ce57c498d881d1036209442c884f0f921aec47789a3066e1cea35dd5010d7503261ca8393097a1c3c30c84dd01921ca436188cf118622ac45888c90d3a4c1c1b585b9103220a432687b68d871ca41ca8393097a1c3c0ee84f31036213c36489a313661a742d786c28d930774279881d10b21ca433b86750c9a0bbc4a2856d127116ee1c8839512260aa449140c98c3216ec38780c903ba13cc40e88590d9218642dd832f25760bec978810d003e0044052930281930cbc38788ab11624c1c0eb817705f64aec40f88af1106492406447478e1e186434d86ed11c60cbc3a388ab11624c1c0eb833702ee207c0f3924905f64aec45780c911051d1e30c869b11c60cbc376870f03ba13cc40e881f10b24924364833702ee079c3a3892d05f64aec48788a501930a3405480c88e8f1c3c30c81dd09e6207442c86750c32192c32686770aca0bec95d931d25e258841c8839511fe0aa447946c991de1aee33a85d787220e54325864d0bad16ee1c78393072a238c34d869f0d3a12f44a989a311ca230c19f8e630d910ece163861908d60574086870f06b6068c982808d0b76230c441869d03c2503c279881b103e213c92486c30d76067c1d981b903ce4a8c19988b1256a22d22ddc70f03ba13cc41287c9103e492440d884f103a2164086835b03460234982815d0e8e067c1d985bb0372079c4d188a50e764a8c199892d256a256a3a3c70f03ba13cc40d884f02ba056c3a3880e8b7707741ad81a3011a4c143c0870f07220e540cf83b30372079cb0b85bb0cea0ccc322848f12a2226495a92a312451d1e0ee810d260a0e3c1c98e630d7716bc0ad81b502ba1aec4d0895327c61d1a35dc14b0e1e13cc40c880b26e21aec0ad81c1036a0e3c71583e7238e10843be93e30e8e253a163c46b058e048c1c783930f3f422c84b83e721550b1e30c844b072a11cc470832f058e429c83a80f711c61a743cf860091c75b54a0781dd11552386840870f0c320e3c1c988e12116425c47188ab11ca077434e84f31036213c1f386c291c70e4c84b838f21161c3c30c81d709e6207440d8859109e0f9c36186e50d3a19d44d148e18e1e0e441c98395273e50cc25e81bf0dee123c4758335115623bc47088e291d71c3c4ad88b512a22386325813103ba34da46fc7232d7d23563869386917323a470e895891530e441c988a1882e1084449c0b90825203e361869f0d3a254a400c36506d6034449347ef8e360a4c2f147ad8b6e16e43c4c9910f06249a3a3c33303cd1d0e04a8e5a8e7f0f4c954473b8d3a1c443624727838a1c1a36fc5372a19163627084df086115f60f685310b32163493644a383c2555222bd42303cd11563879358884b0a5c14680d1123d0eae37b86d6869b0aa44cc42f792920aa44cd4277916240a448941e792e60bdc46f81d704ee079c4c280d1123a0e441c984ed10321fac1d5896d256e0d344b143ab83ce2614068801f0a2e0e4c1ca939f04b20d7412f42f7872209dc17b89630726079c4c2834d817257bc20942f78726079c4c2937712da09dc0f282f701a224741f98425129a1aa41a6815b07f6105c26683ab256e02848ab89670fde200422b442581a224741c981e7130a4ddc3f6896c87f70d340ad96d0875725840f383ab13090bde4b0827703ce26141c783910726581c4b182f711be4ddc4b683d3182646ec1d5c4cd0732259a17bc97312c20e4413b83932c0e258c068891d016216f426e81e7130a0dac28d802100320e3c288839503ae13b440c87eb07f64adc1d5896d12d24e7c2e884c708aa0aa415e8967029608a449b83990e72440416b916684ef09dc04682f712f2224c068891d1cb625ca13bc97305ee25e444980d1123a157472d889303ce26141ca827712da490c21242779126128c24f80d1123a0bdc4bc8893266e20643c782770486079c4c284d10e764fec4a644a383ce26142668425812a237a17bc1e7130a224c17b84a312e607842be89630efa07040dc81c712c213b440d875d08aa25b42128967099a237c04a815128ee389222ac393072a5ada212c1e7130a25cc0f084ed103a20041cc845708960e441ca896d09a21c9c0cd86df021a1bdc22a848f084a25a2393c4d103ce0d7c4c246df83ce455c4c2445788960e4c1ca86190d961b4c22b84c5021a33b22bec89312e6078417b80d1123a15f43d9896c8afb079c4c281e101a2007c28b8393072a4e7c9218259129a237c04a8263065e)) (q (ReplayFast.packedGroup 6 0x196c24788c70252076c0a34279872224e444a926f2632261c48f80b10b7a081c13c878f0f7e21144c440d180321444113801101a21b1449c891f040e01ac7b346c5803e00641c78011072201ac2dd46518a1214442c7898d00320e3c00883910ca116ee34c8f82884b1a8c3628425003e1b0c06385bb13111b160088019018e01a4351801f071e0e4434c8f83003e0a5c361c2fd03cd1aee00f838f07221a6475246a38d3a23cc457812f120e48040ee8753103a13b234ec2f3003d12862fb8031094119460358f828c9722bc14588b08c3f1c942c4932a8b7722540ef871d09e616ec40f898724921e0c409891e8bf7166c3b245d78e4a4caa2e8c32f04bd16ee055944a8a3f023490d44a1889a52a222bc5b906210fee354834b22ad0f5632686748767456c6f19146869b1bdc36c42f7abde17ba16ad04f2446470c1f5902c82bb398c8d8401f803e1272065cfbb1f8a0f247f4401f82ba26ac0ae82d5114a032c4c982f701a224b446781d9003e0f543d989a28197032c7e182f703ce007c3be81b91021032e0ae88cf05aa22940ec84f305ee079c0ae82d5114a007c40f92490196025444740cb82ba0b5445282f701a224b405488cf03b2032a17bc15d05aa2294467801f07aa268c1b2834d076626ac38e8457132602ac53883fb125a1e8417b88ee88af05744d5871d119e0b5445281d90f0624b427983fb82ba0b5445289ab003e0d341d986a9065e4b0c4d9863f22ad0d360ae87cb13550b560ae89ab069a24b406888cf03ba007c9af82d507670dd40ae801f07664bea1e7d5ef0f0d0d360ae801f07aa268c1c8945f03ce1c7449588190fd60d3414989b324de4adc4c9434d803e517c6ff81e685ef05441a64277811a30da0bdc7212bde17aa0aec01f29e605ec1c8839509360aa417b83fb02ba533c40f924920520f3c44684190f06115c13b88131022079a1e7c3d5205224fca67881910161fac1c9873712764adc95885bb26a224ca0aec01f07aa05ec17b84a11106057445d855d115e0f3c28f455d8ae605ba28fc01f07aa05ec17b83fb0942006400880671176220c20c8783071e0e447c182fb2acd1286461871507261cdc45e84eb10321fac40592b7256222c49a888b487f7007c17b839109360e4c1ca96bd0e420aa40bd871529e60f541fd85650942533c40e881910b21faca0a893f12764adc93c85ba89431c54459940709d50fee2f682f787220e5424d82a902f6007c1c98f3107f65af438a84eb0e2a13741ea8393072a207440c87530a3e0bdc46188b302ba232445e83690ada16dc90691f3094220a217bc3d52aea24fc4a282f71275147e45d90291271146e1a986d888af147c2848391072606dc0dc86e108250fee00f95ef11510bdea6788190fd60f4c9ba81af28c505eea79801f07220e5417b89970552250c463817b07f63f0c4d383b311d2115c3ab885d0cf215b44c44457918e07441c8839505524ffc4a143fb87f607440ed88e92ce6079a1fdc3930e6e264409783d5133e137c40084570f4e52041029319124e02c439c815102aa23a44ac84cd07f5115e3df845712b2146c1d988e88a3758d40f383312c2d115e354863f2c6105ee4638391072a0aa44a1812f07aa267c44f81d902f61d44991417b913e05ec26f88010f4e1ce422b90f302aa0a9cac589588a2f0e441c9889288af23a4400889f02a205ec39c43d5898e17421d9c4cd071e0e5431f8dda858f0794050962e82bb146c28485170a220e441ca864b0c9a22fc15488b281930774adb40218ae24a6200fc0c9003e23a4010899f09920572010c01f019223a409189af1356231c16389a707660d6c47484570c32231c00c801107aa028401093a700d6477a010c1e50a360084050945d05a60bc415e43d591d20f5430c89af0e16221c44f817b2652241c16982f1054e250ca21953a87ab076c0ec81e72b72227a1d9c69d05ee1c2c33a8857109e1b1419783b3039e076c9f181e687670bdc4439516858f032416342f787220e54325864d10590b1e4d589890f5a26bc1c883950b5e210424d82a91285007e064801f135d05ee05580a90f11007e064801f03ce0cdc38881d502d60de43e387bf0f821d843d7884f02f6256445c81b1a68a4efa0bdc38f07260e549cf834309aa267c7319444803f26ac38588c703a205ac1ca839302f613549cf8959003e0dd4068851704b20d3c131816b003e004404680a5270e4b6c2d789a682f70dd40688927003e00441a7855d014a4b6c4d385af05f6456c147890681930e3c1c9839501920b1c0d8816b02f60ecc9cf84d508f2043417b43b382f60b1c0d883b326ae079a1d9c34f0e1e075c279881b0eba20743d483b312b60dd4068891705de0bec49988f5040e52021d9c335232605fa1c2c33526290d360eb84f3104a13741c883952482390c098834d128d0bde38793f682f70b1c0d880c9119e1c3c0eb84f310361d740b5838f07260e5417b88832022025445a939f118613540a8817b08f10bde0eb839105ee22f43c1926f116222ec46485b911d90bde38781d709e6206c427875d1032202c3f587af07260e5439f88c3273e22d419a817f277e255c6bb824307d623249f49361116106c6163870f01920e3c1ca81b11156048c23c84c911861a7417b88bd09d620643f5880b256e4ac44588bf111690bde3c188b106d6) (q (ReplayFast.packedGroup 6 0x124e70b8719155a335c60b41bd80a208f49bd4117822e36a402241178926011437d84e509d23a1408b86bf082e06f41ad89248d7f379402241c58a9e1daa08bcdbb022e011467a81c51a2e11a46a48d2307d634fa0e2c11719ea0fb469f4117808a139435f8d031a2e14dc01886f319fa21446cf846b08b2351c69680f1124e1dd43b9874d107a071408b4927808a1afc68b8b171a0521460228453089e351c6ce8d2c8de737e402241c59aae57ca0dec045037a11a422c88511d3d06f602286fb0de606f40e284e51a1121467338d951ac63a644288e8a924b58c426a492385f2126a490c4690e81247e0cc84d4923b139c34c849a922b14d46c4477b922a2cc2067c81f2492033a32ac3a1073e0024938447f8caa50bc23e847f0c061dec1254919895e445248bc70f2769245658a8b1e8dd71bac52e833314bd244e44888c888fb195423e48ab8e4222aa345c35b0d1522ae45585ee921f0a4414b8b52920f03c4227842c9207116c99f48ff857a0afc3a748fd8d323dba067c1e1019d17862d785e091f716e403448f980b63bba47ac719260d23ce04a92a091e3059c35983432b25146e391863f0a3523be1f185a30db523ae060802291d30d741fa48e58146027442b48e3aa3a43aa470c151267a53f4a81442f81e210ba46dc5130aae155402f80228b7708fca1085e70bd206d42dd857f0b0a08ec01c818301f601f40e081bf0596538412f802300be0efc19184870e4d0c8e45f832302d1236635386d691af30cc6a18cc091a31c342d79444919f07b46c241a386c2068a2acc5592ce900460088e7c8c5f004431743cd80220f32464c0112869231e0088b4487bb00441ee48c380225a7a45fc0112d6922f600896ac89b7004426d41658022059245dc011227122e60089400916b0044b3448b38022596a458c0112cb919660088658915f0044b3f45b5802216d20a4c011029122ae00895849153004463a415980220562452c0111e69227e008935a913b00449b2489980224cb244ac011250122460089032911f0044a12488d80224e6a444c0112619221e0089046910700449554881802247d2434c0112489215e0089246908b00448d140238022008a290c0110a410b7e3e187bf0f521ebc16f482d90660844b1f9688902707d47b7822b2c7920462fc94a8901f15bc72c45f18df217c2393c1c30e4d200628585130b211fbe0eb949488ab075c22a47b78e2240da3d9c5b90fdd1576326855c8f5b0cdc685468383ba1a0a36ac6a70da91e860f1928c830300c40c047918a7259423c4c07f2bf51e0e74d8cfe8efb030454e47638e5249e223ac46f08e90ebe0f183ae8eaf077cb3d47478e3a592a39bc01104ce003c98f473383e61cca381d5cb2d650d161a2927c8dc31c5498846c589c250da057c609015d1b0e0e895b68d471c5ca0a45e381721f922e8d4cf0b1f050c40e432d9296053c46e430b8b06126a007c6a303ea07dc9e8800e860315bc2f1400f801e1a8c14486c30839003e185858f0d46003c33d888905f60cb4448400f8ba2163c35181f503ee524c14086f10372003ca3388f6801f1a8c2e894930dfe51240fb81f50df21c0c3789283018e0dcc28586c5126a0c0400792e504811b1618585d105f60bfc45b902912f51746185832d83ee17443e5430b8d460a244c7858f120a1b0c4d285b709c607e40fa81f70cf6524c140889d0dfe1be405381c128920cb44a0895506160bec4b7430b86d207e40fa81f7053a1c6c0ef9127221e43e4185830d05ae0b6495e46c383ea07dc941458f8d4607d40fb92830a16144c11581f50b1e58da144c0c30b9e0a22351d4e1124a1a8c1ae892e8d471b1446b86c312320d0c48a95db011a38743b186a28d931b1497995da8d8b0d6ca7046c3869e538235dd53b14b64a3a16fcda505bd1a8e0eb88252539005e00880b906e204fc33389b11d0e586403e80e6801f003c00b80668d3b1c54a0a468b80225b120a1c64d025e1d4c3d48859028654ec33fc675021a298a328c557047a4bb2325c481061116ee05c94be8a2f56046bd943e8a2319fc34587068a1302049c944c5abf23e843018fe6884b075c0ea81d314550e4e4348d1e8723131425f86a709b10e3e5ce8aed16fa4d5c5d14279827e199ca7841e7a02a44d41f6914881a337c46f58ed713e101a638d8d0e803f3a0463840199f460f247d74011803e0044068806903ce0a6400c41e780d2034400888c703b6221c9a9906a80330bfc4834011803e1b0c13c80690ba600640088dff03ce0a743c18895083e019c35d427980d209e470b80d084f3007c3618dff0f960e3c1c8878304f10e46197806905260e441c989212c0e145c05c95ef12621dfc19b95eb11b10e3e1f98279884a01a42e98509071e14441c882790b1e54d447d4425803e006400882ff00d50e56299839a80d301a413cc2ff003d079e4948dfe80d30064008806b0d3a1a8c212806903ce006428882270a12163c7b741e783ce22340688883025e549c44f41e780321444113931904f2079c1458913124e1c7466b864a84f30bf400f40d18d86007a034c651084a1a8c00c869d0a22089c00f838f00220e440688279072a01a42dd439580321444113839124de4c641ca8dff12850e56362820707291b166ff8926872b37fc493801f07220e544c8934b0f221d4c3d48673132e) (ReplayFast.packedGroup 6 0x2a7a60eced728ca037439285eb26560d162df8c6284c717acb31932b04c616fc1a28258952b322454a870f2ad2335c60e4eefa54a3eea76bc6990bd93a7e45983c690bf1c8442f4e9b81c203640e64a2994520f1a42fc85f22ad0d1e39083470d52455c36d82c30c7e03d40b384d08fdf0cd43f74e998c12042a272c4e505793a2e3608fde9d0b3db41168f5e9d0336940834e7d88be0aa2733c12f2a51398e0ea837c9cb722c434691569c671be436d4e298232047c0114e258e2e0dda2d4c6f70b51386e24d86672aed385601a9643024d37e6a60926c9be312bc2674deb840a088c274c0ad09d137962c194e30551249e28692968afb0e2c2be45a3878e249c30689190b45378e330916c9bb7059425f4dcb86e221a401181cd020a0bb26e2c9b10399324e0b296b0991332046448c271926069c5f24a95952a2ab2413c827040136ee65387cb18ed256e2ba895a974b2d8c5a98ba5034e2e526dccb8117662dc457787172b1136d60178ff496632cc46474db38cc6158a6d4c5b50046040c4524137856604da317d4e10c5e1b5a6d2c2790935368e43483028d6b373c35a4d9fa3ce472c1e492188cd3215c434866898e344041f391048d6b51944348c708b47168c35a4d9d87c240ba6cacb791bfe2e326c4c53d249d361600982209af70c844d54d6391b213626afca5715d251e45774d49aa96041a6a3c13f0cce45b2334c5530cd129ae3758a6a9a87364497c4d3f856e2112660ccdb198231ac3f68bfe85ef1c8417b4d378a52149489e4d2f8a6245823d6cac5155a29843d68abc9a33036c68c49df83b2277a696c1c70be60a1a622d30f1889349e5b8869f1769348e38986789a3f1c543858ce09a33035424988449a2f14cc29b95bb21e9343e04084129a174ccc03c4d09857e2906165810a89cb0dbc1e384e5148116a62d488bc956304740114aaf8dee342254aca9515622a140d38aae9a1316a43304d03a99211e267fc7210bd526c600989b099fb2f9455c90c1191133d60dd81cb01c517c637685f099df01141e24ceda7a6334e65687fb02d1332e282924e8da311a426b46cd8d9a1b42656c0df01ae07324b3c01312cd31d678e8f1a98e30afc1764c3389b2135422c939e98372de43e58b8c9827099c0078373078e0a1c330855f044d2f3e5c38a7f28f22ed25a8c4e9044d2a66497845323b12906356852092cf00244b34a299532198c29049dd93ba28a4520935714892d1635c84790906126a59ccc1718fe52045564a11945628445178c1113812cde0ee89c096632cdc665935719a52c6645f95a6962b040c97146d18da20f1a54ed08f2135296e7fb900107ce3fe22acc559078519967a28f3907923cea330c6650cc21482340c71f04ce003c340888f0c5d28fe2d183c6936b4f4c08549b38e261c5465849b1803605024d7c10308f1122e245849a93571a1c34b83c6934f31f46168cb729322b024d2c8b30db5268ea70888112e526861e09373091249ec0e6499f8dea1c142f5499ba2ca126a4ccd195234e0f248ce499790ae3c3a4cad11b2241264e7f78fbf07923f1a4c8cf751eee0f247bd498fa7a6388200cc0191f4926368ef93a6931320cc8174987a9c207040dc88af0335226e2af889a930b538439081490bd525f626a84d9117e55ba4bcc39109a125ce31c896d8e3e1b5a4b4c227117221a40e64967802a22ea4b1c1c10372067a4b0c18f030e0732307c63b0c1e0b4a4aec0ed1b7d256e0a081cc92b308cc7d7495584724df24a9c03727b5254629a9564929f0bc44b240e783d2039a4a6c4e904512526a899150928f48542ec914c928b07040e3810a91af235c641494390ae123a25ec8bf097924fe37786ff0bdd24f6504828b14550c6e130831b04c91a3e34785910606154cb1348518922123c37786f70dfe1c042f7885090b714d496447a5a8724ce2357c299051e2f92355c29116a11a865018a25051627ba25cc4b90e4d130e45f84c28bff1644b4b870706de0962252c5ed2666531c0724313a876511a09bc1370215095e70a94ce82230774355410fad6659aa03ac3db0d5e5ae420940078d42075c27788191016216c1c58151094a206c3ae87af103a1ea41b387151c6638a418a83130bfe01d4088810f0e6652bc92087ff000e1e94a4082ac82c7095c0b193c292773e441198ff09273016402a81cc926f149c2298db8926b114c016853503fe5964704876d0e161fd428b89338bee241a498c183039924bea6e90ac925b1c54a0a92592ae924ae04381cc92530f841ef85a30981190e06f86f28c0f09fcae946058c8624a430286070bce17a41e34929a3ba190a47cc53103f9011602288f88ab301142ac4511808a1442493c045231524960229170923b01146774085808a021244ac0451abd223e02296d290e30114b454851808a4b923fdc0452b8d1836022860c8f9f011491a4707808a465a37dc0451835183e022860e8de7011444a4103808a040a35fc045111d19f602293e68aeb011496744e9808a4ba2273c0450cf91396022927e892701143fd43c7808a1c1a0e6c04503990e6e0a7869f10e1045e02288f90785011648e8117008a36d46d98d26808b37143358117008a139c24a8699089611b46da8da3078e14a4017839b0f9e1cc42bd857505fa0bcc2498abf18f6546438d829906fa1f1c65681312a21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2842c2857f04764c6412f94e126661a6424d849d016a095445e85210d5a18cc21a95b0816b127463694b9267214542d2815d08da3b6c56a8c7281630cbc11183cd04764c642bf85850fda04a499986990aca027c04d80a1011a001ca3a849b093a0d1442b82cb06860afc1668079094a02d456895ff114a11e424383bd09aa235c45f84e3078e1c240b08ab3193a2f7c64f8c21164631342de80b129f5058611183cd0476001c34c83450252026c04f849b10ae1fb4999808d00f21294aff849d014251d40b088b2894b026c04f849b10ae1274050888d136a06d40e0885082c304a41119333011a0f3403c809b013e215c11d93190afe161434c85650142001c1d484870902229423c84d5117e05841e3888d0e1217a43be837911ae1f1c3b087f31c3a17c21e6cebb04470f34a708223025217b4b229461133e449404f809b04be09047b082ff190e126c24e8857091e32b422e845f290d0f36094822305fe59141a18c868447129496d94e10252591489280a1000e22b439283cd2656088c4a544a5800e04a4b2284a504b64d8489280a1115a1c944b548c582be2232459c8b314c9215615b83248fdb08fc261c6991159098e54f8c3327b104a6132927506b6576c09480e5082a51448ef832f04c6001c17f834304c2127412188330fda15942bf8585047625f498c84c3020e3304462924f27d6002496f954b0c8a19e4a6f8855193e2c8ca3f8c4c8fdb1274b31946104822a7c7b08d488253098c11f85ed224a0984419806104724c6406c80e100c6267c4d094612cc6576c197800705fe0bec90d8343093630bc04381cd273204a466088c529da2f7c6418c4d0fda3252462cac715162a943f68ad2868b23144a0896f2aae26a2131c263115a1a64392800726560d1407284152bb625ae1e682230d320bf44a5cf6f120a12445d28b8c920b2ed453c8b9d170256845774345a8ca22b434c8725068912ce4be84b30e4d0d161a285ea84c722b434c872503ca0d6ca7088b528ca098a3d1c711277919de65a8b2d18f61e8c33b48dd91522e6a459cb0b2aae2cf242fcc3f2aae338a33bcb2d277e31522f8d3a117a116d636e88d909a112960fa8f6f1209001e2da8007094a16ee2c4835d29c222cc42f44a582f6001a21fd5d30026570210dc08d1a16267a003c43f0b6a25ac587809f0136001ca7082ff04be127424d8857094a17c45f8825502be0c7c44685bb05a618cc32085210afe086c12045bb88be16eca3089808be316d44b58b0f087e0bfc003825f29c2026c04f849b10ae12940e18415093a037c06b92db014257c4643856504764ccc2f485e70b764c644a585a50e4e121c27695ff103a20640b2885110b2202c30c867717ae2bdc3e544a5882a20cc0508cad0dfa267c54f93331dfa3afc1f38426887f16d44b58b0f0142001ca7085ed284210fc252857f04764c6412f88dd0be221ca4c0c8b7091d25ee68182d28be325f454f857f0be112ce25984d492d7001c132494b8b0a15fca7094b90a4236442dd860e91bb350c99c48b792ca0902458c3f7103a1ea459c43f78f961dec19b832d8662316a003d275116216d45248b0f013e026c050808d065e127424d82cb059a0d0c15f8c870afe161411d933300f20cb400385e901ae037c2f387cb022e0fdc42b8cad2bfe21460b2802309aa26ba1fbc94b2b46237208bd2df0902045c243801508f2415c39340078aca126c23d849d089657c4acd9421136a0fdcaff8851004651bc3e5894b116e25ec46e800712d50fde1d495a90902229423c85ef12fa1c243e583d109e6207440c88590fd62604b6795a3035a0fdc6244981964e5054584432d86860cbc9378415077a1204a6d94211a12008c3e5898111ba0cb422a4c878936027c04d80a10bda4494a30899f0482037c0fa8f6110ae123ca378cec961f08fcb224a498b6a2c3c11f80e5082a098441991df04764c642c2857f0b12159419787cb2bb60bec90d83432be225f426184ed103a206442c87eb10162f5c38a941514912c3e4588b0f28c2039420a94510b6a127412082611ec220cca788d48961f22c42da823900c2018c98c849b2bb617b48929461133e098406c80e1048626846178087039a04a493a832f0f96486c1a195f109da207440c87530f5e48045874c2f80c6211442b8103091d22c617f85b58b6a30bca7088b097af31445eb8c869877538472d4c2f86ba16d2458d45f06060d7431c817b1162455a60ecc1d1e3e0f9c7944c1d87da0fa47e94baf97da081c6174b9b810e096254cc91b05a524be8ec8a99239e24ba47ec103111916d62da88ada4ea0c0a2dad2750b6a58f40fa88fd29c20cbc456947911ed16d693a85b4953f553c26a45b58d321c9499585eb2bea2a7c45a85b51dad2b4642b848100bd16d6af884ed10361d7440c87af0d221c9499585eb133e10547b78c1d011a037c06b809b013e4e2c61d825f2ba630cc9b585b52976136c6d482b9002a0b4c452845f2b0d16d6af884ed10361f9c1cb83a108e20fbc24882d32bd216d402f812915a22ebc1e98b9a95a355a45684c3b865e0d0c3e58b8716d605fc5744c1d84ca0984197834304861f2c5c38b6b277e2ba2492c10312492b465398acba6ae295a45ad5eb06b622d254fc6991839069e0d381dd09da20743a98147025e04c461d41a795962b145688a91034e) (ReplayFast.packedGroup 6 0x2ad21dec023020304041de4941853257b23f9c9410fe5259e52d8a9d07d60fb48434925a37e145456444b98972249248cc33725f9236e2cf83e2919344ec8ad83ed2031079e46d81e68f7b1ef4866489b9f3629ea3acc3412671167e2cf8a3e888712a422146b583ca5172328d137217a454c8ac90688b431aa412c43238b4a1684288406b864600dca3294a31b9e141403580e7a862318a035c06b1192105a035c323006e01ac02794a30a0a58f403696431b9e5194a0f845b2222531c46480e718c6259ca1886ff2bde55dca7282f304ca0cbcb1b89f10eb2306a2d1cb6b05262d22269d431082d0c8e269814d28ca01b446486b5186e0c8c17e82f309a60534130921b04ca2fc45bb82cd0596168a2f8c0311491168e1b9814d2c86519446484170ab650c42e7821100a2194444d89810d2e26ac2d18449123217c24c0c6971356168c22489191dd226045a182990b5e3242191cc3706462324269814d28ca01b435acc6304c2169c2d08bcf205d0c8e8c3806d05ba0c0c464859309a60534b2194650a7e098490d826504a22ddc35a80090e56105c2e78322928315cc4a08ca08fe725045c144d380da1fcca328ba31826236c0f38261293e169c1d6942d05fa0bcc90d8c3704ca2f5c631832f059a3a4432889ab09a6112448c91431b75304e46488db03ce2e8c3f9946510ee30dc1818371082e126caaf872b07fe199c51f83e297af0b2c1608dd7167209725e8d55f06052f3e06c946a974b0c0c46392ba97471fcca3288db03ce2dee1fe8e1326e52ddea2c898896733a4449b48db91b64fbc80d4b0f84c2567499c48db87ce2c3a11ac23528b11f8e3f188db05325952587c3eb20252c2e18f8b07a4d20af2569c8a316d5235e12888d6958f2dfca9c8b7a954f31f465c8cb10fe2315a552c2cb04c925ce14d897294cb2c1cb0f48bba8ca590c45d922694a300ac6da4a49805200b47fb44d3889641b4833849509a612142568e9a940b105c2098937875a5b2499c47e3926e2c923c3c64d025e1f8a073c89d01cd0c8e05b867b06e61e1c60982e9043e0c8c74d46b5ac86519433d88bb0dfe1ad24d7c9af170d27c63e58b63176a399c53c49af85262d623accb7f170629cc5bd875916b926a6b058dff163d26865be8ba3066e2bb24cbc337188d26065a182991922322c59087ef189525ce14c8a2a92df25cc4b7497d852a2d1a4b9c973051e0a6c506497398060a34528496f9b5a2eda4b5cba717722ec4ab58a7a92b32244143494ba89e227a4a0c5710ada2e1249bd65505162c0246dd655051e2be246bc21f0a412326003806c853f14ac119829e918f0d3c181419b836e066a321c0d70c8522f6385959e916700bc49b48adab52265a1eac71707a92296a4988c8913319ec46343dd8a0a0f7244ac4531a81221e33d8898900319ec44341638e26347a03ac5c700e902ee05d81628cf719ec36447ed8952118428283e30036141c22344e9840a13a2356c71329211a861b98894829353840a4460b88ba534a062c0c5039916f609193928023169c6498010882b28145be89f105222d3a194c6a1051a0a5c5ec431b8c163a62111d5832c8605a42ba41bd88da3852003c8b3000d045e4ac8f52800f001c08b81bd082a1fb424d849d0b063d8415488c108be586a0dec007037a027c04d811729c221a411187ed0b7a50842f69327127e0ca4b4b831b05da14e4169825f2972181ca27889f023a1272252cbdd1b1a2f8a08bc1bd04b64d8405087ed0b7a001c08b85ed06861292261d3eb0e1e3292252c0df06e2126c09f858329c6130c4524117837a026c04f87ed0b7a001c40088690636140c29c86ad082a179c2f4835d06860b2c06f809f013621a499980a106e2129424d849d002a045c452d55f19a51ab600385bd0fda06f404f809b100221a4999969704b64d84111893f05da538c9378345a28a4a9a111c1bd01ba1fb42de8007127e5344ac141bd8446039420a82611066001ca2887ed037a51841768f612cc6576c8ef817b116a386c4564223800e1fb43568345093609841b8813f0b06255474d850d04450d1600385c50b7a4c646e780370d5a10541a296912d323a02356c1bd0bd90c6e6228590837b06f4072800704c21fb42de831b2c6617a4132849b06e2199c2c183c726f6004c18e431b8b7a06f40729319261e14ecb4c80072c66513c261849d2c52227a111c31b173506f63f68007044606f41854223a43616f4111800728ca590c9a8841527aa1ab4003837119323a6a111c7ed1b06001c49f85bd05da155c9be8345298e22942de8222914b16f4452926e8fdb1fb4459c2f3000d22b654f8106914b05343f9d017226e0fb48a847ed8d7a16f400382e326321fb415882bf04be5a5ca5c47ed800e0b8c35e809b03f2027c43480a1011a16f41b885ed2c8a32b40a5927502f60ac415f94751ede02c45e78d5f275a2a9c5b846adaabe05a2319c83304c117c6497838e8b7b0bc400345bb8e164eea261c49b27a60aa221bc35d12e50f362a98555093a126c42b848f086e236a1dec10503990d1612893608447458c8174161a9c22272094caeb17260cdc5bc40b5a8ca590c035849b0aea5394a378168816302d40584007800e05842dd812882c3130c094c17b000d02d6b09833706622dda058caf52c9e2ba2003d2750252088c1e680b1000e)) (q (ReplayFast.packedGroup 6 0x58eca18801c9f87122424d438187021caa7cdc88d1f2b030424d4f7b900225927bbce3b1a8d2a5654a82249eeb0f247ca49e3929e0902453c9e3114d20069a688008783474405f80c307813db61998b72900320047b0850329f13d9e1988c609e8b08b47ad4f3b81ae51aa79ac11f10ae0612798c88b29ee1742702ce05267124ee49d8f6495cf2bd46bb8ae69e531cdc1404f1f842a008a78ec2331ebd3c3e40094e2916f0bd445b425d90660972067c0cf09d525f64be8b648ceb1c5433a4f0785360a345fe4ee98e862d5a772caf3012a27e276bcc8119720a4c5f74ca984663d52316c62d1f012f9e6728ca5053a29524cbcbe725de32a242fc85f132e28dc14c8a249d334d341d6855a946731dc654829d146530560178f2c962330546138331162139f65da8b871776095c53f4dbb830a36ea733c205015a07dc13e8215049e0ef272dc09d0146008a4a7c94f29c5217e4f78b79053a2e3a428c0df10a232b2174c85f15b5031649c82e90189265e14d829718f920069a68f61100245741404213842609023e7c20501590be612082f90f9d1deea9e8f86865b1e2c85e43058ef60cb44cb8305066a1dea72bcf5b0faa3eda728d4e3044257d402a841291d7058c387871919c902f605e88ea9c77538c73e961a9c2b1bc42b1434d8dde0d326d9c3bb1b6533be72b8cee831b16e49c44185831a06140e64e1390d20bb26ebce590b410cb61968c808bbf177c835474f99162ccc19b8ccc8c231d3ca8f8327064a1844a8e4dcf8ade4a626ddc0092d4936d63f383f09093025406645df9092177a6d6c02b201536a637b86ff0e0228a26afc3e922d501ae03584d89a930a4457141298252306a5c5c3991f751f4e1ed86608cfb19f45c587d29a871e349c94d41a9921acca8f4d1f91021b5a0a4c721029217ba689d39716fd24ae041892a8fa719f43e943bf932631d41f68fba848b0efc1e0850d0489269600386c91349343e3928d0b800e340eabe85ea99df10040e64ced8776125266bc9fb13da0ccc4f540c1827a0302660c34317a932261fe8106990f01ec68745d183ba174259cc08b1671320e0ca939298e727b43e589f4901b27b44fa903f13f50306060880c98b727b44e9833713f5312626483ac988b11b426c4c198dee158a5becb7d1bfe2e72609c1d313952f5e0f081d7136d2f3ead693a096ef001c36488812c612d365a689b886530ca45bb46ab8d562dfa5d2c5c512952e8e12a8c18971709542904b77a0e227ba5a6ca73052229b257bc35b04bd2ac65c2829116ad2abe00483c4953b1adc2d84a6ba98207fa375c6eb14d62ae41988aaa834f2bdc0d34a95802a189a4f8cb9326de2e2a4b5c0070831255e2aa8cee91771044060937a91671c1c29047d3a7ae1482316c78b1e9d189e00981691271171e560856f1585169608082bc89f318b427c86268b43076c8354125824a2ac219ec53d067912e6835837d29ee337a0d3c1a718a20cd465244558c0615f2206c5af12ad0fde63f856f18f90dc61998b6c862716942d042238686551a0ded4552709069e57b8b2683370ad44734189875a103a087c1bf033501ae0c8818903990196036800700ca0dcc0de836d00d6560c05087e3244e014c06e80330e0a043c37e8371011a0c0c3358223276210dc24895e3152a4d5c0d34223815a109c280807900ee14dc0c08399059e1dcc41e8e5129423b920dec06b00da037471d8064816b57dc71f4065816a01ac03680db2b0615d40c18e1508e2088c34c806d00d60c4cac18033016a036c11182fd00a615d40c18e150cd60b3c160844b01ba373c0328edf2c6e3adc0de853503fa1dcc41e94a122fd0c4e035958300da02d406d8575030603740de914c844702d40359583009e01b416580db0aea060c70a805304460e0c3779520816b01ac03680db016a0c4cac1857505fa01ac03680dd298e052c0198dcf011a0284a4494b52c6e0bccb3083f7065e529405843f793e22ba45c08455170d0f4e20696b30b8e395a032c06d00d6001c06e80331b9e489c9e8806504b658dc5c7964d2c1d0c4e05a8699016a0bf4035958300a601b406e80b506260f4c76f86911d6e14d40198dcf2c6e19ac00383f7092a112c84992c90ee620f431686b712d616bc6cf43f780d6560c029806d01ba02d418983d31dbe1a4475b85350d0e1a5c0198dcf2c6e028406d8575009e03540038491091e12e484992c90ee21e641fb89410ca31f8c0898a6487ef1be4036806b0142037406380331b9e58f413393d107ba01942e682a104b6583c31780b087a71a5c17e806d00d6028406e80070066373cb1e88bb244e1be49e883dd00ca1734121825b2c6e18bc33b83f716f10c4e05a806d00d6560c02980dd0d3255143488650816b02d4035806d2b06013c029849b07a655da05ac06d044601ac05080070b26036cac18575009e014c06e8033093612741e994f1016a123c22e83131d6e424c3e988531dbd1f4e3ba87d3238e484c45991e2862701b4a2f831287a71bbc3338ba4862701b403580a12b06014c06e80331b9e01940b387032c6e2e245c68b9315d62d345c583d30625088e035806d0142126c035958300a601b406d80331b9e5194181955f0b060ac4111406580d600cc126806494b700b42be4a498dfe2aba51fcd13092d260601792ca928358b44a08a8d0516) (q (ReplayFast.packedGroup 6 0x1ca7080d701be105c0808f9a837b06f43e58ca518a2228c59341bd993a337c6358cdb037a319a1e9c6ff112507ce1ae814105fe08ec0f980070f560d0c1308e0503ea50c4631800b07a60e8c0f343d3800e007444985550b1614ec47e4263a086474c1f491fc83eb41d407241f383e60afc197835b04b6050411d9333000e0bfc3d58c5d0aca4f4404d93a52b36508404682fb05fe0bc424d89b5111a227402f80c115a20ea41e99145153e1a6ca3a822b000e07d429382631946326c6508c8517c21c2c82c426384c610e2293d1c5241e0f9c8f74439994a2c9c64e82e98b5e4072131d3eb04c633f464f42638b5e1b1c85190e9126a48720fac00705d21f2c3d188670b5e157a0f9c14105fe08ec1ad809f013620e400384172666317424d80d710a106263d8924e828307cc0fa8141057e1b7441c84c705e20904acd85271ec2253c0c48f7a828307d40f98141057e0bfc4f180e5013607e4345825f28423e1c00e96b31066098c7ec414181ca02341208215278202dc15f81f905f60bfc1788007111a0adc15d88870a7e0e5c0a08c6d034e2c6c37587470ba2533c588881b0b5e36d20a0c0e5296a469202dc05b02810f4e17f899b107107d6169832f05f60bfc17881f3045609041ad835d040a07d44a78fd909b2112c2348ea5098a1e2c1e941f585a6039412d809b048207d4acd835d06b650849d28267042a1e5c9b1934d00461724ae884392025157e5fe8bcf197d07ce17d81f2817702ec01144c59f0618b221fc1f5057e0404438825e87a7001c4d341f3887e027c06f8241000e105c0f9934d04b6399c16941f38482253c003843f082e026c04f82ff05e2037c06b81f5045620e424d844b10ae07cc15f88e104bd07ce2af8015008207d404f809b0936215c23d83f301420b4c12d83430c4e127ca378075091e1bfc6d483d30a4607cc0fe876d0fea13142148fe083e7436c87683890a8e0ee47a88f631e9a13143ee81f30bf5157e0fa809f0136126c42b888d0452157c4c7487191c2016444647978df2096c9b1443f887e0992293c2ff10721b746a994f0887f10fc12082bf10e20864120826104ce0bfca2891df03ea08ac0638839136a28f401f84691712149c7f587972d1a31de2ec82a08f2f1e5c3b781fd21be0fac8064aa78cee2a9c3e585d918f121c621f82ff000e30dc3958261016e0afca2891df048209fc17f81f51072126c4da8871147a221c1ce803e98531834684443f8482253c178826106864ce421f889320e92cae2ec8fe890a3215c0608850962b223455dc0071f2a105a524c485162904d66148abb026a2a5a4cbd08719910e462418390902b31dc40a899716551f4e3e98a48830b358c2684161832e05840c24f458de21be436b4e7b9e8a3daa60ed601219923f660e8e7a821759b4085421d8cf60b8c10e88fd0c2d32a66548f80971744ec8ea85d923ad168e2d18b728e4f3e0c5c58a6481130ffc04444bb8826022604484bb0e4d2dfe354896c9203240481b8b7f0f961fca843d611191541d60038416a0e31b3c36587269a2f345c959505783ea01740115055a5fa320225dc4bb07c5413e59692fd163d411e6d4848ea07f0f0474c4dcbab5e372a488c9112bc64eb43f150379b2a396497e83f69aa71bbc37b8d5327e5281600e8a04a06742e485a826921792e6e5cd8520a05b26241304f1fa93e098272ccb8d11ee32ca6afcd5f07d64702712d04524520fb48ea4d8d8d82264a60dcf1d1fd1149e29585270a4a43d25c4d04524520fac8ff4901845624046ff83f69223306c4888b7f97662e045d88e2513e315b472c4911ac4a1f2c5bf8b850fe636321fbc7f307ed240647b902d1e3d23de2b9856f196123860e681011615234e5c48b8f13e22baa1e9ce8701720f4c67784129027204c46988f712022384488502d8ae232ca59bc88d01c52ace1d78b3694570ebc55981d914551e2ea4e878b1ced40465d885af1769304e0e88c129f6b095412f40c58d9221a406282ec8b771b942dd4ab3875e2cdc5594c198dae306468f4f69a72a1b0a78dcf811eaa08b47b44ca999523ef273dcfbf1f6a0fac78d4b3783c22cda70ace7b14bd0ba63e582e895ab0a345f1443989b210e456a4dc589d208a25cdc6ef1c2909768a2825c810709645cd80831b8921b619994988d8f0fc436387e910d92c761188b1c918711144614b0b810e2c2a4acc67b12b1008638c80209b67015480845cb8b9636ca5d1c6b117451ad605086b487bb19ec1ee501b85e201924c5c6c9000e262a484c6c9000e242223fc13508fd0f3628983cc92d307d44b44ad180122b42669c0df19a51a3e29c868e8b531bfc2d446058a721812477c08111dd18be38f862ea033502c4b74bd783ba2f5a80ac44d2be50a5614a8a1a9e3f337c6ff8ca09b531bbc6d44a3d849e3c7a511c7130bb927962b68fda93af28f44eb8a23066227926fecdfd2295402e14e945a8873006c085843907c53946432855b1ca13fee44882b311493bb67768027005a402a776d05500523fea327c64f1dda2ee2809d1f121ca447c90b879b213d404613e8220913f085444f5009847e0192800c97508253fe6006950a9fef10e46844411817a10427fac2ff00393fc609795169fa7093c7944fc780221aa499c495f85fe0192007c00f13160a4c4af48c38d92363c4614fc5829a) (ReplayFast.packedGroup 6 0x11c4a0f481588b21272344c3c128b10ef60fc949f01160ef2314c2270a1e169228bd40910e910c62fb886a846f076c38d8571046e189a187c6390e3e16d2125c8e705a618f4443424984460c0a122c0511265045629c8ef880a317dc0788689107a57cc08a86290e16145a002c30f055d00068c2912900a243fc861822d232214c4000876d03024b248b7879d20ed000640a917b10a2430c8c8853100a243fc11687850ef21fd4125917304e634141fe916f222e00c42cd924d049240840008005255a3c2424f824509fa11ec21884812311205642890c32322014487f822d102a40841f3916f266600ec8c788710eda1dc43bc87991d5631dc02094bd1f4121c68c883e722de4634861853100a243fc11692c904d641da428d19110a201cc810485180a243fc134911710a245ec12d8b3890a346441f3885122dd219e01a95fc80a346447d08051230a01cc70c902090a352d48c6481587d6464211ec23d00c9204e25483ac8fbb08e403247cf8596350a3d8c5390d1a11ac20c8caa821f5384472810e8b0f538445a41a38b0e33a429e846f03451e2e44895d28b0f0d8413283612cca4ec22c0cf4519fd05260a483611aa21604b32849c8b03538438f85810b0e347a36dd309299d0eae37783aa829305249e244198d9e1b2c31d88b28347028c9284149800e068c20c83610291068e1b082650f16068c266933f0b860d8404680790db6455c273849c8db71e2c0d184cd267e023403c818f030e02742e1836129c21aa435284490db6073420988e512ad1b6e06194c48347170c3908a8306c2538436e86db034614e444088ef0aaa258c209478b859e0d8497386dc8e4f14c453546d58a764c3a363c39f0742140c557469b9492073207cc0f919591a56394932a8d1705043e782408cc3173c20783ad0509196e73d8f868c5b06bca26462785320df2098c1312cf106962db85e081d30bf424e845f0936019431381e905960474a70889d01d206941c186ef091e04f444640e98c4e127408e82cb29c22274074806503d2038c16e94e31f86538424e81e906da1fec55d812481d3019431381e905fa1274165811d29c222740744627807221da302c5f114a1082e812820b1acd17ee32d89428bcb14d40fe8773107a18a4a5085f722f9079e00e81e68b9318fc36a455f87ce4782293c6f11c6510fe003843f1a1e27e221fc007137210fc2f596d90e4227d4a67881d0f5231cc406832f19ae48ec15382b12a7627a221fc0072af910e6003955888471a542f4859287a71884984929c873b25ac20b43458d1a181202dc48900b50c7e99194412a750bb61488bee85d72a1c4e1829115590b9e74c8d8507c50ad67f0804b1e4909e61818d7b0579087e5c68a7517222d7c10ec7150ba108465128337147507d66898b5c83e72e0c0decdff1761052e5748ad3170d04ee09d80a106b6263209dc14b027609920a5c13b029606f406b80df03e60bbc1c1809b29c20b4c29f825f020210fc4468b0b160e01147da8d91173507ce09d8141013e538404d8da30606037c06b82d32c360b9c55d8dca837b050416e830304ca027ca7082d30a7e586c15a8ffa829704ec169814b0d7a0b4ca7080d701be4cd412f81010a0a52e418f888d195a04f424d414b8282001c16e83032c36134a09dc1bd029604ec0a088c706860afc24d8583129e098499c8e80837b052c09d8141118e0afc1308343267251441a7835d000e1cac20b81f3074206f492741f386864ce4004800b2ba6318c18e88930a1a0f1c33383c4837b140c282839d18c6004c112858305da06241e9414b82760504463834f06ba0d0c15f80070cf6529c13091df28a21cac128814b007e14fc33082ed0c0e235c614894a829704ec1a7800706ba1caca2891df0cf6050446381f52862173c175821f078e06f426a84d9029622fa0dec49d0282231c13081f528620bac1a7800706ba1cac2e783c7043e090ca3a945123be529c33d8343065e052c45f8211171224047f581bd154e3c7480887cb0bc9052e1ae8343073a4b147fb894a82770504463834f06ba0d0c15f832f013e035c06f809b027614fc0f9814b0282126c13c94e30b05052e0a080070296087439394e30b06125a10ed22720da20520a5c0df01ae050423c8423020651bc0a541f384b619ec3cb93d126c60bac10e88908277026c04f8141118e0d3c1ae8343057e0cbc1a293b108d204ea0a5ccd3102621a209dc08d0282001c99a850b1b4632b40a5813b29c6160c7b789108277050499a850b1b4632b4282850301ae001c21c81f302ca04ec17590750e5612ea0f9c0df000e4a5c54a88930b063dbc4698f8b000e3fa43f981f31fd510e637f9576868b096c9a6907483e7001c5958a7b176e2bc45dc95a5174d050617f814083430d541324161878e0bac4a6411f83ca068408c811f02c105060a08aa5068a10e411d8141058207cc24e933304be2ce42368eee88730d140a0849d0482026c01c844b023a415c2388ea51cad0d160a081f3068a08ec06b80df0926538458a434582820b040f9824101ae037c24994e10072026c050888d04be415c0938059042a112c49b80d70456001c79d8a050dfe55dc26241f3859605060a08699068a07cc1324345828207cc003825f0f56538411d82d308720d14a1894b9056e3e6a1a2c0070f564ccc1a2443985a6)))) (q (q (ReplayFast.packedGroup 6 0x6ac40d875d28311b664808f5a8da740a45e2466d907e11be3c787a710fd0f5e7f58fbb07da3c92180c71306010e961d285030cd90e2e41e887c841b1fb423092510016003449241098a62083207dc0fb07ce0fac1c5902b021211a4a0f8f26871703ec1f3838b02123ef48e484270763037432c40f981f2561a1c5d4b50213042429881ed01f60fac1f3859907164754822803b27621e74225845b08de546c854921f245600b442986ed0bee1db41eb876b0fea1cb4216804108f60ec40c491ea821343b407d83e70212434a223c4cd0996547a084c0fb07d60f9ca5a900f1ab103ee07d903523fe357c49091fb08c2507c7e840fba3e647fc762878b021203ec903846b06721b2c1ce86d9084103ee8f98755238247fc07d90990da6468422390e08da747fc8f9878b021203ec84c8ec521c20e7421094610b861b343dd84d508b2127c37691fa89471b4c19c4447962e1dcc41e84530d8235bc27c91fb0cd62052084c109240e05d48ff41098eaa47048ff91f3033246840b5878b01f64264017852f011a3b1422986c11b8222548fd917908b2042430a84470de64ddc0538a45094633323ddc7ab09b2134424e86b90e3e1b3446c47ab88d60ce436786cb0d720f1a3c5d1f301ba3f4207dcec50072065475080f981f603e46c74755807653a48ff46f3831e29244b046ed8f7613da345c0011a3119f60fb878a8c4f14a43aa451d83b6189a104c51d0411190e00086428ce70004379400f86ea003a302c3970c09057e0af88548ce32acc51545d183ae304a25cc18b000224c223fc9a9209d106623f867285db4a1425c401183ee004210dc00104350bae0fb88dc8413143c104425383ee235a108c4c707e904d60078211000e489cae68c7d0e3204d455682f1182e0bfc2e88c7e826b0d6c007813506ba320209ac00f163e0844003800f18fa2ab40e8832f0686311c6bb886f251613c4ae6400f8422001c0078ed72b9a30949ab95de801f30dc0078211000e0d74913841905da04d41b78140826b097c00394b90f561a2a007c211000e026c04f835d244e106417582ed2bb20074007806101b6035406e825f07563f1c17887e504a652e428685051a3e0f0c37a8c2f2b9a04d4a31425386ba22a412990ea883318fc176849c86530284674415982b2477a176c211000e0bfc91342eb950e0a4c560421186520bfc1758e5f04221c8433882ed052228ec376923f25ae1c5c19783370666276c50e95951336284a176ce5f04221c843768671247e4b5c38b8a0317de0bac19782ed066e2f3457d959513362efa175c6710f9648fa108c3290ce248fc96b87171cbe2aa43648211052219f457d85eb05d62fbc20c8bcd029e0cc405942eb8ce20844148867d15f648fc19b82ea929706b4059467d8ce20d6c10882911cbe0ca455486c90bd6252c5e6815b0cf9252e338923f0422397c4a582ed0f95084672f8211143a25344ab894b1475255e338923f06660baa4a6c211143a19c491f81e325ae1c5c4ed814f0662253451d8897a88e228c40d82430eba225c130494d986e0234b6742119cbe0ca455486c9068625344ed821108322612108c671247e0844175d47905d525361a18e5f06522aa4364815b0bd619f62c2857f0cf910662c2836f06960fec4d28fb5083119c663d895725ae1c543388b1f129a305c1ad899a8ce3255c96b8a2517e6078472f8329012a26744d38c47272a568c640832f130a15942c2857f0ce218645bb49a78652255c96b871506860bc44cd8c16933b0ca44ab92d70c9a0bc460b496b92d6511a4cdc5d105d525ae9ca8c4692af0bfc194494d85e20ca24a5c14902f5250ea18839c84a707dc1298d3e8a0336a4280491183ee50e499c8dda920300b479f48ef91de1c5438b8c7a91df32cc38e8c7e91cf28dc5f5828d171d2386a18856128b122d642684a90a2a26742238fff020521c685288b5212242cc43883ed20064b847a448d387fa4dca45ad0ad2c823d22459c22b00c921c64388f4891230ff41ce487190e222448484871806e21c2448c007072e224484a8053116626b480148b387da42ca448d05b2122402485885d320de2206018852b046608049f0875490e353a485646d98b861bea32fc1cb0e0a104a32cc9ad1d4e0134027896080ab0814056844500aa01644b045018cb2126a176c33305d9082632f8b188387162424e4127832a1b7205ac97d13d101de592900b13b1000636c819500020d7462240018db257dc05680b50f3a109c046807703021dcc41e853700621b640ca8501059e049c0e180011cea08241838e2f293e3c441f38eca838714dc22688712be5049e05680b50f3a109c046807703021db40758e6d011a1e742808e55059e3bd436c81950dfa1bd40e1803908da049c0768ab7060e389ca4f86d729e902d636c879d084e0b3c4408e49089a02d2440c08d0f3a01dc1678e49011a1e742808e310db206543ce8427006222047008773107a2454438c6b718891b6672082cb059e21c47378f030dea1bf436c837306da224445386c11df9224676980dd1a61220611580650f0521c638286f50bd63b3c1158007011a4ccc21380770dbe1db43c28871000e02b444083e71dfa391c641807f1bf638b2440c0ad1d8e3afc71b8c8300e201fc711826923d121c6284949f0326097a239c473093921aea55825890a3) (ReplayFast.packedGroup 6 0x52d474e499f9dce03741f38ecd01023c14641844310e23bdc58b844f0eda1fd4b4e48818bb222022c3c35b0b0d267607d9218917722ec130474f83be59ba212c55b08490c3e53280d104ce0c3a20ac49d0e9e20e417e84148e9f12743a782fd17b51d3e6ff8bf48b432aa42f7440d8aca106a105c30f04160dd441c800714ca267c5448bf7081a2fe42b78dd6881b0c3c10583751072001c5328a8917ee16843e18753114a0bcc5e0430f90720c3c206425384a60c0a187c0b700ca57ac1ae830f093908de14c8236881b082c4cf80b710720194af5840d06ea001c5a1899f1c2e082a206c99d06ea001c664874f0532136489883430819267e41c820b169e2e7405b80652bd6267c53b81db000e2e7c38d84f1104a1f241bc499f95da0dd44d0833125122dba4cec1e303b62b324cdcfeb16563e2a1b7c265013622d41b78140916b18f43188886881b1c6c63387c70f824a2c42784f1166633342068c5e9147001c80481410b25082e6f788b505fa322c5ed8c251642082c2e7934d271e090c625899b11463242105cdef116a3094105899b86ba0c3a105cdef116a0bf46128b211bde22d417e816b000e0e7410584d9242922d664782dd17f1000600088b48f5700043d547bb80021eea42ac00110a9110e00084428b4b00042d24629800218a232cc0010cb124ae000892a8f6300043d841418002050208fc001023d0d16000834484f3000413c41618002058209dc0010275031600080c481070004041498d80023cd24bcc0011b7501ae000806a92d3000467742f980020be24b0c00112c1236e00088da82030004080432380020c8a2cfc0010b3d256e0008e9a92af0004514494d8002256a307c0010c1d1b3600086cc92730004656455980021562498c00116a124960008938923b00044b4451180021442480c00112390216000808491cf0004b5047fb80021fea306c0010c1918ee000863a91a7000474348838002392a383c0010e0d1bee00086fa8207000408146bf80021afa2bac0010ae91a6e000888289cf000427344938002124a1e3c001078d073600081cc86ab000434d40458002060c714818b008903a61aa80a100ca03a44c648c583ae511c94d817e917700044958258914b076c9ff489f9f92363400c46af8d5e26ba3f9c5f70bf2407c8ba83e922d10fde1fb87f316f11e0e8338b7c81f3000407c470583a254da380c00b003617fa313c00b0c4d0f56a9d8a6307a91bf6153953a86930d2437ac24d04bd1b8e1a1822e85c31f0c3df87a90f5e535417041b190361d7440c87af036205fa368c00113551a2e318865f8c7a1482117c0b70cf608ba313c01b1fa517fe44f88a48ac34d341ce45178b1e1b0a1b7c00129c21a2c06a80db06dd10e600087211d3e17aa213c7211a0502be0008481015d109699c9000883708ac0328f6e87e708ac473829b22ed0ed622c8ac887631b8c90a43258b86516445d42319e6e08c483c803729d24202118d07f20a24194212908304623cdc84285d9110241ec2b088d3076108c682e908520ca1094841823120f641440c083e70eda41f43c28779163a4184682907e84d31e143bc8b1c846342142ec823107920124192862704d220c4830872f076a0f9c1f9841a884b402479b441b906641f21d8c3e720f90dce29d933504c90dbe422810105a50db680480e4864b5454313428580020ec2117c24d050a0a0410a86f91af22314195421b8bee114457e420b992216bc64641cb849a0c940e085168393085479441bb8f1a307c13241898872108203cc773107a10c2000c079000102b621295331c2900060008df5041501e603c822f015a086c21040ad800201e44a9822f0e0a1bd478f865f298e17ac20d4079815a0bfc03c40ad800202b403c8061006e06ec0c48701039255da0ddc001041608bc05680dd08d20724380956304e63bf475f83eb1ae502b603c8001015a08140e581bb048214ec69d422f841600042348ed280f308bc03c836d06e60e4c10d80010dfa1c1437a85eb04c214ec1d1800b0d3217fa117c0650f060dcc1b6807900020dbc0e581bb000e57ac67a8d3b0b461f8c046809b0a0a053c12c825f065e4eb4af1420b80f200041b9836d045e082c1c98065276233d2105c20b000202b4102941f048108be4cf820ba67e000203cc0791c920004a568d0c80f3370c03c8d8b005a0004056820b1c8a15241178e3f299638c42fc8e411c8e15f41068e36845f02b46e1820b1c8a08bc03c8d8b005a08043ba874d0eda1fd400085f708a2382421792670d6e127c0b586d11c81082e7788d0c80f31e74000c079011a000203cc42706de0dcc5ea820a8003000403c48dd88d612541ce8403112211ac2408489090e23744bc8edb0d1a2404aa185112cc61082480c46b0dfa35445fd48dda0e2303246bc6cb0d9e13a243fc71b1cc521be55496d88ebf001c53d444189021102329c6530ebe1d6c3d488290a960b8242ac0070b2604ea221c4591169110622c844300361102028c05108590e262298388907f082429046d38da620fc1478a09205227f241fca172052292a369cf07051a0a6c36947ed8dd236623c5c28d17c62ef42ae8bde8eab2f945c3828d14611cb63aa872d13aa0a2c4e9475596462ba44ec8b270aba2c22396c2971a9115360ea8622871314cc07785f90a9907161c481c48de7)) (q (ReplayFast.packedGroup 6 0x1cbc4d0807285930b4407cc03d1a4a33ec07c8d3280e700f41a2802b00e60b2472e40739ce600aa001c02b09c6137c27080732d3a04cc2158429000613f41dc87df0eee0b4467d82c91a210b4601e82d1068b36841428daa85a300ac03282c904561b7c6e340738ffe1fdc3bb87d900e6065e4d089e90056065c168868d1afe11cc6c342d1807a36c476e8e1101ba3a4a0cbc9e91a0e0b4469c83c9032d0b4601585390d1a4c3c69e8d01045600c4ade40738fee1f644f487ff0eee00ac03982d11a72341c29c868d261e34f4115852f25923402168c0730fee1f644f4802b05a20cf67018d7f1db90b4603987f70fb21ffc3bb82d11bce019429b822b25910b4601e8285005627a46998d7f1c1908f6227969c807b0cf41ce8355007a0cf4015839507fe1eaa01ec2d11d1a0ed41cc84c909960b4419e823d072e00f401584dd07d20fb47648db707fa12a475996c7194e0f241a28f0a873308f401584df09ba32bc1cc948c876b0e7419e4395807a08f41f483ed1d910b4601582d104c90d5611e803d07da3bfa19ec03d047a0fb4771423d805611d4747823d1d2d09ae29c85e909ce1c1c2c8423d847a0e74741423d807a1f44741802b07fe11ac76d85110d9637c20cbc7931a7104ce30180f70b1900f6015803d059e352a01ecd75007a11ac015403d807a35d2042c475005500f6015803d067a358201ec03d089e35c401586091afa0f9c6b48133095233ac00d84cf00e3120c36788da807b00f46b080711af901ce1e487cd1ba501c61f38d691ada00ac26f84dd073a33142578edb07fe1442025c8dd005500f619e802b8056012c01e8071283e33ca038c02b007a012c4d4802b007a01c46a5899f09be021201ec04b032e012ca5a80711b56012c9d88073007a012ca5a8de0807b00f406e804b2762116ca5a899f1dd600b43a4816b1d4d01ce025899f09be0ed4b5340718f3a012e0258e8f00e6012c4cf8071047a11344d28d331dd650f4433804f009a12e211ec07100e61b240258eff1a6608f46d583e71d82020428481830316046435f423d80963bfc01e899f005e0f9c760808116f63ab41ca8efb047a38344f487df0eee214c6f04071809601c2039c04b007a01c406e8d3280e300ac6ba404b933e01cc74b804b00e2066473286c129c200f407c8d9309c6137c27084dd1c6a028404e80a304d6330c66e8cd50992215c666896108a202f421e8e8884d7137c26e84cb02924b045238c950b020a7466c407180e6012c03880331a2901c6039803d009603e46c9899f09be01c422c8e8909ee1ffc3bb88531b9901c601e84d90d6e01cc025899f1d2e14b427184df04d639fc2cc835500e20f643eb88350136339c2d84355807a13642688073009603e46c9899f09ba029406f80d728be38d418384511d1212b41aa843b09290c1e003820b04ce265a135c03d00964e2c3dd4073809600f403980f9832a11b407c4073809609ac1838cfb133e137c22980731a560ed63768d00860f012c135830707ce3482183cd3d04d70a1401e404b805635840258d4b005635f44cf845307ce35a426f80731ae202163768d4e80e7137c26e845909523312025c02b1afa353c0398d7100960f9c6b4404b88ca12a46e8804a80e700c40158d7d133e1134042404b8056357423284df09ba12a440985771aaa18446ad830718c900f6015899f1ada3b5402580731da200f474184532bee36820cbc44b276101ce22694b51d05012e76a802b1ada267c0258e8300e63b44b5187ff0eee4ec423b8da110a63762039ced5005635b40258e83007611841d0404b9daa267c771802b1ada37640398ed1032e012c1f38eb9109a14546c783b4832f0f9c75c819189524ab4220870280e700c4042404b82d606540cc8da11cd21b0444a8e5308b215dc1f38eb8807b267c0158d6d007600f46d083a109be376437689a6807b11c43a0803d1da100ae0158ed500563b8c02583ed1d05012e0258ed1041a0fac75c404b87da3a0c4908ed4805700ac1f680730322012c0cb845b135d00f6233803c832f0834230941f1a41012e0c880730096267c0cb8ebd2d461ffc3bb8ec104d6366c4298dd4832f0644039804b133e09cc0cb87350ad65a8c3ff877708d211c46f088531b5515ae75489e91c0e15ac6954735a83e1d0469541978fbe1f6c3bb87352d4626ac775885304d6369a0c8c99f1b9a00ac02580731cfe06447448e8f011a204c13041918052021608496a280e70fac015404b8896267c015804b136a0e7450180731d1211446c9802b073a1f4420083ff092a1eec0cb94e1010a022c4c64085832e325a039c4df09ba1f4425485771026100426784d100e6562c70f808518ca06441838e6494070fb401549e989c6138492949b5809600ac1f68e8e8fa30fac1f68e7e8097112c015804b0fa226bea0f8d328fa30834b2083eb1a41012e4cf844b0f3a1f442288eeb29d2590402547d18e82369a015c02b1d2e3bfcb208d3c8e931d24b51402b80563acc1f488911d9100ae0158f0b201234f2015c02b133e137c26e83c907d21f447648ef31dfe12a465749ab9baa37841068ddc8097012c69549a988b635c24d3c45b1da10e561e483950f9b1f343c949a588a636aa4d0c3c90f25243e4878b81051a2f7a4cfcf131bda35144cf8d8113420fb474e49a1ac823c124cfcf05133e) (q (ReplayFast.packedGroup 6 0x13543e98dc4848b01442f385e9056a070c2358d1708b211b422585850b1215fc00386c90ba607ec1229053219e435c86a90cb0bee03c42cc849b08f610b43fc88370b625a6c35b90c504b606642d484b2848b08fc12283e71eb101c6038839c80e7121c1e3843900e5091611f8f62827b53cc4994071a9b6101403894b080a30ad412290cd048a070c23682b5047e572412282b5038611ac8e682b50386112c236845908d6091468b813d0752422411581ff0eda1fd43b98565238a17dc078805085a33ce47dc82d11f8109162bf813d29b60ea42c483290b421c843948aa9056a4c9c0e1846b1a2e1164236844b047e08ac0038565068a1b7c3b687730fea09141f383ed067a0d349538f211e7e0be424f84f6869b112c67b91f710e20be4078849f099210ac222847b29610cf622c91ef067a40e2122c031241e428c122921c868b15fc09e94db0b120ca42d087210e522aa415a93270386001c87483e721ba11643de833d85f21324222832325bd0be604084d507be10244b042a9805a0be4431413d856a08fc7ad83290b122aa449f81c308b2126ca7896bb027a0aa48164329847e3e1a191c4c908165b0c0f584b103990c6e02a84ce85f3216c3b9883d0eea1d343b687f50a6a03c42fb8e09085a499cad28430856b240c738847507464ccc11f82b485a303c42fb82c9a9e610b2159c5a10bde56fc81e42a9a64e3e1c24d8139037e0aa423d849d089608ac00386c90ba616843908fdd11f21db43fa82b3010220cc1f092ad024a24a42cb8515093e23fc26486d906721c9c7ef85e50c3610a47eb42b3837e126c00386c910e6239454f4289993a0a445264253a9ca26b2112c2610afe14e44649291020e2aa42f4863b25f106ce805954883470a6c38a862d28c5067e558829715a9065e060839c830f13a4112416181521d3a001c0030ca505360018e428293000ca4d4127800620aa085c0030ecd034600181b2818b000c39c4057800620a202ac057029a1b2c36784cd0996049c0a4836106521b2496082650f1a028c0ca818700aa031406885030a1a143c26d83930d02223c4898da30586198c08540d1818a05341b08265030e0654051825f0f1a015c36583290d924b040cb8da312c2034412881610e6d03460a692c1018a0ca4093814900ae1b3c6818392818b0d8412f8057029a1b2c36781270292186419492c1018a03440cb801d19fe0f1ca1492330c8a19d4a7b885d251613aa0cbc3230c5d034606283610f1a0ca43648265014605340c3818f0292015412085750046097c286819704b103160a48055048205341b08265032a028c12f80570d961b3c26684cb06521b2412880c50a06143c2e68957058659b406840c5829a0ca402b836104be094436586810f1a1b2413280a3030e063c2ba8023032a133406281c702c30c6c32f40c58d9215d434d849680ab05341b08265031e061c051825f0f1a015c36586cf024e052419488d700aa058413e88b501890586112895502c20be400e414d82920d842938cff27e6049c02b861906521b2496086310c7218f416782c304ca1e344b180a3029a384c4ac888b285248cc32687150ce23fc430e414d86c2015c167896304be05242938cff024e0ca49608639029a0e4ca1492330c3a0bc4798414d8c7a18e4318814c824f0d8402b92c1024e097c73083ad0a4e1a9cb6585110c7a0b3c1618963126e2ce40a6c8b504a5049e0a48329084e0ca421081a3207904669a6882c80af015c943929480af0bfc02b40d1910e25142ff40c584fa247202bcce90146015c1af81490b01015e1af812705a64a54223818f099a015c19492c10d6e05ac41783ab0346052404e825f2b560464068896d0d5216949ec8db301890346960835f00ae049c16992950652133412f81a3029256ac08c809d075620bc22386c90d6e05ac6d189611b66106c06283930f05031636482512862148420e8563018a03440a68f408233143c4d18302818b42f48348dfd22a5015e164828900f606e40e0835f06521b2402b819502320b04457834d017a031202bc2f305920a2403d81b903820d7c19486c905a6067c15984cb099a008c02b8a3e85930a240dc81c106be00e40cf82f3250d0a2619486c9013a028c94a886912c108f61448857207d049e0c98126832f0adcac541338e3254fcaa940f9990e0e72042c2e31bd501ce45f94db12c21352038c9610889012e2fb8109085900f690191f91c16425a015c5390c761482001c071009600ac01e800300e63b44348845d09021262001c03d000600ac754869108ba127201ec003007a021475182851d59021601e802b00a601cc6ec9583059e08e46d08e3d1c0608f46de8180809734940018d1b009634ca039cd65007901c6001803d005601c4a568e831aca39e2038c03d0056522468a4003807a01cc0018d2b00e20a1477540738056117424e8691005501c60428003007a3a0c76880710a0a3b8c1f38eb9109a3b52038c0851d06349403883c920123b72038cd2500e61cbc41880031da2021474190091dba151c459857b0cd600ac22e94d31dc600ac22e8609007a0f9c0384073810a3a0c01589e913420cf2038ceb901023b54254807119d5000e01e800300763624015400380063a3c741803d050a3452001c003089e112c03981330ffe1fdc3bb87d9032d01ce07c82c90eda) (ReplayFast.packedGroup 6 0x1c54279881d0ea64de20c3c707076904ee34c813b08ea228c210413b86e614ec34c83b50bd21c1cb40924f00164ccc1308943063903e651d8a35144a4d5c4ed405f830e106a025c01700764ccc6c4805f10a2507cb20933508b61414285804b01f204ec06e899d2416478c8f8921521ca485c84f85f70a8e296a09dc04b00be00ec31240f991864a5c03280dd063601840b2404b80964ccc02f8197000e5184a0f845b04a6126a025c0a100be4cd4291941f08b6112cb20885101f208ac0b5804a81f301b402fd4b504e600ec6c480f905a23f6499a93b1073a140c285845b070203e406b81bf002e00ec99a850b04e6059402f85051b12050409d86870d2e0bcc0448e50870350e41ce803b0282001c0468397127212fca6183d1010250c4702886900ea3e2c1f787e9103e0bf4a3a84ed2bc50c6e26084bf0df20204b59892885a3028407c42738076362407c8141000e4ccc00b827306364cd49d8813b073a1414179849105fa3a6494b82d11126106c7278f8b2bc625043a38b6127650c6e7ec827388d20c6c6e4413b81f200ec6c493330f3a04ea025c421009503e6a5a803b2666005c139835b014a0b9468185ed0de203e2172c4211fb10b2634b838084e74cd429193b108b6112ca5a879d2666005c1d1878104e6518468187252aed09ce0b584210ef6012a035c0fb2451012e872909f2aca482a01ec2d302020b9415e4017807a005c02584692c821d047f2404b807a005c23a90ef245a48843a085f7089611c485580f1009611ec21687ff0eee216c4598fea80970ee47f5403d8902116c363401788ea01aca51941f10a2590402983a50772254c28185050a16112c1e1847b0912124400b82c9073e09cc02583eb07ae00f484b802d02110e7e03588512c82507c4a980532946142c23a83a50772141428183c309121244164801708f6112c77690e5242e40ec1f585f702120f22164c06500a600dc6b288e71926103c2f1801d2299005e035941f074a59041ec8d65002d01ae164806b27620992035c2c927621d0432a839f0a060e8400483c50902121ca6d83db20720fac8f795c5080e01aa1edc2c927621d0432a839f0a060e8400483c50902121ca6d8405080601ae1ec86cd00d50b262348f5f08d2116c7f08475089611c42348fed1e8600b407885f710a652a43b6866b0fea0b221ecd04124160fac13991f887af439413990de879300f4216827301e2427a025d00d1ffa4124078802d00950ee6a5185030bf9005e99a850329b6142c282803b08d2116c02980650bfa4dcc248895301aa239c06d801702ca324c33085e312ca3f148aa43b58b2200ac2c543a380764c4a1ccc03304c90e560a780d10f6a0c521b3c36906ca0d9c6044361846614ac413435f97e21baa1aaca7f0b5e29ea1a6cd6b08590d162aa8114867b189c7484115822a00ac1f2426b805609aa062c0c51bbd04ce08981328653070425d42f99e5a08b479742e792621e5c11042d185ce394215ac6cb0d9e0f1a085d41b02150ace01585ec828b1c5c0a24245921e24f44fa404d809a013c4bc4225805609020e1c227083506660cc9009000e05049e24199800e1e420cbc6991a1d0586202896080bb01740298196827b001c364888909c901d6463825e80e70134209407197d2058451a4051a7d619e2015c589056a0144038822500ea08ac039813d0dbe1db43fa80710586014415a823f0b1215fc00386c907ce06640e1844b08ba09142f4802b059a126c23d82b3295e3e72159d1f90b4e097a122d20b22fe53cca5741998b121bc42f385c3056504f611f80511ebd01c60388051056a162409e8479093904f6028823f1fb201cc03a83e700a208fc2c285890afe001c36485e90bce1834290849b0906167c7e74071847e0ad4028807107ad01d6028823f1fd501ce15a8051047e3eea038c589000e1274165878d0b79014615a823f038611b40288f3904560ad40e1844b08b211ac09e80510b1208fc236802d1a2e07fc3b687f505a101460e1846d00e208fc7a3805107da3c52028c23f038611b4038813d000e014403a8f47073a100401885e70bd216142c486c90ba6020422483c7065201ca03ac1c308da01c411f8f3d07ce3d1a038c1c308d608fc03880751fe60f9c7ea4075847e070c225845908d6014409e80310456001c1ce86df00e23f9c3b687f50bce17a42c285890afe1b242e984011fe60fb4795808108920f1c039849f07b610bc2fa852080e7020411583e30b2e1c9c35b84d509162582038c13d045608fc15a81c30896116402886df0eea1d343b687f5073a00c42f385e90b0a066403a83fd00e2098c1f383ed206101c6028839d080a15fc2f385e90b0a001c364807300e101d601886df0eda1fd43ba874d033201d47e683e71fc901d601886df0eda1fd43ba874d03321dc441b80070d92174c7f283ed1e46020422483c70a02165c03a87272d361adc48f8faa833317dc2178e0924ce127c6ab413d838611b411f8f2d0b12161411f82b5038601442f485e7048a3d5423584591eca3d7409e839d1122345c00386c90ba61fe43fa87fd106e212c7b28f630bee35bc1f682f9218e401c12d8199010242dc224859b078e16c435b84d506530f6c28042f9870e001c36485d31e2e3d4c040825b033211247a6934d088a0f1c0f8859b0eca16c42a786b71e96))))) (q (q (q (ReplayFast.packedGroup 6 0x7e41d0402d81c6230c06e801b01c6020446180dd00ca08e4748816d04be0cbc80480c704560b240809123224243dc831911d0a6217642a4802d25920d843b6877101d61e6415682a50096555cb2c91188203038c461900901ba019404082391d2205b41648073026a031c11581ed05a248348848ed924324284935838d01e2180c298859b005a4b24107876d0ee20b643c287f5038a1dac3cc824723ca152c150830d0202176c1e5812685a3038c461900901ba019404082391d2205b4164825f045614ac0fe80e31186037403282390eda0b44851826920bd0b463b887990a56038c4618065010201cc11c8e91026a0374063822b05a2252490782a10ada0134166921c85a303bc3b888370f321db43fa80eb0bb2166c1348c77054a16c4883826d0e22180430182ad0d8a52bc483844b283e4402164d073230243f48c19113005a0b4440b416d84b624da080d4af152611ec24f89270bf9038e75380e301ba40244ce40e380960404753816d01c603742b2954500e6019411c80db01aa001c063852b045600cc04d8d9f18e2176447c876d0ee209a43cc8837132a31dc0fb825b04ce215c4cc81cd05d622a42cb8a9d1635038e2b2804b02023a9c03280dd02da08ac6cf80e30eda23e2071c09b01ba1594aa280db0472018406a8d9f220631c42ec8269132a07dc0719093005a34a41b0416d80ca3a9c06e816d0bc656a49b980610472035478680db000e00cc04d888d115a220c0e6927b1152097c1ae92c7059215620b6c0651d4e018406e823901aa3c3400d895f0039040675380650202037400d80dd047201cc09a93d102da096c8d4410181ba03540258065020201848dd801b047201cc44081351e1a157a080c0db01ba019403080d50096006c2ec83e71316223411c81030926040488091c52112459c2a4802d08a909ae2f3826a85af107c00d42af8842006a12ac0391549094e2d3902e845f14fc41f421b87ba50c420f8d9c83d309541934195832a00c40149026832b36b486640278be24014013905282db02dc197822f06de0c1208fcbb1170657943e540e3892619cc42280e282231c441bd873a815f1bc49d140738222047c386807305fa02bc65982fb05de0b745c68c2b17d219b46e740af85fa044408f80af00e6001c17d82ef05ba01942c9816d0b5e06520b6cbb317fe15c40b641958ada06543498841040a16e420d8b52832b2d8c5e1816d851e3e320b1c6e91445047e17e80af00e6517c0f4834f070632d4671870905f60bbc16e8bb5187e34d46004111815e01cca2f800705fa32c466f82fb05de0b740b18bb1187a34d45fe40af80e6001c56b82fd05f601cca2f800700ca164c56c8a7915b616bc47b8fee80e701cc17e945f000e0d3c17d82ef05ba099405080af15862b045628a6114ea2a5c543944708de2062057c007015e2b745348ae114fa2a3c0eb85af0ae216e49e440af800e43ec40e881f10b2210c057856d0d5a1a741aa8021150102be003875f153605b45464073a8be001c17e88eb03ba01cc1a782fb05de0b740578cbb196e2e445f685b9051e0c42057d4cf043a207c5af8c2d177e210c6e7407383ba517c00382fd11d602bc039834f05f60bbc13280650b260234279881d0ea60444aba8c40822323ac0ee84f310361f9c2d783f1072e264c1d481112ada2d9a039c0af2afe047c2b68072823f094c17e81e9000e0d3c17d82ef05ba0874a70838304ca01942c98b6518721bbc04f809b1ede15cc42b894f29e23fa2057d45f000e0bf447593b328be04bc00382fb05de0b746218b690d062f2203cd57f00e716bc356405b80960992026c07910b5011e29c83b48087014c039401b80363e1a01ac77b0cb61a6436a401b806a41a44599009229e42f401680430036010c89b803520d2112c22991530d22126445990bd006a41a40169009229e010c89b82010eda1cbc227914b0fba43e423d8481228255141db4043806e543c459803520d242f4a56915310b61dcc41e876d0fea40248a7852b2296086c234914c806b00d4032804300c20ee402388b9229a0b2c0ca8d83023d011e85e806520120b3c8a98851226e00c48a7822b10ce452c226801a808700d4033914d005f11b4026401ba26e15940179069065a5514021801b22a5010e2b29137005e41a41968f872a8a014c294895f058642f4893820101de1db46df87f5078645344d6846b01b6035424c80af08f652bc8a5402f805e0b3c8a9402f85960b0485e912f224e08042fc8773107a21f48a8401b9f0e1f7489b8453005e1594299841b0036010c85e82010ee620f4a508046808744dc229802f225e42f41008773107a13e4360915080370f142b2841b21f244dc229802f1f0e014c29990bd00ca0804021876d0eea1dcca70912f01d61d3441e8389224e0abc0bb9017135a036c1d0801b00b61fea157d5651b7e452c076861509024b8c22c914c808744dc01882010eea1d340218823008f0afc8934043a26e114c337803104021dcc41e876d01d615a40f68533070e38e415f912701de17e448a8de9055e1d2c3b582d7029e07442d680c5270e1cf40218046878b406c7c343c3a02e05dc166912e87730b2ca7043a5947232dc14e8c7e8743211406a8100873f00c460a4381805e00b47aa431ba25a44ac1f3913285a309a43b642738a1a14141da425383ba) (ReplayFast.packedGroup 6 0x2e44fb8b8317720cdc0b5815104ba522c3ad87af10161cfc5cb80c30b9e4d349c6824328e502e605c8073170502e607180b9023e23a45cf40b986ea07cc08f8b9f1762038c2638bab01722bc438e875f2636047c5cf863f06ba20845b9928916aa054440e87a90ea620940ed811b021a0b4c15382b116ca053413782da823701943af8705054a48c2071c0b915e22ec498d88250f92540c5dc40b980aa038c5b98909023e2e7c05c81e50142046c03291df2bd60674090889c81732ee434f8711023e2e7c3af81db09922ec45d581551c562e5c05c80652bd5038e08f80e3173d047e5d8875f03b60dd40328c2515e2047c0899357041e55cc5dc82a5811a2d948ef954084e31c2c0e8851684bb031c1c98b830e225b3210dc34f17620cbc0d9c7cb170506be32b8616828f2b1465a902905de30c2079c1af276503ae12b8cb4805f00bca1e407780ee06cc75740c5a4722f4c1488a20817f5514002cea512be3a9476f800528b2093c75287dd000a51642f692091ff2086c01980bf1e5100162f68ea500ca007476f87dd11660974904863505e20bec0fe888b246618743b6877901d60bb430c853f054a0014130825318c500167fc86c9006626b42088041000a54cc05f8af6800b04bc3268369028e1d443d390f3290217e492e8eab04de09c4062805701e60012152c7090e16229c1ae82a485db3a947fc86c91d6e0b341cc826504be104405f425d9d4a019400e96b31dbe093e81681ef814200b205fc659106621ca023c02b017e093c2e286991a5a09cc02395052d22231c70d8da510e5011e05f824f0d321714696802b000e1a24a18934d28b2103c470877d011613ec0f78047264e1d8c165849d0c960c8c23c40bf805602fc34c827304ba170c176849b0f1a097c43082591a8e0c0a12ec69904e60974015806504ca4ccc953424f857e00ac1a7824f05da1a64185830285db00aca7182ec849f001c1a7835b03d60d0c197802b0d320c0c127844526f60c2a127c02b000e006c12281350ce21b24455830304e60c9427987cb103a201412785f31175093e03285830cb60cb40d040bd859602f41324235817e17a417b86990b8a00ac12f824d049e3e5cb40891b046a0b4a127c6990056093c12a8ebb093a04745d2424f817e097c12682f70d3200ac1ce943115325a0211ac2650f1a001c092c045272502fe17b85c500564c9c05f868928624d3411a877d049e586c00386c9024a1bea05fd50524f24f1c49f876305ee17146968699005602fcb40891b131e0b4c12a8ba51d7502fe92b80bf0382189c2e29505264e24fc34c8d2d030e001c3648e91068e261c4c78e5a868f2a7c1d88373238d0bde29c85c51a5a1a64015968124ae06e49f1868e830f30ec01582f704e61c8402a8007073a30dc1a3878d04be061c9c994b90a720b4c48d9430830f099412f8273030e5a04354943129710e264a99576870719ac155437b8a6258521b7c46d2c390d869d4884881ef50bc23e80f708310d5604a80d4865b2b1c53942d78e1e252ca294193aa060cdca09418b9f1e08cc7b141838ab61e2420940ff8f4a0eb205ec7cf008b048c24a80a10316060c0c994e111ca073401c804508be03fc24e883905fa1a5c34c8d0301790116091819329c2027401c849d008a17ea05ec6c90e6e02f41c982d6864b1c74261430d8c6e25b2183c2cb059a11e20bec30702f9049e1a1812685db00ac19242eb8e26373a0e4c00903910ba6015817a8203040403240278c0a009a0f4c6b103d10b6601895c885a31c6c28e42c980e65a1a104c50704110b1e1058414854b538460c4293861e2df2123c0071e750636149818c8113167c04441e382820c0a0d0cbb301d303a457981a11776078c5ba8247176e1a7c19a82e8848f03a457981e316ea053c0d08bbb066a1c3c00380b313f1078e12381e316ae06845dd870f01d227e47728594848f0684074807303f1078e0d080e9281607e20d0c1e303420a941638247054a27e40d081e3176e03a4579940b1dd10b1e80c8e4c854b06840f18bb728be2e14152829325122d5a152d45f170a078c0748af303ae4bd417641a181d22bcc0d08ba116ea053c0f18bb703ae13c440d875d054a3b94a0c8a7c854b06845d08b7501d22bcca2f8a7d262e2e120d0cb7503c62edc1528b8528be27e40748af30e862d5c47a881910160bbc0d08bad27064ac41e88b991ca250c2152c0e915e60cc43e541e381d22bcc53e81e3170a0a945d082ad8e3a4fd2152c1e3170a1c740748af303ae18fc1fd84f310422dd20f1c0e914fa001c4fc8af303ae13b440e875305de4c8c5b341a18d4e131c28d40e981d22e14163805503422d5c15692fc834303a45c281e3058e0a945db805508ae2eea074c0e913f20b1c1528bb7034202346f942c7854a01545dd82c701d227e41778a7d16ce04bc48b42c7976e2e14726829316ae019416342a580aa001ca1189f9170a0a940cf87cb055b24341978f0103964ad415b80bf1cb6261a152d423048f37fc5c2420faaa61bcc27641f995e62e145dd93571765071653d8a7d0ada29d20add6230b8d049e0ad82b110f1038e09186b481ab16bc46a402d80ca038c04088c301aa018406e80db04723a44080816d04be049c165802c824f0204081888d0a2614641f183e1109a12dc0e6848d2d663fd48a6410181b6)) (q (ReplayFast.packedGroup 6 0x12c7c140db8f3a021a06cc5ed0482582404740c99fba3a2c7d440358456021c4598034810f03742f680c901b640bc0438fb704720cf2064c0c901b25aac7db40db81fa099406d80c901b2055207ec0fd198240ba07ec08d01fa006c06c835d06860d6c45380c500ee2314a1440fd81b6032407e82f512c904b61a7825e81fb032406d88b706ea006c73b91cb0456472488080fd223204b43ac825b205d04b6064805301b20e6403340fd99f20386134879481b7032400d94e3083639dc04740c98036032406e91c90bda39dc04782332199032606d801b05f6032406ed0091f6d036e04390cd04ce08ac8e585311f6e46dc00d90090fba472405f8e772a62440206cc0d91f6e036c0ca801b219a021c1159009239208043b88799018e09848e5902f0366022c63740d99f6e43340f790cd24ca360c469824e810f01947db4083a01203fc0a0406383b604bca0283d480c3442c1f59104802303f40fb821b00ca018403180d901c2020c1de808b075a169c64980231106040c09c849b010e53a425781af075a019403080d900c6022c2d381f71926021c257821b201214fc4438010810f03640fb806500c6018401180e10206244412984c081070e7412e81f700ca018403180dd01b2038404181bf02b222a40b2842509aa005c083408380ca0bfc032839d000e020c450855b010e037400e968e810f001c04188a10df20e742ad808704ba019403180dd29d22fec096849103cd04b6a7380648107256c043839d04ba086c032806101b2038400b94db091214340968ced04de11b449180830d6a30ca137c47912462402043c1f700ca03640708103108a021c49584851246253212ec0dd186d094e06c86f90fba0a1a10dc2cd0efd083e0eb8896818b03145e58295018a313a0f9cb2f13b60a7458f41e585b249b20bbc3a304c904463d68abd155a2b140bb8110838f14c46fc418395fe2be443d8b0082570e04829411595d20a344ec40ff8d1a11d41a2811504e6143c28985510f6203fc09596b306da4514439412b8d1a03fc16681152012099404f878d01ae0f3207fc2cd022a1544289868d04e6143c3d885570aa60d1429c81e5084217a41ce826b00560ca4a1881870586182c132825f0f1a03fc9ec81830372071c9f1812a83cb04542a885130d1a09cc28787b10aae11d4439825f05862ce20dec7032559000623180008367094c13041ad906606a620e8872831b08ec9e2817386ba061a0a8c6991fdd02ae0a880ab011e06cc56781a9191a0bbc61a8ccf205233220a8c1bd166a33240d98a43015605cc0e993cb109102ae0c682ff199e06b43e187a90f8e2b3c1b281b3148606f459a81d302a20bc461a812f015603420d6c71706ea06cc52181bd166a074c2a6950306f234740d68cd0837b2b3c02a8cd1037a323438881b30352023c66494cd103a1d4c45282f1186906f617e849c836706cc0398c251685042e0a78395268a042a0d9d45f191a2b3c0ed8cc90e3a37fc27987cb061e207419782ff05e2333c0a18c34835b4a247b341a994860a5c6ff8cc8833b02540c940ab8156063617d8c8c815706a40d68a4301520b1c0558cbd284e3184a188205269a090c0c68b3506620b84b0b82ff199d063602a82fb19a23234388833305c20de20a8c14f02a23184663834311e25b2437e8c3482e70bf41874155ad56278a0a6c733062d04b610b94308257378c181412798363e2a090cb81031a2d4a08fc49b002e520a08dc5d117ae277a082c34b10e903de0e081b50926041416940e388d21362064c0bf026902e609a8b9316f22e34061938d06e21f2a059cf751f3d024e81782611312022c2d380e6811f02cc5b2808f01c60682047ca7b01662d94097808f05fa2e0c049952914f502ce0478bb105de06ca047c0b315e2024c05c80c917060ccc5b9808f024e0e4c0de408f94f62d9409780c901262e0c1998b730e2202cc578821b011e02e44fb96792cfa1d441c982910f4e200c0e592b5049a4b4c07b8d41038e200437b848f174d032604980b913ee29ec0ec808f173e0bf40d082ef01922d92071c093017227dc53d81d9011e2e7c064c173176102ce0498a7b011e2e7c059833717060bbc5b295b505fa0682059c08f173e29ec05c89f72ae22ec2049c09317062ee402a8af114f6023c5cf82ad1761024e17e81a117720154578808f173e2ec453d871527e9023e53d8bb1011e2ee40599447103a21643a980c90126068438780b913ee4f3c5b982ef067e2d9432682a30cfe1c12064c0b3011e2ee486c8bb0816729ec5788bb1011e2ee438780b913ee02cc5b2812f276902ce0598b831762023c5dc80b9144e2dcc093839303e502ce04981a11762023c5dc8a7b0246032440e87a910b202cc1778b6481671934a9d8675054e186474a4093811e2ee405c89f71762078494e881b104a1d743e4809315e250445b982fd1706038c93b8bab01a60e4a049c2fd170602e421089f7176207840478bb9253a20743a98a7b00da22947ec8b6508da11ac1ad8e9505623db47d4408f8172023c03682e4811f2ec40478637099a02e457884c71756054404989f7012a0d5c186806d08421a94790929700964a9a049caf1017227dc5c1871d01660cbc5bf95e4811f29ec05c89f7176206845f9881d0ea6242c03684212cf253bc7ad812d0256023c04988ce81c7) (q (ReplayFast.packedGroup 6 0x51d46518ab5164a511c40e8897189e0d0c17f82f11942050c6114021801204a4003802105ba01440348ca3156a2c94a23881d0f52083c6278343049a072c9e882a70562081416d8c2280d301a403cc7cb001101a6028802105ba04a40038b1b211a4e3a028c0690252008416e9475001200441ce85cf271e01442b88f8f060a1754188905480a301a40048dff00a101a601082dd001204a414c80690bb215c41ce8c81163e173c3f7938f188d01a614c805180420b740348051194a0024003802105ba1d1c094947509e620743a98ab92aea0bcc613406980a204a401082dd28ea00242d793c90dce16cc99d938f060a03f40d34051801215bc03c856f00420b741338009025201a414c8ab912fe260c59494cf0db61ab440e88190a5a1d4c42c87af00a21b9432386490b561dac3dc884b0c561b84099939d0676025c048817124c60532034c56f28ea385c42387ed15710086004812900d200840398e170e3251d4279881d103e2164421811102420a3c5f181458ade01e2090c1110242115c5f141218ade01443748300822332941758be48043044409482fd28ea002403487190456001c279881f1086048414c87e3004204d2090c00900d21c6409482fd28ea13cc40f8843022237fc090802119020bcc0a240218e32008454293f50415051638c947509e6207c421881d0ea637fc0a2845717b105160108a852aea2ef2090ca5f15f21a0c58f411182520bf4a3a800900d21c64115800709e620743a9812105322504088813482430024034871902520bf4a3a84f3104a1f2440f884320d60484542802102b1048600480690e3204a417e947509e620943e4906b103a1d4c0888bd908ae3202088c68326f212445ee406980d202de34c808880d301cc003822b001223ac094801100d202dc0888ca107ee1b6c0b293f682234d5c5a087e304ad02de6518ce5180a0a2c12b4069800e299c56f935715690026039800880b33d8c0aa8f8f25ba08b47b84009828a016405b80691702327c63d85af0ae219ac094800900223fac7df8fef09aa03fc211868503323fcc1e38f63094212ac7f240fd802215c40a8406980b2051407e8bb5022201a456d9431196a081411b406980b203f45da8145053202dc094947500d2330a088c05901fa2ed40a28adb05a21f1442180b71802040c3d940fd80b20514094800702222bbc19b80fd2022048207ec0590252044457795030f82213c19b814501fa034c4688ba881fb054c02c811102522bbc0a28d2716e236bc121934d01f9054e02c812902222bbca8187bf0f5e0514a3a80072bc62fc45b893bf0486098404680d482230514094947502220a64008818b0bbd04462d7814480d316dc03481038aca022205bc1450252016405b8103170232742b78011000e164c2d78fee820704a40a28059016e040c14c8aef03f2540c3e187c510b2210c5c681391a4616bc0b14103a8ea001c081806902723962081d47520d61b9c2d985b902062ffc9c7936318d6090c6d78b3c8207203c4f88b8c816f2ed459f8c9f19c60a64407887e80b304a405b8059167d02de0a2805902060bfc05b410382522c8ca3a800715fe56442dc85e080b30bfc05b8015845604a4a3a80090022050430c82cd01fe0b3c16194e104ca097c12089e302da037c00a888d00b22494123801d12ea13147998f8302ce044c088401580220504166826504be0b0c0b680ff13c6090417880152b82091a05bc0070e56051409480090022099c05b867b0dc631b40a082cd01fe0b3c132825f048208c406f827f042a2cdc081863b110e190426c820b23562e2a01fc255007d0516094800719c22cec64d8337028a001c56b82ff05e2337caab8c3c828b001c6708c9b02522cec04795030f7e1ebc0a295e7000e04a459d8bf118d24efc1218560828b001c0948b3b19c22b5ca8187c30ea6051445282f3187905160038ad7011e04a459d81d10022337c47b8153028a059630c810d10a9052e1668140825300442c3408980220bfc2c382fd02ca002400380890836023c0a5869102523f240ca899312861abc3f195e30d82083c0c241959f0636520a5c14b0752004417f80070112106c04782fd0b0e51d40b2869105e6065435787e32bc6250438684f326ae20745ae88052ae607d42488650832b106ca3a8011000e3e3c7c881950e8e13cc6ff881d170e29cc57488050d8235340fa8491071d065600390108297022420d801105fe161c17e816527a20f04121824d092202c448287cb0295022617f808905e62192044c2ff032a02dc00886910d2e0bcc5f88089037e06dca2880590d420b9c321862905a502260ca94a7073a0bcc3438697001239442e78e9901121b4449c8449096a09941838350832b0bfc34b868705e63b8411095f50a1a004c02c8c63073a0ca449c418580320d0c2d14165abde05941e7835d0da2097c3c6831282cb059424883090e3e1724af78007086e30dc45086a5252d0596af7871f0c721ae4b2f80550d9a06120accac514c22ab49ab8abe81fb37fc53c80fd17290026039801108ea002424e811f03c50026004801108ea05040038159011e04ec4cd400985e6004423a814100960e74a748d590012002c2818505044e039a0acc2f3002211d40a0813b024e53a46ac80090a06070a0aac18b1fdd04e62b68571034103f60ed81a481bb) (ReplayFast.packedGroup 6 0xd62e2818d19fd003e00780790106022401a8b1f06b601a201ac00f00f2020c01a813517e2311c0448a2500e60244640835d00d102460ec8354811301e417f885e810701e4178885e80f30bbc17e82fb00f206845af8a75025e518c5c6407985f601cc17e829b0b2628e420d856f040a0bbc50989c3233e28d2039c00f18fa04b40078c7d05f62e3c17e8593196e01cc65c805506ae2cbc4d98cb115824fd405592bf036e106c177863f07ea21941d594f080e7003c63e82fb171e0bf42c98cb700e632c416482ef158230b40aa86c10f0d01ce0078c7d05f62e3c1f9940b18ae090c03c80730f6901e634f8315035632c4ab48ac080e7003c63e82fd196e4a2c65894cf1581003e1ba800f053a01e4039808310be0bfc1d2803505e2555c616408386660cc465c8055165d003e007808317e22872041c375010607cc0488a37012e023404480d5147502261ba808303e6053c1988035012228dc42f800f06ca0d7417882ff18ce284c04487c7025e0b7c06882a7014e092a04bc097186e28ea04bc375010607cc04888971469020e1ba885f001e1b2404180971439020e76180a30105025e51b8055147616bc048869f06661e8a048c37503b600d2044c375074a0954086885f001e1b24041808900e6077c14e8c2d012207cc198814f2c2e1f1c3b0809502f102460868055024632e401a88bd14650226364800f06ea217c12a8083074a284c50e808913b6015451d952500690226364800f06ea217c12a8083143a0e9432695e103aa0cc4b0b87c30f7e1d4c04485ff023a00d4519812f273902262d98149113228ea041c24d0686057c0e480ba80f30d0c37a800e80e7311c14e8c5680a30bec09a85c500560bc417f85eb0bda1974338870917e204d41ce9431269a0814121805106b601a40398cb3185632d455f886d18a901ce0398079043a51e46058333186101e662c87f1197501ce55187f1158901a663d8c1718fe087455640518cee22c42794035955a2b0414e89c280631b040e340219fbe114c79f4015801200c40438021002a507c22d8009010e528c29e8523283e112ca638051002e4854004803501b63bb487281ff0eda07b49059213242e478c1c68e090bee151c75a4051801259040434015802a00860048021006300c40328239072e22cc028806901360404004801b2012031c748816d03de439c85a9033217243a40708c7680d30284004802d183901461cb800900ca49946c182650472576c1309291205e38140458813063229044224031801200c402882cd1f510146004801b1fb24a940188007065e097c4098fd701fe0b3cb048f3f089e11ac0554031801203940048fdf013e0284039809b1eb600c47ee806900364a940288fd700f23cfc1628f990212128454994af0cd6127c23d81bd07c60c24139841b01b101e62fb803101e204241a684a080a300240284073801211342298fd72bfa3cfa034cfdd1fbe14dc0188fa90192080c3b9883d202a3f5c034844b08a633c479f40698a6e00c41018773107a40547eb83e71f961f5443e84f91fb213fc33591bf038e09cc4f24051a54a06447ec40218096021a00ac00901c900461ce84d5191100260048d5100120d7400a80090dba004405b959710a900560088141001200441ae826504be035c1ce95ef01fe22d416189e3126e224a004c06900420994003839d0012004406b82fb02820bfc167872b002a173c028400980d20084132809f04be037c06b82fb000e00241ce94310b9e0854733864305a60bfc39580518c1e221c320883880130084041806900420994008812904be090c17d947500a20024003814104820bfc4f182c3040a24dc2788247103216cc00e878f04ea060a010c073011204a4010807914ae01cc17e800900a21c640488199299a4e3c40d80b1109e2b9a048caf528ea001c3f1845715c501e6048856500f10246044807280f301cc17e802101222e1c094947500a2025c5f880b100f1025e5c38b590d5e23ea048c00901220cdca23881f108604a403982fd28ea014438c85af2c1a1b9c08185dc8123008403982fd001201441ce85af0fde2dac04885cf271d024603982fd004200245398051169616e4081880880e701a400480510e32008409480e90122025c039947515d22de42d788ed0fde16cc2dc8b6b271e2d2a04bcb8715ea29fc17781d7299e163c5b4409180420024074806900a204a41ba809114fe39f4a3c94cf0d5e02c440e81cb0ea61ea442c82b100c62da2048c3750042002407480690252001c04880b1066e295c12b94cf0fc620740e587530f522164158806315c902460108009025251e45654069865e04a41a79475012e0024028834300d2525c048409780d20cbc0108009012e51e453f40978022052a048c09128f22aaa048d47926ae2972034c34f02520d0c197800900a200840348b1318a62dac0088b5b0c320502034c34f012200240288719157201a465294cf103a21640108b87190215b4a0a82f1184d0246094834f28ea0cbc004949700a101a60348129069e51d41a1802100120bfc5c38b6b112e2ba2034c32f00f10146004805100d20cbc3e5406980a20084003808f05f60024094806916361f2a034c021000e023c0088141058603fc17f825f02521b8cb6489e3126e13547c5801d1141014600480070042023c17d87470252)))) (q (q (ReplayFast.packedGroup 6 0x2dc05681b08443096c1568801054a088404f832f06ba06c4048834f039506c644880b7073a30cc0cb80d7034206c412242ad80960a94156822104b60cbc05f80b7073a02b40cb934d01ae068412282af868606c2110c065054a106c04f825b036e012c166853f1e1e54f405b839d032e4d346d28220855b003c152407584b606dc34c94b300ea2004a5882bf1bc90a9615280651e9d0a9602582cb00ca027c166934100ca036e6978f8f1e663e047c881e507ce1db400d8f850fea02dc22180ad1f12135407884f4813f019412d832f06860b34165834f01b63e2c03281b700963d0c04f81271d0a4dec133934d04e63de47f6914521a21e6c7e7409f80ca597c0d08fd9054a06c404f8244836357c43e584ef170e2ba40d88b6a854b03949a681ca81b71a640cb834f0096096c15281cb269a105c06d42a581a2453200ac015055d01ce00a807282ef00540bb42a3802a4c4a08ac0150229031600a80c4805f0054017411b802a046a0d6c015035902f600a80bc819303243454295802a0e22117c0c9045d0a260648e5a850f00542de4245802a091213fc015051106ee00a81ba831300540c4426f802a1d52135c0150e5909a600a86d2816b005405a425d802a287a03bc01500ed094e00a864e849f0054871424d8192411a125c0150ce1091e00a85d0846f00547fc422d802a229a113c0151135087e00a8a18843703246d4420d802a2f9a105c0151019080e00a8bd683f300545a641f7802a316a0fac01519ad07ce00a89d683df00544b941eb802a25ba0f3c0c912ad078e064866883bf005450841d9802a27720ebc0c90979075600a9392803f005400f41d1802a5aa20e5c015072507260649646838f005444541c3802a34720dec01524b506de00a8444835f005430e41ab802a26b20d4c0152465069600a9208833300546c741958192215a052c0150149064600a81ea831b00544e3418b802a27320c3c01513fd019e00a8066804703240114185802a27ca0c1c01513cd05ee00a89d282f300544f64171802a28820b6c0151435059600a89ea82c700544df415f819214820acc01513a9054e00a89fc82a30054507414d802a28020a5c0151411052600a89c4828f00544e84141802a28b209ac01513e904b600a89b88253005450a4125802a281a091c0151375048600a8a0c823f00544e5411d802a26f2088c015139d042600a89fa8207005452a4101802a276207ec01513c103e600a89b681ef005452940f3802a282a075c015138103a600a8a2e81cb005420e40e1802a293a06fc0151391036e400806c81b300540d440d78b865b62068c015032e1082066c01500ee229ca14820f0189032600a86c8818f05a4268863f01ed030e00a8ea68013099400480011f523d4c7d88f7f00963e8c44083e71f4a22447d340098012065c06140099f52030c13293331f461e347d882731ea600241f38fad1f4e11244268c83252e09ac7d58231093e1bb47d940c3816e3ea205dc0ff05a502e60038078816705ec1a98186815b05cc0bd405facc6017a038c0b31f2501a6038942300d22ab403480712846005451280b918f6003c02a8c810e1e03cca25407185de00540348b1f144a003c4248069155a31ec924881f299e0bcc63f4069801e00541ba8069017602b451a807124921f141be82f311dd02ee0348015146a0ebc00782f31966188c3e387450a3e0332038c00f10922cb2034c00f1bfd001e00382e905fe32ec034800f01d62b12003c0bb00d21c44003800f018602340638bf11bfe003c03840c780d202ec063800f01a20ccc06440d180d21c44015822b0ba6003c1bb9133000242ec3df852511f21dbc39885790a8a150c0a480c99bfe3152063c2e900d20dd4007835b08fd030e174806906ea003c90d847e817701a4003800f066e49dc9ab87c711e628d2034c2e905f602ec58f8007144a32040078069065e0b5c63d406985f60bfc03440bb85f60bfc1ad806985e201a205cc1d9155901e603c80b780121082050d4e3118238ea04cc11f093900068d980992332469c1f68001204502668d991af29d2356404c91ad041a03ea000c397236603ec8d7800111220282000c009236646bc07d8081190608c429780b7000246d205bd1592191000600091ad01e2113c05b8c1f1f5d02de0b5898081430a1400c409fa69a025a04dd431012d013e02794f0812f0e740484093a17e1134229909c8123011c2f64089ad36383c41d4031840600c43b984ff0715020e790808901060e5c11c8092811301947904083a04e020ca0f8f208107409c234903a80f3003c00d407381020492036c0bf001d013629a804c80a314d41bd4035928e484a007c015001e014401a87291a05014605e800f00a200d417782fd069e087c43b8073030e4b7407f9333001e0144039803500da0be478d807900b2020c11691591ee5020e7a58f65175e1b040a340799f6645647a94073801e00d434a834f046900d6048800f00a204d401a807917e20224039808313dd02461ad800f026a00d4007805104ca028c3c68091026a171436482350bda175c1ce8da3018602e44b08126806b503401a89428123003c02880648113003c0288a35171a0a5c63d4083801e0144041829715d64f3c5b6408392d62c7a03cc00f00a22e4c6408297147501ce07c829718f62c7c62393cf1901) (q (ReplayFast.packedGroup 6 0x45c0aa826f0d8224ec76d8126810300d402d800900b201f4010830280ff36445d1815e80fb09943c6825f28c21ca4b6c82ef0b8202bcae982c3056e0ae429f813c80b3004c01081cb03d60164147828d03160bbc1344059844e00d40e5821f004207ac177821d01690026036807f006a1e3413281d5006a03fc010808105a60a9c13280ad04be004c04294b904460c8403e83750e524f8c16481cf01b20a34004805901ba1b04068809101c10376abd8f6481b3068406c80918aca02446cb85e70c8a0f1a06cc13514f20c7c5b1407d810a03fc010803504be01f413240b3802600840d0819f051603a2042c02104e50206b0d92dc807b00f40e6407f806a0084036825f2846486c02280ff04e601f612494b880db00842c9405f821e123a02dc03500b500b623580ca8027004c0a5801300da00d4016807d02a100b60108013001e00b401a805f1932048438a857320360bbc091814d04960f4c004925f058e0ccc09281870cce02848b6405f8042004c090800f0e2a00b42b9806d02a61934a0a885d2516511c0ac9423110a0532009c06d005a00d40108081002602cc1778265011a003c02f8c07151e55b45e3405f8aba53bc5404013805a004c206841b0102078414b80350042097c3c6800f04e61e2c12c8d470949004e0408021006a004c96e82ef033e1c54016829701fe0b8c169810d27ee01fa009c06d005a00d4b3180d90e52508c9f196d900be06d404285bf002606dcaee40d9810200840cf871500da538c0168297006a003c68585730e4229c4137881d0fc2201cab082c7072e019444f846b1fd10206036802d006a00841228bff0166508c0328a8b1802046c004870b05de2f0c02c864d025e1b04a8b406d805a01b4783814a80db00840f5802d00da0a6c546808104d101b6016802103d603cc091806d02a6020617781ca80db15bc496402d96a6060c01a8021034200b40368227043a0bbc4be406d8e2a060c0f080b3284629b45ac8ae30d8620741778143168d00b606c8ae3010201b40e58b53005a598c5a58a6d2ada51e45a383332b2a2d22016c08100da2d2c5a980210342060c607881d10b21d4c0f080350aca1a8c5a38a6d28f204c436d83d3066600b430c82c71eee2d2206cc08100da2d2c9ab8b528103072c01a807d82e6261201ac07d006a02040a780d90306074c1a7835d1696067403640d9869e00d404080dd01b20a441ae826e810301f41a7835b010100d61a7807d068600d206ec34f01b2008403e81a1052229cc7b4824481b301f41a7835b06ba082a03ec34f06b60d0c1ae80d901ba0a5c57c826f00fa2f2a06ec0d906ba0d6c0ac8151029a540c3e3928b288e052a06cc35b05160454146835d04de09141a1820f02d903560b98cfe81a303a4059810280af1a7c1b587af00ae09b49df408195c62ba4148817a80db2e1c5ac8291021100d65b58b4905220592016c6ab030900860cb802105fa072a010c06d243601141ad82f3032e0bf402a825300ca1a4434c8035001e227c43283c12862106c269849105260084016406d85fa065c068808f0102007c06a80b70d3200d40cb806d29ae044c18784910781035612a82cb05460992068c699006a106c179886501a201b201ac035032e4f1201ac2fd032e02dc0cb80d500ca00d41658176806b007ca9e808f29ae0204089830f08d200d206ac04b24350336040808e8127024c04340c9a40a04d2040c17b053a2ba203fc0eb051a2a1203ed3cf121d01ee001825e80eb09f4443406b8c7e18e424c805500d501c61cf82d9025501ae001825f00ea06dc31f86310c7a03fc056800300fe19f403886cb0d9e0ad40f3866704a2169c03584d100f64afc0da839080f7072c00a40718c7e0e9c0568003058618c431e81ad00e224dc97c80b711c101d631f83a7058618c431e80ff015a000c07a86a911c65b24193810503d206fc12683ad0192086c4a781c90b960ad406c4071816e21ca035c1bb0f1a097c435824080070d6c03a80b9000601ac06180750482096c06e82f11ef501ae001807500560052001c35d069e000a016c0e5010d000e0018033004a012c03a82cb04b60cbc1a182bf059a00b4015823b019a4d34140833d0506070406c86f9153d00b668b82f105fe08ac0db808d04820814016934d13c6033400e82290bd6150441c8709000e112c4c88f570cca264c0388fc9259a20440f8859b259203bc2fc876d0b3a1dac326949912e24cc4758402d873a003c7bd8ea480070d0c0528075000600b417889b103221fea016c37f05ea26c43fd4003814a0884166802d00960b2c16c81ed00ea08ac68b81ff0eda1dbc398834f0096345c03a82ff010201f403d825b036e0cbc04682bf05e251d41b3806b044a082403b822d018a06bc0e381a901aa1c2c34f814f270e05fc1cd86bb025e064c2d680030bf225dc3b542098e0209ac37f86f90c2e082421a84d681ab01dc11680d5018909ae3138887047614fa112c08101b24d34066406b8456174c9a7802b2cc608944f19399045213542a0806b019615e2110c075014a020403e804b21a208840159663153d08860db8067016e3d6a04fcb0d164a299ca4c8b4080eb0d741a78221278a02440cb8075054a027c12d832f011a0e74007934d048a1f2c15683431b4a09ac3c595a302d90ab619782af034101d603a82208363) (ReplayFast.packedGroup 6 0x40a04043800203f201fc001194100f60008c028077000407b4039800203ca01ac00117a500ce0008bfc805f0004580402d80022f12014c0011569009e0008ade804b000465140178002310a006c0011809002e1ae8081004e002c0068033007600e4051821107ea18fc01487090e460644181836f0336088c0b4803d014e0234015841b004a36e40678016804b0094004402b80024f12014c2d30dae1a9435493212c36097c12c8025a8620092013c0550545009600080e5255a4a9a011c02300020094592829701f9009614d82990201008e00080cc802b00040364011800202da003c01500030044011800711fa0094000809701ae343c0144025804a04ec0234025800e23f4011c0250b86008c01387250bd5009e012802301ae009c000802981320c0a013c0250046009c1fe80d70022001c000830300d20efc6d28302804f17b4011c047027600440038265004e0d740114027800e00fa011c027000e011c1328001004a1a64466827307fa098404583ad03c651bc014896906fe008a014c047000e09841d680270dee19141328699027603fc2b280011efa0d3c1658307125e23240ec838f166205bc0be4027800e011c13286990bd200941fe85c3078e098404583ad063a12d46968e20804b001c31940238d0e2f4200bc1791bfe04d2008c00100c9001e0008065032e127400380110bd2179c999819701fe000422588cd04e6005c004800304be52e405e82d304460adc19083c7168a09e49f280db1e9d005e0018235000d004602380078bda065c000800703125b641818191031e025c025849d2a56008c0228003037206d424d825f075a104c02e8481026e0a22003c5ed032e126c24e800100220c0c09f87fb0006025c1438007002e05846d24017814600049fc8017174a028406040078006012c2f68197000202b401280271f5a02c40038f8a804f00040cb8303012e02b46d28891067230ccb0e80b1063650c40d840258002049c19c961d0835008e24d946f2abe0ff41dd81d6802f055c144401180064f8a003c00117e20022000c001032e1272000c0110002011401c82cb054500060088001000e069403d80c30066008c15981970056598c04b81890936010c82683ac800f08dc000c011009600441598001005608ac2e980171a6e009400180071f063e3c7bf889108d63e147c8859901123d3a012c017012e00b41d940178022065c554802b000e025c00b8c870196001c0158011000600644c985d3089605d422c8fc9004e029401280311ead009e0cb802b28c2017c24d40178566004404b802b07fa101400b80a3013a009c4b084c9047a278a013c16b08961e7c1158635048243444ae9056802f025c159840507fa00440cb800300562aa443780ad011a000411585d3002e009401390d102ba08043b887990052099c9c682a1034e31b4a77835e805300ac4f1402780560044b3180ad0566065c437809707fa005c1208309004a000c225808d000208ac2e984d5273210cc0b3817513c6099c013835f034e31b4a7781f2804f3d4c1188fab1f660aa414f401780060a8a008c0270c3e00a4159826104a209940158241042e005c32e8097059a126c90d86bd045e004474c4029804e08e404d4017802e009c30f826500560d6c32e94612cc6025c74c957701c651bc89f4027804e00a47c7802f161e00a401383eb1f0900be01480271e3100b6159802b07fa3e0c05c402985fe00ac55485eb0e1233fc437802705e209041258205243609841328243065e0d0c016802904ba13cc3e581df14be2ae49ca8aa0805b00d43e5802c805300ac4378aa90bd61c2467f8049005200bc0ef9499025100be1b3824b005e02a46108b23189a327c097869f0215012612584f30f96207440c81df0f521e3c054827b0dd24f7c5848b05184d00d65ef8a8517c630445de402f8f960a44016c25d17865264014c27f17fd009e0138037199600a2013c261004e169c0144027805a184c0159461020e009c0338053009d009e083802d04ca0b2c013802b0c6a486c15f80070c2633fc000822b03f6259c100876d0eee1fd426a849f09b2112c0f684a31866205416a88cb0fe613dc2cb94a904c6159c2be8769070e46f2016c5c3012d00a60d28c628003000401585ed005203ec016802f03a20984a1680d501c500be0158001005203ec016802f04ca097c62493b0805f000c90d402d805600bc7f44001805600a407d96630bda00bc2e980b9048208647ab8035000601cc9c5800100e21bec2258031005a3f2201ac0b9005600bc2f6802901f6090410c8c7507da3ef2017c029005608e42f6966328c2025c0c48d0f0df600d401980fb093600bc712846b0a7e172c1fe94f1037e098403e8e04806b126c01781a50312019c0ca805d00865394a78946f075a01ec712402f834a00dc0ca829480530214015915f2cc617b411c910d21e208ac0c486fb24520a14825802903da5904017845908d6476c8579225245e0e1c0c0803501e201343b680491bed02160158fee81030bfc04086390b02008400a4081804230ec00a407f82b6071203ec34300fd016e0f780c880b314cc80a404d88a2254200ec01d001100d649a804c8027045c7bf40098012016402d803504ca023403e80b3002610fc0fc94ef0489004e040901b006a016c004805900fa261400980210516))) (q (ReplayFast.packedGroup 6 0x60008019002d004e05e80110026006417f800f1db63f6200cc00b00060b4a00bc00f0045004e00b83ed0025005e0108001817a012c04e800f00323d1c0038241040a0bc417f82fb04ca0cbc90d8c371fd6004423496090002006c00b40198032003c04e80268033012c132809d001e090410282f105fe0bec19780070bb2486c61b82610686000400b82430076006400e8469003751d404c801b02260d6401f80a1005100760088f3e8033003c04a8f2480270044041400b8016012c35e400b803a08ac0158019003a08ac005801317e25322009c00f003a32a415f801302aa0b0c49d86c10582345c0f28773107a01641158f41004a08cc7f1401d80120bc400c8bf129920afc132801d047650c41618d1705fe0b040078097057a03b40cc816b073a024c6df8f3e803b00740044025804a00b200ec01917e2003c00c82c30a7e090410a82c1057e09943c6825f0c0e01d413e82bb0c1e0a2403c800f04260bfc17d883900ba064424d897b003a131c06381cc80330064022400b85c6002a016c00f0faa32a40044025801e00ac7c192af0015006603c82ff05560b0c15f82a705e20bec17f800f058201c4016800f13c63e0c7e48993003200942ec8030805b159415382f105f60bfc003802580da019c03e806f063e01ca011c011252500860088086801f004400780371166002411c9009034a093c6c494a30082014428281fd0eda1de4025826101ce318c4198267133a020c7558060803f51d4006806d00fa019c03b808b013604bc326870b00ae377a00dc06d00fa019c03b808b2b6a01ea007c8b300124024002c011034a001c11c800f000a014c0d5902d0366039a00ac22b009e0a5c14c921b04ca0d0c61b803a8017106c004c0650012008400a800f013e009a004c00905fa019402180788013006c027800b03b6007c04784f1104a1f24027875720d61f2c00481f7069207d200fc08f00b6001a005c055003e0d4c3918023001601ac2da402387f2007e1ae80810036013c0d08055011e0c0c0348c370f1a02340ea800b0446022400f82570266008a00fc08f00b636e200dc01f05fa068403f801f011e29e400d8bf3103a216438c941505de29ba00fc01f000d0036012800d01462f7a006c00d004b0094017400d8296003414e8006801b00b40068033004b0d74012402d806600d4016402f806a00f4017403585fe0112017c02d180d0096040802f0072028c024835d004900be1ba802f00ce37fa017c039005e1e84023402fa8f21e8402a802f066200d201ec0a3005a2f940458257152100e6090802d02a20114178815306ba087400d402d809a00b401c85af024213c441287c9007a05643f781870686017c177801b04e2054a02fc02d029a021493b403d805a00e4278881d0e1e0d6c090804505e2006c0a18152805b011417d802d17c61e8401e402d805a028c02f804704ae012202fc0a300c6029402f40639bfe00b602282fb014e01b4024804517e651e440e832f0ea61ea442c806305e200b2053c29d00be011417d80a586b6009202fc05f1606028c0178af92016095c52c4085808a019c44b809b06860bc403e821d00d9017e0228095118a017c042829d014a0bec03340a5808a029417d804517960d0c13882f100f9029654280a385f60112042c03d006b00d4022834305e200b410e804680bf1c3c042404d83c2077400d40458012001a021c09f00be3e3201dc043009a00ec9088044813b04ec73894c71fb1013e02780918042001a042c1e106c1013e032809100be009e0088fda804b2f8c54281a3043a2d2c1788bbc803b122400880be8037009c0a3804f023e1c6401280df0022006c04e840f029216dc253928902c5006e00d80eb023e01b46ff401b8022009c0a380a301f2091c027811f09e220643f5802501be0bf41ab88df0372006c12f83ad010a048c00e92b70fca0522042c025004e051c1ab825f075a004405180f9048e013c08f84f11032202c06f940b081e058c9588148804f013c05180250d6e16bc26a8026804b047c0528025028e021405180f9288e20643c7804f0406029c0b183410d66059c195824311e2047417d804f024616e40968009040e09d2053d4471036213c3ae88190f5e1a7c19a928f070a4b54153810d0c320d3c1694085814603e4075806d12310096012818d010a0bf40534085823e00940c680a501d601b4053808525f9029e1c18110814b02940a3835d01a6058c05380eb0e460fe403588d8814f028c07c8247023e013c278881b0eba09dc70e40a5823e028c10180f901a6225c0b140a3814601540a340a381460bf4088804f023e0bec0a2812c8147013c2d780eb0146206c42787b702c60d2402781230b7201b408f824b0621028e027811f049613c2050c5bb06c50216197808080d301ac132402780224852012c4c711d1005e0458025010a009c00b8bf100d2555a01fc62106b2568401f409f8272023a04ec3ad02310006000809e80f3000403c409b8002031204cc0010155023e000808e80ff000403f4077800201da04bc0011cd5024600083f681170004116408980020a4a042c0010419007e000801e80fb00040e3407b8002070a039c001037901b600081ae80d3000458d4067800206a202fc0010b250176000872a809f00040c5404d800205c2024c00117c1011e0008a8c808b) (q (ReplayFast.packedGroup 2 0x2001c00d000a00dc11c800729d2000a003c04b04ca0d0c90d800f186e0bec1788007001600241ce400f85fe0242006c0110001002e133801e801350c4006400180023d6a001d0e50003002c05e8001000602ec00780110ef5000e0038003069e098412180148003002405e800f0002004c17f8edb1fd5) (ReplayFast.packedGroup 0 0x8065001900060088003047e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35916 : (runProg 6 (evenMask 217) (s35916,get4 s35916 0) p35916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h38 h40 h46 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35916 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R Z6899 u118 118),(R u1 Z8 1)⟩,⟨(R Z888 u26 26),Z4802,(R (R Z7813 u46 46) u118 118),(R Z888 u26 26)⟩,⟨Z2007,(R Z5505 u112 112),Z2007,Z2007⟩,⟨(R u49 Z2930 49),(R Z6266 u40 40),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3922,(R Z7124 u46 46),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z4953 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2217 108),(R Z5716 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u92 Z3101 92),(R Z6542 u40 40),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4234,(R Z7355 u40 40),(R u65 Z446 65)⟩,⟨(R u92 Z1438 92),Z5099,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u49 Z2524 49),(R (R Z5963 u4 4) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R (R Z6696 u46 46) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4550,(R Z7615 u40 40),(R Z696 u46 46)⟩,⟨(R u92 Z1645 92),(R Z5264 u112 112),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2682,Z6099,Z2682,Z2682⟩,⟨Z3512,(R (R Z6796 u4 4) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z6970,(R u65 Z32 65)⟩,⟨Z964,Z4846,(R (R Z7838 u46 46) u118 118),Z964⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5604 u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2977,Z6314,Z2977,Z2977⟩⟩,⟨⟨(R u86 Z287 86),Z4040,(R Z7155 u40 40),(R u86 Z287 86)⟩,⟨(R Z1205 u22 22),(R Z4991 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2312,Z5750,Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z6570,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z503,Z4340,(R Z7471 u40 40),Z503⟩,⟨Z1491,Z5141,Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z5999 u4 4),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R (R Z6724 u4 4) u40 40),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z721,Z4700,Z7709,Z721⟩,⟨(R (R Z1760 u100 100) u102 102),Z5296,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),(R Z6143 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,(R Z6817 u4 4),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R Z7023 u46 46),Z88⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4885 u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2130,Z5650,Z2130,Z2130⟩,⟨(R u90 Z3011 90),(R (R Z6386 u46 46) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4100 u76 76),(R (R Z7223 u46 46) u82 82),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5018 u76 76) u100 100),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2344,(R Z5833 u112 112),Z2344,Z2344⟩,⟨Z3195,(R Z6615 u46 46),Z3195,Z3195⟩⟩,⟨⟨(R Z562 u76 76),(R Z4454 u112 112),(R (R Z7532 u40 40) u88 88),(R Z562 u76 76)⟩,⟨(R u86 Z1528 86),Z5190,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2594,(R Z6025 u4 4),Z2594,Z2594⟩,⟨Z3378,(R Z6742 u4 4),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R Z4740 u76 76),Z7745,(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5436,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6174 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z6847 u4 4),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z173,Z3866,Z7071,Z173⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z4911 u76 76) u100 100),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2167,Z5690,Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z6446,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z397,Z4160,(R Z7269 u82 82),Z397⟩,⟨(R Z1366 u28 28),(R Z5056 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5870 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6646 u40 40) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4516 u100 100),(R (R Z7566 u88 88) u118 118),(R u79 Z657 79)⟩,⟨(R u86 Z1546 86),Z5241,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2636 113),Z6063,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R (R Z6761 u4 4) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z767 15),Z4765,(R Z7769 u40 40),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z5461,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2883 u40 40),(R (R Z6219 u46 46) u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3654,(R (R Z6870 u4 4) u46 46),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z6909 u82 82),(R u65 Z19 65)⟩,⟨Z934,(R Z4809 u112 112),(R Z7817 u118 118),Z934⟩,⟨Z2016,Z5587,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6272,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3982,(R Z7130 u40 40),(R u65 Z238 65)⟩,⟨Z1181,(R Z4959 u76 76),Z1181,Z1181⟩,⟨(R u108 Z2224 108),Z5731,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3108,Z6547,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),Z4242,(R Z7380 u40 40),(R u65 Z452 65)⟩,⟨Z1454,Z5116,Z1454,Z1454⟩,⟨(R u113 Z2528 113),(R Z5968 u4 4),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z6702 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z707,(R (R Z4576 u100 100) u112 112),Z7622,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5269 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2691,Z6110,Z2691,Z2691⟩,⟨Z3521,(R (R Z6800 u4 4) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R Z6997 u46 46),(R u1 Z41 1)⟩,⟨Z969,Z4852,(R (R Z7849 u46 46) u118 118),Z969⟩,⟨Z2104,(R Z5611 u100 100),Z2104,Z2104⟩,⟨(R Z2989 u26 26),(R Z6334 u46 46),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4048,(R Z7167 u46 46),(R u15 Z308 15)⟩,⟨Z1248,(R Z5000 u76 76),Z1248,Z1248⟩,⟨Z2326,(R Z5771 u100 100),Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z6579,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,Z4360,(R Z7500 u88 88),Z512⟩,⟨Z1496,Z5147,Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R Z6006 u4 4),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R (R Z6729 u4 4) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4714 u112 112),(R (R Z7716 u40 40) u118 118),(R u15 Z728 15)⟩,⟨Z1765,(R Z5303 u112 112),Z1765,Z1765⟩,⟨(R Z2750 u118 118),(R Z6154 u46 46),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3575,(R (R Z6832 u4 4) u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R Z7033 u46 46),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z4896,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,Z5655,Z2135,Z2135⟩,⟨(R u63 Z3023 63),(R Z6398 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z374 u4 4),(R Z4112 u76 76),(R Z7245 u82 82),(R Z374 u4 4)⟩,⟨(R u90 Z1324 90),(R Z5034 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2381,(R Z5847 u112 112),Z2381,Z2381⟩,⟨(R Z3203 u46 46),(R Z6623 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),Z4468,(R (R Z7544 u88 88) u118 118),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,⟨(R u86 Z1534 86),Z5210,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2598 49),Z6030,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z6747 u4 4),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R Z4746 u76 76),(R Z7751 u40 40),(R u79 Z752 79)⟩,⟨Z1821,Z5442,Z1821,Z1821⟩,⟨(R u127 Z2847 127),(R Z6190 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R Z6855 u4 4),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3875,(R (R Z7088 u40 40) u88 88),(R Z190 u100 100)⟩,⟨Z1130,(R Z4919 u76 76),Z1130,Z1130⟩,⟨(R u108 Z2173 108),(R Z5702 u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3068,(R Z6507 u40 40),Z3068,Z3068⟩⟩,⟨⟨(R Z404 u88 88),(R Z4176 u112 112),(R (R (R Z7276 u40 40) u82 82) u118 118),(R Z404 u88 88)⟩,⟨(R u92 Z1375 92),Z5062,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5887 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6658 u46 46),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,Z4532,Z7591,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5246,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,Z6071,Z2656,Z2656⟩,⟨Z3465,(R Z6769 u4 4),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z792 79),Z4771,(R Z7781 u40 40),(R u79 Z792 79)⟩,⟨(R u38 Z1931 38),(R (R Z5469 u100 100) u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2902,(R (R Z6226 u82 82) u118 118),Z2902,Z2902⟩,⟨Z3675,(R (R Z6878 u4 4) u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R (R Z6915 u82 82) u118 118),(R u65 Z23 65)⟩,⟨Z940,Z4827,(R Z7822 u40 40),Z940⟩,⟨Z2028,Z5595,Z2028,Z2028⟩,⟨(R u113 Z2955 113),Z6283,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z256 38),Z4006,Z7136,(R u38 Z256 38)⟩,⟨Z1190,(R Z4965 u76 76),Z1190,Z1190⟩,⟨(R u108 Z2271 108),Z5737,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z6556 u46 46),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨Z470,Z4250,Z7413,Z470⟩,⟨Z1469,Z5126,Z1469,Z1469⟩,⟨(R u113 Z2532 113),(R Z5979 u4 4),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R Z6710 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z713,(R Z4636 u112 112),(R Z7632 u118 118),Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5275 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u100 100),Z6130,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3539,(R (R Z6805 u4 4) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7010,(R u1 Z45 1)⟩,⟨Z977,Z4858,Z977,Z977⟩,⟨Z2109,(R Z5616 u100 100),Z2109,Z2109⟩,⟨(R u90 Z2998 90),(R Z6350 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4064 u76 76),Z7171,(R u15 Z320 15)⟩,⟨(R u90 Z1262 90),(R Z5006 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,(R (R Z5783 u100 100) u112 112),Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R Z6594 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4368,(R (R Z7518 u46 46) u88 88),(R u15 Z519 15)⟩,⟨Z1503,(R Z5156 u100 100),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R (R Z6014 u4 4) u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R Z6733 u4 4),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z736 15),Z4722,(R (R Z7728 u46 46) u118 118),(R u15 Z736 15)⟩,⟨Z1785,(R Z5307 u112 112),Z1785,Z1785⟩,⟨(R Z2775 u22 22),Z6159,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3591,(R (R Z6837 u4 4) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R Z7042 u82 82),(R u65 Z117 65)⟩,⟨(R u86 Z1053 86),Z4901,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2146,Z5661,Z2146,Z2146⟩,⟨(R u63 Z3035 63),(R Z6422 u40 40),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R Z4120 u76 76),(R (R Z7253 u46 46) u82 82),(R (R Z378 u4 4) u40 40)⟩,⟨(R u90 Z1333 90),(R Z5046 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z5851,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3219,(R Z6631 u40 40),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),Z4492,(R (R (R Z7550 u40 40) u88 88) u118 118),(R u15 Z622 15)⟩,⟨(R u90 Z1538 90),Z5216,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2621 113),Z6038,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,(R (R Z6751 u4 4) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z759 15),(R Z4750 u76 76),Z7756,(R u15 Z759 15)⟩,⟨Z1871,(R Z5450 u112 112),Z1871,Z1871⟩,⟨Z2855,(R Z6200 u82 82),Z2855,Z2855⟩,⟨Z3637,(R Z6860 u4 4),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7097,Z194⟩,⟨Z1136,(R Z4925 u76 76),Z1136,Z1136⟩,⟨(R u108 Z2177 108),Z5706,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3092 u44 44),(R Z6520 u46 46),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R (R Z7290 u82 82) u118 118),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5070,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5954 u4 4),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3250 127),(R Z6666 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z679,(R Z4539 u112 112),(R Z7601 u46 46),Z679⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5254 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2666,Z6079,Z2666,Z2666⟩,⟨Z3491,(R (R Z6777 u4 4) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4777,(R (R Z7799 u40 40) u46 46),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z5484 u112 112),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R Z2910 u88 88),(R Z6238 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3684,(R Z6882 u4 4),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R (R Z6955 u46 46) u88 88),(R u65 Z27 65)⟩,⟨Z951,Z4836,(R (R Z7830 u40 40) u118 118),Z951⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5600,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2965,(R Z6294 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z268 u22 22),Z4028,Z7149,(R Z268 u22 22)⟩,⟨Z1200,(R (R Z4987 u76 76) u112 112),Z1200,Z1200⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5746,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),(R Z6564 u118 118),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4326,(R Z7446 u40 40),(R u90 Z491 90)⟩,⟨Z1478,(R Z5134 u112 112),Z1478,Z1478⟩,⟨(R u113 Z2536 113),(R Z5994 u4 4),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R (R Z6717 u4 4) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z717,Z4688,Z7694,Z717⟩,⟨(R u38 Z1723 38),Z5290,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2706 49),Z6138,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,(R (R Z6811 u4 4) u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R Z7016 u40 40),(R u65 Z66 65)⟩,⟨(R u92 Z1004 92),(R Z4866 u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2116,Z5640,Z2116,Z2116⟩,⟨(R u90 Z3004 90),(R (R Z6373 u40 40) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4080 u76 76),(R (R Z7195 u40 40) u82 82),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),(R Z5011 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2340,(R Z5787 u100 100),Z2340,Z2340⟩,⟨Z3182,(R Z6603 u40 40),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),(R Z4432 u100 100),(R Z7525 u88 88),(R u79 Z551 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5181,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2569 113),(R Z6019 u4 4),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R Z6738 u4 4),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),(R Z4734 u76 76),Z7740,(R u79 Z744 79)⟩,⟨Z1791,Z5311,Z1791,Z1791⟩,⟨(R u63 Z2815 63),(R Z6164 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3598,(R Z6842 u4 4),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R Z7050 u82 82),(R u65 Z128 65)⟩,⟨Z1075,(R Z4906 u76 76),Z1075,Z1075⟩,⟨(R u108 Z2163 108),(R Z5670 u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3049 127),(R Z6436 u46 46),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z386,Z4132,(R (R Z7258 u40 40) u82 82),Z386⟩,⟨Z1356,(R (R Z5052 u76 76) u112 112),Z1356,Z1356⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5863 u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3226,(R Z6641 u40 40),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z646 79),(R Z4500 u112 112),(R (R Z7561 u46 46) u88 88),(R u79 Z646 79)⟩,⟨Z1542,Z5221,Z1542,Z1542⟩,⟨(R u113 Z2632 113),Z6050,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,(R (R Z6756 u4 4) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z763 15),Z4757,(R Z7765 u46 46),(R u15 Z763 15)⟩,⟨Z1897,(R Z5454 u100 100),Z1897,Z1897⟩,⟨Z2872,(R (R Z6207 u40 40) u82 82),Z2872,Z2872⟩,⟨Z3644,(R (R (R Z6865 u4 4) u40 40) u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,Z7118,(R u1 Z213 1)⟩,⟨Z1154,(R (R Z4933 u76 76) u112 112),Z1154,Z1154⟩,⟨Z2187,(R Z5712 u100 100),Z2187,Z2187⟩,⟨(R (R Z3096 u28 28) u44 44),Z6535,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R (R Z7313 u40 40) u88 88),(R u65 Z434 65)⟩,⟨(R u92 Z1429 92),Z5091,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2511 49),(R Z5958 u4 4),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6690 u46 46),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,Z4544,Z7609,Z692⟩,⟨(R Z1629 u28 28),(R Z5258 u100 100),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2670,Z6090,Z2670,Z2670⟩,⟨Z3498,(R (R Z6789 u4 4) u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4782,(R Z7804 u46 46),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),Z5492,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z6256,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3701,Z6893,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z6900,(R u1 Z9 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4803 u100 100),(R Z7814 u46 46),(R (R Z889 u22 22) u26 26)⟩,⟨Z2009,Z5506,Z2009,Z2009⟩,⟨(R u49 Z2932 49),(R Z6267 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3976 u76 76),Z7125,(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R Z4954 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2218 108),(R Z5728 u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3105 108),(R Z6543 u40 40),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4236,(R Z7363 u40 40),(R u65 Z447 65)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5100,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u113 Z2525 113),(R (R Z5964 u4 4) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z6698 u46 46),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,Z4551,(R (R Z7616 u40 40) u118 118),Z702⟩,⟨(R Z1656 u88 88),Z5265,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2684,(R Z6102 u82 82),Z2684,Z2684⟩,⟨Z3514,(R (R Z6797 u4 4) u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z6989,(R u65 Z34 65)⟩,⟨Z965,Z4848,(R Z7839 u46 46),Z965⟩,⟨Z2083,Z5605,Z2083,Z2083⟩,⟨Z2986,Z6318,Z2986,Z2986⟩⟩,⟨⟨(R u86 Z290 86),Z4042,(R (R Z7156 u40 40) u118 118),(R u86 Z290 86)⟩,⟨(R Z1206 u22 22),(R (R Z4992 u76 76) u100 100),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2313,Z5751,Z2313,Z2313⟩,⟨(R u127 Z3151 127),(R Z6575 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4348,(R (R Z7472 u40 40) u118 118),(R u90 Z504 90)⟩,⟨Z1493,(R Z5144 u112 112),Z1493,Z1493⟩,⟨Z2541,(R Z6000 u4 4),Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z6725 u4 4),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z722,Z4704,(R Z7710 u118 118),Z722⟩,⟨(R (R Z1761 u100 100) u102 102),Z5297,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R Z6144 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,(R Z6829 u4 4),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R Z7025 u118 118),(R u1 Z100 1)⟩,⟨Z1023,Z4886,Z1023,Z1023⟩,⟨Z2131,Z5651,Z2131,Z2131⟩,⟨Z3012,(R (R Z6388 u46 46) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),(R Z4104 u76 76),(R Z7226 u82 82),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5019 u76 76) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2345,(R Z5834 u112 112),Z2345,Z2345⟩,⟨(R Z3198 u46 46),(R Z6616 u46 46),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4456 u112 112),(R (R Z7535 u46 46) u88 88),(R (R Z588 u28 28) u44 44)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5191,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2595 49),(R Z6026 u4 4),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R (R Z6744 u4 4) u46 46),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4741 u76 76) u100 100),Z7747,(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R Z5439 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),(R (R Z6178 u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,(R (R Z6849 u4 4) u40 40),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z179,Z3868,(R Z7075 u40 40),Z179⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4913 u76 76),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2168,Z5692,Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z6494,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4168,(R (R Z7270 u82 82) u118 118),(R Z400 u88 88)⟩,⟨(R u92 Z1369 92),Z5058,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5871 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6647 u40 40) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4524,Z7588,(R u79 Z658 79)⟩,⟨Z1553,(R Z5243 u112 112),Z1553,Z1553⟩,⟨Z2645,Z6064,Z2645,Z2645⟩,⟨Z3458,(R (R (R Z6762 u4 4) u82 82) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z768 15),Z4766,(R (R Z7778 u40 40) u46 46),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),Z5462,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2884 u40 40),(R (R Z6220 u46 46) u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3656,(R Z6871 u4 4),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R Z6910 u40 40) u82 82),(R u65 Z20 65)⟩,⟨Z935,Z4810,(R (R Z7819 u40 40) u46 46),Z935⟩,⟨Z2024,(R Z5588 u100 100),Z2024,Z2024⟩,⟨(R u113 Z2947 113),(R Z6278 u46 46),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3992,(R Z7133 u46 46),(R u65 Z239 65)⟩,⟨Z1187,(R (R Z4962 u76 76) u112 112),Z1187,Z1187⟩,⟨(R u108 Z2225 108),(R Z5734 u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3109 108),Z6548,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z455,Z4243,(R (R Z7381 u40 40) u118 118),Z455⟩,⟨Z1464,(R Z5123 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2529 113),(R Z5970 u4 4),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R Z6703 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,(R Z4578 u100 100),(R Z7627 u46 46),Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5272 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u100 100),(R Z6114 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3524,(R (R (R Z6802 u4 4) u46 46) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,Z6998,(R u1 Z42 1)⟩,⟨Z970,(R Z4855 u112 112),(R Z7850 u46 46),Z970⟩,⟨Z2105,(R (R Z5613 u100 100) u112 112),Z2105,Z2105⟩,⟨(R Z2990 u26 26),(R Z6336 u46 46),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4052 u76 76),(R (R Z7168 u46 46) u118 118),(R u15 Z309 15)⟩,⟨(R Z1256 u26 26),(R Z5001 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2327,(R Z5773 u100 100),Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z6580,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4362,(R Z7512 u88 88),(R u15 Z513 15)⟩,⟨Z1497,(R Z5150 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2545 49),(R Z6007 u4 4),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3316 u112 112),(R Z6730 u4 4),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4716 u112 112),(R Z7719 u46 46),(R u15 Z731 15)⟩,⟨Z1770,Z5304,Z1770,Z1770⟩,⟨(R u38 Z2756 38),(R Z6155 u46 46),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3578,(R Z6833 u4 4),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3842,(R Z7034 u118 118),(R Z113 u4 4)⟩,⟨(R Z1048 u22 22),(R Z4898 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2136,Z5656,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z6410,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4114 u76 76),(R Z7249 u82 82),(R (R Z375 u4 4) u40 40)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5035 u76 76),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2384,(R Z5848 u112 112),Z2384,Z2384⟩,⟨Z3209,Z6626,Z3209,Z3209⟩⟩,⟨⟨Z618,Z4470,(R (R Z7546 u40 40) u88 88),Z618⟩,⟨(R u86 Z1535 86),Z5211,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2607 49),Z6031,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3417,(R (R Z6748 u4 4) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4747 u76 76) u112 112),(R (R Z7752 u40 40) u118 118),(R u79 Z754 79)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),Z5443,(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R Z6194 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R (R Z6856 u4 4) u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3876,(R Z7089 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1132,(R Z4920 u76 76),Z1132,Z1132⟩,⟨(R u108 Z2174 108),(R Z5703 u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3071,(R Z6508 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R Z405 u88 88),Z4180,(R (R Z7279 u46 46) u82 82),(R Z405 u88 88)⟩,⟨(R u92 Z1376 92),(R Z5063 u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z5891,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3247 63),(R Z6659 u46 46),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,Z4534,(R Z7593 u46 46),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5247,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2657,(R Z6074 u40 40),Z2657,Z2657⟩,⟨Z3467,(R (R Z6772 u4 4) u40 40),Z3467,Z3467⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4772,(R Z7791 u46 46),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z1934 38),(R Z5470 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6230 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3680,(R (R (R Z6879 u4 4) u46 46) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z6949 u88 88),(R u65 Z24 65)⟩,⟨Z948,(R Z4828 u100 100),(R (R Z7827 u40 40) u46 46),Z948⟩,⟨Z2029,Z5596,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z6286 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z260 38),Z4008,(R Z7138 u40 40),(R u38 Z260 38)⟩,⟨Z1191,(R Z4979 u76 76),Z1191,Z1191⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z5742,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u108 Z3114 108),Z6558,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z472,Z4320,(R Z7416 u40 40),Z472⟩,⟨Z1470,Z5127,Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R Z5990 u4 4),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z6711 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z714,Z4644,Z7689,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u100 100),Z6131,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3543,(R Z6808 u4 4),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R Z7012 u46 46),(R u65 Z62 65)⟩,⟨Z983,(R Z4861 u100 100),Z983,Z983⟩,⟨Z2110,(R Z5628 u112 112),Z2110,Z2110⟩,⟨(R u90 Z3001 90),(R Z6362 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4072 u76 76),(R Z7172 u118 118),(R u79 Z328 79)⟩,⟨(R u90 Z1264 90),(R (R Z5008 u76 76) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2331,(R (R Z5784 u100 100) u112 112),Z2331,Z2331⟩,⟨(R u127 Z3166 127),(R Z6595 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4424,(R (R Z7520 u88 88) u118 118),(R u15 Z530 15)⟩,⟨Z1504,(R Z5174 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R (R Z6015 u4 4) u46 46),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R (R Z6734 u4 4) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z741 15),Z4724,(R Z7730 u118 118),(R u15 Z741 15)⟩,⟨Z1786,(R Z5308 u112 112),Z1786,Z1786⟩,⟨Z2806,Z6160,Z2806,Z2806⟩,⟨Z3593,(R Z6838 u4 4),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7043 u82 82),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),Z4902,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2156,Z5662,Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R Z6423 u40 40),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4122,(R Z7254 u82 82),(R (R Z379 u4 4) u40 40)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5047 u76 76) u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2397 u112 112),Z5852,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3222,(R (R Z6638 u40 40) u46 46),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z632 15),Z4496,(R (R Z7551 u40 40) u88 88),(R u15 Z632 15)⟩,⟨(R u90 Z1539 90),(R Z5218 u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2622 113),Z6042,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,(R (R Z6753 u4 4) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z760 15),Z4751,(R Z7757 u118 118),(R u15 Z760 15)⟩,⟨(R u38 Z1873 38),Z5451,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,(R Z6202 u82 82),Z2859,Z2859⟩,⟨Z3639,(R (R Z6861 u4 4) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,(R Z7100 u40 40),(R u1 Z200 1)⟩,⟨Z1141,(R Z4926 u76 76),Z1141,Z1141⟩,⟨(R u108 Z2178 108),Z5707,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3093 u28 28),Z6522,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z423 1),Z4204,(R Z7291 u82 82),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5071,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5955 u4 4),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R Z6667 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z682,(R Z4540 u112 112),Z7604,Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5255,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2667,(R Z6086 u46 46),Z2667,Z2667⟩,⟨Z3493,(R Z6778 u4 4),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4778,(R Z7800 u40 40),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R (R Z2911 u88 88) u118 118),Z6242,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3686,(R (R Z6883 u4 4) u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R (R Z6957 u88 88) u118 118),(R u65 Z28 65)⟩,⟨Z953,Z4838,(R Z7831 u40 40),Z953⟩,⟨(R (R Z2079 u100 100) u102 102),Z5601,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2966,Z6298,Z2966,Z2966⟩⟩,⟨⟨(R u86 Z276 86),Z4032,(R Z7150 u118 118),(R u86 Z276 86)⟩,⟨Z1201,(R Z4988 u76 76),Z1201,Z1201⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z5747 u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨Z3124,Z6566,Z3124,Z3124⟩⟩,⟨⟨Z492,Z4327,(R Z7454 u40 40),Z492⟩,⟨Z1481,Z5135,Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R Z5995 u4 4),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z6721 u4 4),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z718,Z4692,(R Z7695 u118 118),Z718⟩,⟨Z1736,Z5291,Z1736,Z1736⟩,⟨(R u49 Z2707 49),Z6139,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z6812 u4 4),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R (R Z7018 u40 40) u46 46),(R u65 Z68 65)⟩,⟨(R u92 Z1005 92),(R Z4867 u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2121,Z5642,Z2121,Z2121⟩,⟨(R u90 Z3007 90),(R (R Z6374 u40 40) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4084 u76 76) u100 100),(R (R Z7204 u82 82) u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1271 90),(R (R Z5015 u76 76) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2341,(R Z5788 u100 100),Z2341,Z2341⟩,⟨Z3186,Z6606,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z555 79),Z4440,(R (R Z7527 u46 46) u88 88),(R u79 Z555 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5187 u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2570 113),(R (R Z6022 u4 4) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3335,(R Z6739 u4 4),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z745 79),(R Z4736 u76 76),(R Z7741 u40 40),(R u79 Z745 79)⟩,⟨Z1808,Z5312,Z1808,Z1808⟩,⟨(R u63 Z2824 63),Z6166,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3602,(R (R Z6844 u4 4) u46 46),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R Z7052 u82 82),(R u65 Z129 65)⟩,⟨(R u86 Z1110 86),(R Z4908 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2164 108),(R Z5671 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3050 127),Z6438,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z390,Z4140,(R (R Z7261 u46 46) u82 82),Z390⟩,⟨(R Z1362 u28 28),(R (R Z5053 u76 76) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R Z5864 u112 112),Z2401,Z2401⟩,⟨(R Z3227 u118 118),(R Z6642 u40 40),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R (R (R Z7562 u46 46) u88 88) u118 118),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5235,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2633 113),Z6051,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R (R (R Z6757 u4 4) u40 40) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z764 15),(R Z4758 u100 100),(R Z7766 u118 118),(R u15 Z764 15)⟩,⟨Z1911,Z5457,Z1911,Z1911⟩,⟨Z2874,(R Z6210 u82 82),Z2874,Z2874⟩,⟨Z3647,(R (R Z6866 u4 4) u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,Z7119,(R u65 Z221 65)⟩,⟨Z1155,(R Z4934 u76 76),Z1155,Z1155⟩,⟨Z2189,(R (R Z5713 u100 100) u112 112),Z2189,Z2189⟩,⟨(R (R Z3097 u28 28) u44 44),Z6536,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4216 u100 100),Z7322,(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5092 u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2514 49),(R Z5959 u4 4),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6691 u46 46),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4546,Z7611,(R Z693 u46 46)⟩,⟨Z1630,Z5260,Z1630,Z1630⟩,⟨Z2671,(R Z6094 u118 118),Z2671,Z2671⟩,⟨Z3500,(R Z6790 u4 4),Z3500,Z3500⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4783,Z7805,(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2002 u40 40),Z5493,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),Z6258,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3703,(R Z6894 u40 40),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z6907 u82 82),(R u1 Z12 1)⟩,⟨Z917,Z4806,(R Z7815 u118 118),Z917⟩,⟨Z2010,Z5507,Z2010,Z2010⟩,⟨(R u113 Z2940 113),Z6270,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3978,(R Z7126 u118 118),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R Z4955 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2219 108),Z5729,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u92 Z3106 92),(R Z6544 u40 40),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4238 u112 112),(R Z7370 u40 40),(R u65 Z449 65)⟩,⟨Z1447,Z5101,Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z5966 u4 4),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z6699 u46 46),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z4552,(R Z7617 u40 40),Z704⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨Z2686,Z6106,Z2686,Z2686⟩,⟨Z3517,(R (R Z6798 u4 4) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z6993,Z35⟩,⟨Z966,(R Z4849 u100 100),(R Z7840 u118 118),Z966⟩,⟨Z2084,Z5606,Z2084,Z2084⟩,⟨(R Z2987 u26 26),(R Z6322 u40 40),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),Z4044,(R Z7157 u40 40),(R Z295 u102 102)⟩,⟨(R Z1208 u22 22),(R (R Z4998 u76 76) u112 112),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2318 u46 46),Z5752,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3152 127),(R Z6576 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4354 u112 112),(R Z7491 u88 88),(R u90 Z505 90)⟩,⟨Z1494,Z5145,Z1494,Z1494⟩,⟨(R u49 Z2542 49),(R (R Z6003 u4 4) u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R (R Z6727 u4 4) u46 46),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z723,(R Z4710 u112 112),(R (R Z7714 u40 40) u46 46),Z723⟩,⟨(R Z1762 u100 100),(R Z5299 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2744 113),Z6146,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,(R Z6830 u4 4),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7031 u46 46),(R u1 Z101 1)⟩,⟨Z1038,Z4888,Z1038,Z1038⟩,⟨Z2133,Z5652,Z2133,Z2133⟩,⟨Z3018,(R Z6390 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z349,(R (R Z4106 u76 76) u112 112),(R Z7238 u82 82),Z349⟩,⟨(R u90 Z1320 90),(R (R Z5020 u76 76) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,(R Z5843 u112 112),Z2347,Z2347⟩,⟨(R Z3200 u46 46),Z6618,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z4460,(R (R Z7539 u40 40) u88 88),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,⟨(R u90 Z1532 90),Z5192,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2596 49),(R Z6027 u4 4),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R Z6745 u4 4),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z750 79),(R Z4743 u76 76),(R Z7748 u40 40),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),Z5440,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),(R Z6182 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R (R Z6852 u4 4) u46 46),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3873,(R Z7084 u88 88),(R Z188 u76 76)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z4917 u76 76) u112 112),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2169,(R Z5698 u112 112),Z2169,Z2169⟩,⟨(R u127 Z3062 127),Z6495,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4172,(R (R (R Z7274 u40 40) u46 46) u82 82),(R Z402 u88 88)⟩,⟨(R u92 Z1370 92),Z5060,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5872,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6650 u40 40),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4527,Z7589,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5244,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z6066,Z2647,Z2647⟩,⟨Z3460,(R (R Z6763 u4 4) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),Z4767,(R Z7779 u40 40),(R u79 Z786 79)⟩,⟨Z1923,Z5463,Z1923,Z1923⟩,⟨(R Z2885 u40 40),(R Z6222 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3661,(R (R Z6872 u4 4) u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R Z6913 u46 46) u82 82),(R u65 Z21 65)⟩,⟨Z936,Z4811,(R Z7820 u40 40),Z936⟩,⟨Z2025,Z5591,Z2025,Z2025⟩,⟨(R u113 Z2952 113),(R Z6279 u46 46),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z4000,Z7134,Z247⟩,⟨Z1188,(R Z4963 u76 76),Z1188,Z1188⟩,⟨Z2230,Z5735,Z2230,Z2230⟩,⟨(R u108 Z3111 108),(R Z6554 u46 46),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z459,Z4246,(R Z7395 u118 118),Z459⟩,⟨Z1465,Z5124,Z1465,Z1465⟩,⟨(R u113 Z2530 113),(R (R Z5974 u4 4) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z6706,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z710,(R Z4580 u100 100),(R Z7629 u46 46),Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5273 u100 100) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2695,Z6118,Z2695,Z2695⟩,⟨Z3525,(R (R Z6803 u4 4) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7000,(R u1 Z43 1)⟩,⟨Z971,Z4856,(R (R Z7851 u46 46) u118 118),Z971⟩,⟨Z2107,(R Z5614 u100 100),Z2107,Z2107⟩,⟨(R Z2991 u26 26),(R Z6342 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4054 u76 76),(R Z7169 u46 46),(R u15 Z314 15)⟩,⟨(R Z1259 u26 26),(R (R Z5002 u76 76) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,(R (R Z5775 u100 100) u112 112),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z6587 u46 46),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4364,(R Z7514 u88 88),(R u15 Z517 15)⟩,⟨Z1499,(R (R Z5153 u100 100) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z6008 u4 4),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R (R Z6731 u4 4) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z4718 u112 112),Z7720,(R u15 Z732 15)⟩,⟨Z1774,Z5305,Z1774,Z1774⟩,⟨(R u38 Z2761 38),(R Z6156 u46 46),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3579,(R (R Z6835 u4 4) u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3845,Z7035,(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),(R Z4899 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2144,(R Z5659 u112 112),Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6412,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R Z4115 u76 76),(R (R Z7250 u40 40) u82 82),(R (R Z376 u4 4) u40 40)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z5038 u76 76) u112 112),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2393,(R Z5849 u112 112),Z2393,Z2393⟩,⟨Z3213,Z6627,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z620 15),Z4472,(R (R (R Z7548 u40 40) u46 46) u88 88),(R u15 Z620 15)⟩,⟨Z1536,(R Z5212 u100 100),Z1536,Z1536⟩,⟨(R u49 Z2609 49),(R Z6034 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,(R (R Z6749 u4 4) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),(R Z4748 u76 76),(R Z7753 u40 40),(R u79 Z757 79)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z5444 u100 100),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R Z6195 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,(R Z6857 u4 4),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3877,(R (R Z7091 u46 46) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1133,(R Z4922 u76 76),Z1133,Z1133⟩,⟨(R u108 Z2175 108),(R Z5704 u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3073,Z6510,Z3073,Z3073⟩⟩,⟨⟨Z406,Z4182,(R (R Z7287 u46 46) u82 82),Z406⟩,⟨Z1393,Z5066,Z1393,Z1393⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z5915,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3248 127),(R Z6660 u46 46),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,Z4536,Z7594,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5248 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2664,(R Z6075 u40 40),Z2664,Z2664⟩,⟨Z3488,(R (R Z6775 u4 4) u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4773,(R (R Z7792 u46 46) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1943 38),(R Z5471 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6231 u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3682,(R (R Z6880 u4 4) u46 46),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z6951 u88 88),(R u65 Z25 65)⟩,⟨Z949,(R Z4834 u112 112),(R (R (R Z7828 u40 40) u46 46) u118 118),Z949⟩,⟨Z2066,Z5597,Z2066,Z2066⟩,⟨(R u113 Z2958 113),Z6290,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4012 u100 100),Z7144,(R u38 Z262 38)⟩,⟨Z1192,(R Z4980 u76 76),Z1192,Z1192⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z5743 u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u92 Z3115 92),(R Z6562 u118 118),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z483 u26 26),Z4322,(R Z7419 u46 46),(R Z483 u26 26)⟩,⟨Z1471,(R Z5128 u100 100),Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R Z5991 u4 4),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z6713 u4 4),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,Z4648,(R Z7690 u40 40),Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5288 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u100 100),Z6132,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3545,(R Z6809 u4 4),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,Z7013,(R u65 Z63 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4864 u100 100) u112 112),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2112,Z5635,Z2112,Z2112⟩,⟨Z3002,(R Z6363 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z331 79),(R Z4076 u76 76),(R (R Z7181 u40 40) u82 82),(R u79 Z331 79)⟩,⟨(R u90 Z1265 90),(R Z5009 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2338,(R (R Z5785 u100 100) u112 112),Z2338,Z2338⟩,⟨Z3175,Z6598,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),Z4426,(R Z7523 u88 88),(R u15 Z531 15)⟩,⟨Z1510,Z5175,Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R (R Z6016 u4 4) u46 46),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R Z6735 u4 4),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),Z4732,Z7731,(R u79 Z742 79)⟩,⟨Z1788,(R Z5309 u112 112),Z1788,Z1788⟩,⟨(R u63 Z2811 63),(R Z6162 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R Z6840 u4 4),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R (R Z7046 u40 40) u82 82),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),Z4903,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5668 u100 100) u112 112),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u63 Z3037 63),Z6426,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z380,Z4124,(R (R Z7255 u82 82) u118 118),Z380⟩,⟨Z1341,(R Z5049 u76 76),Z1341,Z1341⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5859 u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3224 u118 118),(R (R Z6639 u40 40) u46 46),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4498 u112 112),(R (R Z7553 u46 46) u88 88),(R u15 Z634 15)⟩,⟨(R u86 Z1540 86),Z5219,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2623 113),Z6043,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3436,(R (R Z6754 u4 4) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z761 15),Z4753,(R Z7763 u46 46),(R u15 Z761 15)⟩,⟨(R u38 Z1879 38),Z5452,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2860,(R Z6203 u82 82),Z2860,Z2860⟩,⟨Z3641,(R Z6862 u4 4),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3881,(R Z7103 u46 46),(R u1 Z201 1)⟩,⟨Z1151,(R (R Z4927 u76 76) u100 100),Z1151,Z1151⟩,⟨Z2179,(R Z5709 u100 100),Z2179,Z2179⟩,⟨(R (R Z3094 u28 28) u44 44),Z6530,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4208,(R (R Z7292 u82 82) u118 118),(R u1 Z424 1)⟩,⟨(R u92 Z1425 92),Z5072,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2509 49),(R Z5956 u4 4),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6670,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z683,Z4542,Z7606,Z683⟩,⟨Z1606,Z5256,Z1606,Z1606⟩,⟨Z2668,(R Z6087 u46 46),Z2668,Z2668⟩,⟨Z3495,(R Z6783 u4 4),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4780 u112 112),(R (R Z7801 u40 40) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,(R Z5490 u112 112),Z1989,Z1989⟩,⟨Z2912,Z6250,Z2912,Z2912⟩,⟨Z3697,(R Z6884 u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,Z6963,(R u65 Z29 65)⟩,⟨Z960,(R Z4839 u100 100),(R (R Z7832 u40 40) u118 118),Z960⟩,⟨(R (R Z2080 u102 102) u112 112),Z5602,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2968,Z6310,Z2968,Z2968⟩⟩,⟨⟨(R u86 Z281 86),(R Z4034 u112 112),(R Z7152 u40 40),(R u86 Z281 86)⟩,⟨Z1202,(R Z4989 u76 76),Z1202,Z1202⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z5748 u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3127 63),Z6567,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4328,(R Z7468 u40 40),(R u90 Z495 90)⟩,⟨Z1482,Z5136,Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R Z5996 u4 4),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R Z6722 u4 4),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z719,(R Z4694 u112 112),(R Z7698 u40 40),Z719⟩,⟨Z1758,(R Z5294 u112 112),Z1758,Z1758⟩,⟨(R u49 Z2719 49),Z6140,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R (R Z6814 u4 4) u46 46),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R (R Z7020 u40 40) u118 118),(R u65 Z70 65)⟩,⟨Z1006,(R Z4879 u112 112),Z1006,Z1006⟩,⟨Z2122,(R Z5647 u112 112),Z2122,Z2122⟩,⟨(R u90 Z3009 90),(R (R Z6375 u40 40) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4092 u76 76),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u79 Z341 79)⟩,⟨Z1287,(R (R Z5016 u76 76) u100 100),Z1287,Z1287⟩,⟨Z2342,Z5820,Z2342,Z2342⟩,⟨Z3188,Z6607,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4448,(R (R Z7529 u88 88) u118 118),(R u79 Z556 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5188 u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2575 113),(R (R Z6023 u4 4) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3341,(R Z6740 u4 4),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z746 79),(R Z4738 u76 76),Z7742,(R u79 Z746 79)⟩,⟨Z1809,Z5432,Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R Z6170 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z6845 u4 4),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,Z7057,(R u65 Z130 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4909 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2165 108),(R Z5683 u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3051 127),Z6439,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z392,Z4146,(R (R Z7265 u40 40) u82 82),Z392⟩,⟨(R Z1363 u28 28),(R Z5054 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5865 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u118 118),(R Z6643 u40 40),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R (R Z7563 u46 46) u88 88),(R u79 Z648 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5236,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2634 113),Z6059,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R Z6758 u4 4) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z765 15),Z4761,Z7767,(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),Z5458,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u40 40),(R Z6211 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3649,(R (R (R Z6867 u4 4) u40 40) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3885,Z7120,(R u65 Z225 65)⟩,⟨Z1167,(R Z4935 u76 76),Z1167,Z1167⟩,⟨(R Z2212 u44 44),(R Z5714 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3099,Z6538,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),Z4224,(R Z7325 u40 40),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5095,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2515 49),(R Z5960 u4 4),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R (R Z6694 u46 46) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4548,(R Z7612 u40 40),(R Z694 u46 46)⟩,⟨(R Z1631 u28 28),Z5261,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2678,(R Z6095 u118 118),Z2678,Z2678⟩,⟨Z3508,(R (R Z6791 u4 4) u118 118),Z3508,Z3508⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4800,(R Z7806 u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨Z2004,(R Z5503 u112 112),Z2004,Z2004⟩,⟨(R u49 Z2927 49),Z6260,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3704,(R Z6897 u46 46),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R Z6908 u82 82),(R u1 Z18 1)⟩,⟨Z922,Z4807,Z7816,Z922⟩,⟨Z2015,Z5508,Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6271,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3980,Z7129,(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R (R Z4956 u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2223 108),Z5730,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6546,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4240 u112 112),(R Z7377 u40 40),(R u65 Z450 65)⟩,⟨Z1452,Z5115,Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R Z5967 u4 4),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z6700 u46 46),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z706,(R Z4560 u100 100),(R Z7619 u46 46),Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5267,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2688,Z6107,Z2688,Z2688⟩,⟨Z3519,(R (R (R Z6799 u4 4) u40 40) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z6994 u40 40),(R u1 Z40 1)⟩,⟨Z967,Z4851,Z7841,Z967⟩,⟨Z2086,Z5607,Z2086,Z2086⟩,⟨(R Z2988 u26 26),Z6326,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z300,Z4046,(R Z7159 u46 46),Z300⟩,⟨Z1235,(R Z4999 u76 76),Z1235,Z1235⟩,⟨(R Z2319 u46 46),(R (R Z5770 u100 100) u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3153 127),Z6578,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4356 u112 112),(R (R Z7494 u40 40) u88 88),(R Z507 u76 76)⟩,⟨Z1495,Z5146,Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R (R Z6004 u4 4) u40 40),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R Z6728 u4 4),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4712 u112 112),(R Z7715 u40 40),(R u15 Z727 15)⟩,⟨(R Z1763 u102 102),Z5300,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2745 113),Z6147,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R Z6831 u4 4),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,(R (R Z7032 u46 46) u118 118),(R u1 Z103 1)⟩,⟨(R Z1045 u22 22),(R Z4894 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2134,(R Z5653 u100 100),Z2134,Z2134⟩,⟨(R u63 Z3019 63),(R (R Z6394 u88 88) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z353,(R (R Z4108 u76 76) u112 112),(R Z7239 u82 82),Z353⟩,⟨(R u90 Z1321 90),(R (R Z5032 u76 76) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2380,Z5844,Z2380,Z2380⟩,⟨(R Z3201 u46 46),(R Z6622 u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),Z4464,(R (R Z7542 u46 46) u88 88),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,⟨(R u90 Z1533 90),Z5209,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),(R Z6028 u4 4),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R Z6746 u4 4) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z751 79),(R Z4744 u76 76),(R (R Z7750 u40 40) u46 46),(R u79 Z751 79)⟩,⟨Z1817,Z5441,Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z6183 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R (R Z6854 u4 4) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3874,(R Z7085 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R Z4918 u76 76),Z1129,Z1129⟩,⟨Z2171,Z5699,Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z6496,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4174 u112 112),(R (R Z7275 u40 40) u82 82),(R Z403 u88 88)⟩,⟨(R u92 Z1371 92),Z5061,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5883,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6651 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4528,(R Z7590 u40 40),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5245,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2655,Z6070,Z2655,Z2655⟩,⟨Z3462,(R (R Z6765 u4 4) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z787 79),Z4769,(R (R Z7780 u40 40) u118 118),(R u79 Z787 79)⟩,⟨(R u38 Z1930 38),(R Z5466 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2891,(R Z6223 u82 82),Z2891,Z2891⟩,⟨Z3672,(R Z6873 u4 4),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z6914 u82 82),(R u65 Z22 65)⟩,⟨Z939,Z4812,(R (R Z7821 u40 40) u118 118),Z939⟩,⟨Z2027,(R Z5594 u112 112),Z2027,Z2027⟩,⟨(R u113 Z2953 113),Z6282,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z251 38),Z4004,(R Z7135 u118 118),(R u38 Z251 38)⟩,⟨Z1189,(R Z4964 u76 76),Z1189,Z1189⟩,⟨Z2241,Z5736,Z2241,Z2241⟩,⟨(R u92 Z3112 92),(R Z6555 u46 46),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z460,Z4248,(R (R Z7404 u40 40) u88 88),Z460⟩,⟨Z1466,Z5125,Z1466,Z1466⟩,⟨(R u113 Z2531 113),(R Z5978 u4 4),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z6708,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z712,(R Z4634 u112 112),Z7631,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5274 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u100 100),Z6126,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3536,(R (R (R Z6804 u4 4) u88 88) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R Z7009 u40 40),(R u1 Z44 1)⟩,⟨Z974,Z4857,(R Z7852 u118 118),Z974⟩,⟨Z2108,(R Z5615 u100 100),Z2108,Z2108⟩,⟨Z2992,Z6346,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z317 15),(R Z4056 u76 76),(R Z7170 u118 118),(R u15 Z317 15)⟩,⟨(R Z1260 u26 26),(R Z5004 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,(R (R Z5779 u100 100) u112 112),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z6588 u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4366,(R (R Z7515 u40 40) u88 88),(R u15 Z518 15)⟩,⟨Z1500,(R Z5154 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R (R Z6013 u4 4) u46 46),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z6732 u4 4),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z4720 u112 112),(R Z7727 u46 46),(R u15 Z735 15)⟩,⟨Z1783,Z5306,Z1783,Z1783⟩,⟨(R u38 Z2767 38),Z6158,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3589,(R Z6836 u4 4),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R Z7036 u118 118),(R u65 Z116 65)⟩,⟨(R u86 Z1052 86),(R Z4900 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2145,Z5660,Z2145,Z2145⟩,⟨(R u63 Z3031 63),Z6414,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4116 u76 76),(R Z7251 u82 82),(R Z377 u40 40)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5039 u76 76),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R (R Z2395 u102 102) u112 112),Z5850,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3215,(R Z6630 u40 40),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),Z4484,(R (R Z7549 u40 40) u88 88),(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5215,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2610 49),(R Z6035 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R (R (R Z6750 u4 4) u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z758,(R Z4749 u76 76),(R Z7755 u46 46),Z758⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),Z5447,(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R u127 Z2852 127),(R Z6198 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,(R (R Z6859 u4 4) u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3878,(R Z7094 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1135,(R Z4924 u76 76),Z1135,Z1135⟩,⟨(R u108 Z2176 108),Z5705,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3082,(R Z6518 u46 46),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R (R (R Z7288 u46 46) u82 82) u118 118),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5069 u112 112),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5938 u46 46),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3249 127),Z6662,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z677,(R Z4538 u112 112),Z7596,Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5251,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,Z6078,Z2665,Z2665⟩,⟨Z3489,(R Z6776 u4 4),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4774 u100 100),(R Z7797 u40 40),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),(R Z5472 u100 100),(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6234,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3683,(R (R Z6881 u4 4) u118 118),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R (R Z6952 u40 40) u88 88),(R u65 Z26 65)⟩,⟨Z950,Z4835,(R (R Z7829 u40 40) u46 46),Z950⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5598 u100 100),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2961,Z6292,Z2961,Z2961⟩⟩,⟨⟨(R u38 Z265 38),Z4020,(R Z7148 u46 46),(R u38 Z265 38)⟩,⟨Z1199,(R (R Z4981 u76 76) u100 100),Z1199,Z1199⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z5745,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6563 u118 118),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4324,Z7422,(R Z484 u26 26)⟩,⟨Z1473,Z5131,Z1473,Z1473⟩,⟨(R u113 Z2535 113),(R Z5992 u4 4),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R (R Z6714 u4 4) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z716,(R Z4680 u112 112),(R Z7693 u46 46),Z716⟩,⟨Z1712,Z5289,Z1712,Z1712⟩,⟨Z2700,Z6134,Z2700,Z2700⟩,⟨Z3546,(R Z6810 u4 4),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,Z7015,(R u65 Z65 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4865 u100 100),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z2113,(R Z5639 u112 112),Z2113,Z2113⟩,⟨Z3003,(R Z6370 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z334 79),(R Z4078 u76 76),(R Z7193 u82 82),(R u79 Z334 79)⟩,⟨(R u90 Z1267 90),(R Z5010 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2339,(R Z5786 u100 100),Z2339,Z2339⟩,⟨Z3177,Z6600,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4428,(R (R Z7524 u40 40) u88 88),(R u79 Z550 79)⟩,⟨Z1516,Z5176,Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z6018 u4 4),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R Z6737 u4 4),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R Z4733 u76 76),(R Z7734 u40 40),(R u79 Z743 79)⟩,⟨Z1789,Z5310,Z1789,Z1789⟩,⟨(R u63 Z2814 63),(R Z6163 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R (R Z6841 u4 4) u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R (R Z7049 u46 46) u82 82),(R u65 Z127 65)⟩,⟨Z1063,(R Z4904 u76 76),Z1063,Z1063⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5669 u100 100),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3045 127),(R Z6434 u46 46),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z383,Z4130,(R Z7256 u82 82),Z383⟩,⟨Z1355,(R (R Z5051 u76 76) u112 112),Z1355,Z1355⟩,⟨(R Z2399 u102 102),Z5862,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3225 u118 118),(R (R Z6640 u40 40) u46 46),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4499 u112 112),(R Z7556 u88 88),(R u79 Z645 79)⟩,⟨(R u86 Z1541 86),Z5220,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2624 113),(R Z6046 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R (R Z6755 u4 4) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z762 15),Z4756,(R (R Z7764 u46 46) u118 118),(R u15 Z762 15)⟩,⟨(R u38 Z1880 38),Z5453,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2870,(R (R Z6206 u40 40) u82 82),Z2870,Z2870⟩,⟨Z3642,(R (R Z6863 u4 4) u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3882,Z7106,(R u1 Z206 1)⟩,⟨Z1153,(R Z4930 u76 76),Z1153,Z1153⟩,⟨Z2180,(R Z5710 u100 100),Z2180,Z2180⟩,⟨(R (R Z3095 u28 28) u44 44),Z6534,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4210,(R Z7300 u40 40),(R u1 Z426 1)⟩,⟨(R u92 Z1427 92),Z5090,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2510 49),(R Z5957 u4 4),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z6671,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4543,(R Z7608 u46 46),Z688⟩,⟨(R Z1628 u28 28),Z5257,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2669,(R Z6088 u46 46),Z2669,Z2669⟩,⟨Z3496,(R Z6784 u4 4),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4781,(R Z7802 u40 40),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1999 u40 40),Z5491,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),Z6254,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3699,Z6891,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,Z6965,(R u65 Z30 65)⟩,⟨Z961,(R Z4845 u112 112),(R Z7837 u46 46),Z961⟩,⟨(R (R Z2081 u100 100) u112 112),Z5603,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2976,Z6311,Z2976,Z2976⟩⟩,⟨⟨(R u86 Z285 86),(R Z4036 u112 112),(R (R Z7154 u40 40) u46 46),(R u86 Z285 86)⟩,⟨(R Z1204 u22 22),(R Z4990 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2295,(R Z5749 u112 112),Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6568,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4332 u100 100),(R (R Z7470 u40 40) u46 46),(R u90 Z502 90)⟩,⟨Z1490,(R Z5138 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2539 113),(R Z5998 u4 4),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3291 127),(R Z6723 u4 4),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z720,(R Z4696 u112 112),(R Z7708 u46 46),Z720⟩,⟨(R (R Z1759 u100 100) u102 102),Z5295,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),(R Z6142 u40 40),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,(R Z6815 u4 4),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3826,(R Z7021 u40 40),(R Z87 u82 82)⟩,⟨(R u92 Z1016 92),Z4881,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2125,(R Z5649 u112 112),Z2125,Z2125⟩,⟨(R u90 Z3010 90),(R Z6378 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4098 u76 76),(R Z7217 u82 82),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R (R Z5017 u76 76) u100 100) u112 112),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2343,(R Z5832 u112 112),Z2343,Z2343⟩,⟨Z3190,(R Z6614 u46 46),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z557 79),Z4452,(R Z7530 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1527 90),(R Z5189 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6024 u4 4) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3345,(R (R Z6741 u4 4) u40 40),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z747 79),(R Z4739 u76 76),(R Z7744 u46 46),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R Z5433 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6172 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R (R Z6846 u4 4) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R Z7061 u40 40),Z139⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4910 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2166 108),(R Z5689 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3056 127),(R Z6442 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z394,Z4148,(R (R Z7268 u46 46) u82 82),Z394⟩,⟨(R Z1364 u28 28),(R Z5055 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5869 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u118 118),(R Z6644 u40 40),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4514 u100 100),(R (R Z7564 u88 88) u118 118),(R u79 Z656 79)⟩,⟨(R u90 Z1545 90),(R Z5237 u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2635 113),Z6062,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R (R (R Z6760 u4 4) u46 46) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z766 15),(R Z4764 u112 112),(R Z7768 u118 118),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),(R Z5460 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2882 u40 40),(R (R Z6218 u46 46) u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3651,(R (R Z6868 u4 4) u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3886,(R Z7121 u40 40),(R u65 Z226 65)⟩,⟨Z1168,(R Z4936 u76 76),Z1168,Z1168⟩,⟨(R Z2214 u44 44),(R Z5715 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3100 108),Z6539,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4232,Z7331,(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5098 u112 112),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2518 49),(R (R Z5962 u4 4) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R (R Z6695 u46 46) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4549,(R (R Z7614 u40 40) u46 46),(R Z695 u46 46)⟩,⟨(R u92 Z1644 92),Z5262,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2680,Z6098,Z2680,Z2680⟩,⟨Z3510,(R (R Z6795 u4 4) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R Z887 u22 22),Z4801,(R Z7812 u46 46),(R Z887 u22 22)⟩,⟨Z2006,(R Z5504 u112 112),Z2006,Z2006⟩,⟨(R u49 Z2929 49),Z6262,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3706,Z6898,Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35916 ok35916)
