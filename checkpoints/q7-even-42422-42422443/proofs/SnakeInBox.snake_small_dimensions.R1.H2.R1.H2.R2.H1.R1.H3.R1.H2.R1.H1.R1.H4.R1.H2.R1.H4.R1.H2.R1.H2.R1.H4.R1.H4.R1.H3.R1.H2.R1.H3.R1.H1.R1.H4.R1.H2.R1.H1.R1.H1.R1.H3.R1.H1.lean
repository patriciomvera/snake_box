import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 1974447) (lf 14362771542) (lf 1974447) (lf 1974447)) (node (lf 48933972369477) (lf 1098969576328912934) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880279) (lf 990907372917112844) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 702640709391581200) (lf 13624369291) (lf 13624369291)) (node (lf 106115288719541) (lf 963875879816708160) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555817045) (lf 1004423676470984774) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245757) (lf 972892974139195412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14564139169) (lf 85768349745180) (lf 14564139169) (lf 14564139169)) (node (lf 96718788228421268288241696) (lf 1135026961187029076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 891787497707831304) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 9002956957358282653738) (lf 3178765) (lf 3178765))) (node (node (lf 12953329821) (lf 100061195714600) (lf 12953329821) (lf 12953329821)) (node (lf 6241755211) (lf 122610042732556) (lf 6241755211) (lf 6241755211)) (node (lf 16175194343) (lf 1044909887589253128) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 8560199080687033729084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 1116982327450206224) (lf 1597579) (lf 1597579)) (node (lf 133603213615283) (lf 864791189650931766) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995510293) (lf 1004423675128807474) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643491687329514818043960) (lf 846767993437601812) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956871) (lf 1080943082922639376) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648939) (lf 119860592590926) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556749) (lf 1098989367538212938) (lf 68725718556749) (lf 68725718556749)) (node (lf 115457138689183988937637950) (lf 7748398214159633039398) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 837755299040804892) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565911115702338) (lf 122604673400840) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577798375) (lf 747672312182259720) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 9003001997752602951730) (lf 3195173) (lf 3195173))) (node (node (lf 56628003266567) (lf 688168) (lf 56628003266567) (lf 56628003266567)) (node (lf 121509793849541) (lf 122607492284436) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990771) (lf 765703198936973324) (lf 1990771) (lf 1990771)) (node (lf 3178841) (lf 909834884116725828) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617319431) (lf 1474723) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 1135007169977778230) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 882808887433527356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956054201) (lf 945853783786012692) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422740499) (lf 9664462864) (lf 3422740499) (lf 3422740499)) (node (lf 1423205656265465914) (lf 131956025983066) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778331) (lf 1098997064119607384) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 8560136018197622521894) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719763613) (lf 138548935098396) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 972852292678778888) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 8117396129536604045320) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359031) (lf 8117450199120411656248) (lf 3359031) (lf 3359031))) (node (node (lf 7046897705) (lf 117654187327528) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770998018190) (lf 7248273428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 846777889042399244) (lf 2007157) (lf 2007157)) (node (lf 3162467) (lf 9002983994349209714758) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188959098322862084) (lf 1116998271643877440) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100617327796375) (lf 9298239979323086733370) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 1004421477313478724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 972880879511109652) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659591) (lf 963849491537641488) (lf 5838659591) (lf 5838659591)) (node (lf 16980091061) (lf 981896875395989580) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 74768132964360) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281792) (lf 9003056034351061729318) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1564827) (lf 9298275991627431346204) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 105015708942348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 7969876220142187741192) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 8117540271112959230008) (lf 3522881) (lf 3522881))) (node (node (lf 1540266) (lf 136351119769646) (lf 1540266) (lf 1540266)) (node (lf 50033618231379) (lf 1004410480183771174) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461493) (lf 1098981670956531724) (lf 139104664461493) (lf 139104664461493)) (node (lf 3285391) (lf 1044953868054364248) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 1974417) (lf 16644472952) (lf 1974417) (lf 1974417)) (node (lf 64327672045651) (lf 882798991828877354) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 990910671452045324) (lf 16577650871) (lf 16577650871))) (node (node (lf 42333143965709) (lf 702640712344371216) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 9298239982621621616704) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294605) (lf 122608834936902) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224522429) (lf 1098993765584617492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 118759605141654) (lf 819754098697355292) (lf 118759605141654) (lf 118759605141654)) (node (lf 12953526433) (lf 1080981565830070358) (lf 12953526433) (lf 12953526433)) (node (lf 958565) (lf 990866690986377224) (lf 958565) (lf 958565)) (node (lf 3293453) (lf 6936804531906789441586) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 12482723880) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 127550328922124) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 93461307097100) (lf 16040943791) (lf 16040943791)) (node (lf 3211601) (lf 9002956967253887303740) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 89620667334684) (lf 872488965) (lf 872488965)) (node (lf 8929061901273753084066) (lf 113261912113206) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 882810542673657912) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1044926379994693652) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706439) (lf 1135006071808557072) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 138552290541646) (lf 138001260109995) (lf 138001260109995)) (node (lf 105181121531399715726917660) (lf 1044957723190165586) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105567) (lf 6789203551122010554406) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 864776895999770652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115943859833552900) (lf 860280996443275272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 7231889363602151653384) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 7231970454783723536440) (lf 3326245) (lf 3326245))) (node (node (lf 819750800901554310) (lf 16107044904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14765629642) (lf 107758515421204) (lf 14765629642) (lf 14765629642)) (node (lf 8255332403) (lf 882796790993436684) (lf 8255332403) (lf 8255332403)) (node (lf 3342681) (lf 945863681135755332) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79187223900077411688054791) (lf 131953476264048) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 65424767508503) (lf 864793389479493690) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 990896933999181884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 882806686598234132) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013756563) (lf 918813494458548240) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 16643981408) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827031) (lf 120959097733212) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7969876236634862157862) (lf 8658034801) (lf 8658034801))) (node (node (lf 120958896832669) (lf 9298077833243826683932) (lf 120958896832669) (lf 120958896832669)) (node (lf 963883583311200390) (lf 105012488142856) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 7231970428395444469768) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277113) (lf 7453376419664914595896) (lf 3277113) (lf 3277113))) (node (node (lf 1400875) (lf 1135043453861691432) (lf 1400875) (lf 1400875)) (node (lf 5302231057) (lf 134153237331988) (lf 5302231057) (lf 5302231057)) (node (lf 112434676557187077582389332) (lf 945857082320945164) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3309923) (lf 1044946171472969802) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1188972292932182020) (lf 13825761358) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 9076653869361651925142) (lf 12885590080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 1044942878508122180) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 909834881834975252) (lf 16846250171) (lf 16846250171))) (node (node (lf 1499287) (lf 1116971880478933008) (lf 1499287) (lf 1499287)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 882780298318807048) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 7231952432688632627242) (lf 3227907) (lf 3227907))) (node (node (lf 1826967) (lf 105565196386344) (lf 1826967) (lf 1826967)) (node (lf 129206509478091) (lf 122608700391436) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 9002893888271801679880) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 8560280143281303289912) (lf 3227973) (lf 3227973))) (node (node (lf 11142112669538808283150) (lf 12215287862) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222141603906) (lf 1004413778718703654) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498612) (lf 972885277557686284) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3309941) (lf 1099005860212736104) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1106053) (lf 105564055560256) (lf 1106053) (lf 1106053)) (node (lf 63225878470707) (lf 112162266415180) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 990896932791222314) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393785) (lf 1044956066809085964) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9887797112474035109892) (lf 9297861653864642740240) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16711688377) (lf 117661435084876) (lf 16711688377) (lf 16711688377)) (node (lf 51133398229021) (lf 972888583004946506) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606779068) (lf 1098997064119549972) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3959660571) (lf 98966516269084) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 1117024657037197408) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 6272640657369000624136) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 8560136024794692288562) (lf 3293461) (lf 3293461))) (node (node (lf 160535408869380) (lf 12885426216) (lf 160535408869380) (lf 160535408869380)) (node (lf 5167947789) (lf 14966161420) (lf 5167947789) (lf 5167947789)) (node (lf 8855513644349823500462) (lf 108856348934156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342673) (lf 8560280145480326545468) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 105557613084712) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447603) (lf 136351656640566) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215052822) (lf 945860937456959544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283625) (lf 846770192460890132) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143082815497) (lf 105562780467216) (lf 18143082815497) (lf 18143082815497)) (node (lf 9224227824150620029082) (lf 16107044948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053652125) (lf 1098993765584724050) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056415) (lf 7231952430489609371686) (lf 2056415) (lf 2056415))) (node (node (lf 33537319477269) (lf 9150449837458353291292) (lf 33537319477269) (lf 33537319477269)) (node (lf 125357547602052) (lf 882780298319224840) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 6936777487219280986120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 7969840217733447778360) (lf 3162411) (lf 3162411))) (node (node (lf 8486322024707295297670) (lf 112156629106728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 115455096930324) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 1044926379994693644) (lf 16443662547) (lf 16443662547)) (node (lf 3178845) (lf 972885278900027460) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 113262180548666) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 909834889686761540) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 972878680487821332) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243008891726479364) (lf 9150512881256066826256) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685107357) (lf 138555109113976) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 1099000919389798492) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 8560235097389424853030) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 1080949679992766492) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 1098953083654496264) (lf 1663051) (lf 1663051)) (node (lf 136355549880548) (lf 7969840191345168711688) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506491) (lf 7969903268128231079992) (lf 3506491) (lf 3506491))) (node (node (lf 1342130966160039946) (lf 98967724130350) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7584096333) (lf 1004396186532397094) (lf 7584096333) (lf 7584096333)) (node (lf 13724936101522781798484) (lf 101162317971468) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3309929) (lf 9002984000946279481426) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1138699) (lf 112161125564492) (lf 1138699) (lf 1138699)) (node (lf 35737953558569) (lf 131954281152576) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 107759388057668) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 1044942872669356052) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 819740897712603164) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1080977167783460942) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 74774038544392) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8560118005998136262698) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 117659824472104) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 111063492804620) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144652) (lf 8117513223126915891208) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162439) (lf 9003056044246666379320) (lf 3162439) (lf 3162439))) (node (node (lf 11745452175) (lf 102266661765178) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222074355730) (lf 1004421475300212774) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 1098986069003108364) (lf 8121147479) (lf 8121147479)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 819744752043212816) (lf 1138823) (lf 1138823)) (node (lf 102816619602099) (lf 138550545711200) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610181) (lf 882803389875388466) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305946681) (lf 1099005860212703244) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154255887) (lf 9664004112) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 136353133035596) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 1044957722653294666) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 1099005860212703252) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 819740900531290140) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 107764958093380) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 7748380183268449107976) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 9002902918560800620594) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 105559559241768) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 105014500835348) (lf 59929625468997) (lf 59929625468997)) (node (lf 8657969261) (lf 120952453234700) (lf 8657969261) (lf 8657969261)) (node (lf 3342675) (lf 1098981670956924988) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630683653) (lf 138546787147816) (lf 4630683653) (lf 4630683653)) (node (lf 103366442524850) (lf 100062001266742) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804250415303) (lf 1044940129259290680) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 1044928579017981972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87970662170760) (lf 113259361976336) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763637916) (lf 1044957723592818776) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023615) (lf 828753598149492774) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 119857237147676) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 909832137216704520) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 7231952413996934955016) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506479) (lf 9002857885863061717048) (lf 3506479) (lf 3506479))) (node (node (lf 31338833174537) (lf 119852807913512) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 120952655151124) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 1044928579017981964) (lf 16846315731) (lf 16846315731)) (node (lf 3408225) (lf 9003002007648207601732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 102265520816186) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957911) (lf 138550948364346) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956297302) (lf 945863680263340100) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255135803) (lf 1098979471933243412) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 79171280338960) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139101174472885) (lf 112156629172300) (lf 139101174472885) (lf 139101174472885)) (node (lf 942183) (lf 1099005867393450088) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 9002983976757023670310) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 8855419025868775440412) (lf 1564833) (lf 1564833)) (node (lf 58829174300683) (lf 105014500835340) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742763) (lf 9002857859474782650376) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 7969939296925250109496) (lf 3375425) (lf 3375425))) (node (node (lf 12550758539) (lf 7527136368864564609070) (lf 12550758539) (lf 12550758539)) (node (lf 1513271053890732108) (lf 1004403883113906214) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 139104664576181) (lf 945859281344233484) (lf 139104664576181) (lf 139104664576181)) (node (lf 3244397) (lf 1098993765584830546) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5033517067) (lf 136350381572192) (lf 5033517067) (lf 5033517067)) (node (lf 1405158271937331240) (lf 8855355995265201438784) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9224371956933029675162) (lf 1099000917779185732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 108858899480596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563860617) (lf 918820090991149084) (lf 14563860617) (lf 14563860617)) (node (lf 1564847) (lf 9298239990318203011150) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 801715503818244104) (lf 7315726437) (lf 7315726437)) (node (lf 3457287) (lf 8560172049193664806954) (lf 3457287) (lf 3457287))) (node (node (lf 6509830161) (lf 837769590141796392) (lf 6509830161) (lf 6509830161)) (node (lf 8634058123378647646346) (lf 115455096930316) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 8560262102494514708488) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 8560172059089269456956) (lf 3293511) (lf 3293511))) (node (node (lf 96218744414351) (lf 105565196648512) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771729391762) (lf 1044957720237375526) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 972888576092618764) (lf 16712130803) (lf 16712130803)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 16174817455) (lf 14631207002) (lf 16174817455) (lf 16174817455)) (node (lf 64327403610195) (lf 1099000915765919782) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880247) (lf 1044950569250865164) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 810733704497561616) (lf 13624500363) (lf 13624500363)) (node (lf 12416639157) (lf 1080969471202164800) (lf 12416639157) (lf 12416639157)) (node (lf 53332555817037) (lf 1044943972181205062) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067049149) (lf 990907372917112852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14564139145) (lf 1116978477548240924) (lf 14564139145) (lf 14564139145)) (node (lf 11806492703664705601568) (lf 131948912312404) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 909801896485748744) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 1044928579286925354) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 100062001020968) (lf 1319057) (lf 1319057)) (node (lf 7315497035) (lf 120959097602060) (lf 7315497035) (lf 7315497035)) (node (lf 16175194319) (lf 9003056017858387312648) (lf 16175194319) (lf 16175194319)) (node (lf 3293515) (lf 7969939299124273365052) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 85766403588124) (lf 1335443) (lf 1335443)) (node (lf 102816619585683) (lf 864791190456238134) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 1044957721042681906) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445145505848) (lf 882796790993436692) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745239183) (lf 1134986279256391696) (lf 11745239183) (lf 11745239183)) (node (lf 103916399648923) (lf 13825212494) (lf 103916399648923) (lf 103916399648923)) (node (lf 51132995575837) (lf 1099000918181838922) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 8560054953404329705510) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 8855274910680699322396) (lf 12550627467) (lf 12550627467)) (node (lf 11953868503918561476612) (lf 122604673466376) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257863) (lf 9002758780282980319240) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 1044932977333436466) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912193109426215) (lf 14362001448) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120960038027460) (lf 105015708942356) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679251) (lf 801731996492808204) (lf 7852679251) (lf 7852679251)) (node (lf 3211609) (lf 7969939303522319876164) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764803079) (lf 113261778591822) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796967) (lf 9298239977124063477814) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1004410481660166204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136904835801273) (lf 97863783038996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5570453523) (lf 131951059927056) (lf 5570453523) (lf 5570453523)) (node (lf 1423205656064114716) (lf 136354072559706) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 778327) (lf 1044956072647655516) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 846767996659007526) (lf 8658067569) (lf 8658067569))) (node (node (lf 103364831715482) (lf 918820091528314908) (lf 103364831715482) (lf 103364831715482)) (node (lf 118211393151111) (lf 1004423672310235144) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 8560117987306438590472) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 8560172056890246201400) (lf 3424567) (lf 3424567))) (node (node (lf 7046766601) (lf 119853210615848) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092016033906830) (lf 12818677780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 882806686598234124) (lf 68727597867123) (lf 68727597867123)) (node (lf 3195235) (lf 1044943972449714246) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9740061023700435124228) (lf 1135012670153392192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135801968418983) (lf 9298276008120105762874) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 990899682979577924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1044938474622779412) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 9150548910053085855760) (lf 5838921751) (lf 5838921751)) (node (lf 139100905971869) (lf 9298140910026889052236) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925349) (lf 747672307484426248) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1098969576329019430) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 864786790262095912) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 105015977410572) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 8117450172732132589576) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 8560262128882793775160) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 891817740720455718) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 891820483057057804) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3482023) (lf 9003056061838852423768) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 131954281660560) (lf 16912908412) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 1004410480452206634) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 1044953867785797644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887580933094851559428) (lf 8043483056850111528976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953526453) (lf 9298276011418640646208) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605909) (lf 1098987168514957382) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 990910671452045332) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 118759605059720) (lf 12080873500) (lf 118759605059720) (lf 118759605059720)) (node (lf 17248559289) (lf 1117010363385905238) (lf 17248559289) (lf 17248559289)) (node (lf 827461) (lf 1044909887320129544) (lf 827461) (lf 827461)) (node (lf 3326221) (lf 7969822200036403380274) (lf 3326221) (lf 3326221))) (node (node (lf 1466531) (lf 102261024309288) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 127558314950668) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 101158828015628) (lf 16040911055) (lf 16040911055)) (node (lf 3244369) (lf 8117540273311982485564) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 1116982328255512604) (lf 1409359877) (lf 1409359877)) (node (lf 8929043885775664726162) (lf 12214501430) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 882806688410271800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554745) (lf 91266713174036) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892968591) (lf 100065222246416) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109979) (lf 14362001492) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766861) (lf 115461539594322) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105535) (lf 801732000385220646) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 8043645193033766928412) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 860288693024784392) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 7748398197666958622728) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 7305757431078695960632) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981531652258) (lf 16643981352) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960038027460) (lf 122608700391444) (lf 120960038027460) (lf 120960038027460)) (node (lf 7718199347) (lf 891803990382395404) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 9002956971651933814852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 138550546030716) (lf 9597689991) (lf 9597689991)) (node (lf 30239992635415) (lf 8855301948771138011194) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1044957721713770556) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 891813885987192852) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161240211) (lf 9150503874056812068880) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 16912449632) (lf 12685107381) (lf 12685107381)) (node (lf 1827023) (lf 120953527591004) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 8560172046994641551398) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 927827290783072284) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 74774039224328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 7305757404690416893960) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359035) (lf 7969885253729721565240) (lf 3359035) (lf 3359035))) (node (node (lf 32438747488267) (lf 819754099905314862) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096335) (lf 134148203995156) (lf 7584096335) (lf 7584096335)) (node (lf 13724936103172250681444) (lf 972878680487821324) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342691) (lf 8117540285406610391122) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9731907719) (lf 1335392) (lf 9731907719) (lf 9731907719)) (node (lf 9076653869361651826838) (lf 117660629778496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 1044942872669577284) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 945863679390810132) (lf 16846119099) (lf 16846119099))) (node (node (lf 1761431) (lf 1134986279256850448) (lf 1761431) (lf 1761431)) (node (lf 532543) (lf 963883575726997582) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 945830694041518088) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 7748461266753439596586) (lf 3252619) (lf 3252619))) (node (node (lf 1564815) (lf 1474600) (lf 1564815) (lf 1564815)) (node (lf 113813212455051) (lf 108864469516300) (lf 113813212455051) (lf 113813212455051)) (node (lf 1126030764498567338) (lf 9002902895471056437256) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260741) (lf 990893080339775544) (lf 3260741) (lf 3260741))) (node (node (lf 11142328850567594852366) (lf 100067638411318) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102157552558725185994768402) (lf 945860936248999974) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980596) (lf 990899676335603724) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3342709)))) (node (node (node (node (lf 1138821) (lf 10939433027) (lf 1138821) (lf 1138821)) (node (lf 1378133375436873746) (lf 1135019268364009548) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 51133264076869) (lf 1004423674591936554) (lf 51133264076869) (lf 51133264076869)) (node (lf 70926621122665) (lf 120953527566348) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9887797112474236461060) (lf 98965710503952) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1116998273120780468) (lf 119860458373196) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718605853) (lf 1004421477716131914) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 1044956066809085972) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6107144219) (lf 1135006072613863452) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 1135039055815114848) (lf 614467) (lf 614467)) (node (lf 134155989721284) (lf 6789149491433807593480) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326229) (lf 9002857882564526833714) (lf 3326229) (lf 3326229))) (node (node (lf 160535408869380) (lf 918839882200645672) (lf 160535408869380) (lf 160535408869380)) (node (lf 7315628109) (lf 134153237331980) (lf 7315628109) (lf 7315628109)) (node (lf 1974385) (lf 111055640625164) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 9003002003250161090620) (lf 3162451) (lf 3162451)))) (node (node (node (lf 106501) (lf 1335336) (lf 106501) (lf 106501)) (node (lf 134702591025331) (lf 138550679928886) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 1004418177973239864) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283609) (lf 909820588183601172) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1140957193) (lf 864770298930003984) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150619963546) (lf 16643981396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944780) (lf 1099000918718709842) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056383) (lf 7969822193439333613606) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 112160655638556) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026932878448541828) (lf 882780300131205128) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 7231925392399170682888) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 8117414170323392626744) (lf 3359023) (lf 3359023))) (node (node (lf 3825541159) (lf 1117004865827602472) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717255) (lf 122609640030228) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1098969576328445964) (lf 16443662515) (lf 16443662515)) (node (lf 3342685) (lf 9002983993249698086980) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11208351879) (lf 1080963977066709046) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 12483035194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 909834883244310596) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 990893079265738772) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046450943836164) (lf 9298086833846011674640) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 9150512914241415659596) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 127550597431391) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 9002956955159259398182) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 1134992876326518812) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 1099000913752653832) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 8117414143935113560072) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 8560199078488010473528) (lf 3522875) (lf 3522875))) (node (node (lf 1342130966965346314) (lf 100067235512366) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6510190609) (lf 860285396503117862) (lf 6510190609) (lf 6510190609)) (node (lf 13724936103172250566740) (lf 1098979471933243404) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3342697) (lf 9003002015344788996178) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2885787659) (lf 136350381572180) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 122608700719172) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 107759387836436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 837755296490520604) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 963883576398102606) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 1098953083653816328) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 9002839863767970807850) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 119858847760424) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 111057050353676) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314408012) (lf 8560235080896750436360) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211591) (lf 1098979471933669432) (lf 3211591) (lf 3211591))) (node (node (lf 16040452267) (lf 12886376512) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 990896932522786854) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 1044943972181000204) (lf 8121147447) (lf 8121147447)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 864780748316999696) (lf 1204359) (lf 1204359)) (node (lf 100617462112403) (lf 837769591886659638) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972254741) (lf 1004410480989077554) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 134148204101644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239495) (lf 918813493921382416) (lf 3154239495) (lf 3154239495)) (node (lf 67623924949035) (lf 138552156323916) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057741) (lf 111063493083210) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 134148204101652) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 9150404801462079504412) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 12818677855) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 7969741112153366380552) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 9002920932959310135346) (lf 3473695) (lf 3473695))) (node (node (lf 56628003282983) (lf 1135012667535654952) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458639373) (lf 122606686879764) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 127550328307724) (lf 16175194345) (lf 16175194345)) (node (lf 3408215) (lf 7969885260326791331908) (lf 3408215) (lf 3408215)))) (node (node (node (lf 565253) (lf 11678277678) (lf 565253) (lf 565253)) (node (lf 134152768102578) (lf 1116992771199762486) (lf 134152768102578) (lf 134152768102578)) (node (lf 119311441649815) (lf 1098983324787834936) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 93465736462356) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1204243) (lf 9664364560) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553297830044) (lf 118760074477656) (lf 138553297830044) (lf 138553297830044)) (node (lf 1958111) (lf 9002839861568947552294) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 10469769244) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512300269574) (lf 1004413776705437704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108807751488355205487820840) (lf 7453313342881852227592) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 7453367412465659838520) (lf 3162419) (lf 3162419))) (node (node (lf 57728185999399) (lf 6443139112) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 122610311200788) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 1098971775351734284) (lf 16846315699) (lf 16846315699)) (node (lf 3440993) (lf 1044942872938086468) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 1135009369000935482) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885015) (lf 1004418178778546244) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 882808885621522452) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243039678521843716) (lf 1080943082922999824) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12953559197) (lf 1117004865827668044) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 134153237332076) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 8560280133385698639910) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 9298140883638609985564) (lf 1826977) (lf 1826977)) (node (lf 58829979607051) (lf 122606686879756) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960523) (lf 7305793433487435923464) (lf 7449960523) (lf 7449960523)) (node (lf 3408193) (lf 8117513249515194957880) (lf 3408193) (lf 3408193))) (node (node (lf 15772115115) (lf 112161863598126) (lf 15772115115) (lf 15772115115)) (node (lf 1513262256589733904) (lf 860290894061338662) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 139104933028069) (lf 972880879511109644) (lf 139104933028069) (lf 139104933028069)) (node (lf 3260781) (lf 8560280160873489334360) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11476787339) (lf 138549404860512) (lf 11476787339) (lf 11476787339)) (node (lf 11511308769138242404392) (lf 9150503900445091135552) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9224371956933029609626) (lf 1004413780866187334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 1098987168514752532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14564139159) (lf 85767544438812) (lf 14564139159) (lf 14564139159)) (node (lf 1581121) (lf 117654187327572) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 828737101985120264) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 882798992701292586) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 864791188308672552) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 122609640030220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 9002983960264349253640) (lf 7449927727) (lf 7449927727)) (node (lf 3342663) (lf 9002893916859104002108) (lf 3342663) (lf 3342663))) (node (node (lf 8781505959233624260750) (lf 13691682892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 105014501408806) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 1044946171204288524) (lf 16712130791) (lf 16712130791)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 1581201) (lf 1474656) (lf 1581201) (lf 1581201)) (node (lf 48933972369429) (lf 860288695306485802) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 115455969345548) (lf 16577781975) (lf 16577781975))) (node (node (lf 909820593553129611) (lf 7084252365015470014480) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 136901614297269) (lf 1116998268757999680) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057755) (lf 1044957722384859206) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 1044950569250865172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101165808402568) (lf 1134992876326158364) (lf 101165808402568) (lf 101165808402568)) (node (lf 11806492703664705568800) (lf 136347495694420) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 893029) (lf 945830694041583624) (lf 893029) (lf 893029)) (node (lf 3244301) (lf 9003056036550084984874) (lf 3244301) (lf 3244301))) (node (node (lf 1581217) (lf 1135007169977434152) (lf 1581217) (lf 1581217)) (node (lf 5167996941) (lf 120952655151116) (lf 5167996941) (lf 5167996941)) (node (lf 16175194287) (lf 1098953083654602760) (lf 16175194287) (lf 16175194287)) (node (lf 3342667) (lf 8117513251714218213436) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 98966986522652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133603213631667) (lf 9298023804341949300790) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 1098983324385181746) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 945847186716147732) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892722831) (lf 864790094165835792) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393267) (lf 131955220676686) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 1004421478253002834) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 765703203366191142) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 9150422815860589019164) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 860278797419986952) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 6789167505832317108232) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 9003056040948131495986) (lf 3260709) (lf 3260709))) (node (node (lf 10847144912192706764806) (lf 14630469672) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120960038027460) (lf 122607894986772) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 828753594659684364) (lf 7852679219) (lf 7852679219)) (node (lf 3227993) (lf 8117513256112264724548) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2617434119) (lf 12080930900) (lf 2617434119) (lf 2617434119)) (node (lf 31339772796951) (lf 105565599039546) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 1004411581171810364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 1098976173398310932) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013723795) (lf 136349106503696) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656265465884) (lf 138553095848026) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 778319) (lf 1044956066809110620) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 9002857875967457067046) (lf 8658067553) (lf 8658067553))) (node (node (lf 120957017759898) (lf 8043699236229295472668) (lf 120957017759898) (lf 120957017759898)) (node (lf 127007486173319) (lf 1044909887320743944) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803301) (lf 828737105475076104) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506487) (lf 882806689282687032) (lf 3506487) (lf 3506487))) (node (node (lf 57728185999369) (lf 136347495694376) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510207053) (lf 7248535572) (lf 6510207053) (lf 6510207053)) (node (lf 68727597867109) (lf 891813885987192844) (lf 68727597867109) (lf 68727597867109)) (node (lf 3228003) (lf 7969939306820854759498) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1188972292462395396) (lf 13691543628) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7010591510958326464662) (lf 112163071557696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 990899676537126980) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 103361341259796) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237139) (lf 981863890047156240) (lf 1237139) (lf 1237139)) (node (lf 16980091037) (lf 1117004865827766348) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 828737101985054728) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8560090984400371990570) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 100067638165544) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 107764957872140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 8560172030501967134728) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 972878681830260792) (lf 3178821) (lf 3178821))) (node (node (lf 25841409253391) (lf 837769598329110582) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 1004411579695415334) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 909834881834975244) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3195253) (lf 1098997064119713880) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 112162266316876) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1004411579963850794) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 118754504278028) (lf 2039929) (lf 2039929))) (node (node (lf 9887797105876965343236) (lf 702640713149677584) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136902151184565) (lf 113263388508236) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398294557) (lf 1099000917913403462) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975708) (lf 1044953867785797652) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 972878685320429704) (lf 918833290499686428) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9445602264933595545760) (lf 1135024762163822678) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443580645) (lf 74774038609928) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 9002839868166017318962) (lf 3178773) (lf 3178773))) (node (node (lf 19596115972) (lf 1116994970222805032) (lf 19596115972) (lf 19596115972)) (node (lf 6241755205) (lf 12818677772) (lf 6241755205) (lf 6241755205)) (node (lf 16040911023) (lf 103358119706636) (lf 16040911023) (lf 16040911023)) (node (lf 3260753) (lf 8560262131081817030716) (lf 3260753) (lf 3260753)))) (node (node (node (lf 73733) (lf 12080930856) (lf 73733) (lf 73733)) (node (lf 8929061900174174208146) (lf 12214599734) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103366625961301253300994070) (lf 1004410481391730744) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775456473) (lf 1098969576328445972) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7600842263877932630150) (lf 819734302656217104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260044443) (lf 14630469716) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733389981) (lf 115455969452114) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056439) (lf 9002812839971183280166) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 864776896805077020) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358017388738) (lf 1004403881100640264) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781927) (lf 8560054936911655288840) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 7453331383668640809016) (lf 3326247) (lf 3326247))) (node (node (lf 1035923583015338118) (lf 16912449576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14765629636) (lf 122608834625556) (lf 14765629636) (lf 14765629636)) (node (lf 16577896691) (lf 945847186716147724) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 8117540277710028996676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 837769597188259894) (lf 10134560903) (lf 10134560903)) (node (lf 65424633258023) (lf 9150449853951027707962) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 891820484734795844) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302006923448) (lf 909828284765110292) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14161436819) (lf 9298077826646756917264) (lf 14161436819) (lf 14161436819)) (node (lf 103916399665309) (lf 136355548954736) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510321753) (lf 122610311331932) (lf 6510321753) (lf 6510321753)) (node (lf 8658034753) (lf 882796793678037030) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 981870486714220572) (lf 221207) (lf 221207)) (node (lf 1035945575395639430) (lf 122604674187272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093924) (lf 7453331357280361742344) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391803) (lf 9002902921859335503928) (lf 3391803) (lf 3391803))) (node (node (lf 58827831894059) (lf 837768498414829614) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510206993) (lf 134155384815636) (lf 6510206993) (lf 6510206993)) (node (lf 13724936103172250681428) (lf 990893079265738764) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3178857) (lf 8560262143176444936274) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9731907717) (lf 16107462768) (lf 9731907717) (lf 9731907717)) (node (lf 9076653868811560468630) (lf 119859653066816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1044957722250641476) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 972885277557686292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 9150666003643397701648) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 981897974504915022) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 990866690986311688) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 7969822195638356869162) (lf 3285391) (lf 3285391))) (node (node (lf 1826959) (lf 112162266251304) (lf 1826959) (lf 1826959)) (node (lf 129207314784459) (lf 108858027065356) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 909801898767892488) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 9003002001051137835064) (lf 3293509) (lf 3293509))) (node (node (lf 11142328850567594819598) (lf 12483723322) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438002440724053245970) (lf 1004418176765280294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748852) (lf 1044942872669356044) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 136350381572163) (lf 1204357) (lf 1204357)) (node (lf 1378164161762451474) (lf 138550545711188) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 64327672078421) (lf 1098971775352168490) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306077785) (lf 1098999263142838284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 837748699420753936) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 13690994764) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 1004423676739420234) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609204125884) (lf 1098999263142838292) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107389979) (lf 7084369465202851627036) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 9298276037806919712880) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 6936723444023752441864) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 7969876243231931924530) (lf 3391773) (lf 3391773))) (node (node (lf 19596607492) (lf 927847081589604392) (lf 19596607492) (lf 19596607492)) (node (lf 6241755149) (lf 134148203995148) (lf 6241755149) (lf 6241755149)) (node (lf 7584211053) (lf 115454224007180) (lf 7584211053) (lf 7584211053)) (node (lf 3277139) (lf 1044938474891575356) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630618117) (lf 548904) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460787) (lf 9150503894947532996662) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804250415315) (lf 972882535221231672) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283577) (lf 945849385739436052) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214731789) (lf 864770299735310352) (lf 2214731789) (lf 2214731789)) (node (lf 9224227823600260169882) (lf 16912449620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510666272924) (lf 1004423677678944344) (lf 121510666272924) (lf 121510666272924)) (node (lf 2023663) (lf 8117396146029278461990) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 113260167282716) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 1004410478170505224) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 9002812823478508863496) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 8560136028093227171896) (lf 3408175) (lf 3408175))) (node (node (lf 2751782921) (lf 1135019264605519912) (lf 2751782921) (lf 2751782921)) (node (lf 113813078204559) (lf 118760074313748) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 828755793682972684) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 8560280149878373056580) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 1116992774085738550) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407757334) (lf 131953878499386) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498068) (lf 1004413780731969604) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8255332411) (lf 1044936275599491092) (lf 8255332411) (lf 8255332411))) (node (node (lf 1243039678521843730) (lf 963849490866536464) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12953559221) (lf 963882476215369804) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 127558314983528) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 8560262118987189125158) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 963856088607408156) (lf 1319063) (lf 1319063)) (node (lf 50032947060747) (lf 12817956876) (lf 50032947060747) (lf 50032947060747)) (node (lf 8255283307) (lf 8560136001704948105224) (lf 8255283307) (lf 8255283307)) (node (lf 3277117) (lf 909828287046959160) (lf 3277117) (lf 3277117))) (node (node (lf 12550791339) (lf 819750795330633774) (lf 12550791339) (lf 12550791339)) (node (lf 7583932433) (lf 1004400584578973734) (lf 7583932433) (lf 7583932433)) (node (lf 139104933028083) (lf 882808885621522444) (lf 139104933028083) (lf 139104933028083)) (node (lf 3178861) (lf 1044950569519480914) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033271307) (lf 138549404860500) (lf 5033271307) (lf 5033271307)) (node (lf 66524279136297) (lf 138551351017536) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 1098986074036666436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 1098986069003108372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 864776894657396764) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 1135020364117311566) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 747672307484491784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 8560136020396645777450) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 12080381992) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 122609103093772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788191944845590604) (lf 945830695786921992) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227975) (lf 7748515319844572790844) (lf 3227975) (lf 3227975))) (node (node (lf 11745419407) (lf 918839889180065856) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 1004423674323501094) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798647) (lf 1098987168514752524) (lf 7986798647) (lf 7986798647)) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (node (lf 133602945179827) (lf 105565330604086) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610133) (lf 1004411580500721714) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950943288) (lf 765703198936973332) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 79170474672144) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 13825114190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 111057922941002) (lf 53332555702301) (lf 53332555702301)) (node (lf 974959) (lf 6567806593440074252326) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 102265050841116) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 105012487356424) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8117315064743311228936) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 9002956961756329164850) (lf 3490079) (lf 3490079))) (node (node (lf 30239724199943) (lf 13690830888) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551661581) (lf 105014769303572) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 7247921164) (lf 17248952553) (lf 17248952553)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 100067639058486) (lf 13221568645) (lf 13221568645)) (node (lf 134153036538034) (lf 1135007169977679926) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804116164807) (lf 1098979471933562936) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185305) (lf 1098971775351734292) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422724115) (lf 117657408552976) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 118754504335448) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 7231970444888118886438) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 131951865233436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 1004418174752014344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 7748461248061741924360) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277107) (lf 7748515317645549535288) (lf 3277107) (lf 3277107))) (node (node (lf 57727112241161) (lf 136347495596072) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 127550328922132) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 1044932977064558604) (lf 16309182643) (lf 16309182643)) (node (lf 3490145) (lf 9003056050843736145988) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 981886979791339578) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644776150) (lf 972885284470063172) (lf 16644776150) (lf 16644776150)) (node (lf 16980599019) (lf 891816085010481172) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 1116971880478834704) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 1135019264605585484) (lf 16980123837) (lf 16980123837)) (node (lf 942147) (lf 134148204101727) (lf 942147) (lf 942147)) (node (lf 17249018049) (lf 9003001991155533185062) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 1134992876326617116) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 105014769303564) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255266891) (lf 7453367386077380771848) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 8560235107285029503032) (lf 3440961) (lf 3440961))) (node (node (lf 8633913991695749628042) (lf 11677630510) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052682756112) (lf 882810541465698342) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139104933028021) (lf 1044938474622779404) (lf 139104933028021) (lf 139104933028021)) (node (lf 3309933) (lf 990910672525819992) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13624270987) (lf 1117024659922944112) (lf 13624270987) (lf 13624270987)) (node (lf 1405189058262908968) (lf 1116998268757901376) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9224371956382669815962) (lf 1004418178912763974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 111057922768916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416458889) (lf 963856087935942684) (lf 12416458889) (lf 12416458889)) (node (lf 11806208975238779568160) (lf 119853210615892) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 846751500763037704) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 8560235099588448108586) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 12214255656) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 118760074313740) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 8560280116893024223240) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 8560181066288524214332) (lf 3162443) (lf 3162443))) (node (node (lf 1581231) (lf 13825900622) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 122606687453222) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 111057922768908) (lf 16712130775) (lf 16712130775)) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 1974465) (lf 16107602032) (lf 1974465) (lf 1974465)) (node (lf 51132995625029) (lf 882810541734133802) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 1098993765584617484) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559947) (lf 85771570872336) (lf 15944059559947) (lf 15944059559947)) (node (lf 12953526455) (lf 1135012667535917120) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 108858899685446) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 115455969345556) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118757994446984) (lf 783712102706954268) (lf 118757994446984) (lf 118757994446984)) (node (lf 12953559225) (lf 138546787385428) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 972852292208459784) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 1098971775352274986) (lf 3260685) (lf 3260685))) (node (node (lf 1368227) (lf 864793387331960872) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 122610311200780) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 91262015406092) (lf 16040943823) (lf 16040943823)) (node (lf 3178833) (lf 8560235109484052758588) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 6863008549520194945170) (lf 112162400469046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 1099000916571226162) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 972868784883023892) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706443) (lf 12080775184) (lf 13892706443) (lf 13892706443)) (node (lf 102816351084699) (lf 136353267253326) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 1004423677276291154) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 9002776811174164250662) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 105563585773596) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 1004393985495842824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 6936741458422261956616) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 1098976173398786098) (lf 3309861) (lf 3309861))) (node (node (lf 127005875298439) (lf 786472) (lf 127005875298439) (lf 127005875298439)) (node (lf 13758972100) (lf 107764957872148) (lf 13758972100) (lf 13758972100)) (node (lf 7986896947) (lf 846767993437601804) (lf 7986896947) (lf 7986896947)) (node (lf 3277145) (lf 8560235113882099269700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4765048839) (lf 117659825102934) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508531) (lf 864793388674187322) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061472918) (lf 972882535489667132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360888) (lf 846777889042399252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 138548129792016) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187765) (lf 16107044960) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827035) (lf 1044957723861254236) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 7748515307749944885286) (lf 8658067521) (lf 8658067521))) (node (node (lf 120958896808090) (lf 918820092333621276) (lf 120958896808090) (lf 120958896808090)) (node (lf 1035945575865442498) (lf 1044957718224109576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 9002839845076273135624) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522871) (lf 9002893914660080746552) (lf 3522871) (lf 3522871))) (node (node (lf 10920940896786378440712) (lf 138546787385384) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7583948877) (lf 14966161428) (lf 7583948877) (lf 7583948877)) (node (lf 68727597867093) (lf 909828284765110284) (lf 68727597867093) (lf 68727597867093)) (node (lf 3260771) (lf 972888577434910794) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1188972292932182022) (lf 13691805772) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 9076653869361651925158) (lf 113262583201856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 1004423676336767044) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 1098981670956531732) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237127) (lf 9298140877041540218896) (lf 1237127) (lf 1237127)) (node (lf 9298023808194401697948) (lf 1135019264605683788) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876163) (lf 846751500762972168) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 9002812842170206535722) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 102266661453864) (lf 1564823) (lf 1564823)) (node (lf 120410416455883) (lf 107758515421196) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 882780301003620360) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 9002983986652628320312) (lf 3195205) (lf 3195205))) (node (node (lf 61026049810471) (lf 864791196093382710) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 909832139229970470) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135043461982863540) (lf 945863679390810124) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3277173) (lf 9003056064037875679324) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 9518817189505810874372) (lf 3539327) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 32439284424723) (lf 981896881033134156) (lf 32439284424723) (lf 32439284424723)) (node (lf 46734814781461) (lf 972882534281707562) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 1098997064119549964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9887797112474236461066) (lf 8855139796094808195088) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16711622837) (lf 13690896460) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 1004418179181199434) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975676) (lf 118754504278036) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118759605141640) (lf 98966516170780) (lf 118759605141640) (lf 118759605141640)) (node (lf 565315) (lf 1135026961187078234) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1098953083653881864) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 8117414167024857743410) (lf 3277077) (lf 3277077))) (node (node (lf 19596607528) (lf 1135009369000722472) (lf 19596607528) (lf 19596607528)) (node (lf 7315497029) (lf 7248535564) (lf 7315497029) (lf 7315497029)) (node (lf 16040714415) (lf 107756703088652) (lf 16040714415) (lf 16040714415)) (node (lf 3293521) (lf 9002983988851651575868) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630585349) (lf 12080144424) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273685835922) (lf 131953610063926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 1004411580903374904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 828755793682972692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 102264245534736) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 786516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 122609640243282) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 6936804525309719674918) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 8855301932278463594524) (lf 18143888187405) (lf 18143888187405)) (node (lf 112163408068740) (lf 1004406080123928584) (lf 112163408068740) (lf 112163408068740)) (node (lf 15503777959) (lf 9002776794681489833992) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 7748479288848530505784) (lf 3424553) (lf 3424553))) (node (node (lf 1035927981061849222) (lf 112155823800360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 122609103093780) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 972868784883023884) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 8560262135479863541828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 864791194952532022) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258007) (lf 112162668904506) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882133) (lf 1004411581708681284) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854496202495295672) (lf 945857082320945172) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 945853788618670227) (lf 927820693713305616) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139100906021045) (lf 138554572243056) (lf 139100906021045) (lf 139100906021045)) (node (lf 106390194929471084095537184) (lf 1098999263142862940) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 9002893904764476096550) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 85768350105628) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 1098953083654234120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549880550) (lf 7748479262460251439112) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473723) (lf 7748542339243313807416) (lf 3473723) (lf 3473723))) (node (node (lf 1342130966965370923) (lf 12081020974) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7583948817) (lf 860280998456541222) (lf 7583948817) (lf 7583948817)) (node (lf 13724918087124272316500) (lf 1044936275599491084) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3211625) (lf 972892975481421906) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79174032212100) (lf 16912769148) (lf 79174032212100) (lf 79174032212100)) (node (lf 1515577) (lf 12885688384) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 107764958199876) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 990899676335603732) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 9298239956233342550032) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 113256140800078) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1044909887320064008) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 8117396148228301717546) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627507527822) (lf 12080283688) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410282221707) (lf 122608834625548) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408036) (lf 9002920909869565952008) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 1044936275868319800) (lf 3342661) (lf 3342661))) (node (node (lf 11745452199) (lf 102266661666874) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020455122562727954) (lf 972882534013272102) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 107759387836428) (lf 2023543) (lf 2023543)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 98966986424336) (lf 1335429) (lf 1335429)) (node (lf 1378164162030886930) (lf 119858847809626) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 51133264076821) (lf 882810542271004722) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306077753) (lf 127550597431308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973579) (lf 864770297587630096) (lf 1140973579) (lf 1140973579)) (node (lf 33539064487979) (lf 131955086458956) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 1044946171204460618) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 127550597431316) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 819740899725983772) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 12818571276) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 7231871349203642138632) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 9002893911361545863218) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 105558753935400) (lf 1368103) (lf 1368103)) (node (lf 7315496973) (lf 134155384815628) (lf 7315496973) (lf 7315496973)) (node (lf 7584194665) (lf 118753161543692) (lf 7584194665) (lf 7584194665)) (node (lf 3293523) (lf 9003056046445689634876) (lf 3293523) (lf 3293523)))) (node (node (node (lf 172037) (lf 10939433000) (lf 172037) (lf 172037)) (node (lf 134702859493557) (lf 9298086854736732602422) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 1004423675531460664) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 990885382684229652) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731956873) (lf 112159850332176) (lf 9731956873) (lf 9731956873)) (node (lf 1548349) (lf 14362083414) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 1044953873624399960) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023647) (lf 8560118003799113007142) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569877) (lf 10469670940) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630687883271) (lf 1004411577682149384) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 6936804508817045258248) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 846777892263657528) (lf 3457327) (lf 3457327))) (node (node (lf 7046766631) (lf 113256140750888) (lf 7046766631) (lf 7046766631)) (node (lf 131405532717199) (lf 122610042732564) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 972870983906312204) (lf 16577880243) (lf 16577880243)) (node (lf 3375457) (lf 990899677409542212) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 1135007172595253302) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 136351925076026) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346977364) (lf 945863686705791044) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8255266875) (lf 101162317971476) (lf 8255266875) (lf 8255266875))) (node (node (lf 1243039678052057092) (lf 981863889644453904) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115557138589) (lf 981896874993287244) (lf 106115557138589) (lf 106115557138589)) (node (lf 876647) (lf 1099005860212703327) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 972868786225610790) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 981870487116922908) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 14965440524) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 846751503984590856) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 9002920936257845018680) (lf 3350935) (lf 3350935))) (node (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 7584096273) (lf 860288695038050342) (lf 7584096273) (lf 7584096273)) (node (lf 136905641320629) (lf 891816085010481164) (lf 136905641320629) (lf 136905641320629)) (node (lf 3195245) (lf 9003056058540317540434) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2885902347) (lf 131952334995552) (lf 2885902347) (lf 2885902347)) (node (lf 66524816023593) (lf 918839882737614912) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 1098986069003329604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 972886377069330452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416376969) (lf 10469310492) (lf 12416376969) (lf 12416376969)) (node (lf 1564855) (lf 9150666037728258162766) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 765686706262409224) (lf 1876069) (lf 1876069)) (node (lf 3408135) (lf 7969876238833885413418) (lf 3408135) (lf 3408135))) (node (node (lf 4362346513) (lf 138550545711144) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 115461539381260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314358860) (lf 9002956938666584981512) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260743) (lf 7969876248729490063420) (lf 3260743) (lf 3260743))) (node (node (lf 16040452263) (lf 105565196550208) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 1044940128051331110) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 945866977925742604) (lf 7986667575) (lf 7986667575)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 89619862126608) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 7527136373262611120182) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672045637) (lf 1004418177570586674) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950812216) (lf 828753594659684372) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956875) (lf 79171279978512) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550600218) (lf 117661569302606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 122609103372362) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 6789167522324991524902) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 837755298235498524) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 74773166129160) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 9002983983354093436978) (lf 3178789) (lf 3178789))) (node (node (lf 56628540203047) (lf 13825065000) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 122606955347988) (lf 59929625468941) (lf 59929625468941)) (node (lf 140753663541480) (lf 134148203380748) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490135) (lf 7969903274725300846660) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 105565197197376) (lf 1105927) (lf 1105927)) (node (lf 134153036562613) (lf 1116992771199860790) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211661586583) (lf 882810542942093372) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185273) (lf 882803388063301652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 119856431841296) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 14630518874) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 122610042896472) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 8117414160427787976742) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730843) (lf 136349911810076) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736550504384708614) (lf 972882532000006152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 7969822176946659196936) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309875) (lf 7969876246530466807864) (lf 3309875) (lf 3309875))) (node (node (lf 3825541129) (lf 138546787287080) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770998050958) (lf 127558314950676) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 1098976173398310924) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3514795) (lf 1098986069003436100) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061023700435124228) (lf 105564055699520) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135802102669479) (lf 1135009369001033786) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 972885278027612228) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 909830483788398612) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 1134986279256752144) (lf 3691175955) (lf 3691175955)) (node (lf 12685058205) (lf 8043744298613848326220) (lf 12685058205) (lf 12685058205)) (node (lf 13060808272824844976194) (lf 134155384815724) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17248952513) (lf 1044926380263669798) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 9298239962830412316700) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 105015306240012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 7748515291257270468616) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 9002956965054864048184) (lf 3506497) (lf 3506497))) (node (node (lf 1548459) (lf 11677728814) (lf 1548459) (lf 1548459)) (node (lf 1728595) (lf 882796792805621798) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 103361341259788) (lf 136905641205941) (lf 136905641205941)) (node (lf 3342701) (lf 9003002018643323879512) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11476885643) (lf 1135043456478969976) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058732695592) (lf 1135012667535818816) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1810525) (lf 1004421477447696454) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 1098989367538040852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14563942537) (lf 981870486713860124) (lf 14563942537) (lf 14563942537)) (node (lf 11806492703664705601592) (lf 1080983764853276756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 860261) (lf 882780298318872584) (lf 860261) (lf 860261)) (node (lf 3326217) (lf 945849387484594218) (lf 3326217) (lf 3326217))) (node (node (lf 10805813393) (lf 918834384642424872) (lf 10805813393) (lf 10805813393)) (node (lf 5167996997) (lf 118753631862796) (lf 5167996997) (lf 5167996997)) (node (lf 16175194347) (lf 9003001974662858768392) (lf 16175194347) (lf 16175194347)) (node (lf 3195211) (lf 891816087560699964) (lf 3195211) (lf 3195211))) (node (node (lf 1433745) (lf 1474644) (lf 1433745) (lf 1433745)) (node (lf 51133264076883) (lf 1098983323579875366) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130743) (lf 1098989367538040844) (lf 16712130743) (lf 16712130743)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p28365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd604c81ec8a37146c2d3824d09be069437a87ca85670bd415950a989fa14fa2c4c58d0b1213d2191c30f0645429e03981d2a14b404c38050a38d5a1a8c32650a181d6111284fc035213542760a9815d020d426e28183288edb1ed43b65099817e00dc208902b212f408406b47118f6a1c4284ac59d0b361afa849c68b0bcd42463b787138eae1c4a847d08f0846102c6bb508f9ae210446bf508d89d613b43364ffb8a5e3fea845c453099d422636c8690a10f15e4178809903d542163638300a1070c3c1c785030649420603986eca0ff14142ac807320a60744809871ea0fb418c36a86bea0f70c6426584c9069d41e6317863f0d7d41de03c81d08e771fe439d5075830641ce05280b8a0e306fc0da8eb0821f14242828fbe8217042c0aa810ea0df03341fe425385de094a836c6e50ecd41661759058a0d700bc19241ad830e016c0fb81aca0d3095c7fd50678eb21cce4038732a0cb05640b580b88e2b200438a50638cba196c27a5061830e06b27fdc1871ff5417e32f84af0d2141762bc819903d90efe26580ab077d416e3af87bd8f7e1ef282cc17b0609415632c8115053941462bf86bea087131c17a866b0d7d409e2de80cd045505262d684f50bf617a20a3c14702a605223e7c4df0f9e15d27b3c4ff03253d2e28e8047067d1bee0c180b88de3064403186eb8e421b963fd86fa804313dc0108f630a1e3cfc01d819500423d8c28786f11e7d0cbe02180648043008469f81c3005a13dc7b281910e461bac382832f1ea2372c03a838b0dc930d638f81928c9f198435f464b8c9e1a9432546e78dae1a32197cc35004234fc8138f6709ee139c271832f1e7e3d940e1904306ee372c1d781c303221c843738789072e3d2a821c37d07423d8433a85970322134c802d0450e453d2e059859707b93c2e0e18190986b008469f8dcb005201c427b8f650f2b070c0c887318e461bac38286ec8e5719d41cf85748ddb00a41cb86e581660232010d0271ece13a427384e509c230d43768019003e01c401084d909b6168c2d28f591e163d948028f5101063bb46e5803320561c7c372872b0e62074c3ca82951d6608bc0db8241034a011c7a5834d087e10f413550058dda3d948138f670042168c7ac84dd09b601c400f84f709ce13941fd845f0706165c1b190050ae10cbe18f832e8fb31da42cb86eb0fb215c281dc7710ec90cbe81385330a2500867b286ed204e14cc2898021065d40ce26f87cf8faa1fe43e040218aae0e0c010432fa04e3d9c7a88dcb00660cbc75987950e621b9438f902a8f2b1bb47a880831dda1564038801909d213840e881e303590cbe3768dcb0066020c77685590a66409c2898019002613dc27384e10a3206dc0c8871f0dca1f0426f83111e960d2c1b5832e8ddb409c7b384f709d2139c27187cf20763cfc01e8f65004a394401b905520663acc28c90430e3e1c9437286ed0f821f9c82b8f610f2a0c4c2ab84dea067409c7b387cf09d2139c81d8f3f007a009482a8e51006e3d9427b84e309c2414481981ad1dda078c2ac81950e3e1c9437286ed0e621f9c0e8905700f23d843cacf5107421e5282ac5a30b4a3d640668f0aa0a3394401b90271ece13dc0c987250dda1f9c39186eb0fb240ec79f8f6520aa0df482b90511ec1415e33a84230ba14156273903b1e7e00f419747958f2a0de2829c033032941461d08f510b2e413e2ab8570a07740ec378c7270de21db401d830f204e3d9c27b8e51084a0c9a826c5590ae1412e33b84d2a09305f408447cf809e3acc27b81b71eca1f3c0c750478ed241163f687d8a08713dc0db81908f9f013c75981b709ee1f3a820c6770ba11f3e39086e70f9e01447a5903f8a2e40f62cb853ca04f3d9481385111e7e40ee01d84f7032940d681a8730a06713a427081b72065409e39386f10eda144479f803b061e13dc1c783248f2b1e5421184111ec211947ac47958f2a1f9c81385d10cea3d8281cc6ed0fce174281bc60901ea09a281ac7f90ec940ce75981ef035900867b2850f1ec613dc27080710626165c0108571200a0d82010c02100320ebc1d8834b1e9540c600c801300dd40be2838039084a0ca2816c411017e0362815c509032940a630480f50889409e22f84651eb2409618a85a3017e0fba811c0d920431c94387c7e10e1d1df63be87f90e01407e31386310d7d407609a839f01251fbe31187418e82201c3f745778c5a18f435f457386364072269c57709a615ca80ec56901060dda80dc4d70a790efe2c783be8d2b0c5c19746938d261a8c34a472d89960efa37ac6f50e591de63da8778a03315c480bc5930a9540563fc877c86670c5c19947718dca1dc2809c7f90e6140462ac81d0a01f03ac0b7500d8dda1e52805c5170679402637387ce8e7b1bb439e47738dce1dca803c317066140163be87f90fa91e0e3788782a0071fe4395500181de03cc0124fff81e203b40124ffd81ce03940124ffb80b606ba2f6c4c706ce0efa181c2eb0605179e2f684e50bcd237646e88d908a2235279dcf3b07fe104c79e4f3b9e7e101c7ac438987123d541ce8f3a87130e2c1c48f449ff32a541eb88b69fef2b1c1e988c29feb0f441e38aa29fe7014c02b816e9fe310042098e829fdf0c3c20d83229fdb00b401b803319c13f767f68e0d07363f727f6c39d073238227f5c17b0601) (q (ReplayFast.packedGroup 6 0x1dba898c16502093fae335847c8beb194c08882ed093e1b140ba84bf0f6e1ee43a587150fce0a7c14e813b027a19f433d8feb00e615642d280bd011215c43ea90130e761c740e882150bea15ec3e2446381d209a208ac11508c544be0ab8165020d44b6292912b809e4182894c5850b3d449e2929060a24b1b1c18151238a5e0d32890c15f0171447e08984930ca2118a88ec36708f5446e2829117200a15d2878c367024e19ac23d50ef82e6435e3688302a15b042c0748292a13f14342a6509b809a01ba845c57d03d94216291854ca0ef40343b5506b8fce1ee282bc3ad074e0d9c25b404d809601340b7505182a21f1a815c583078140762c1859ea0171b1424f84ce9fdf03342de822c9fd719ec280867c829717c40a5480f85ee42b2406cfa321ad202e365908a901300c480e48078a02415a402c50920811cae280872a9003131c87847ff898243ba3fdc39d213d1fe632e90508deb0bc437a47f385d642123f6c30f21351f8e187906a8f7f157c83b47b58622402a1b2c03720550c16175830483d70bc40f5433f86260d9219cc31106710bbe188833e84ab0bbc12a41ed85e207b20f4c2f103d10d8618983608f5f0bac7f5430185d60c0217fc2eb05fd0bf617582fc864b0c3c192476380723fba190c30f06410ca6187832887db0c541f6433b86220cea19ec31106790fa618a83e887e30c541f843eb862a0faa231c4c108c51d863b187608ea71d8c3a947478ec61d1a0a8c7bf02a11c5e3df87168eaf1efc3d7400f8eae003a394c7570e511c2e3ab870a8dff1d5c37f46ef8f6a1bba3c7c7b50f1d1c263da87088f2f1ed43cb46f38fc61bca39bc7e30e6d1e763f9879c8fcf20043ff47ad90021eb23a6c8010e991f1640387c48def201c37b47ab900e1eaa3a5c8070e951f863f087e68f4f1f843d347558fc21d523a4c7e10e911e2e3f6878a8f031fb43c047058fda1c123d1c7fb0f451e263fd87888e3b1fe438e46e38ff21b8a3c9c7f90f251a8640586a08f97203c35047c990121a823e3c80d0d411f1640286a089bf1f1c26f47c38f8a137a3e0c7c309bd1c763e084de8e371f2c26f47198f92137a0a8c71d02a11be638d81508def1c640a840498dee0122379c6f90091003e379800e8ddf1bbc00746e98dd2003a371c6e3001d44662808194853b0bb414e429f85da0a7a230c4c108c110ae261842a885f130c217442d898610b2218c4c308610d7e189835e86c70c4c1b1435d86260d721f7c31507dd133e25f84ce9fe3106c7f8510182f64402875c2f521d50cc618b8330a16b0bcc85a50bf830e42fa850c4c9214143160c490c4a16f0bd485b42d985160b62834c52f20d141663699058a0df16f4837502f861e40ba88bc50520a5415617690549e970c447a551158a1e401a0fdc2f903f50f0e26583c288eb131c23a432d862e0cb21bdc31b06f50dd618d837486e70c6c1b943bd89960ef21ddc4cb07750f0626583c084cf0bdc133426b85ee09aa136c2f704d90fd618e83f4856b0bd415a42af85ea0aba0d7c187035d06ae0c381aa8363061c0d842278316089a115c18b04550ff618e83fc87ef0c741fb41a9830e06a21a6c319069911262648448888f1324223444589921112132c2f704c909a617b8268845f062c1174229831608a2116c18b045907760c481dc869f0c641a7434b86320d2a1a3c319068d0d2618c834886ef0c6c1bb437986360de21fdc31d07f51106264844088871324221430d85e60c32889c5830bd911f6263847c88f3131c23c4477898e11da23dc4c708f5441e18c9106a2070a2488150bd863a42f2814c4c92051409e0c59026a06f0bdc81b41ad8a5e06b2888d0fd1c5a443e76c841b1d9d443624b90c6a21700e4193479fa1220c9a397c7f30e5d1d163a287bf0f3d1d0e3f987429da7046c0a147e98b9e0c9c3b687e89d8f3b1c76951098a5a1494323510780b614bc1a751058316198432d822e864f0c3c193510385ee17fc0748268a20312fc36984ce9f473e8c201841d083239aa87fc2b921f53e8e7d18411081a39b27d1ce81084a3e8a1fcc31d07f143f687e8ec9084a389a87ec41d0832388a763d0fd1c4a109476350fd8822103471150fb8932431a87cc173057243de088813aa1eb10447d250f3884a10447d350f1824a027c0b7414b8d96130c87783e10f561eb440388010f6e1e6c845814b085d431e0bd90c6a1df045432c83e108c143b60c18104a1d7198415750e988a6113c4e04331807a0cc2873c4c908b94396292854ca1c716042bf84f4a1c30bdc0748264a1bf1eec3f8c7f30fe1437625f81750932133a86ccd5519de04cc6854ceda1b233b409b813919c133b6684813319d9436e2928548a1b333f467381351aa5435e73a8fb3080a3eaa86ace951f72103c7e950d38d4a1ab434650d1861e00e406b9091064d0fe62de83f8a19f04640a150cd8dae1a3a769ce2d1da6103c76750cb979a32cc2078c78a193399c7c4840f1ef50fe606683f8a18f12fc36984cf20b60c0a862c31b0ad213d2158c2f50561430e0a9815d020943060ad8169020942fe02781aea17b131c26483f4a17714b429486bea17305f408250b78cc20ac2828c6d720a142d636c830ca1670c741fc50b18a2e010c29f8065215f1f4437ec7b50df942b6074826aa157061c29281aa85b30bcc0c282d90619) (ReplayFast.packedGroup 6 0x2f48104bef8b4a47c23cbc7970e4d2fae377872696232c4455183c911812f9e297805b03612f7617b82f921552f6e1948b99a1621dba13fc27f17312f4e38f87270e464054384904506c202341e78570979f142c01d8b59832a2c96393876d064929e628b833884ff458c13f8bff084a2f745fd8bcf08462fcc53c87270e1247dc5fb8723208a14242cb8571072e2d62218c0b300c509fe8b191f9006e10c40b3815904fe2fcc2108bdd0a220cc453c87270e22034409b8bdb046e041213fd16323f200dc13f843114f21c7c393873b0e2203445f38beb164a08dc119863b17b62f4c15c82bf042e13542d092030bc52fae2888bdd17f629e4393876d006e420a5f1c43317af01441a64b2597ae2f9c53c87212012458c2188b2517ba142c2078beb0b6247bc11c868b2402178c5fb860d038242a45f184332166006c1a685150a7d2c9653c87270e122c925f3ca790e4e1c248b18bef08362f742888b2596b20cc4592832d07422f9c5fd91df80ea1bb252dc2b9057e296a8b1d1f9006e425c53cc03722c6065213fcbfb16b209fc5fb86bd0d560bcc8ef859f0b2e0e5c53c51f18c2a10742e751df979e09fc5fb84ff173200dc0ca8723208a0df4162c5970ae109fe8b18b99006e10c40ca87270e4a1d548ef8bff23e247ec13f9203058a0b845ed5203806e0654391904524062f6c0998b58a4071a2c5fd8bf3179e128c2ba51fb8e2247ea8f8c66f23e209fe8ef8bff173200dc0ca87250e921c9c38891f904fe0342900c50d0836103c5f78beb0c6e47fe2d885e284ff2d642868b99086204cc5ed823717ae47fc5f7840508362fac5ee85b10bc6183413f81bf239e2c928ffc50d0c6e178c8fec4ed0a9947c65cc8037032a1c9c38891f901ad477e5cc8037032a1c943f091df23e22fcc4038bfaa3e32e6401b81950e4e1db4384871123e240bc5ee91f723f9477e2d291df17a547de8fb83a116b22fec5f391cf00ea1bb459251fd973247ee8f991f9817e02f45f591ef17a547c65cc8037032a1c9c388837d23e22f4c05e91f323ef10945ee91f58a1e0cb28f9c03701ad47c65cc91ef21322faa8f7c2f505ee47b606685bd045d47ae01e8332a3bf0bd417b85a10b4608bc0668bea979f15648ef8bcea3d341142b751e7831a4796382808ca3c716cc11451e180e602428efc2f505f2154c2ab81dd01062f9a8eec559214d1c163828722a3b702cc03451d98c2a2822810c0d720423d9a8ebc135121d474628b804305dd473601b91cb81ae40840c950a98a2e42a24e5c4331213148c1a6443185ee10c417c89cb05ea27948b1890917b6077c5ac8bfb179e00cc88b81cd03961c9c3918709208a0e5c17a82f30aea0244337812b05cd242617b82f313ce0bd44f2815902c20adc15c81431211472638880d6a2c714145fd4431a39647342188bef22c62e648eb91d109fe14248e451d7883610745ee8bff23ab144419851d1973247448e9c03701ae1c3c3928194a3a30bd417b80bb017a089c5e951638862059c0ac81068fd7173c3f590b18e5206523a2c0af22c510c68e6826f2396183422586430206116c5cc8bf7164a00dc27f81c3216225c42fb80e3234e1d1421851cf8a1e0cc28e6cbd705e625ac13889f2a3970bdc1798a0905262f5c139827512d147265fb863917fd471e17b82f9238b013c0d451c385da194c3e251c193e60aec4f651bfa37e22e645c8aa3079e230245cc3d7079622e28dfc8c3154a0f345635133a26606422dbc5bb0b6d46f601b818c8e1b1b8c38680d6a377464c1bd51b982ba11f28dbc0eb020d46d603e83a6a36701943758192a363049c3358478a0d71b1483540a1813e028401251af8232045c8d6c06d00d600928d5c1110ca60a728d4c60704d9469e2fb80e304a9469624f89bea347142c1934fff9ffe009410d8268954f2b341e58aa6a3430f2c49e519f826e04e46cb519d81ea11222f8c5f10c3d031e06580c702dd466e24d849d092a254a8ccc28b0209465e08d82cd0285465617a811b02dd464e2c780ab078146060719180a3230f5c564518f853e46363a6875a822b196408a5137895644da8c5cac9118a0f345534b11878a0f4c45c45518aa223a447683d1119515462a883d307ae2ba22a8cb1107aa2b922a7c54f09c215428bbd1770242089a8c4c041034945de8139189045104ee8bb813aa31316ec23c518784ca180c116518581ea111a8c1c0eb088d41ae267906b0cf51d1e12987470f9546062fb8252a2fb0d9c8be517f824205ba8bec6a30d4e45ee23d917982be1cb28bbc7170ea145d6176874b0dee0a7406e820d04d145ce385876ea2e340243b3514d85ea45328b7cf8f1cc210947bb516d807a1a5288ec65f223945ae0748108a2d3049c158516789c613c42f4515b83b2456a8b2c50d0bd104f6181813d0e2e1d7a8b1c593041545868998326a2bf045c0a1515d81d611228adc223004944fe088913ea2b3045c08c8024a27f0af489f51578d4a1ab434851558aea454e38587dea2a307740f0514f8c021afa8a6c665056216de2db86be8afb15f40f5514b8a7e45268048720a28f1e0c38c5145806a02428a1c56703b9450633482b2a24b0afc89245f5857a17d2843c1c9210d44fe329829ea27b1444803500f8992403a89dc6c70cfb0c0c33e91398fce1d6a89bc65f226b047488e51338e52))) (q (q (ReplayFast.packedGroup 6 0x1502307c4b3023a12ea218c1c303221c9c38484310abb001c37644318386064439386fd0861156e74d8e7d0b46070c785837906ee1c7c393845f075e1dc43c986fd162e39e41a6842707e202cc004806285430c5403a87951d36168c785871f0e76274426b855b0aba157c71d82a11c86030c10b86e3052a01040ee81ef1c550a8674d8f0b0e42402438f900303862f145e08315041a275402089ef0dc6090406f822b045e0a8411f826f0a7e184c307874693ab3a6c0e1853f1c56185c72b8257045e07540d849d19e161c7c80a85a300ea0c5438e85171cf20d2c1d7838506c11e5603a8794900b138c27b84e11b3a367c0e188050e3e1c9c39186fd208a27449008d9093a31e4c2d181c3069a109c1a98d9306f2117c1f88355801201921a9c5570b2e47c214bc4e309ee138401380150026004418a835513aa0a5c1a98d9d1b3e168c402871f0ee240543c989d11b26155c38e85171b220d2c1a683af084e0fb4005838306c127461bc837708be0ebc1f48b17084e0d346c84805838613dc0c8435389c613dc270831513a23a6c2d181c3100a39e45478c350a2e1dc438e8b1706a60ebc1bb8e7c900b070c2d1834d084e06445af871f1cfa1e4c402837896bf0e14547470d80ea155c386480588be0fa214bc4e509c613dc6868d0f19c2168c88b871f0e4e1c9480987930e121f842e885cf100a19bc33a861719fa342467d8b5f19f20a5c22f83790972340c0958075071602425afc231045a0a5415091dd19ed275684c89d496ab19bc09584b8962f145c021833c947b095c0d74a1b8cc21a3a4f7c519231127564f789d519e527be05f84f7004e27446c281c3239527560e189a08e1b0e2c1b0435593aa0d547f48e19017e009c3cb435589c61384013801300220d546c08e170eaa168c05f8027002600441f683ef084e117c1a683791f863f2402180750e190d562d180bf09c613844e88cef13de1c343aa83ef08be0de46fd8355151d27be05f80431be60d34213879907d91c3605f83150e191e663cc89eb8e26035a4eace971b3627461cb8a8e8f2f425c88b47558f2e0d9238dc0eb08851bde35686a50b531784347433f8c124672161c033005a33a2109c50b007606420e5c50b0076065203bc07716c9068e28485a50326067e10a873b0e3d01de03b924304fe059c0ac803b0a162d7c5aa80bd03462d740cf8b61048606cc0c9871f20061cec10a84d90b4216ac0d28b77007e011c5b5810905ea0be4219834d216613ac00f81dc833f067c210841b084a2e0c5be82131725067e9218b5f03462d7405e850b00760c3c13f82f505ee0be40e58b93046e27ac4f789d1042206640c9871f0e52067a0e5d24316be068c914850b00760d94393876d06520e1c5c641a3817a2c5c285803b061e068c16181cb16c208dc2d48b92839709fc17a82e905ee0be417982430366286c4ea8a2103260a640f281cb05be0b8439386ef122e28f40228173224a1bdc3ac42c384fe0bd417b82f913d627bc16189d0834702f4285803b081e108420d842516ee2e0c5be8b930b62068c5b08213846e18ec84941a384fe090c0d981930e3e400c39d9015042a084c26d84d9034606940e5803f008e2dac219834907ea0ebc22f8465067e2dc209ec173027916a601d8365017a425a161c1cb0a1600ec1878199033a2fea14bc0c3052d0b0634582e6852f16ac1f7407796c6490c5b28b5f16aa00ec28581950e3e1c9c39287230e221db48228b8d0e76404c58b807724ae48a20cfc27f05ea0be40cf819d0e361b8c2a9807103b909f605e80d08263090c13e40778eaa02f413f82970ab201dc10981cf0332491203bc0bd04fe0ba414b8559039e074c10b82c10586084c2b781e703ca01dc2d385a90da204c41259050a48b0bd4179924501a1495e1c38324a4ab146429dc5970a75494e393871101a127963b087f6939b27344f2819912cd4946366861f0fee1d84182524f8d9a0c12926c4e309e2178a523c2bd148d490e921850b0a0a31ba925d02f0ede1ca41b2524985be08fa923c329208e15c2922c2bf130d47f627291fca4872d549218b6504fe00ec0d981930e4e1c448f78b77017e103c06b524396ca2d5401d91ef16ee2d849208b93247f48fc1b2524185ea0bdc2d98233045148fe20880bf212d48f6020805ea083168c820523b8c1a153291cc40f064d48de17c82f3041548d62ac872a8f6b145c02187b4a467063c918d0050ae148be03190af0a7948b63b8833c8e6301cc398522b8e121bb2914cb5d23f62dc25eec5170a7909fe13f8bdd238e1af435582f905e641942cf820aa44f0044803522585f20bcc832820aa44716c4859522189e2077290fc07300ea301c8fd8c50a43b00bc192876f0dfe019290dc4ff0a1631a290cd0090a7528ee1388a3aa42f11941fa50a9807642a40c9521585ee0bcc149520f8086483a909c6171411484601b81bf2365483e0e191b2a1531c8480490a8a41b0bd417b82f90352006c11784ed0355482e17a82f718ea478c60b52098e52445a903c073011944ce8998324a40b1c9c3b690828f6b1ed403183cf0a79480e01681912403010c39386fd00c947ee17a82f923f315a404181dca3ef00b47b351f1870615c28b1d1490a792f765ee827ea29700441994bff8abe0d825fdc6e318692fbe27d8bee97ef13fc8a58f6697e7) (ReplayFast.packedGroup 6 0x42f400d84ed20f50d5e028907a866f335419b8c6d0a06132426387810dd20d5c1b08ca907ee2efc05d90d086c3335419b8c6d0a06312c64c8387117a0f941f18783168e0d843b2832086c3335419b8c6d0a06312c64c83870aae0c4c80a836107623214028907b0a2a1c723c1ccd5066e31b42818c4b19320e1c2ab83130992132c01787e30eca40541b083b1190a441c5fc80410dc50d5e3c08c4b1932132c1ab8a9c8f030cdc67b8c6c866f1aec354859f066e32a445e878107c2312c64c816d02b6132c3c18aef16060ec41e78c8515fe23623c1c6bb0d52167c19b8ca9117a1e041f08c4b193205b40ad878307620f2c1e68c8511b62bfe80c80b88f07132c54e4781866e32a465c8cd90dd210445df46e98996131c5768afd0d761aa42cf8afe866f312c64c84c9098e0fdc85e801b09da41ec6428337076233546258c990e1a2e2a19bc4c709920fdc00d90bd09da41ec6428cb919b22efc18b906f184602f42d28cd50a02312c64c8557062622f43c187810e320cdc5c5807500621ba265ccce10a2240cc65c8331211f430482ac63b21cd40ce45e816902b6112c2148c85020e406626484cb169d2bfe1e58afe99f3191c87343758992131c265837506e6007c27883fc989713242638c4b1952132c67c837b003e0fda67ccc4b195213c485e4c4b98962e2a4f5c9eb0edd2c0626389531602121c5834c4b98962efa663c4c7099615a6041856906f5312e66a8c4b19f231b480c8cd90822331c811c3a11cf1331e66c86b10d52056c0b18cc7028a1a3433a8952a03305b40ad816323aa39e45a383a1198e051405c840b1c8702cc4444cf9806202fc18a840f19f21fea625c4c7025604d40998cc71896390c66c8fc98d1612da721c135198e04ac2088fc9026a331c09584c7096a04d4663837d0742390c6364fc9898e39f633784b6954f2a9c5644e79898e132c1ba83730026138c1994e438992131c01c8507205e1dbc3b587130fc2035c2e880bb017e16841fe8ca89beb13242638b6e8afb02742be4df384d608a2697c4c9155533de67b8bbe99f34244069445788ae30d63d18766917b30d426584c9117a2adc1e68a9e986b082461a4cf7884a103c66c8ce1978232a261acc3509922ae261acce10992132c61a4ce189922ada61ac3cb153d2fee36882fe97a744e433d4bc18b6242f25c9c14309692dbe18e906e96c72dbc8838b5a969f01441a447db92a61f0e242894c8f7f19ac09382b28cfb1b1c328867c8f6b140c923472b80b6448a380c4bf092e171c40590df0c3d193e16790b68b93468449a43ed8db619320d0c6d70c9d03868b8853c8137054c89040498e3a01cc80990a703a20c543c986e307de0fb4070809b03420cdc82a874d0091066e01e802707be2d7c1be85c90e56066c84783a11b0a35bc28291170df301d42ab8bd2833700f439585c9017e2d7c013819b1ade0e846c28d7f026a1f0a0cdc0750e5600f4013819b09aa136c5af837d0df23612379c5230695066e01e872b0b9202fc5af837d004e066c6b780750de63564099809101b21c3c38346f3807a1cac37987da8df32f4c88b46f3807a1cac0cd8d6f169e2d442e480271b0a14142af8075017e0c5488b87c320fe1c7c097812d0f261b8c38e870107da038404d83370de61be2380c55f20261b8c38e81a10f7d066e01e872b0b9202fc5af837d004e004418a83a11b0a35fc28287951ab22d8c380870920261c9c0c881df1a5e156403981d10e3a078c0cd85150f692d8e09a91e10fb7077c69747c3a046445a395c5c9004e48fa2e4cb5f06fa0a5c01e8011062a343c28485a316c6342c2e483a11a1a340c2ab872b0f861c341d783b1069634023e1d0150faa4062395c5570a2a148c3e18d010f020ec438645c9807a2d8c6858d0f0b462d7c1be8297062a34242048d0d0cea17242ac8cf703be1a4c676814712a5172633a85090f9e1cac28a87db0fc248ec2e44b63807a343401e8d0f16be00f42d1850906fa0c542cb8b9313aa155c68183a11a1219d45b184d29727142426b8b77858a2d8e90487de96bf0a5c19649ef8d6a167a4ead0330589274630a84548f2b04cc81181948ab715a41bc437789f240fc150d14903210a5e01e8027002a004c00884e109ee138c288832b0a1e0a5c15084110ab61e546c28cf3222e1c8c822837709b60b161cb82c486ef445c39090090e46411438f8793017e0d4c6b7837906ee117c1f88427069a35ac8c9903f036e1ed68308d228f2b00440098015004e0a84208855b0f2a1ed470d480583de41823dac41109ee070c27181910e42402427087b509b240f23dac1c303221c7c3b887270dfa1c8480487b51bea0d342138723208a1e4c05f83f108be0de41a98dfe8f2b00440098015004e0a84208855b09ee070c0c887270dfa476a3a3c3970166024a2adc4e11fd238642ad8d828c2701d41c5808c8ab7445c39387110e3e02fc01383150ab63b8402086e300e63c1401381df1f2e04cc068455b802241840f181ef20fe3c12150c4e105423a5c6858d9b222e1c9c37e87090ab606d4714906103c607bc83f8e388ab7366c05986ed000e018a150c4e1054234346878ce1222e1c8c39090452012184c0db8cf520c2078c0f7907f19ed10c608080fb02dd0a8627284e309ee138440282a10ab613dc218461389ee0e5c2cb84d30b8e)) (q (ReplayFast.packedGroup 6 0x132426380bf017a2fb45b78bd489b30c748378bc117aa2fbc60143e7899a253a1b1c03d065e112c35486b70a6644f43228ab3180618545f84359860e0a4a197c359006e13fc19781a306c60f9c9078b3487cf2f0401b84ff081e483c59e436386b22f0427f81a309920d8c20d840f194a040c61981c107ce42a21b1c359178200dc27f832f0992316c2028c61020630b40e0819306c60f9e306845c86c71c8480484ff09a214fa1acc03709fe0cbc0d1831109a2132426384cb06c62f8463c841118b60c7483783f7217a306c05d801f003613b42d084f106f631541ac8b35217e090483082150e7a137c0f7855f18150d8e27f832f03460c4426884c9098e132c21290cb18060c7483783f7217a309c05d801f003613b42d084f106f6328c1b18215048206ba1acc4ff0622010c785871f0ee21b8c38e8359162d0d8e39e84df0aae337a197c1a3065e139485e85110ef2408c1f3841106c50cbe198832e87cf13fc5bd8c8f18da32ba1b1cca3172e31fc66f432f83461324263832f20463fb41b18bc107ee0054199837d09b23fb45908b3b16a62d3427f86f906c90d8e7f690230d761aa42998b37167a2c842088b5307ce0df42cf836316992cde7f684d989fe483a197c4d9065e102c59e84ff038600b402180650dfe1f4c81f8cae865f2d0c27f81c3065e1bfc3e9903f19991de63bc8cd10822329a3bcc423081632ca26cc4c9098e132c5e083f7217a007c278837b0ef2108c5a984d919451de65a18c9509b3070c1d891f7162e0d5e3bc8726865f2d0c0e8c02b065d068e29988bd03a22cdc01681c309fe13242658ba103462f64208840f08162e2c1ab910717c21444913834886af313c64083e720460df45b18c7b1912064403a8557175d068e1ab84c9098e0c748378bc107ee42f426c8b8b003613b40d1907b04822f940d88b6303c607bc644907f18192e861ab81d1166e00b40e1902086af02fc05e835717b216f426c4b77805a2eb20e8cb632032074462284ff1912077c606855916ed2e7e3ef88d98e5223620e8cb6303a213b429984ff06260d5c01b81331727494c0ca43578992131c05d80bf07fa2f620e8c533117a0d5c0e884d9174a2e7c0e084ff1bea2f6401b81930e4e1db45c99239189d2e4e0e884d91bea2f645d28b9f006e070427f81930e4e1c445d08b930a6630ba5d0c0bf080a035a2e7c4110b9d07461ab8be5009e05a435b820d03a209a40d741d186ae2f9485f912b179a13fc0f18be503de30345b1803700e6065438f90130e76074426d8ba0974b0d5c63e473f82d2056c08344d98992132c62544d18a2e14642998bbf0e7e2e4c0818b37117a145c28c8c1d171614545d28be5177e134426c84c9098e00ac785871f0e4e1cec3888ba119522f645e383f6995302fc20880d6983b145c28c873f172641545df4bc7803606ba5d0c24104ae307405e82148e7f145c28c873f1716112c5d08bbf0a2a05a40ad810705062f1a63ecbe5009e28f239fc5170a321cfc5e08bd88e7f31f439f85190a2e2cdc63e84d10a6600b40e181930e4e1c4437e8065001232a239fcbbf0a2e146426c85150a6640645f290bf009e28f41208c1d0186085439f8711195347cc45e4c998d761aa42cf4c7d8a2e146464c8c7d17153266299841d117931f628b85190a662f045ec840506262d8a625cc1d220e2f525dfc16902b62efc0844bd98992132c5f6910718f92f3629988bc977f43045e68df50a2e406463e8c4b17b200dc05f84d10a66035c387876b185e0c9c5df4c2f8d521adc8ea8cf897b3145c28c840f08222efc8ea8b8a979b05a435b82690a2e146428a90c1178f406485f8be4974b13242658346966f13242658b37220e2c9a5d0c5c10a2e146435486b70a6619148ec8b92973f13242658c2f220e2f625b1c4c909962d8a54fc02d008246ca45ec31316ad1f663ec83248f071aec35484c909962a7c2cf878286eb124c24f8afc86272f1c5cf8313066e0dd445e4b9b84ae06a245ecbb3198e078418a8c4b0ab200cc27f82c513aa1f543ef85a10b56168c809872917422f348ee8191046a0a540e081b704522e9412b8b9a86eb2e7c2ac80730626331c019833709fe1aec354837506fa0b142cf87d50fba1f7c80987090e5207840e892070322078c05781c1117a082a646c2b703c12e7e1898cc7173d32168b1819098ff13e45c58c6d86a62fe61d887d5202a1c325d7c4c70e4e1c8c3849045012215d40958e7c9613454c376436389f2132459d8b3d00ea155c2cb83530faa1f7480a87090e1a0d8c30983cd16060f845844bad89fe3c2a3c0c17b0da60c1482d910086c345cc1924313975e0d8418943e7898e1e0434584b286c30cdc35d86a909960ec45e3859f0b2e2a92189cbaf066e2eb45fc8bc7099613248838b9b20322c8c02081bd00520d845d980750626312c27c855707ce1f3481e43e78dc60f9c38e4c4b8992132c28c85171736441c5d64c23927e121c5644bf982da056c2638c23175a406459180b917f1308e26384cb07622a825fcc0b3117d2efe26484cb0a32145c5f09107189d2e4e26484cb17e2441c63f4b8b8992132c601910719192d1e80a876506492bfe263848d09322b8246cc4ff20a522f61838ba48f07132455b83cb15711e060ad8163098e2e4a374c4cd15f50f96023851d06790d8626484c707ee) (ReplayFast.packedGroup 6 0xac40ee4a6b88a229aa2c8c4e30b212fc62818bf08d771af435786bb0d4e40f282ac011002602b281fc05506951ebe5f487aea07b42ec0d8503389e60fea810c15d04d129763288a5c941f126c2428a0e9fc305e460147f38a3e152a10ec2830439187e0b982bf0fe6279430f4f0b89da13c42c84221844245a2749d1c30eb103c6134826701e24182743c751053939f60c3818b04cd390e8e18653057a1ff433d413b96c60af4088813a9c171d7c38b90f88dd3162c374461f8d82171c30f469781ea1a5c19f4d2f9d0e100473946978b7a09b2312c31d0632110210ec21d08c5188631286970c4133e611b909299ef171c33d488582ea2212670c4ab08f503be22380ef0881336623e815d0891335600f801b015932e610c9036885f03d413640e381c610ba659c22f047532963628497099d139e24f82bf012503be07783fa80c7010c0318bdc871303240b74387871237446e183871b8d0d8e27484e706c5328e093811f07f5326607a826a991f00ec8994c89a3d21c8a3f7c7ef234d31fe7f08e0b073a3eba63ec7ad0eb51c160198705240d31ee01980030e0b1c140c84c6d8c86153a2d4c6af0d4e16a2625c47f0759311602b81ae98870a442a74c339fde09b2617c4ab0d19309e09382b4983f016c8304c1d860230364f28622980717cc3804bfd80b210ec1a64bf59ce21f3474c47eda08e1fb23d7c10301ee111a049d10120b61eba031d0af00c5023e2f986228007024c001808e97e300bc5f84bf380a21bca5f8c06320da1f8a5f6c0c504552fa6028834a97cb169405e821681c3038419240d981b22f6e0058090947b13942708257147a006c1174bd9822e033a5eac50524651e5e01987968df30e0c37c47db82ee1f6a1bbc03306ed2f460dc923c979b13e481e47018d821c023a3c0290e8d0b1627c82c4978f00dc5f94bbf850645aa0a5c45102951dae0ba876a87fb142c1fe4baf806606425d6c03703252e9627e910a83430bd40d04ba189f240fa1a9c4f906a52e2e0c29198901712fc4054b7585e24172596c50b16592bfe2518afe858700ec1614b63857a46aa5adc17322492cde255911c965f12b489a47fb861e1fea3d7c6d30f5d0b6636c82d8965b00ec1924b2780e6404258bc46506f12c0e304918495e3143431b90e495db147c29086be954316cc11985e8826306cc09849d58a4a20124a5c50f23d51c06229870091b717cc12947bf83aa1efa467cabf117e0f34550434980b20d2244ec15d02aa0512400c56106f51fa602a816e8fb70bf483386f48f9b107c2128e928f8309fc0db81b318711e562db822c8f07132c052816e8ef3061c18c852f20c51dae24384ce8e7b0ae448846e98b0e13d226cc5b30bc510a6040846d06f10ff601d8bda87cf1b5432243e3830620048d684c722fd06060c0830c86c73ff4082435b880a107420d84d918f1068e2d28214801f068c0ad81630a660d6c007836317020c4c19783e3028a14cc1898cb5026a1aec35484cb129e252c2cf83cb12a10f8e35d86a9099614cc8118c9307ce32fa1b1c00f1782068c35d86a9099614cc1b183e316f6329c1899023065e323c65783e78b3e0ec42cb8af087c7068c29984290f050d8e0d1836307fe10a426486e886c711fc5e0815b02c614cc5bd8313026a0cbc0a283e6801f14cc45e83e309fa003c1978039064e1dbc39483fd1bea16cc1b180bb017e3d9c0e08c3304ae1686119822a86c70cbc1b143fd87c60cbc27e90d101760ff405f80bd183d157e143810887fb132426385b107f90f8e1f184d99782316a1f1cbcd03460d6c6308429065e34ba1adc3e306b631cc1f1835b0a6613641898b6889b313fc0d184d9207e1f4c39480371ecd0d6e26c81a30d761aa426585330b42010c39e832f00560d6c27c859f207e165c3e88af116061bf41e6806286b71cf42d091d509b20cbc0d1816d02b6058c05c876b0762157c811814517220d6c666455f8abe2dd23b5c4d109962c5c57788cf0ee20f5c3e684ff0a791cf629983131722168426c84f9034640fc3e98729005a06422d0d1d50a6616841898b208b4347541978533169a32642cb816d02b6132c5788b03079a02e446d455f8166227229fc7db129d13661f181c1179a0cbc26c853f23aa056c0b181c316422cb431d8237212605148eb8b428a7f070461681c302062cd226cc3e3065e13fc0e18037178213648ea8c5b18862da405f879489b32cf405f8b2f0f2a2c821f1c4fd179a0cbc01c83270ede1ca41f181c103250f8e1f18bcd007213f419783270ede1ca45e08f0b1866040c59e43e38a6622f401c84fd065e0c9c3b78713117a02fc8f9400f8a6622f4197853f001e2f841b1c4fd21a1003e1b18bed0a7e0cbc0d184d923aa2c9c01583e317d2003c27c8bfc87c72c9c0b6815b02c6408c5fa814516b602e41adc1351c85003e021831109a2132426384cb07622bac5768b1707c61dec3b9800f06b61f0226cc36317da0cbc0d184cb180613ec2d184d917d20ec454e44d983460c442688cc717a22d6c5fe855913a90d8e197836317e213645f084fd007613645f084c908ba2f0485e860d180616843f444d98992131c85e83f709ca0054803436382d2056c299844b09b22f8445e8363020d136629988bd007613f40d184c9065e0c9c3b587e109b22fb42148aaa89b3132426384d88a7f)))) (q (q (q (ReplayFast.packedGroup 6 0x2a541e68a8ca57b47e439652bb8baa176c37452b985ee17fc35f455b8106156a95ac05b25690b8e1718692a56f15142a184f49fe73fcc0d852b58a5e0d2a959c605088d4ac627584e30a994abe2db8228a55b282c95589fe8fd714243f552ab8b8e28222dac5b90b6a1afa954c6010d7e16e42244769965a1da41ec508b8a4a06ba3b4c78b0ed116be2d785ad0d7d17c60bb86cd0be20c1204ec09d21150a362fd85f909e9060636e828d03014a9e147854e8efb0a2440742d78c261df4386418185ae0602952c6d50d194496892856e96c32d841c88c28a54717541f34069887e01641a640678bfa111a000c0690002019a950c52b0d7d4a7e84e8144a53b061c0fd529b802e0074037529982ee0c0a94bc2df028d4a560748104a4a700dc929819293cb05dc4f2529389c24a4602a83ba8f8b15e43e25257a4ae3ef2947ca9d11760f3c558528d80de012c02883c080ab0d3402a872ca51701440374c0d981a0c1214ec2e50d25094e3ae87590e861d2c14e8252a513061418652878d5e1a8c2cf4c3381ea2c0c8148c1f18654a160c282dd2169036e2a2854320c50356074826c801f003c19b400581b6001406a52838a46152a940c1b500822fae5f5818ca4ff0aec479527d931223dc15c8990949323d44cd82bd130d257e15d895e92432484524492b893212044954959893212044ac527b9386271c2498900a3e312648f85267884a45828e4cacb14de0afc49d4bd180562f420a5c48102950ace0ec82b295071b2454146978c121a5a110c66b044146662828bae843b180c10e4c998c12326260fc52f183d45fe05f91c894f71abc353851f0bc21a3a51ad26722fe2b242268aba92ff25fc51a919914f528d613882771469466613a8a1e8bc317848cc5239a47249de93b827504ee287293ccf63036e3aca93bca3104e229ca93ac1c103663b526fec3970706371a6f2cde51bf949ce939838f072e370a939cf4507223742938d047064149be0db8ebaa4db3ad40db8f68a4d70204400517fa4ce114c8bf52698a3e143c2a55267955e2acc2288aaaa4cb06240f05263838e3e86397875c9bfb37f41c283911f4137f66f7837f1bf9498676181b71f29497e4d489a707a2267292ec07f054e0324094525b901a3e8c20d84011d112bf602791d68923124424e8afca4b302042388128920f245c0cc89069bcf10446f352579fae103c74c42b382460aca923cf97036e3b1275ecebd036e3de2922cfbd036e3b3a921ce23036e39c286ccdb3036e38626d4cda9036e37b276ecfe7036e3b72676c2e1219926061398980947f33b40e1919d21b247dc09981b51c51288e511827104ee28fa91fc961020d347668e81c3036a3b6a294c529035548f675781b51a6d48ee4bc82b911e148e64c889ab04e625f24d9d0c7134d25fe4d9899304e625fa919d233037e06cc69052339a8a06d475c4d799af206dc68d522980e60d9405e8311008e2faa6f2c383072e0e3c6f24df9872e0e0c6fc50a5a10242945934a85950a3b7c0da8d80950b070c0db8d2094472a1413a8a22a41f26644c182731389299e5338a9697ff01e45ff4fd3880a105c7e94e83883a10542018e82a403107467f4d1d9a3a06dc6be51f7836a36c28f8c48111fd47ae0df81b51d7547a667181b719dd479e0da8ec68dd71bac0c651618396142c01d9160a3b7392472c840d1c9d472e27f8fe89a3f476c8e581c10366347a8e5d1cb1a85476e0df81c3036a3ada6b6c37f071e35b28ecc4ff0a0a142c7dd51d78a5241828e5c1b71a25470e28c81b717ed46ae8d58425081e3d7a8d5cf4708223cf26afcd5f19fe34142068d0e9abf357c212840f1aed357e6b484111abd2fc61c78bf0a34334b40db8d108ba3168c2e8519da33a35540db8d14a33b06d40e18ec09b5706d46d551998bba15328c4cab1153a0f2c55751858a6e2b228bfc44f156d45ce69f81b51d6545c68ae845c827b0ae409e4ff59fea2a528b4c99912020ae44c550e9935643a44d043c5878a2a928b1c9ab1342114c4d35155838606d47514dab808214143784043808601046d550a98b7a42a28a4c07323cd44d62828192a2671564039915501194496281810ea247121c56b512183062584082413d822204f288ec1732111442e082810b01d61172883cdd1070a3d524f2c6cd13ca0c1286fc0c707ed3fd67fa8ac6a1a33a0c2068e6e94c729bc5318a70991f142c6474a6787962a32531c3cb14cd297e2ee864892c305540b280b89243258415d82bf1241258652f82b912b9044e328811309261182492c96105760afc492496192c20ae45314cb3996608fa82fc2e520bd0a760a6829ca1970f3453349e593ca188285ec74d16c542de7f7833ea15f011c0d245f193ca17c2159c2cb0565176608d82d1056116a635785d90b52438a854c0cd07f522de58888b699670b2c65950218432408415850898be609cc60e45a985c216a2454c2dd2111220e45482bf1105429e16f814299b31abc35a8cd8a12f00cc6cb50919ede373c1ce8f42950f01fc54443018d9a0c02524c92d14920af4543491d857624721a7c527069d41ee2d9822aa0df02941de4a838d961b345414c1d8d9a3072378c02d0de141762829210a0b7282c502848514052a262b181dc9497121c24c8aac8b2313842c8492f951224bc15e8a4a8bb30b842ec90cca07b) (ReplayFast.packedGroup 6 0xfa42cb84fb098a12fc1ec87910f121e3c38587d70fa21164599908118121ddc5e681bd17be1dd60f78c1e88b313ec22c81030a72185c61544a986be0a5c198832d06fa12a45c48b1e88af0e4c1cb8b8486af0d7c1f4829708ae3134254835688af0d7c2cb83e9052e131425f8a790eea1e2c1ec839716ce0d5e198835687b707141af859709f6131425f83db0c2a115c1ec87890f1e1f5c3e885390eef135c2b8445786be0f6c0e283e90eee115c5d4477786fa1e821edc35f07b60e5c5bf43db86be0fa462f829707b62e241af44558cea134a1f4c597071e1da21afc1c50eee0d7c63887a909f631c41be8455197a130c25f83210eca1dc43c98a7907d2321c656843315f50f6e1988b4086bf2e3c1af877f197a1ddc1be8297038a131426184bf06622d2c05983db0f0e1dc43c991d107d2321c6588cac86bf2e3c14b833116961ddc1be81c5098a12fc05983db0f0e40541af8c9d07421ecc665477f8eee0df414b81c5098a12fc3d2841519960e845c78c9d06be1dfc3c487e507b51e963bb837d052e071426284bf13a21e943c583db171e1f96059833116950d5e58f8b6d06ae2dda3d1c395171d1dde3bb87a1852e0cb23bbc1c509f613042618c71171e0e4401a84550f421ddc1928cbd193a32b43b287a30ee2332c53c8465190e10cc56f47a9884a2f123d1c4fb08aa130423f841f06422b5457583f315ad1e8601a8b4706bd115e27d841d006e27443d087a90f461dc439487e514f21d8c0c98bef189a30ac0db845688b3145422c4b898b2e131425f8b88982b131425f83830f1a0f645dec7890efd2e261ec92c10f212de62c187a78db6167a19dc6db0bfa191214bc33b038a0a5c3d34b738b064a324e8c4c3097e27423d9c4231789150639386fd00010a5e27284f709c21ecc5c7859716e6005401e8297163e2de40e190b316ee1c7c3908771201229e42a08b6d0c2a10cc5bf4b73971e165c26284c1097e1a541be83d90f0e1e443b890150e5229e43c68b7716da2dcc58f8be906ce2afa3d9c4a90f660df41ca8ccb070a327434a84e300260a5c58b8cac8f6712a426284bf0f661c7c39387710f1e29e41ed8c87015e02cc5a58b45807a4a2a3d9c4f720a51ec61da903e8953131425f8597072e0f64904879086771e9c28781c517120cec2878bbd0a1e334c1cb84c5097e1c9c3c783db016645b45a2433b8a1e2e240198cd3072e13dc26284c1098612fc1958c15025631dc662867509521ec43d987710e1602443a38003000e2d14057833b2516320a63bc4c1097e12b455f4c15971200cc6698c150742325c37c8bbd86ca2ef260acb89098a130466283a9182a24d41b38938982b04d45de47a78f4e30546388c41872e2d9a61ec411175130563d38c71038a2d9c27084c5097e2ea41b287270f1e0f6c1ec80af0166164c5998c151882077c604907f03c644ac1058bdf05aa0c1c6158c35836625aa60ac3650e4e00cc5edc13317b52f2e638839325952e561c98c7086af0d5c53c4b51871a332a575c7650ece1dc43c48a7916a2332c6568c87071a107c65e843307ea13142618ad507460d9c5754b51898a12fc1c7859707b12b562618ad488ab130c25f84190c2a0c8461a845486bf1314260835e960b00ec84147a78f4e0712579c76516591e9e3d3838f00762cb43b788058e5244623d3c7a7165a1dbc394836517891dde20687768f4f0e445c74777864e41dc1f4c4c10986168c1f4445997ae10cc62c84bf0206116c5d48c2b0822185c5824457983241a45ef43eb803642ca0e2c1c519ba0e5c5ca41c588b230f40e28cd70382115a0e2c3eb18ee07148e78b5088af2f2c26284bf19ba165c27c83d90f221ca45d641c588b230f41f58c771796131425f81c519ae1ddc1ec859308ae1dec2878af28eef116461e81bf0eed115e394802b037e44d466e41c5898a12fc22b8459187a07143bbc7910dfe3054000445987d631dc5e584c5098220145a8845919ae1ddc3c38791202a1c2c5ca80b30f4e322c1af8ca099170e84667880919b91e9e0e1899c8f1b1314260855706b91dde22c92c719ad116626284bf0f1a1ddc3ba87a70f1611641ec85930a9d1e361f58c770a1e131426184bf15e6164c1ec878d0f4e1164872854d1802148c7a58c8a88b3130c25f860d0c8611646604af3a59a152c2918c8a900b0fac63b8805239e335a402caf30f0e1dc43c487d70f221ca41f58c77007a33742cb84f9200e13844028b9494f313142618a7895e70fac63b803d098a130c25f83d907b6164c05792c719ae143c081854b24d24a0c07b92b3251a2bca963c4bf098a115e96383d887d72f2c01c845719820fac27b8b58a5a31dbc39481ca8ec707045d644579796130c25f841b08ae1d8a963c59719b932c62198aaa87d72f2c1f58cb1098a130c25f92c70eca1d9c3b8878907b2164c66e859719ae4b3464592cf88662ada966c4c509860ce428a854aa59712fc54a435f80ea0d7a963cbcb0072420c66e43eb8072103c19190770982130c05f83ea982b02cc5ca4805a3322ddc82681b716a2305460092c710094b2625f84c515454b1e26284c3007e014419d8c8a8ed3131425f8768953f06d454f52c58b56085214ec4b105394b0e23483fb07ee18048c14bdb8e221c245ed80d0a5831ca45bb406788b6019a95fc6770a0215ba588c8b71622)) (q (ReplayFast.packedGroup 6 0x5f40a241c5a592071425f83630a220dfc0e2836306be0c643c385110eee1a941b392cb0b5a1194850437f86fe0e9c54a436386be0c6435287870c4a1ddc22c86a7097e0fcc1f4836310d613d41b8872d014a0ee21b1c31908b20d8c0e243e986321e1c3bb84590d4e1a8c0e2917d06ce1a141dd872d0c02178c21f81570c6a0d7c08443638db61b5c2f1435f8eee116418c86a70d46071434f84c3097e112c319835f22fa0d9c59786850bce0eec39686010bc6055c0b280a70866138457d895516162c348598be3002a0d8c5c5826f0c3e2a021afc4bf152a071418c86330eee116425e84570d0a183c2f1837f08ca117435386a506be0fa222bc45709890c0633d91390601116625f878f0d320c6435186a7038a16c4300836708b2137c2d6469986321a8c35381c50b6218041b392ca88b3130c25f8459156d18061dd87a90e59116618c81c50b621a9c35186a5097a0fa43d4872d08da0d9c850835f8d0a1aac1af84ba87d30fa41e0435f82fa116218cc31906bd11ee3c984f506e211ea2f0c2730c3d10ee09387e507f210ea262c7a3199511d6093843b8cd60ac21f8c29125110ede401876106050c6618c87868747148c5eb431986321dda18ec50d0b3d0c6618e83f107460c641db83bb06e20c6c302816b097a07142d780a5038a12fc43584f50a1a167c1dcca9511820f5456343b78d5a10f43d4431982d6059425e86bf076e0c641a083b5097e21ac3c9837f15290ede224846f07750e8e1f8816b097a071418e85af02ca057c1be8367166e0eec18c8341076e116c2fe86bf088a199c23384c107450ede0e285e30a1a167c0e2850d0a2212fc5648ac7076e31c46698537191d0ede0e2850d0a22165c3b48c6a863b0fc40b286b50772111c22d86b507e205941dc8449038a16c41db815f063a2cdc2f18511074d0c7635a83f102ca0ee422481c50b620c741db80a5097e2a542c184bf06fe1ba443b83d5103d0fc62628777097e0fc42f0872c87e30fc43bb84c50c0210ec21981c5097e1a6454a8583076611d42c784ab0bce0e9c8ea90751716082a34cc45b07e1180625f83bd0bc30d9c54a44c586fa1ddc0e284df01d613141de83c10efe11942d644c5838a0df426f877707e210cc21c8601076613142f046018c021cb22d6c5ad0f41180625e85ad0c021afc23587a08c032c641c78b1a8bc332b4638840f178916b61c68b9489bf144419644c18a22401c00b84f4895314342f143f18eee1a64396836709520cb43c686990e5a0d9c25484c1038a0e3c1f844c187820d04396837106ce0c6c0e284bd097e130443284f50c0216b40b3844489830c6c2d8887109e90fc6396836707820cb41a0831b097a2c6462f85af0c0243140c3818b18122f7c60c85590a0a0fc462c843d08de1afa1f8c4bd163216bc26084c3062a0ffc2d580c318ca0fc4235900d0d7e137c2fe85190bd2178c2f08c6a8953071425f85110a1a167c3c684a918d6165c56344a9838a1444254878d98e232f42008413195a11946654699838a12fc2c187a50d321444286878d06ce11945638a950f662d4463847b3871e165c6354699838a1e942d886b50c4a161c2c5869909e91e360e285110a1a0dfc3d9876918a631ac2cb8c148ed321ec3c68c970b2e1da243dd01515e51ece0e2851118e232f420d8bc486ff071428884c5193a0dfc63847a58d6a21ec3d24699897e21aa300c7930d7e1cb4300837109e913161c1838f18a50fce27684ef06822b521abc291041504860908024852f0a3c08541c5898a12fc551877706ae0a5c0e284bd0d3212fc3d9831d0f0e0fcc4358aaf0dd22b5421e83410f2613d41b883bf0e5a277c0af816b014a11ec35f88c115be2b1c1ea8a9518ee2cdc56585c715921b7453791c925321d642b58733210d2b7e25e84bf0ff21b6c56585c715912b5637483bb07820dc40b292b309e929e62c187f28f67130c25f8ab70eee0d5c3d287b30d6a21ee35783b3237211123d9c0eb0f651f462e38aae8f670d5c3d2834106321ddc14b84bf088a1ab430087a90e5a0dc443584f48f53057c1da847c8f4b110c22081650d6a0f0223bc58301b61afa1abc4c1097e0d5c55f43e982ca11221abd2c907d20d5c23b831d052e12fc3c3886b0fa111de26184bf259e0eea1abc47725920fa414b84bf0f0e1e9418c83570e5a1ea40af887b0cbe11f21abd2c907d211dc23a8357052e12fc2c18acb09560cb454a87f30f6511de26184bf156e07141af85c7097e116c564447588ea11dc357917893a31be488b47e5824e3faa3e8c3f30dd11ece64b837f18d51ea61dd872d08660d040af879308f91e9666c83ba8f27198c33384f48f23160c39643e98f260a5c19687a50f5212fc3c983e9038a2b643c8841f17711ea61f48793179631923d2c7a507261e8a3d2c793052e0cb41f487a198ca0e3c6654793898a12fc3bb836715451e46212842318c91e3e2608abe8f1702941e04787898612fc55b477f8d6a0ecc22443e987d21dde26084bf157d116621d83b502dd0fa60e283e908b211941af840d195a12a61c792ca88b3119426284bf06ce2bbc212840d17610fa623281c5098a12fc1f483a106ce316461e8aee87d30d7c2328297038a0cb461e8c5887b7148430084f486bf12fc557435786be0fa42548c4109520d7c1f48b6709520d5c1ed81c506be) (ReplayFast.packedGroup 6 0x2d2e2258780968f17fc133910901e12d0e2dc83f496830a248b54b0d961a26c259fc4a5128d2cde32f83fa966747c493d4b2f8d7e11bc4114b259caa3d0c2078f5c963f177c3254b1b85a23b4a58ccb0b04d52c3647c84e713692c2e295860917ad2bee0cc8eb6929b0f2c4cf44958906127424a894c95e702041bd4aef8a5617f45eb4aeb89ce220256fc3d71115298636a864c92bf119425b492f890e024a491c92f12be248c15f8a6092bf0ae44af4ad5885e03348144ab78b620fea551c6b50d4e1932540c5d50bb613d2512d16f144a396c20c8e66944b106c20e8f7a94371b6450d4a0d9e7a100c7a344159cea105473749e793ce3a3c20c8e9a93cf106c2128fe493a30e4401a83248d331a6470b8699071e37b24e6c5fd088926de738841d1f79023603a808c92ab00d427e851901c122e6202917e869f160c1a748b796be1a5243dc0eb0bfa116c22248718a4a21c243bc27513cd11de36a847690e303a4622479f8f3e0012217c609085d20e623290a89063061494a48238b6a0fea2a3c4ed09ca151a40fc46507f51df62ff877c8687160c1a183c087e31b741f847eba16e40da3a2c4e309e217aa162c2c503c21d140198b7c8e8b0be417a91f9192232ec1628c470a0a0654393870916fa01d41c5809117690b165be8bb5006e0be41798cbb222e141439387230e1241140ef8c0f00e60b141be904d0e8a0232162cb7d222e1c8c82287270e1215643f582c5196d1fae3f5800d1296420459f47eb8fd632ea401c7090e4e06523f5cb7d0fcb00d41ce8503164a445a3e3c03913d51ece264914e8f5b16dc11747a983ea41823d2c2a3045d1e8e15c90ef0222463a3d0c4e109da17aa171c4b105c51e6e23383f484f3141413c478fa356476a377c6ef1c360e3c6f8478d941a4aac5094787a1520cfa3bfc3171bc91dde1ca83931bdd1da606192c48e6313fc0c746ef87220e5c7df469987220e5c7dd45a78d6a2bf4135451b871e1a6226ec0cb206645621c4c50309fa141c7f442e986c2000a160cf3f1eb2103c7284299872e0e3c6f4427980662742126cdf91c1a0e147e3424b89d6138c2a4421589de13a42a441e785be07820f2c1892539074e5818c1f1931067617b80ed071203062ff82688117086c13240498a1e4212022d1590285003617982f705d209fc58c824b058230fc0ef82df05c2301c5b28c6f243e00cc2ac911720fe1c7c39381e720261cec0e9804518ea01240068ba7017a068c126819d03321bbc4118831107204bc17e86731d2500362ac91170e3e404c0e98723208a1c943a487270e121cec83f81e503ce141401981b3001901260228c75058230fc5b28c6f222e1c7c28281df180e1564019921f04fe0bd417b8c1723da1cc462b8ba7062a168c2089281009100362ac8299053616941218215001a0024060851b0ed2022c0b982788117022c0bb8914808b0b0461f81df180e31bc2ac8b65243e092c88b871f2026074c39190450e4a1d2439d827f20fe07940f3850500660b8458c82e905ee0bcc11a8237182e2e9c6148299053602f40d98243042a13742d386e3008a1da409792528ed305443af87c70ed2289486b856e8ed31b1c360827a85830bd417c82c1180e47e46288c6f16ca0e2c88b921f0e4e1c240488ba685830adc0e481e0849709fc17a82f705f227345b280330ed209fc17b824b18ea0b0461481b304862592160c769174e02f403b827f05ea0bcc90a86390c7631a490d8c5d036e2f1c9298417025604cc63182c1187d092e3b48ba7017a01dc58c827f05ea0ba417985c10a1216941b2871f0e4e1c9439190130e761c443f09045042a093412580d1025604cc097812d187e077c1738c0718de19bc14d8559164e44942e581e703ca1b24828476985ea0bdc60b920b23da315c84c8ba68e630bd417b91ed18ae02fc5d34091806204cc04847058a0a48c48cc469f8a3214f234cc391071a384a312c637213d187e30f8e8f1f62103c7e7461f9a5e106c2028fa88aeb15642ba45ad92862b7424f8ad88b1b454c8f044c380e61b8a25ec63708b91166292854a88af0ec44cf432f970e0cbc63384bd168616348b0432f897a2d0c5c38033065e11644a583a9097a2d0c5c38033065e11644a5837d198e304c6668505222e01cc26587270e461c24822808d209a02bc45c432f897a2d0c5c384c318ce40646408ccd23321c84804832f12962e8419b432f970e0cbc64a8ccd23321c8c8228cc71826156428284cb06fa15c438283cf07ae26da197c4bd1686130c633832f0a124754668432f970e01d425e8b430986319c80c8c81062200cc0c887271776115c37780470b5a0cbc8e783368b5b115c8e644c3897a2d0c5c380330a160644393876d0986163635b84cb0b1a33445e08ca7081e10041898cb517e618dc8b8458d884a2eea261c7fb199912f65c384bd09863252262c0b30e09130e6638c13199a1cc488b44bf83c6429225ec35100ba2e1c059816d02b6132c05c83a9116d115e05f80bd08ad116619b81c1038606dc61b8b43001e334422c8bbb065e1fac30a8103196911662d285a308af30846fa8ca687df02fc20885a307dd10fe21f8e45081a390221fc425081e3c721f9c49f02ea41aa1f4c7ad0f350ee617c858d0d7d0dfe11b8108824b148c1a34121824a04821b1c0eb06bf05f40834319823a))) (q (q (ReplayFast.packedGroup 6 0x41148ee923500460274430882b1c1602d204ec5c7072e446a011d265056e217c43988290d9a382c17f40178112499400e830704de315c15b84e9030e005c011809d051e20fc422882502e60bf43ae8743234e211c22d900721fa443a04ec02324ca0074183826f18ae0a3c93282b7030e062441f88251c5638b46c38e1d02e6445c17e871f0e461d7c80990450e2e477491a90f88047022400e8c5724ca0b9416f926502fa0c1c137827f056e07940f184f3004620fc42586c705fe1d743ac87430e66469c04e8847108603ac43d83fb023a403c3c1847704150226044801d0512214205ad265056e2fec17e887d02ee08244104089a4ca00741838c57016a0a4c11b82670112062c0c38da31b0e067c6d942678316061c7558e2b1dc6067e05e819f06c9085684091530ae1067e2d2819e816b305c420401da4ca315c0c3801d04ce02d42b68eb90a0a062474f85591b4a062c75481e503c6445c38f8723202641148ee82110d861cd4105821505aa3adc29b88488e6b061c0c48e9f0b260e5c82646c3a4ca0adc0f28a091042205416a871d0fb621822b6d26504ea09c450482d510c1099e00e8c57030e06240578209042a099c0e08db11d461b0c76f4267815e061c6d28eb9102e1cd205ac86d24ca02d416a883c816b007442a8c57030e213c13b8da501123ae200ec18b030e099c00e8850811314140199265107a445c17082df05aa0b2c393872310ae209c427884d0e1241145ad87590e9644fc04480af0412481c2b68852811307940f18819041602242c9904c803b315c0c38189003a02d474f8da51d721b0e01986c3102f1c2439391168e6b061c01981891d3e1b0e1cb9206816b007413880b5040a216a05ad265102e0b5440d401d98b202bc62b801d030e005c05a81bf00de338a127c03b240a072a05ac1e5013202bc05980b518ae00740c380170d86093c0378d208d8700740c38189002e01bc688424f872e07140f2855905e200cc282911722361c7c393872320261c2482291dd23c215c432981110af21b0c5ba8735049e42f262cc0af003a005c0378c57030e36940598d1298af07940cc8841182e2142629d15523411a8635083a698a33a7c0db8ef0989b36940db8dce972b05845ca4223823e088a3cdc5b90f350d0e05483428f4b03243d24c478cbe3382418c28710611d8e27f8762811703b40454c418bf24a8a61fc0332291124625184908e7310747e94117822e429a350c3ad095a0dea052c0a50e59093e39c873702a2093c35047db8af61f6a61ec02d250130de27484ef0a9530ae01a91e0985305541864c21830a42d260cd27524f1305e141886d8316061c870406781d6019a434c453194920ee36b859e903b3ae40db8f6e83cb20ec0ff883b03ca0804434881d079e21b25b3cb6723d11ffe6d281b519c90796055858f03c90fa61f487fe982b062c0c482cf21d5304e1b3917a981f0c5c06d909496cb1ab435282c716ca0ac2111c22305693026219872a980f18a431986be97df2b2c49d8493157d2f4e3958b859616203a435c421081e3d6a2dfc5850b4d11ee35a86a70c890cee18b828f02d6132c36d8583067611ec27684e509e617e42da85af0b6e16fc831879310f6198c2598bef0b3e0e8432189ff101b3e8c4068b7d1709198e0ab815f028911ee23b847b0cc5219601e806e8ccf1b1c5e982fe8cc7160c36d859f062e160c05280a902d6132c83c8543069a0eec2b292b7103a21ac1e9886488f70c5c23b85830db602940b281570b3e190c2a18bef06d2302223bc0a502ae116c23b929b236d11de18b816500ce0d0443d86db099605ac2c185fd0d7e116c05281570b3e15148db8793251a00541fd433b8b061b6c0b584cb0cc617f443d85b5067611dc01183fa88ef0c5c36d84cb02d6160c35f8291051e167c5bc92b708ee0b9c2b381e086770c5c0b2866300ce0d0426585830db605ac43d85b50bfa1afc22d815f180e119c333847b256e0c7419d4bdf83be0ad25bcc3170cca19a495b4663862e160c36d80a502d605940ab84cb0cc6167c317864317be11da331c5830db6167c18b86630b060a4414780a502d605940ab84cb0c8641e42a18bef06d22de43328c09a56e2f7e94d810696f30b9c05591f903c12c3e24684a509322c3a331c6630b0602a4053816b09962de483c8543069a0eec2b283788cc70c5c6038bdf0cce198c95b8b7897bf2f7c2c186db02d6132c35f85fb17dd22d60ba817302e222d2603cbdf180e005c052816502ae116c033928b236d301e2778bef8b0602a41a683ba97bf160c36d816b09962f7c83c859e97bf0dc42c186db05220a3c331865f0cd60b9c2cf831724ca4ada5e6c1650211243e50a82bf121d219e4dd88fb132e139c4df477fa3ce357a18dc5f706350d768a3835c862f1dfc18b88669797198416990cc86370f840714317862e0c6c1d3476b8d961daa5e3c21904712f1613b84e697770af487b4bb9880a3e925dac3ff1cd52836506841908023d7a5d8c17d02862ea60ae81088ca31944363867a974f46345b14b9582c61afa133c5ff04cd2e3e0168505246206425c5c1b51da92e2635686a30c91297e36a8a5e970f14748574b859d22103c7e84b7f8d5a1a3a5bec44b24b52db612f81ae96cf070c8fb477f86361dfa5b2c15306192d7e5428d1d0cf246725a8c5830775) (ReplayFast.packedGroup 6 0x28241398968801f003c37443e9801e0fa2423c00f181d21160078c069087003c9574841801e2cba411c00f104515de00785768863003c21847ad801e1eb21dcc00f07710676007819c907f003c86f482b801e4aa23cac00f0f2916d600785b48b5f003c2d74829801e3fca412c00f21351fe600792b88fab003c576471d801e42520d0c00f034116de00785b68d7f003c8ca40c7801e031a35bc00f22990136007804c8d53003c3fc45ab801e42ea283c00f20f10526007814889a3003c80f44cb801e1afa0b7c00f02dd13263608cf6869705f444e8108866f09dc2298780865f0a343244323801e1ba41a540398a462f8a007c00f0a1600e41c8803516b100e65ab800f00720cdc05f840f065e27ac1914337801e00e426490830ede1ca419b84cb222e2e5a265c00f00721324841876f0e522f0488b8b7a89930cdc66f8bc1195d0cde007850700721094193876f0e52072c007432f801e0e441c78b9082b7269c4cf83cb079a26a41048898801f1c7419b815b065e132c1d085ab0e3a0cdc00784d10d52132435b91cf10511c7619b800f09a21aa426486b708ba473c081864689970cdc8b684d0873f0824588433789a24064627833718aa31cc1c183b109960e9c546433796d231cc1cb800f18f214046638c0b09960cdc05791bf0b2641341cf87d4866f2da419b87fb18e50e7e6638c0b18e615640078c790a022da42689019189e20ac1cf90130e3a2c9c28a851d03c644ac5f047fba22e00cc8f24797940a27f41e583cd140e0824453473f89da13942a543ff940a1144500435b945a06644ef43138a3a1c72007c73f16d21cfc5d5873f18e61cfc0078c6106b62f0462d80bf0f2d003e39f8337104a0c4c018800e866f01d403983fe801f2f0439f8c5b017e134480c8c4f104a003c0238103185a0cdc18a86e30e3e1d8a39fd1d509a116ae2d58cbe89a31cfc86087fb21ce00b4306864309a11fee0ad832f16421fec59a9023167609e45a647fb96462c8441f92d10ff62d3241fc425081e2d4c5e08b3c907b1c848048bdc8b572e0413c8c92842f16ac10b483783de0782268c33709a2070c5fb483389da17a2415c30f0622313a414c6451469205601691a320da01923e3c39d191d01960168041036a01923e1c243170d1e7e05e816c8d632f7c17344c798462b0a25ec0390f3d0ffe62a8cc718150e06448888b090a22321bac815128105b63e3902e82d3077c0fd416384ee28ea0adc15b18960e020adc16902b60ffc0838375239e0cdc00781b702da058c26384bc87ff0ffc1ba44bd91f626ec24389b887ff4754847416d86ea13240b6840b07fe1ac425e8bb68d6305b420588bc82db0dd45e0816d18b610845d9416d86ea2f045d9837502c62f048ea8b3d16f605b40ad84c7026a02cc05c888d0902222a1bac6a90d6211fc34681630f860dd458047c3898e2c3c3e18481091625723e1c4c7161e256c24b895686eb058c26383750f86253a1bac4c706e9209631b90e682c711fc0ad816302890e0635888250d5211fc3488380904b209417283818702131c413c82715c22b9c2458ad8904f209c24b848115c5209e56e848515ad123e2478a12904b0e04263882507330e6424c912287332514240894287030e641c0439f8b46169462d8df518350e061c98381193d0e6673c839918e60e7c5b4439987320e6c5c84825898e20944a789470912255a412c4c715fe124456c482188a6437240dc26b04da0a0c11648198d2a0cb400884e10695205e35a86a70b16161c2ef8648902b247449340e38bee038a409c2bb012509a61408b65204209a43518c288bbf177c2eb801c9023307c581448f941e28442478a168fd3197c61747db8bfa19223e2ce8b1fe239ba3c9c017106d1e0e00b88328e6b12b408e817e8e3314342f546f79402281422689fe8dd301643f444f389e605120bfc17f02891b0e0be90c30285171605480228b870b3c0ed86f7003916a660f83bf2569162610091f88af7197c347456f8d6a1a9c323456d85ca051a015c02b00c90fa629392a086370fa418d4317862e2a0226ec31709b9130618b84c089eb0c5c3c943db862e0f6a090c3170241011618b804489e70c5c8ac40db862e036a146c317051911de18b92ba87c70c5c95b429b862e16a2133c31722b5095618b86e884a70c5c1f14211862e46b20f6c317235d028618b80a0839b0c5c7ff419f862e16220a7c31721c5052618b907c816b0c5c0a4409d862e418a044c3171ff9009618b900080470c5c012401d862e13d200bc01d002e499411b8840802f02241209265003a0c1c1378c57056e062c0c38189002e0a4c17080231d5a36cc7718c011d4e38b401b9117017a14142ac871f0e4e1c8c8098711208a47740688211053604d404e88610cce21fa04ec1e50be6027440888630e3a1b042bd8e42813b499415b81e505e21b3417f86670eb21f142b740238112090400e9265060e005c14982cb05be0b841378c57056e0794011809d10be21cc43a8859102620a436682ff0be617142e186530eba1d6412987430e661d2c05e8255227e053c0e681ed0af61c6438891f2813b008c932801d060e0224120801705260b84137841d084602742e3886e813b21843c088788047499400e83070112090400b829305be09bc62b8187031238ac6c38e1d0ab2445c38f87232026)) (q (ReplayFast.packedGroup 6 0x28644fc82bf122119a6334854c970f25b465a89f495c7102c5c38faa94ef20344d04a498b7a328c7f743018d820c024dec38d14920e546e142b583b20ad24c0c9bd1302265a4c6c2e115c5261e064816e8c27184c8a9904e922b23dc4d682bf132124164988275122920ae07591830d7220aa47ac90511e925e64c3897904e62632524c38d1e8127c64bf8a76931f309c537473d93f21cf44f8490594920afc15c898e91eb241493f88f4960f128c2538b0686b70d6c4d34a59857229622b5c14f0ad521fe1c5887e946315ec09449e193c206645184cd780fe07725c0d0d5170243d42034949a3362522669c2df0525334648589f3057e282a4a4c5ad092e12644a44ccf8bfa29823d9c7b30995333606d850699971b5c3484cc78b0a14a2662c2a50451329665281089983214c8304cbf8b6208f265ec3831ab932ee15282310f2932de2d79164996b09dc5044cb18cc24332657c6af0d212e2e6bc81c3171532b65e78d48994f06fc0d98d14994b18dc11f4ca1994207040df8d5499433cd40e18d3698cb31940e081b31d81327e21284111ee9327667e81b51c4103d617b80f485ff419c17f40c7818e0fea08fc11f0421325e6e583971ec92cae13f81b3165532564308081042121ce17a8872992706cc68b4c918a0649c42b84c8b8fba1db45964b2b84fe06d45954c87a0e234e2641cc1f163132060df81b31a3531e62bf85810bbe15ba63bc60908b931d60cb81ab0b5709fc2d54c73801a0e4403b4c7187d2003a637c59f203a2002635c6db0b3618bc4454811902210ba634c98912fa26944d1831b1341319e4d689a7093e23da632ceaf036e3cd2439c8730859318e8d288fa89cf2a545328a9b09ce24ca5cbc3f910190aae15580c9045d21b6090886c95c308bc11c4adb847a465c1174ad9893e24da513cd41138b070c7b443e78c8e040c1f3494784322e5a24ac39915c22b642468946873312541cc4999933227144c589010d9a04f22f1c5af0bc5276e4ce8a2713b52a465488adb153120ae41592b3003918163028530978b3ac40db8f42961b06cc770438d871a0e446e64add8b0a2bf256dc451152929de586899292872b744338a7712862b6c5e28ad897df0bd40b74a4ba4ca0c5c3474903920623c413988f490eb2fbc43a8a4b1281318635586bd0b3d256e240895a837b13fc0de49ef8d4a27ba62fc3831bf511868ea864680c713fc0168062837b06f42304c5d89c213b42f140638386018a62dc08102420dea5f8c041036a2fc2513c199144d1bce91386f298b302240844c57874e379462ac99d14ca09c43be8a26977b0df48fa4a1194221e044fa43dd87621c345de83dc989f37f48834c2f940a431c4f949c99346268422689a690ef06ac0d484e122951ba63748a0904ee21da4c2c985133609cc4e44c2d8a42182a614c5af0b6e08f2613cac9145a447449d4c23967a118a60dcb3d04d920a68619295105105b6212816c8ad715ac00e4c1782b2059c0824669a1ca46a2332c2b50cca19a2607cb4d1d2920a6292882898171ad43538648980f148c9594c01851a19125f0c66b184d2f7e2da90b297830dac396400f801e0d325dbc85303512ece35682a504d917862f985e08d131a0c3444bab8daa1fe25cbc28308c52e462d581ae970f10842034b81880e109486a47b38f66181400e46698cd200725bdc4650ad12de620784251c0d2dd606390b296db363c6cf840d1b291a2634484ca96d312ec4af83a696cb2d9421084231e8d2d967a084251ed92d5e20f8e5296a710942118fac969b106c20e84171f712cf6303860300392cee34084ca966b15942654b2f93ce3ec2364c6c90d962b1a31ac62b0c6a132a57fc5bb0cd9186e57f861b1f2e18647c6461b8c2e186c7c74b2382fa050a590cff11f1610847304b01955e292c49b4aff9e723cd430a8f308ae715cc6f24aed8a5a2db2215c42b1bb92b8e2ee86d50d1d2b5e35686a30c8d2b560be900e81c313f4070469b81fa03dc0b7446180821464917442d81f203fc0b7442b8c2e37820a6c7bb0f6e1e743d5842b085a1a6c0a68460951b1b5404e868c950302248244a51826e19e448940d980621c4438480d8947714245d64a29826a141463d4a17a00a1152507c5050a123a6a046c03301190ffe1ff8a088fdf17cc3f749fd85460a9c0f049eb8b6e08aa4eac80f0efa14842a649b98b361fca4cfc56506f50d6631c823706b1253633c84d2928b22bc52883cd14a524e60cc86c704e2498c182491d91320f344cf48bd91560f34514485f84e2066442f4891a19622c2156c2ad03b9222e17a8b79099521fe03a87fa86df04841b7808490fb02dc0b74879940e27f41e58a0490eb127c242893890e7048c08f802290df17e4115486d81020de226ec11d09b91fbe0cc82750fdd218e0ab913090c30bdc074816e8147060c051816e90bf071c7d0905890b71e2c9464859935222644d3878b1299215e14190b884d30864163826890ab43141d344c9894a1322190c50b0641214e02b805302dd21464ea81e0909f00c409a902c8e8332641fc435b85f20bdc1ad827e8c3b1b2413a853723021d0430e484d8bfa116c3244407909a101c744841f1cd5101e20384091ce921368688e94909701fc0b748498ca60af41f940f58c1203d46198ad500460284091816e831f14140c746e992ca) (ReplayFast.packedGroup 6 0x27ca5f8c6b71d51263e863898e8f1b49cc3c68dd31ee63d1c6a38ebb01662fc2594c8a316513f3e1fc878e9f8f0b9c57c4925a4e624944d04fb9886a21020dcc78f1abe06e47634f758d0221126bdc14109752aa655488c7079a2b2a689c2a91f49341e2fd8f7496cb1e0c63c87a6891f49cc0f091f9074e123c5084aeb801a49cc5e748a38ab223a244fc5450f06150c36d862d099613d40a48e78912b341c2128d7a9027227c44b88a310262252452c897113e2bac451488391062292440c89711020afc4514b5796ca39245ab8e58994701f41bc4c4b9fba328a448c89114dd00be104859324e600bc44c4955a08e0c9214dcc4b0535226e2c9889b212213fc7dc82c30321226e1048593005e226a14dc2090b2600bc44b8781113d03863c186d7053500be7e3802f016634e44aa8d12805f33946e1802f01c236927e3cd430166373a7dcc7270e421db4804853d0a323ac44e88da49f6f01f40b740e18a32373c0708dc2932f265c3c089ba984f48cc61385591261324e919838f20e2324a645d233190e0e3c6454fb58402307a492cbcf190d23a628292310329238e2da83f491c316bc25448dd91ba238c470844f11d1248648f892108a624927d9c1db0039173658185cc9f6300441a64faf94de09dc5644a9d996a25aa50bc8bb155e0f3454e41d383a628d2092c505142e064202ac0550249238e229844d11c508562ac82149f5b14148264c89991206427d5cc8f1e7d3a7e6478f28991748cc6438c8b09a524c674f81b51a49249649289309f4b159c3364349a56a0d227d0c1850dbe0c327bdc9ef101d247648e89a69eef03ac58192b3035d23967b683c08ac706242b185df11c93dd635685f90ad53db6291800e996b32d44f94f5f89ea208a7accce50386373a798cbcf1e7d3c761e080a9224d31166228e49083a3d1a76ad161190d309e9198c27190d3b363ea801c990332048b9434999320d1c1a4852b04d53abe2c78eae9d93267444c83d3134d2e265c487f89d7302cc44c4eaf815607ea754d1410039182e26583e90c153a4e07890aa800b04cc0024c458832106c72c45638ac6159c26847418e8247b22e9c0c5045d1736622844689ab174c26a85cc9c4b47ac6a34bb5836633d2472c6310c4e2ed2249c49311c92ee63958441a0523fec22084430a5a31125dac1490b5e1c62079c1d30352307c0d580f325652c3e6a086751a892bd6062822c95171cb45884a4d84aa0eea491c8f512462bd429b893093ef20348c4495b961e125c4ad49319262293415e8a8a921f243c4fb4b219c4a2aba3e2cff10f8a105c5da47c59fe22ee43e24a7f96423dda53eca7d0829267e76481b71f5d11ae1d683a708d6267a52dca730a6e29c2523ca950f02299248fca5b123e291c53f4bf597ea0d3273eca7514de12145364be197c2077c23a4e258f0229a26f5c78114a536be8e08a0a9a37120424b8ac495eb23d44918537124921fe7c0887f1bb91dde28d877694b7296c48f47778eee3edc1cb8dea8807100c7eb84051d31100e201841d1d0923be201841d1c490a6e14d859e91a723bc46988eb079e2bd2469c3cb07ae234a509c0332385253e0db8ee2892312444a749f5836e3e421a7c34f0b3d24364fa890d057e284a12cc259054605ba67bc1b71d9924c6492893098df37ec0ca4bf5a11a0fa25c0cc6f074d2c4e0ae8cf695f316240f04141828204fc0b749878d021f52322c6b90d561912477c8ef16260f3457c40c5818a261a571c5810a61193635c86ab0c99101e5c0840708462b8a5f7c39d1b5d2c5e58b84f1103d2cd683d85b3045303240628bef04511596504896b0a6e281a2b0c95106f1092e2b085650a0e092a3e6cbf50f9a346a1f2c3e5165925462b08b349113254444483d7129d39e625b83ac9cdf19842f542a189fe0a825c8cb4f17ae162c052418b8ff22e4207ac0f5031610ba736c5670ac618d26fdc03b1bf51f365fa87cd08423f9a704ce0902663a2a735d0b310191e7e212879e9ca30a9c727d221045d215627584e309e22152721c6072255390681b8839067d384e4d68989134e212447b4e0d89d6138c2a54e0b9f5e3a342128fe29bfb126424b89409bf700cc01b8d8e9bf3046c66b4df58d5a1a8c3224b7b96f647e26bcc55b08ea47e21f2d03b07c92dee23a856894cf299c54a49bf874e2dec1d648fb932e26fc15f88fa8b93172449d4953857e2912494cbcf0829247e48f8953057624a2697c255078134864ce8a990a6e2a5a68dcfbd08463ed268ad02921522042688cf8f1cc2108c7c54cf782aa050a445c6db111518762fb861c903703a440d4b3782ae2f3232dc65b166d01169328044960f12745834b53883a2d4a671c5050ae933162dd8cc499c305d480545a18b661682051c2f90145215e074885690431b2c41042ab8b760aaa66fc4650742138c1bc801f09ca0fea66ec783003916ae0cb85aa9923032c9614c338c1230ca50fc17d253d099e0c58266839b39f40e649d993b2264c0cc8a1e894312844ae4c0f92922c1c4a74b4d815a05ba2b9c37d0ae50a6614c8fb10722383253ec413181d105653e8b4d0829309e1c78c9094fb3eb47d984231cd928866138e49080a3cf22b5c7830ad5058e0b18a2104ea29f266cc283101d303e20c8c0e99473ec41c98fac984f100420d8e4e8f4b08ec3d2823e93f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48a64acf691caa04d46e74a19992a49b232cc93b158e2afc5378a530cb21e8a489c2911bea4a94173449d9226127450c4cbf8a0e153a65ec38317fd32ee0b780c5144532962b28ca4810b0e840ef8084994b3f347f190991d19312617a8c491246330a64ac1b31db5048e2b283ff1ec5047e091811e992746145634c8b8a9e15947ed4c63934a121c47b425ba086096c23a4c5b871e33c262bc7092101315674b839d1b3530f6715839d1b0d2d0e65e8d6693d72d0c4f54a5d826a44ea1dcc40b1e790a364b486e9012625d20e6c317051a0ee20d3c1a7039924463298a5c805f31748ff802e894f126c2538910984f33f40e18e6293eb27d475f4c179f1e3e0c2088e60982b06fc0e08d7c93f30f4c4fc444380fa34ba012c02508850d5637e8354905344b44144a7d889629f23e2c44b0f89288e03f8e5094371a8c51141f980a607e2302c58b0c090b261648a1a95bf0a3c6524a4b83063252414cc171051170e60a85c294471abc65d495b8daa292a47fca23241d0f9e36a83e68a7f14fc4ad88fe881b1e3c20681bb1d8d00960ae8165004904e65f88139026e362a4acc9590932120456f4c0f9b3238542088e0097e3391c79981351b81180e20681c31abd03c6276860301e11ece35287b2910b05e44424a13a2c23d0c6e18a131d612f0673f83851b3d2bde062822695a70f3c56949558e5a0ef42c5834c91db013c43248d182be21b41de43d5877e307c4aa43c7878e0f541e48af6878f23b41e388d0880b101420e8f8896f33a2c7ef84111f9507e60fc81a896db0bdc322829296cb057c1e08c5a969b17141e04b4385ea089a1d2c4b70749008e01185c517812cfe16f811696672ac429b8ab28a4f149c5eb4495966612521edc3db230525de4bb8ff707aa0f444604b2987ea20324f6ca2513fd12162428ab4878b3fd453383d1078912460e18c8e891327b44f982b912150e661cc8489092125561de83bb0152475a429c85304ba2d324a9c15f02ae050a151c15d054609b21bac37512aa254c14a82bd06e92b6e5388acf057e24f2556cd83036a3b8253fc1c3036e348a52ccd0b13e306dc67a49bb913226a41eb89a692cf02fc18a8966822f045c56d45c5814e17124dac053078126be3e28a7e92ef3fe454b40d581aa0a4a302c3410c0925ce144854e92e3345c0db8d6492cf01cc61e4025810a00924b2c2bb0ccd25768c991be8c2b18548e149578cbe2d0a1c4c3890a1213fc7de495594b229d224acc63137512461cc8491092912162428aac894721ec81482928913125424484a312ad23fe4ae848b12ad0aae90682aa8b5b303c2d648fd9ad206d476748f38456039408342ab83562edc15585aa8197032c92c48f191e223f447f831b11e5245675381b71e091ece35686b50d721eca114c229045523e68c98ffb1d5d239643d8bd6913f281c50283d7114d15c68548cbf07f50abe10c89470d5a0aba14dc9550ae1003e007829b091f347c4b5440da4ae43cc742840d1ce10b1e16383f085370a6c0078b648373155c474400f8536003c0dc86b3091e26344b5448f801e042c2258207091d06e6007829b021618b43c1859b111618dc22d844b040e15142a1877d108e06e444f89af02fa166c4728f72913f0a6c2a187830a8a042c316871d09ea211c007859b0896081c4d984b7113e23e20dcc23f037225ba247c96b13662452007c29b021618b43c1859b1116080422582070a8a150c0078b2b0e3a211c27a8c9318ae31548fc83ad03c211fc25b82b7136630ba0dcc7830e3a13d44bb896512ea25c44b38973092e0c6a017c4f508f9003e0078d1f005d003e0dc90b901ca0a6c2a190c30216116c60b817d001e1b0c10488630c4a1b6c2c9859b03be0f045ef891d0f1e309a0dcc48f182e081c14d810b0c5a06e44d7c7830b36211c44582e68373123c103829b0216116c22585430c4a08ec4d783f903723b52247cc17040e0a6c085862d0896150c31287830a8a150c36d89f1047e166c100871d111613d424749af85c208ec7e788669327166c44549819ef61ba249acb6d120b2de46f38df092072414481416382c626023c6c4290f210a6e3c68f7b0535246e4c792388537081c91c829a913724ec1e6893485372ca4103878d11360df4085844b05352416482827704e2246a47cc777132626c44da88f9135e0afc87d4b298f1a347a573c949167e2b9a575cd1f1239284636b84ba8d6f1adc7d98bf0930f261c31249f1813a1a3a4d9c2df0d85263e59e880e92fb148c312496d932226ac4be89ad11ee17844d049159322245463389b291cb430c43188e4924b077c11f48e196522d223c6c10b040e164c8fe88e1124a11748b28c990dd249cc3c6866f191625b24a1c47f14211fb63f684d2924b042c22e80eb2172326447091fd0896081c49282e1059612ec2548777047625fc4f891ed0372250a492c8630216117447091fd2562166c1048fd315152386085845d1932081c47086e923fa459407583ad08fe0e9c22582010a6642e44928bcb23f2078415b898e924b0eb423f844b16d21e3c59048e18216117464c820724722bac085845d01d642e41d683a723fa4ac42ce859b1fa60b844708b690f1e24927e9c59b0f06078411f85890a1a12a41ed81a09ee7082448e4ebb8f1e27fa754c4990f01212e03d884a83f7218c0fd498f931e) (ReplayFast.packedGroup 6 0x203406583a71bca12e44944399934229a44ee893712322ad451581731271026e102809a81472a1c95e409b873249940ff8473002e026c293811f091207844f68e6d19ad026e239818303fe08241cc926501ee09bc00b8293016e05bc08f809b12d6122451a8f8d014624621ccc205041211cc07b806d00d6005c1cc852702be1e0c08f82e70daa310406384490aca25542b383ad06d21a2c2898c008acf057c43688d109c634ba2b2c3c5075a1a2c4fb452788e6060c07b887c873311cc0c181ff041201b403580170526149c0af809b0f06048441f8a35194a424c1d683991915149e23982930983060c6c1410d92c20432239c017030648fa224c0eb018e2732207c64b14c217aa206c7190cfe13421f4d03d03c10cfe2a7873f0c4e143431887190fe62cea191c3e90699067634987cc813740a45248810805f35b45a14017805e026c00b8167033a419403686bd04120c6c22d925f078a216c1d187c08637153c1918c3916c2348200bc09b067e01b4035831b08b6082405b842d10da103400b83c511a2161c42d440d81360f9e104925e863707fc102802f06360cfc07c845d0892273c04d916d0f0602dc12984b5073249dc75a89bd13b50c6e04d802f08ba03ac0ce8473067d06768b690ec813700bc0ff809b0d721aac832819d06360f2c00687c10c6e09fc0d98ba324ce30ea18dc1ff0136067401782090a9e1f020cec1ff0136419417a86bd02d60bdc179844b041202bc0ce845b1342216418d85ed169d0f2e8e78460874b2e8c61d841118610676104802f03fe026c83286b30d7a05ac35582f705e602bc22e89a110b210cc0ce800d06462e8c2078c3086470bdc1799238833b112c8ea833109c22fa439683a10d1a25b204dc02f0896060c10283cb08b60cfc07c80b70982005c129883f033a473c31b862d1052203c1d6847f1306026a0cec1830796116c19f80b701f2130400b8253107e01b40358873085a00bc19183e70a4e10348e28afd033a17fc1d2440d802e103431485671cf1149e017820923aa0cc42b784e109ca1e2c895877d0f4a21e21f3cbd70aca13841984323867e02dc07c84c1002e094c21683cb005e112c0c183230a4e16c40ce85ff0b4e0e9652583e7074916c610283ad08fe026a293c20923aa15bc3c59188864702dc07c801704a601b40358873085a116c102802f0a4e2bbc5eb872b09c20cc419183e7123e31922b3c3ad0baa176c1d389171a5e49aa2b2c5270e561034319884517ea19fc1d6432386460eb2260c33f016e03e41e5845b040a00bc2608783134203e4036806b089621cc129831a898308240578bd30b4e216218dc31b18c623c493e84c087cf0f9c48b83ac87970cfc07c8205005e117422489cf24720824225802f040a0cfc05b80f90f06094c22e8449139e0f2c239854f0aca159c0518b250b62031a051c0a314b63aa464945678a9e246472a8dcf1d6e241c09a81331ed23f2479a4565889600bc19f80b701f21e0c22e8449139e0f2c239806d00d621cc21685650f1e032c1d345658412153c10289191caa373c75b8907026a026a239c02f01f2117422489cf016e1e0c036806b10e60814225820908e648e44d0854f164a028c93e853f934e130687d899088e701b40358873085a03e410480af0866032c063885920de3c2a1e5c02f067e03e422e8449139e02dc3c1806d00d621cc21682090a9e08141be80af23aa0cc427b84e309ca335c3d281e10dd20b9c337896b189a00cc2b28f6f22663bc219fc02f22410c8e34484b6855b02042398b9481372c8404aca2b04e229a2017c02f051e040c047d075041221e203fc07f172a159c156402f812a0f2c0478103030607fc102926503c241d4137844b0412117404d9225064608cc5bd83a70752144419f802f096d0cfe1d4847f0412026c0e4864f188e19643c08a6286470a4c4198cc1064610bc19f8697154226fc27184c088fb005440d41eb80e61fea051c8f7127e14dc49e40958206060c661408f8796040c83a820501f61bec05182090a9e09bc225818303c2072423e809514c61724553887902e62a0c14183050eba1d7c3ac87f10f7a1ccc29f8623011e1a740f589d28a7f24644108c9288fb040c21888610d561acc8fd82930d1e31d411e91ef08fa12dc6248495147e14fa1e5c2b7020641d410282090896298c2e48aa702e6248c844887905060b841e590c71459248e48c90fb19251f3649187cd123d1bee0af81030df5260e3c781b31d8d246659989a0889302dc8e3818700d6094c48c81af1ff613b429680c7089124668e38187030640dc3c380c5149616a2063c18304a6031a3c3c787206d245e342867f1729043e285810e8f331e6481244d98a2213621e5c9190796125c24f8916879728dc1e58a429233290451c84a5123112360e18d0c8637270448089831386262c246831a8b2316443f94a279e8221ac7294a01982a289a239c47306f1273e64c877d08b920ce27088328fdf2c0459047b3818a0a9c3d642c9859228c2364c7b30891129e504856513d228044b589cf07fe1b243f7449d894e1272436cbd7172213ac277886c9bcf078411c81d9045d360e05b88609afb02dc2164cc38412330a649cc93134d20b600b882c82db3d0c7b88f5d02da39526afc1b31d9505b605f816c998741cc1e241238c96042407580e90dd2)) (q (ReplayFast.packedGroup 6 0x61c03a80731e363b9c0ef8b7b06de0a1c105436f8b362d321b0c1e303de0d82037c00d00dd0d865938ee686b74664382872109ae486219fc081085902d6265884522ce02d2194c19f15110b063528b7e853b0a744bb40cb85820b94065831b801a25da174c6850cfe16bc76642c185820b16258856c858308241608b1081df03bc59442c18b061b5c82f82e512a607842ad872c856b141464442b3865a1a542708fb0851b143c22c406b80d605ba108d1531855081656b868c83db18ec55041b1a3c2454c2ba41a5a4da070450c419da04e46c48bb406d8d7e01b20cccac70f0229c20c1c23b0d6100d601a8361228905fe4e3898b1202059e5d38b5a82632fbc76b41239e763d047ad84011ec1047e3538cae81eb00b48d940cb8962051a05ccbe7136a06c205bc015003601ba04fc04b0159026e12f81aa811f278c0cc8a32810b02148cf8e08810b39846ed81351f1501de502890b13e624bc501406d95ea09b2035c43716e901162db8d130995005e28c81a4801b01140b08017164601140b3818300d6041c08482f705e6005c09580af05be0a4c03691d50c7201dc006921b006a31cc174406d808a059c0c18109020e0bcc00b812b015e2db48e7800d00ee31cc01a810f05d101ae00b82df002e01140b0817f011e040c09580af00d60df403691d5212601dc31b87c1243631ea036c01700d61cd41be804502c205fc23f808f0206112c15b816b0d560bdc35c812b03060824057806d0c1a116c323873f04520fd41e5827f001a01dc087803500061c1c38587490ede0ca41d28131087d01b617b82f30a9e1f04146406b802e0b94022816102fe023c08186bd041202bc03590930f42116c31b87c117ae2162035c08f22da005c022816102fe11fc081806d08960adc13f86bd0d560bdc35c82f905e6082418d8c7308b6191c4ec83a3218e216c7fa4045802e01ac0228209186e07b4042811f01ea2c8c0c1900f00da0b7c04f4085802e08240228c3700d607b46be406b8412011400b818312c202e48978c6d21710116047806d00d6005c0c1804505be023c0358183002e01b4022811f01360cc48b684e903da13cc05b842d010a316204dc08f016e01ac0c1801700da011408f820903fe081417281230bce1e84830819d02122a8c07280eb24462f5c42d809b0dee032a0cec08f002e10b441681ec8247047c0c182090246023c036806b002e03e4216814103da13742038792823f023c0c1801701ee02dc0b7878303d9023e8908017011e215c1478017030602e44a9830719a5025635386af0d1d005e00b8473012a031e8e780a1801a31cc5e74017802e0254162820908e60174063864d0141031e2398017012a09fc359816105ee0be417980c70c8a0a3c92091d518e6276c1d383ad23f6078434586b0818f025400b82c508e6082402e80a1a2c609fc17b82f905e60d6c4f08453033902560ff8094813f0e8c39f8b750a9e473c19f8c0b101a216c8c44095812a005c0c1809f239e48fa04fc09f018e082404a854f040a047c0c1873f00da30dc00b82b3014211241d1821100d644b43be8e0d1966143431386310bbe17743f98d2f0996379c16581df211a0dbc1e242b381ca042208fc095013e44b4104854f0efa005c61b873f0a66060c05b844907462dd408f850d0fe634bc206816d875a0f1208fc05d101a04344d040c7812a027c89682090a9e1df400b8c370e7e017429980f7254e310c31c80b7018e20344b5810d955e2774515885f14d1027e00b8183021a0254104818320e602e42c88cbf013e11ac661409583fe0252065c209015e49d442c409b84a6462204ac09b019611cc0368017030603d408f864b0bae1e0c2248c5916ea081400b864b0f06007c85182b30b822c7c19885d70bba183403680f500d6060c5a091c5045e08e40ef816d056a272416087c501290b0625b836f09750ad693a8e1282db094c509411f802e11cc036809b0196060c08f833123aa13942748c59003e2efc659411f802e11cc036809b019608241028183023e1e0c62c801f02122efc07591c52472488c0b6825394420b020b6c9a113ba246457d8a2a823f026c08f80ca824309947218462823f081400b8183041204245df80eb247208ec1fc8b97123242440b640f583062f32065c20508e6026c00b80f50c9647540c1806d019604240748b35214647140ae8783023e0ad462c411f8136005c0c181090c961e0c07590a302ba122408f8c6511ee26844e4853e823f082417386870d1631042ed8c71075a34bc1e240f58136005c0c1810901d203ac10484a6819702dc239409b88e6026c19884e3030607fc10284e12256144427484e501ee017400b820901960a3c14180b702de031c129811f19ae07841708399096e21d45bc91631d063b72065c473013607fc19884e3040a144427484e5002e032c293815f023e11242448cd703c2244c23f86f7185d032e2398183013607fc19884e12256144427484e500da03dc035801704120a4c07a80cb02be031c51a8ca481971304239409b81360a2c141828f03fe11cc036806b00ba005c29387830242047c25c80cb03c2028e0af80a2833b268453489dd12322abc42f8a2a8197005c0ff828f05060a2c25c82092312032c11981e116f615cc1d38a6681970824512880d033a032c1d384b48973082411b82e10732) (ReplayFast.packedGroup 6 0x2f8a2c5c09d0d210fbe1cb858b06fa0e4c70883ef1c060cce66f83330026005458b43ef86fa0fbc26f8e188b2314140ca43ef9b3600dc1c98e110a0a0df41f7841108be0d9439387250e221f848168b550ba10d5601b8a3b239a0d5439343ef8eaa0fba2c5c39718bd0ca60c483288b0f143c379457381ca2f622b5c0530f5103260648a228acf1acc50d456582f6003444245639f722f7a2adc687130d0a6e281829a8a4f499435b40558a460152289c1bf1389142e2868562862f0c5c952436d803a0db42b5434986922c0a279c6190cf5110e67085f514890dce1bc844306e5134e60784d30136102c70344d38812108c6ca43e9994e48f209cc13917e237340998e52869f05f42794345868a1b2c3668a6e868b2b243698a72868329bc053c3d714e102961f4858b0776148c1a28341014e0d3c0528976869f1b6c1a7445195ce16b21f4c4e106620e9a053c58b0e5a05940ab83bb0682029c1dfc45d02110dfe103897e814f162c39680a702ca055c0af83bb068214ac291852f014a0efc27684eb09c22d141bf83a7107625da1bfc0b7168a040c1d38977040e4a1c22885e506fe08cc1f44451874e379413789fb19b22cfc73585ad1bca0e9c5488a4681a70a9411f40af8e722de201ac031064a1dbc38980350016034a04dce9b0136093c73a409b813600344dd80af0a26343c287809b036a116471640af815e367a19cc59707620e0c1a983390fad02be74d8451178239fc0198e9909fe165c37c86131ece02bc269445188a2343c01e8e9b0a163a541d086948a173a642288d0f007a142c0db85411c59142e74c8597072a13fc8cc87050e42135c804853c89a711446878e99036e23b471644519d363a646cf83d9838609065bb81918e42402429341878716184a04dc09b1d36061c68782090b26090471e8d9f0052283c0c887270e461c248228747072e02cc09584d30cde081c0ef88811ccd090674d85590136061c68785931b3e0e5c5c7409b830e343c04d81bf1cb1026e1208e99030e343c04d81b51c5909060c381c31a1d061e2898e99030e013c7168593036e13fc34f87d30e522ebc6cf4187830e39ec29f8240830f08240c383d910ca39d21eccc8f0a263a640db8fb51c59061e0c3837d22d9090673a803b0a263a6427f859304820a845ee42418b26144c74c8e750a2e0cd427f81c1036e3964716804f15da061c5968767201214e4306810301ee3a442238a34830f142c73a409b88a23a6c1ec85250356095c0158241224e006c04d81870a26343c5e4859b0b3a1c740168505032a1c7c393873b0eda1da48418e891cea143c7af445183de38f474d81e30a26343c8528d9e87b314944b981aa8673145c3b990090f120ce429c845107b11506027806e8a7f00f4037452789fe165c1cb901b0e09144e8e78e750a16473c5e78e748a170e3c74d44dd869a0f02249c49f0925130636d864889730be417984a7801a082a244c00d016d11ce0068356889300341488448889f244433344498156082a21fc17d163510de3168992881b3ea47df84111ce510060e08bc487c300cc90343dd836e0dda1e5c6ad0d4a16ac04d414d889a0f84240814d22010f262d185ce874b24cc52782b914c90e16366827718190d8609b87808317428c551818a867b22ec54783d3155d02e6395919301710c860e185410ec502362a790e5001d01d614190be805700ac01b8e44805701d4756802b1e4a14640db84ff1e4e165c6424039801a4a2a015c0751d5a3914015808d1a6a00348e78f170a16106c21f8f1f020600e4786823b1e3206cc5d6851d008e229c38f8c8f079248b2046c0751d5a06d4020833d06fa02341908f16811b0cf41be80751d5a01040da8e4506c23c6c0468dbe86c30df403a8ead036a0f2a19ec3a500ea3ab402081b506420e3c79343218a164872015ce4500ea3ab40158f1b06c234d40da80411b7e02cc1c2805e811b02cc02f402b805602341be833d1a6a00345a28f17064236fc3b78729222e3c9a19ec08d06fa391403a8ead036a0cf478b83cb874236fc7938f21016628a2046c08d1a6a0cf41d2d1f51e2d0cf603a88151d5902364a5833c80bf00dc04687030dca017a1b0d1cf067b458478b402ba2c23c5c19e8f19239e34d403a8ead008e391401586e50e420d842828f2686c32eb4722433d80ea3ab40da91cf1a6901d603a83611e4a0804793833d051a2c1478b433d9e4e0cf469a802d0a0a2e621b0c33d1a6a01d45bb871f1e4e404c1b08dbe867b3c9c03a81ff03de3b9c0f188ed1e2e36fc1ce8b2d206a2c9a143c4ff038620f45bb407580ea3c9427f8e45006e065460f8f1900ea3c941b78d35030e44ac27091c509d6308c0818f1f001a0a1c10585931c8a3c9c07e80e90a2e13fc38f87270e461c843b887090eda41148048539067a001c6df83970122413478981df1dcd0cf660f8f19238a2bf40278517030e309419e82ef075e113c5d28f17007a0ec478d8b651f6e214a1b7c4ff0386480a03acdbf225a34d403a83971e4d01d6793850506de449c03a803f1e1a06fc1ccc0b30de10dbe79381e303de42947734075801a3c9c282807506de0c1c0ef820b1dce164c584904c86df078460f8f19224e006c008800d1e4e061c1cc820b0b260dbc5bd80b307ba3c6a1ccc525050e06aa03ad1270036004460f85250356))) (q (q (ReplayFast.packedGroup 6 0x210e06d8576908325a43c08974907f054c5d4435397f20d4a41ed26f1ee11d561fc8c99204d03b61fb8b6f0eaa006c07691d704d9157e0ef8eae89f70614074855e86ab13ec0e18354906703ac084482d8bfe31d2414c6ed047920968ea864a8c03132c27a8560861f0c3c1888f9a89b71c9426d90388927160c1b3860108662d42243d113096d102e11d82cd0dd90e061c0849311ce121c47544098812102c04d455b95e2040c10486370a1a18948fe80b70d2e1604290883313aa156c0d08ae08d53176c2ea819f1755182e12a809e8bd310e4305456d8b6608d42f443299136221a0a7c783029d02d617280b483cb078c0f2819e816b10fc2b686d50bba176c2ea81470cfe49945918bb1023202d419481e08c57347c4dd456d82fa00343158b130ada0d5c35488238a5a07822b6c62b0daa49942ea85db033e132c33f856c902b02fc3e641c5838a41423e5c1c522e905460e281508f9307143e545d7838a1f221ccc4d10731105653e84150bae0be4745481190222b2c49d84a5155d20466fe8ad915691fc612b8c748f0b14342d7801c8e1b02fc20591cc89fb06148db44a98d6e1532193c4fd064d0cfe38692090f0901ae234806a80fb01f419f42e9a56247f493284a90a1a459453d82e88faf35141cb8ce4880b0bdc2028c168abb157417b47d5a50e1b9a2f8d2ad0be22aaa1c1c397070637da0a1c1df1bf2050a1afd0ad06bd1f3601b8b928f830b7c86747ad82fa2f323cac795080117e639f85f90981170e0759048855f0b8410e82af0b86251a32ec0511699162e32e868122a114c68ab85310b1517c653488bb0be22aca057c7ad015e3a0c04d47b3802225523d6c0af16f2026c2048e808f53160c60947a58f323132200c40117891e861be81030f421e948b684018802357a3d2c7a106fa040c8b68bc48f43040c3ca479f8366070476f4799836607046d847958f2a20741ce8c4c8f2b06cc0e08db1073a3b7a3c9cd87036e366a2f5c5c10d25017e02f85ea84bb017c12e469b80be1a6a2e9c05f0ba50cfe02f833e816b017c05a42e980be0ba2036c05f00d9062e02f818a8647017c191425980be09623c5c05f0f65011602f80448f13017c57b477380be32ea3b4c05f1af5158e02f85628ecf017c7ba475580be238a2adc05f0ab51d1e02f8bf48c17017c305473980be2f7a39ac05f15e91c7602f8f6c8a17017c285456180be1582062c05f0189050602f81408497017c125471980be2542389c05f1999178e02f85e28e17017c614468980be1a22216c05f085918d602f86348e0f017c5db470380be2b5237fc05f108d1bee02f88448df3017c42146f780be2102379c05f104515de02f85768863017c21846ed80be1eb2372c05f107d1b2e02f87948b6b017c2da45af80be16ba35ec05f10491ae602f900e8d6f017c3ea46b380be1c72026c05f00991aa602f86a88a0f017c283414980be0522268c05f09a1132e02f84ca82df017c0b746ab83ee2bf2035c05f00d51a7602f86d70cbe1f5234bd1fd0951185e00689ba85f3108417c45dfa166017c78585b48a5b017c42581dc89ab33644bf43c58cc226320d3c52d034d0e7e1cf83c4854f017c05b8825054e08b225cc03d0071106620c841b0135115e1ce879e873710946854035873604d401a441f8b3a166c5a883c102be078429385888793160c8c98f1c85ef0f2473182f71cb6363420f91cf19f9107e73291170e4e1c2473290811c621bb4003850500661be472f80b30de2017417b8e5b0792398c2879265037e327472390e5051a18bc4dc888b0b110f2629983c9184e33f473282411b190f266c682f71cb600347328b4511da39741ee8e208733017c65b42f9883e026a17bc24f1cc90bd61c78c8e85e7143c941427f83ee449a02ac58300aa2d420b5c00d117505860198505036105663b187250fc2185c211867509a9031e39287e10791017e25c8c61018e419402f40a18a120d5202fc0c70142056402f8b1d169205841d082791671017e0ac80a10a06017c050850f0d7a05ac396827f0de62daa13fc16b0d7a1cb402f8b7104fe06d422b405f80be141413f81b500820e6202fc0a1171a2ef413f81b50082056405080b302c20e845e1805f193505868fa80a082b302848fa923705f20bd41d491f90b260df40ac8161028a031c7f6878301421acc35e816b05e6078417b8b2b123a0f041b4852300920c5c17385df11c206340c1872723de1c4437e86971146336c6558cc9171a213c5e1469784fe2d745ce8c0506b302cc5e842f785f20bd41d491f903c2164c1be815902c205140638fed04fe1acc17b83590dce23840da818d18ce1c9c5c18cc918ae3042281c3a123e90cce1d083328423140c108904c8d0f16cc05b822e8cf70e9c545429b8ab20a6a2d5c67f0d0a16aa32cc5251d25193e21992228c9b1b6c89446479c46040c0da8cfe8c8b025441d4633817e1e62311c4b70ad20ea230ccc9f21910e160bb85f3070917d63cd880c815f02bc39c842308163f422f5c00d2516324441245e582e6493a2ebc41516a629f42108fde8abb344420e84171f250ce627c833885df0bbc213921680c302cc01486ff0e161574030431386220c4a2e8c3a11af1151e2ce863f0a8d097612e8bb68b9f28bc1348a548b6f003444f41af89da08740d745b1807a15022d3c33109c2) (ReplayFast.packedGroup 6 0x156c21591d5062e1a541d09007239e13842b7834f007e0eea1a7c3571fda37ec8e791d50ade1e9c02f43179bf63fb48ea8357004e0cc48e7916d09c2138c274856f15ae0c5c2c283a90f4e0d3c1b3805e869f0cc4274887500be0d3c00d865c8b0b00dc0198d988ab7112c1ab8dfb1fda20946fd91cf1fd910ae01b909686af0d5c2158dfb1fda473c01391d508f614ee02f8519801a4a321abc1031fd9079600681e506ad145628885b3029d10ae7f68dfb0856473c0138103227a11ea215cfed1bf61b6c8e7859e876f2b2c3c08a7486ef449c8eb859e810346d4040816e86b7297c36a85dd05c22dfa17ac97716a22c42153c5850b063352121c0150de506ee36383b70ca1063e60f8529078105661048b72818f08fc44f405f801a46fa00bc23f002d00ae1038292802f186c3258a0880130034004803d200e13948ea80fd00de1af40258017047a0a0c4fe85d2802f23b4004810323aa473c00b855d0d2625bc50a924713ea19d49304017807a002408180fd23aa017c20289fe80130bdc01e900709c247548e780170c1a192c01f80091efe3e5479b8517006e07045fb4009807a005c34a8009074200aa01fc5a711c900ae8e791d50c9600fc0158ddd04f23e0201fcdc104f23cb2015c03d0d2a183417b837d200e13dc0e087630e4240242cb8ba106b6063c6eb400985ee475411f91cf002e2b5c01e900709c613844ad84f70c1a00ac01f8f9100123cca01fc67508462852004c2f7006e473c8ea803d200e13dc00b860d005608fc0e08f6702b2031c38f8f8511da3afc3aa80091e1d00ae7cc8f391f2e1d8c0e08721201223b492a8ec4802f47548e7823f1412186c17b803d200e139403788ed007e03fc632882f1126005c0f081bb054e00ac05e80868377475411f91cf03763e549098f36837747548e7823f1412186c17b81bb242642641bb8f2f0b4e3caa0ddd1d5047e0bdc8e78f351d8242648cc8f870e3e169c3aa90031efa1f0c78841a3820631920c7d1d51bc2169c6ec82f7018f031c51d4017802e37746e081c11bbe07840d1818f05ea37520c7c0171bba37040e084ff23aa10ac0c78721201214ea0d1c5150a32369c0f7912a802f370400b81a3009e21420d1cc351b4d005e00b80ff01f208fc56f855b0a9d005e17b8ddb239e375420d916080131cec80182430376068c00480168b9f192c8e7810a8b732ec47d083f10b9e16e4010854f1f1a070430b45b9830a0fc42dc45cf830a0c34352883307e23e843058c21146a008400685cf037306e446245cf801a184c2e783d71132231c4438275057a22ac4a388ae8b9f2b3c4d4893d057a09d42e74613934e24ec5658275057a28b44a38a528c173e842db45b9906628d22d5c1ab04060a4a2c6c6370c4a1a5c55b869d0a9d0d1e291843313960d1c00d90b309ca16e48fe8a790aed14f631b86250a4614848b844fb8a462ff21ecc5ab18b90a860df8ca704de32841508d571a920e3c65642a1a3ea0a84292826f0c4a042a150cd5919ce14946ab837d222e1c8c82282a11aa60e8413c8d4c8543143c80b845484cf03a45f641b9a3222b320cfc565116a24b20c4c783033e182a014c037000500860068c970b1a13ec2c983d91eca14146e58033054213ec10085930a7a3d940c48dcb006600a469f8021009e44ac8e284eb1846099c2c481b91ea10a867b18eb324f20a8434f458d805234fc01e8f3089f725dc1ec853d005234fc2c6927903de082c27d91c48b1b0df4010858d200e3eaa2c6c37d005234fc01e8faa8a7b0f647b184ff1dda372c01980291a7e3d942cb8559072e1c143ec92790b623cfa1ecc0291a7e0f648e78f3e87b30c7c7b28f3f071e3cc2014c3d91ec6017401443d99eca0f646e5438b99c642c43ef40298052372c7b28d3f0042001c22c8c808053372c7b2853d1ea20e2c69f80290b2602cc28286128a7b082469f8021016622643c18c81040216742cd90e50a4a42ac3138b888773289c43583b889af143c87244d38a960fbe84686b68707227485c42b58aee12a2068c6cd0d8e2c52043c031056a03440438bea856b1c3c39291bc8567096439a424189960a9436541259ade0ec46b5407386161b82000d1f5024a01cc8b688b71c0a3f546ba8b7703861c9c37e80b30001049621982b280e7137c1968695116e20648fa916d1fda138427b801117fa0d34219807307de09042cb82b507b2049215ace0109a60e4c547424187de0904675819183224662120c5970482381c5bb87230e424114804853d09ae2f5415a92bf070619bc6ec83b50ed10fbe70180071ae501ce03981c30b2e06dc6758d19072e1dd44518d2a80e70fbc7018d73016606d43fd8ed100e61dd477e41259ae235dc1cb81248a83148435942d794f20eea0f5c1d7041506f622d90b280c7163482640039b16018c72a800319f6395c3788e49007a12e472583dd0a82387a031c00319f61bc48e78e488007395c1cb80b30006077c0f58e2e8007395c0de8e4d072e1bc472480631caa02cc88b87270e12000c2818138837b395c1cb80631caa02cc01486f11c92141430982d70b260ec41798e4a80c7211c05980290386018c0de8e4b1c3e307c7da81ff1141211e2cb8e568de3093c72b4487890e12ea313c6270e321e12003c0b30a0a2ebc3788727000e48aa342c67f0d0a132a422c72b0791)) (q (ReplayFast.packedGroup 6 0x30c10b454d8a1e15322a4c00d0dfd0aae12b830906160aaa1cac6db0de240721c9c393072e0e547b543939ba20e4c6e6453d8d7e3d62277c0b70d7a40c409444c78dd20a4c20f44a985860652235c6e5015d0f6e38c83a6869f032c174850d069e148c2a6810b0a460d5c2a543b9966e0f021a7c00d01960ba4286834f239e26e48188b3707820ee42a6854f0a421acc235839e877300341ab91be869f032c174810a80cb00b43758064866f00dc45140cb8c72153c0658783069d032e06586d707720a0c103800d0f0618e413782e90a1a170429992b10a9a12a4291869d0cc20f6c51a87ef0b1a131c2778c6911620cdc46043b98c721434550850d040e18e414980e90cd10d3e31c850d18ba49341a7854886e70ee4001417382ee05cc44742e98a7a0dcc31b869705d20eb22c6cac914e6295c87f893e89df18844f287f514da29bc49387bd0ed5131e26386210fee1d8427789e50bca221a277c92b14dd0dce312863718ba0e7c31284ef09da18dc958897d0a1a153c526869d06e503d628280f4811b163428686830c6e137c04646838b1a00843eb868315321a3c2298a948d1f16343eb8a8e8d0716343eb855b1a72149c547458d8d06042c29ed13d0a7a00542c6468386fa138e5e78d3885bb066c80341ff89c61a0c0ff83cb183e0b74287800d04160f243598755073d07fe34781ff040207dc34184e304be1a2428783ad12ed1a3e27182e10d060b7414985450b6d1a0e27182e10a4a1a0c2b58fb50b361da2341c7850a1e1a0c4de8b57075a2a3a341c4e305c2153c34786d50d061f0c0ff878a8f873fec0d687f88f17138c170854f12ba1a3a3c2c4e305ba0b8454e86d50a8a1a3c006884d0e562572271c4e3047e1e12271c78509c628f411e4785906e0254292856b183e1da61e0879689c71494169866109c6256c5e5854e8d1f139436a912721562d1c00d822d0cc20b4c34747638bfe42aa3aad1270e0a0064235473590520a4a268c777080e2a3a06dc78301b61342214c429194610c2394cfef01a90b3e1678cb085d31a2c17446ff84160c1c0f04651851223e42394631967a011460d45fd917a28b21f3c3e71d910d3e2ce834e853b02d414e87830bfa12c432845fd8f0619441cf8583016a1e0c257833d10761c4c37f884323ea17e42fe8b288787165433887c881071e14318909e80f701ec04183c281cb416c61740cf81ca033a0c7c1a900a6063a2dec4670d650fae2de83ea854f0a9c37c417fa18e05fa387c20122550fae21983eb13950a9e11382a70f111c1660f83c889e313c411281dc8de31e0c317888a8ddb04848e241c58222194c0e246d98db2043c7df8e1b13a21dbc3948c6e8db31b6401e91cf00de3fa4027894e8db31b6401e86dd801a26ec5b9891c8db33efc3778c8e8da314148e546cd8b3a18f486d46bf838206fc67746b789fe474a34fcc5b19d119ee329896489431b542ee884c88a3252425084508cdf471412081208ccb2d6c63e911e8cbb1fac22e4651816a1b9c06d87d48c67368c0db8dbc8c4f15bc3d3461ba562439448d420fa49a08f206fc20f01be236a305c6bf0f110b6e16d86130c1608e416d800d02fa184c361860b061a1a940fe861b101e465c05b90cf1c9e078230dd12b03c213ac0a146138516182e10385b68c0f003410389768c03461c40745af95962b142408ab4839b1b540e642af855e251a108c39d042109760ae825c8907057c24142ad8e320ab2068c6d101a10a9e10482a686db1e0c1b642c98db20b2224dc79f1039081636a8204824303a4090448382a61e2a132c21904c9098e1b8831d084a1002120c9eb04c609021e8c36707a90dc641e81c116190c7600181c1036638a20d7c1af2165007600683d1073e11fc3c189770b06120c32f86d722f60dc437385af063a007434e883a8907120c1e98a9b092e2a3a241c4830936231a241c8cd092e23221e8c3d11526120454743d187a60f4424188bf04122b020aac15502ca1cd22fdc4110c650abe30382ae8b5b45b408545858b0a45b41048b110b4f218c81545858ab601241048fb5168a347c4ce44d589aa2e1a2add1f50ab6137c196869509ca00544fd8a8f152a112c11f82b70b0a1b5436e8a9b221a29922c2cad70ade1fe4659455ba3ea137c32543998d5a0e6416041ed8a2207b2293c0210836000a285c81f074d128658384a10b5913a636d873e839b176c0e6441f988a00821ddcb2f13ce39cc20e8fbe86af0d5c316800d2062473c35984e90db6003405b835708b615144dc87390f0610dc2a18bd70c8618dc8e783c90efa1bb411d896b130627fa1abc00d206202dc8e7854506ae18bc4dc86b30776107c274c46b1621107e31785450a861b6c20f84e907461bdc43d43bb8a861514006878306ae18bc359828f0dfe31ac4dc80f7052240c48e786db05ce0eec3008b1109d30cec3c843bb875a11ac19d814086af0d5c006883f016e15142a18783137208040ef912d0efa0eec4458665059621ba1ddc00d040244b43be854513722cdc05b91cf0a861b6c3c186ed077613a411d43bb8a8a26e400686db166e473c2a18783077613a6313867a8777151459b8783098217e45778d2f0f2d0d5e41f8b370a8a150c36d81e113720804293850b23f208fc3968796869f166c3c2431789c213b42fd840e807f009c7f68dfb06ae) (ReplayFast.packedGroup 6 0x31642a86a0817312e4239919300bd008e0d780c501de008c0088015007a041444e80b92206042c43190c301ce116c006805f07821cac31540e788b603bc00686a70d5e15bc191922308f246fc2b78783232611dc35d887501cd02e6011803d0216031400682e90476227a011d115018a440c0119007227a1384325845b0ade03bc00691bf0172039e0d289ba8047031407790070d2a44f427084e5040a15bc325845b0046017c948836707ea15cc43a402388b6401c2708695001a46fc3c185c500462d342f680e717ae42e443a40c581de03b40dd80c5051e0a2432181030c8203ec0ce8125031221d4331860a83131a346628692824b03bc00691bf1376347423981ef0ca103160dd80ed08b60034062803d066213845eb86bd239e15bc006815f078246fa069c00d0d79031607790c3028a03bc076845b07f2218c861929503ee03140dd800d045204940c4850f0c7a134c3f9824b01a627aa125c50f0c7a1fcc15a412590c603140dd80ef024908a606281bb01de049443a41f788f246c42dd85d2837703b422d83f901de003417481ed227a16cc8ea8105252a005444e8267045e17748d88875031328044dd40ed801a2d040dd85110b6603b414785a1166a478c479801f031239bc31a40ed81da06ee2e78b4101de0a3c1489027015e06ec0068449251d06ee077800d155e2ac4367902710f606743c182290f1213b4272843f151a159443a890f11120f5c46b88df116622b446a867d03762d6c17585f70ec20f0a092c693254a159c94a910481df03bc09287a703ed07fe28486d083ef06bc040418fa326063a092c081024a06be14785b6824b02042c1828f0f2d03be28789b901021e0c07787130f060204283850f01de150c27a8643239e44bc84e8125096e06b60be87030e3904960408643239e44bc147876881df020432191cf0a1e44bc00687830e7e0bcc69791be81db1444198810a81030204076862d01de1abc359926881df116c07691cf10c6445400891f50742255400a850f001a46fc2bb90c30c7a0ba43c188430a8613d425b817d16464a54205879681db116c09280ed10c606b407783c1074200020d6c56f09be44f41d087b281db47542b780ec824b00343c191bf0db619343d389ef0c4e14542bf8461227a144461180110d762baa077c8630e5903b68b6833107424a4a040c10b239e209203ac443124d01c651a845d0041019e30c82f680b71a240a084b6805f011c017911100e2070c033805b00ea42ac84581f70036020431782010a9d0206292880d0b9a02042a390b280eb01d420a825f16060a142fa86b30a9d01d6292856b101a10540778075024a097c581808103ee09fc076801b08ca0ef42ef412581de01d440690ab211607dc00d80810e7218bc27e84c681df14942ce859b0102097c31785aa80b73ed403881c300ce016c03ac63f21b607fc039405b835a016c5768ffb00e2070c033880d082a132c3cd846706c60a2425b81ff21b501c631b8d6919fe10746b04047805e040c0238067222201c42978ffb00ea0a2450485371f6a281a038c02f02064444023880d082a01c410480fd01ee32441a3816f09da15aa040c80d082a16d4265846701dd01c60818067077620340278597001a02dc5038f77035d019e7058419136d011e406841500e20202017c197036a0494131802f082a203417c8047248a019c040c31b001a02dc39f850a80cf20340388414808f065c0da802f05f2203420a810f036e011c738806700e3166c2ce85b5001a02dc1a387390de610f42de4067821e37ec1dd831b001a203420a85910e4a1f840338e6908ca20e41258e3f0b4a01c451286770b9618342a74071860e03f407b820b0102157c1bd406786360d441d340478776203420a841d006e382c03383f907463c541878f9b017a169402383110e3e1cec371831317ca01c42a985590aae0a5477b8f9f23f211948dd4067801a0eec406841500ce3e6c5f9843d016e37a41d7833f05de3e7a033c00d101a105419a80670b3616742da8347816e207c1d382f480cf0cd4033854e862344641dd42f99ac2480447e402f821e06dc0da81970206191c3bf82c31aca23f42118d6318da06d40db8d65068e356c28e83111ace166c2ce85b505f20fe41fa92171a66117c6ae802f0b4a155c1d8835c85f306d40db8d65068e356c2138f4b100a1dea131c125032e1e3c20f8b5704c618840068c870b36167405b862485df0ecc40f86f709d247f2092c419036e06d40cb85630736049463682ee824b166c2ce812505df093c1dd412580760be40da819702061dfc2da8347024a10946868d091a020e3c841851d008e0f943b283b10ee20bbc6814125807635ac6c28d7f0a3a011c1c7908307ca1d94092877105dd158e0cb80030f1e107c1318621001a10941a3800f0b36167436c8f4d016e0e3c2b183e507623d5a1cdce0b02060e6c556463788322252312c7390de610d42de462184c6260c3128621037e18dc33481b31a2e109467a46378e7e003405b831b0c6e2cdc41f90b307f6105438184ab16d119a60df86398366348a310c2631306189439f8003083e00343108637816e06f2312c54f04c5188664384251c49179600e90c68b1b13b42928df2842f12ec10b44d38a1e153c31e84d2891b070c70b4451891a3a5a10bc4511a3901ae03583fa8187)))) (q (q (q (ReplayFast.packedGroup 6 0x5d40c0817912810606256831882f32b445658821156905d60bb82fb00ea0c143af87bd15a22b2c2d7880b156905be1048113918e2a6c1e98aca81c7061c55f8aaf09162b2a053cac7014e08a4558800d01c610fc14e8a55159e125c0898a710576431c225844d0f5a20fc3818ab88227029c0c08a0681c72b1c00688c302f2029c1148ab1127a044c0b78ab9140e0b641638acf01c629520b7c18508b620ca089cac7156224f424c800d118605e453886d312ee46fc0b790c70606112c226875f15721d5c50387830452029c43d8b3707be128440b8acf0bda044c560416f94e224f405382b915b605bc50340a795622b34053893d02ea29c456384531d5243ec87f923915b629541578a0682eb2ac456680a7127a2b1c2298175140e0b6456785c710922954134822c82eb05d456782d9140d05d65668ab10b8e029c49e8ac708a605d43808849180617bc5038a55128e28ba053cacd156200344618ac708a60f3455280a705b62b1c5588199092e120400e8acf226e2b02116ca2f04ea26a2053c2db014e29c2114ca0704de2ac4006828b051e230c5388acd02ee493c3af87bd045224f44108ac6845300344618177249e1d7c3de8ab1158e0f4c4348a97058a2b3a113cddf09f2078454f836f1b4e1dd46eb421b99ca36946d58dd08423123467841bb90ea12dc68e41a7a3aa0e9a0c3cd1b0909050e006855080c30e7402b8491073a0c7c656405780ae00247bc824f1f29015e7ca8057233a050a02bcd5500ae001c6ee405780c2015c6aa802d001a328417b8ddd0166061c7c881a71dea12fc37f41a7801a07bc10582ab0ba221fa0c3c50510062022030c50500c2355202bcd551f2a141402b80619ef20e3c3f180610edd015e7ca8505250e3554016805703c208047ca8593001a377405981871f0216242e885d917c23e44665838080af37741008f950a0a4a1c2c98d55005a003405981e1030e3e042c489fd034e3cd40a1919d183e1fc412b8b9b0db607e40d5805708624acc46e8f8c834f0a840a1418ba4960bda0a1cf951bba050c00480071aa9050e6ee87c71ef101860308ddc824320ec1a78bca81030484040837d04120e7c2c1928d007a49ca090c08106fa06e421f821b0412048410086ed225613b405b822c8243086c104812101d202dc3004121840e1ba2040c17d0436082405b81211636089c07485bf041202dc090818b0102050c10d86010d9623b436f83ad170d062e0be821b0db610fc15386cb01d216fa090c0810242082414e81b90db605f410d814506320d5c80e862723aa1d1457983aa8243050c10d82070dd208040904081828605f410d80810316081c37480e9206e0efa0c5c17d1636082405b821b044e08b4074860109da1c3a040c1b90db608241ab9031010212b45c041438376086c0a182090f2e0eb42c1803d2519050e108821b0316082405b84ad13fe1e5c2c1928d007a1e3c1d381a707ee207c0a1845b23f9084610d818b058a0ba42f386db203a1e5a0c5c209016e40c4001817d02561e0c41f810900422a0402685c3113a00f451a89c9095a1b6c1ab864b03162adc8ec840104a612f20ddc17d0372084441f8b3703750846114844b02fa081c108814508fe291a108c2e50b0a04ac08e813f104e164c7a08dcd1ed6077c1088eee8453112c103821b1286051a10ec781089d086e10d817d05be08048cb912b03c22c8c2758cd684370b7c5d8817d232e492411c89cf04121a1a109c791073d081636b87e883ef40ac1cf41bb885a1ae4548802083730d5c36d81afa03a0e7a0a1c23b0f2e081c31389ef08c608ec3748583075a11fc0a183b9140a2d2c4f941438b060e9c1b48367075a407436b820113de0ed40d780eb00b6415c0f0817d028506be313823b040e27bc23186e900e1069e1d68839074d0676288856c82df0f1452a407f84ba01fc0b740e387e2194c15e84a50d8a113426783f30f761edc3dc879d0e961c545b18bbb041a104488180e305aa27a20c4c47f11221ea473e414d8bca2a520a5c6530991029e03a8acd04ee26a2045c14b001a01d404580a71161052e7d789a6820b06ec4c44075953a164c3c18209247209bc045885d14e622c4082861b0a1a0804537889103721c1464c880f14d61ab4676924900ea29d2082c08b14e648e454e820113de251c5228209116203a413789d701c2026453a86530d82052c85c8375124e041408887cb0f6e1ff40ce8a6e8297038453a89ef101e307c4a38209116221740748593206216fc89584eb03ba29bc44881e107720b7c2258074822b218c1e0408ba47209bc0068783153a06240d7814b1592462c1e985831532022c008801b068602a45a68abb22260cd4561814d1565022e006918b0b06045400a801f016e022c10d81a710c640dc26e4115801a462c2c18ac9022a07dc1e0845d166d07de395834d0a56203a08ac1b914ae08740748c990c120f441ea8ac306a22acc1fd8481088a045422587ab0f6e44020a5c00d035e48e454e826f04ee269c48e83e7029632641e88fb50f0d052e4d1814b17a61cac007880f009227ba0a5c1b913122d441b389a5029626820ddc9ad02ce23da0dcc0e9128e32e4132884513dd06be0dc82771375067624f84f319c1062644c8277118904964158a34820b05c40bb892681db084c0c68731006637b2073c23b12d5) (ReplayFast.packedGroup 6 0x28c02685b6818b013430b40a3809a028c1be828b051e0a0c953817d02561f0494b82df058a12b48af8ed303ce1b842b881eb001a129c0f9870b0e6a19b42f184cb09ee144406291930bd2185c06489190452187a064cdfb16b2490c40a8fa681470c6c026c06705be02b402680a3028a019c10380c906be12bc168844b08fe09bc9568179022619ec6f540c980ce0514056839f0b0612cc344804d0146081c0158c7706bd02b605680a3028a12c403384ad009a0adc23f820704de4ab41af844b076e0b4410e89f2815b0b7c033404d82fa0514033813f009a14fc34d810301460b4416f802b015a02ac61980c9095a28d414c89fa8193040c051806705be00ac1688145027e1a6c05680ab18660b940be804d0a7e1224103826f0bce28d41fb880d05f502b6033817d028a04fc02682750d36080405640a3828a019c09f817d01461a6c06982010676094a033c14500ce03bc36d80c906ae09d459181af023a2e02064c06701470a3c3cb86db0676160c80e83c10c8642740d640679646019c0be8ed301920e7c0f38201014503260a284b100ce0a0c59181e7040203241078df880cf019c4a9806da0561e5a033c95302fa3b4c01580e9040e019c08180511616069c0f087750e51019e591811912a605f401580e9028a067c103909d08ba18242198067074207842d4820101aa13c4036406796464274225817d1da605140cf84b10bce11fc103826f1b5e019c59042658efe0b1a0d3c17d09462ee41a684ed00d9067e4a98b23073e05143c68b23073e160c0a292b11076183a0a2c147040e0514225831905ca0b7c15b80e4828b05f40a28119063209940cf8a1f0db606bc80e87a708f620040d3419f85be081c14983190cc60b940cf817d040230cc2f3846b13fd09962ce819f02fa0b940a28663063204641f78265256215341d6839f06f21e42132c3570c8642720cfc17d023605120bbc2650aca05dc0cf4189831236d21a0c8f900bd08261a08208831f3fec0c7416f850605ba19fc0b31b990cf66cb8e8f1cee3a341ee8e26866f383c7e086d91db20f747f1429d921a27e414e42ff85fe1a7c1cb8d66866b08043aa42ff87221a7a0c8c6d722520dda0bbc1770321047e08f82fe80ff00dc1c5400d801a01fa0bcc00d02f1023e006808e822700340894329801a0ca2197c00d12890c8e0068aa8824b1e0c0924173801a05ca190c00d09dd0c460068958861f00342fe430b8f0618c2041c78301050bd600682f4861300348c5419f801a067a183c783065d07ae00681ea860b1e0c42143038f061aa217fc7830a610bee00685f085f3003444842f38f0610da177c00d1d710bae3c186c8858f003419e409f801a027a15dc00d102507363c181cc804b1e0c01242b9801a0f1a15ac78316990abe3c185c48557003445242a7801a285a150c783131d0a760068882852b1e0c5264285801a234a140c7831a5d09fe3c1871284eb003481842718f0631e2134c78318d5099e3c1888a84cb003445a42638f0613d212ec78308ed09563c183e284a7003482a424f8f060952125c00d119d05263c18148813b1e0c04e40898f060222056c00d015908b600688a68417003444b4209801a22c20f6c00d118d07a60068898833300344654191801a22320c5c0610386015a0c4cbff1b8d05fe0df8bb482eb3d4c2cb8f54822f319c47a817e81b3347c1a791eb0c72351a063c0b3064102de1cb88e880d30d3c063854f0402112c06c80b7018e148c024823f0b7201a464184c713fd031e22580d9016e0e8c21e84c1001a031a05bc3a3087a2fcc00691cf016e045c31f835706360e9c1d986f6822f0e8c21e81750a9e081c7da854f00561acc21781170e5105d600680b7051e08f414192a723fa08bc35981178552078206cc3a317e6112c006902901b22df40ba80fd10f642842a791fd058200ac08b9057067905d65be823f13fd03661d1852310f61532061c7630cb1018603080c31a92355c1c780d91a6e032c0c58d5881b30a840618c8f1a91030e6ab8061069e356417b836501b21c9a030c061045a092a030c24b04de082402b81ed00c2355c2cb81c9250e081c1008ce7072e0644105919d036e06643ba8d4b06a635348fc83a1052a05d46a980c31aa213340c489df1596230404c86c705fe07a2061c4ff222e1c7c39187210e76411480484550a72356430680c28323015c6ab824f233a0642127cd570eea21dc6a5825706a635e46a6424b9942082e02b8d570322339a104c0571aae165c104820b041208b602b8d570453165c114420b994226a2030cd571a92018467341ed9aae349c02b859703da0cdc17b41ed872e339a0ccc533233a145c7da8d4a80ff07bc1e5820b05020c2418581f90a5201fa061c0090a2207b48ff8d310186353a06cc2f719ce0e5c13c8d4d01b2140c6a940d999ce04d406c8423069e35620c3c6db07da428c100882c82f3299453783d3116105d61698661199505be07480812171023e04788c680ef0ffc03b40e380920452047c20902de1b6c0898aa9203a0d3c047911306ce0cec4268054811f05bc0718ab5011e080410486db1552407456589ad05f61c143be8a3306ae09c41db844b089a0d8c55e408f82de038c10486db155240744d684b704021c143be8a33011e09c475a828f141505be0bb82fb00ea0c143af87bd02de)) (q (ReplayFast.packedGroup 6 0xadc5e383a481b7009c040893300de06e400180db040e299206dca91152a0d842f24027804e01bc1cf8583077201bc06d800300ba008c2258a8f0842081c52340db804e0204499806f03720dfc3038b03206e29945c3844b04322a3c1d290fb006b2b9413b89b0804f01bc1cf85830372020401c803d0912009c07c80350c9e2a3c22e843901b60dcc1bf8fb51631036e34284ba806b009c547839f0b0606e40408039007a117421c8433080e12d425d86d70d1215ea013c06f00ba009c0418a8e804f009c0dc8081007200f45478415096a12ec36b82070af60b845c34027873e160c0dc85c1006a009a041c527004500d629192b10105009e037820714ca02040bb83e7126606e401c803d004e164c8ec89ef1f6a135418e849b08021e9460c8133006a106c3da87ed15321554180406f873e160c03783570f4d01be03780db01e22a64103806f14ca09bc3c08453151d03c60378a9481b701bc00e8a9480df00e401e8de5020600e401e827500de0d5c95880cb06f21ddc37782c708ca3e8a037c39f0b06020401c803d0eee20ec25d403980de012c01c81f68103013404040cf857e0ca205bc17705f20c24844830e811f0d140478a74816b0dd40c54085810a2a12055c9ab01aa114c86340a585ee018402b8f930aba0d52048c6db0402061c85585ff069e1922044c04d070501ae02690b880d30e5c10a4043875212dc249845c805b179460e8ae4801704cc048800b0f9900a6034802105d2374c046802d1ba21414014850f008601ac0c9871f0e46405482280891b6a3eb42ba85930cea11646e6821b07420f3c0c4408980420ba4492896a80d7143c046802d00521ffc14689b90a4a135c366859305e60c1431685771146098c6da8fa503de011407890aa80d30d3c6e98dc324ce000a021cdd10a1e473c014855b0b0a436c3ff80130ab601242c2850f21b6010c07a4029a4e60e4c62783330006372484c834f1ba5008e0468013004600a42c98dc31e8a0d3c7a392730066445c45187231dd241140ef904b1e5100a61a78f47005212242a7873f000606f484c8f3c80530d3c18d83ad074e008401484a705b64a144af9057141a4622014c02100be122439f91930156163c40f8069177205a2011c08d0026008c7a18f450b2e029a011c081004610041f3815b203a1b5c82b40238d56370c3d38023074e0eb41008fb5238a390403840238d56167c36f800324e602041cf89331f6a0ee409a844b148d004e04680b500d6004c30680230972473c4f7918300e1008e25c8021007a008c07584470d6a14ea011c60d1469004e05a808d239e033c25c801302ea3d4c7a48dc70a0a145c29c88d90fa5004e01e801302b2473c4f783ed0611004e8e7808900260e8407782b90149004e010834b154e172432580132312008c2e08285000600a464a8139082e06142cb82b71b9a298c05b85550ccd022625c9193007a129c0c2802302860dac0448108819f00848e784b904f2373c19c8dc4814b16145748ad3033101ae03580cf007a473c06d869506fa0e846e78f69000619d405240db807a473c2cb85b10006029c8b6808102b21b741d083290f4a04d40d240cfa3aa00f48e785b106e21b72035d1d500d63d5c6e991cf1ee20d4c25c8f4c80d7033c8b683a906621394244853f01fe012c03540cf800642647a782791b9102d604691cf007a16c424d86dc811b02340ef80b4814b108c089408d99ca35142828d25014a35043eb8033000604d40b08063161e165c6a3808d1a8502d600180b51a8602340308d471a8a140405286931a8204dc33c87d719ca051c0188a510362249469240b580c202946a08d450fae165c6728b9f129902960528d39016a033c69d83a109bd033e67282791a8902d667280031a8e1f5c0528d391a8a09e469d83a1066634f42088a8e814b351418f8d39071e138a04ec1c31d95021610081a880fb1614007407b84de00ba009c34f00260a4403e810b002601ec3b383f080f71abc00980db1151004e009820b00bd004e105807d01b6176c36a825d002618ec3b386fb0cc2021404e811f00f607bc8a1409d8ef20292042c01304ba1bec10585d50bb6129c0558eaf0ef20a02009c25d00fa004c31a810a80271a04330865f010a004c2c5820b00fa036c0d685dd016a20dc30b8d1d233a0c4439e4013802644f2042d0a30512063c12e86d50cc2177485182890df201f484e85db013a1a043028957019e0212052cd1f0c2d021606d81ad016a1b54348865b0f8a312c04283ad126501f609182e9029e20ec8ea80db02da048c0a786fb0cbe176c314814923aa036c36a80a500fa0eb42b0414f8bb61754127814f00bd048e09181d7024617542ed814f03c9048e2ed8331069e048c31a86610d0202d406d81ad09120a4432d89af0f8a312c1d683a48247176c19880db0bb617542ee840f199e0c5c0e681ad0bfe42fc091896b034a10042099274839b122491140db8baa176c06d81cc83af0d3c55141cd8cfe1a2c1f884a7060607340eb8340841717542ed80db829e036c41d41ad8bba27fa0bec17d2215051635a81448347068c8ce414b857a052a0d3c58307290236065808c833f1b646c241458d4a0e6201ac421006904fe131836c825708c4159411d8bf247f208cc1bf0e19044e282911709b6446a06ac9ab12f6082c7f0899a8193) (ReplayFast.packedGroup 6 0xdf42c980230076013614d8c508033081c00c802723fa00ac00b8001009a0b4c02d881b002a166c34491150759016e36b8019019600043f48027005603241378017056e01da026c027005603241378017056e00040268797074e0d9c02d80778c1201da02dc02700560064064801701d20b9c5d986b2809b009c015801701d2006406482e7176601162a0854c8033013400c80270056005c00080e9040e27bc94381df04da024404480a90752016c3ea8ae305ce1e5c11182250b060da402282b4815300041d080430f2d022600b81df040e00641378001075a11fc0444091804e00ac07489ef04da005c0ce80270002005c67c83ac8113009c00b82b70112458c0354089858600041be8593150a228c629406b934e024c4c84043a50e009c00085830f2220ec021912e80b7009c00b802b01d227bc136819d250e081c100801904de00041d486e705ce0a8c3cb8367076a10c468a8875037628d442040458656337200cc00104ea080400b80270056020424480f713de09b400c809f0b0620ec054853f20ad006610380fd000204ac12c869b0b660b9c1028128802f000402287970b06407441d86df0032334400b800920ad005e02287970b0620ec80e86df002e00646688057233a018401fc2ef044d0066040805a802f011400080170032191401f83ad075201f480e86df00d6051c668406b80d625aa01fc019002e000401f83a107aa1e5a01fc001074e00fc03ec20116f6078201fc045000219144f7803f08c6019c82b4019808a009c00c85e680d716c40c54019a50e000436b81911996004400c84ab227a2e0200bc045002e1e5c01385831076179a00bcfb5008a00043cb901d0dbe0f441ea83690b06191401f826104ae464c1e0815703c214b47698cd1002e112c072404580d63ed4000802700d601241d3859d0b3600fc0f08207040247e4090807d001e09bc12d80c9008a334403b40458c120114217407d8002009c03585230b3601241d3820103c247e409087b1075a02042438be880d7009c035854d0a42160428784d723fa00fc03e81a108fa401a03ec59d004e01ac2a685810a1e135c8fe92b1007e1e5c000829507820d9c0b2830b03c101ae035859b00020e9c0a281a115f101ae00083a703c208048fc806b02362c8a035c027007e166c103807500020e9c10081e123f216741a783ad19a24ab425b825b1e71016e589806a807f00fc013802b0f2e063c2478027005600fc000901d0dbe1ba42c1883b031e0df4040851919a200f46328e9e807f009c01592b1069e1e5c2c1818f040e078437482010b3a00fc02e82750102122401181dd13d604840018cd11e6e370479c84571e1100fe2c1802701c6003a013c207004e00fc3d340598102022202ac0810d8500fe01f8027051e09c201cc677005b29fc55640278b3600b401382f900720a3c01fc02d0f2d00e63cb815b06ae024491980d90db60d3c324811d0a8a150c000835b064619dc1f481df05be341c09f8351049619941944027805a0c14316857704ce00e4321835702b615142a1826305d200fc02a8aff0aa6009a02ac23b0f2d00e62a286db0072080491383768073150c2a2857704c618b41338643060a00e457f8201018500e631686db07b60002016c6db0b0640742a185450072141c1318055005a016401c80550db640742a185450b06141c131827f04d21b6c88a801110f61d1a02cc0390b06016202ac5830072015402cc33b078101562c186db000240741d3836904aa16d401c82690a86151428382630b120eb431787b110f6242402c805b03c100e636d8001203a0d5c2a285430b060154182857705e6098c01c83a7001e0da41e4818f15fe13ec06040398072015636d8001203a0d3c2a287db060e0da402a40398db640742a185450b0615dc13182f3060a0d3c1ab9115002221344318747078100be000804907422d42016c2432229009e000837d0b2623a4919401d8b262d9c5428c530a0a01a452c40018002112c013912f005a084a000c02d003a37940178001005a0bd2017c02d049a0076017820714ca09bc54a801d0f0100be016802f07aa0e7a017c02d004e01f4627800f09be47d4103862700e900b6013802d005e00e47da802f07920e7a017c02d004e00bc68f83e6805f0804016802f0896061c0798a34805f00b401780db004e1b0a06dc0db142206ba06dc02d01b61614017802709be08fc349849d14020f9a06dc39f203a00b41cf8027001e3ed401785830db61b7c36b83c102be01d49398b2309cd00be06d8607056e009c1f38179005e053206dc02d0b5a00b41cf80270b06000408a406f81de1172016c39f0b0600b43d3839f005a009c2c1820707ce4a1c41d806f0056013414e818b042e160c7da82570782057c358406f805a0e7c2c1883b07ce009c0268283031e085a017c69903860bfa016c39f0b06081c026802d034e09fc1478fc6805b47d42ce83e7005a032c137802f058d00b61cf82010e0a0134103817702f20f9c8fe92b1019614cc1378583089601bc3bb80f10bde434c06d802d05060a72078c4cb055a10c41da8ca308de45c206dcc2d086a1342037d2b10196009c214846504c900e68fa800e806b164c6e282871b9d009e01c803d00de009c9398207037201d2013c06f037202040138a9101b60dfc3038a65170e03c42f2803481e3))) (q (q (ReplayFast.packedGroup 6 0x441a7802723fa005c100801b003b1224659401b803200441a78533002e009c855800f124a01242d38c8d016d006600c805d0022081c03b8023063e08040088019010209d400e8017004e000403889ef01c20e9c82b8b69096e11b404f842d21410066100801d0032004400b8027003e347c0d581a909da0f6400d8cb2803f006400e847f003e07240139163002e00441038091132e26cc0bb89a7004e26ac00c880b0f021edc4b180d50e6615f436b901d1329007e01391631356005c008820703c2079c15b82cb05c2007c0b188ff120625e44c286530b8e0fca00fd163011a219c15d80ab0166266200ec091002201340468017040e009c02c928701c200748b1805a803b023440885128033004400b80910032273c0b7801d1f6a01342d380e102b62044500401d8022009c0488071206e083400b801902de182465c89cf0002081c7da915d0f0e12ac233849306460be41948167065d00660488011004e00040389037193218241a490a107a242a2008c0170022000405680290596077c00c80fd007a0c8400e801f000200a429f804b222600f407e80d30206005c11b83a908e202bc153401f88be00a401e802701fa034c29f8051239e040c2d88017046e00041d08469004a28d4215833d1f8a17ec19b401d804e081c00c80fd000202b40088017059600a401e83210a7e012c8898051239e040c2d882e1046e0adc137835105f20c2419189ef07522b8c3d7847f146a0cdc04987d0803300440ef801705c20b2c15b8001004e006410380ad0052007429992b10a9a143c024859d0b360fbc00f80b706ce0b5a00fc0270896049200ec0171fda08dc15b82070002009c00c80ad02ee09bc00f801d05f20c24191924f0eba1d7c3ac875b0e861c5c3a587e706520c3c1978653029644fc06f802b04222974228402b80020df42c98505209a1f7438880d7013619d45dd401d802e3fb411b8001003202b4014837d0b26063c0218b67150a314c00e802d0742140403181351a39007e00080ad02b6010c1a883670002009c10380ad132223dc0478665134900460008207015a00a400b820103c2004400f80e106ea00240308057005600fa00fc0270032081c95880cb0b3a166c0ee801f0e6900ae0008207015a005c07080b48023005c0f08001015a0044065823301c24a1c23a82b102a605740af8623019600040138019040e02b40148583031e0f0425c8107089606ec4b64011840200a40158583002200f428c4011802200c400b823d000243c400c818f0b06005c1678027040e02b4014912f078201248548875037602bc47d80a48057000410080110752005c16781e103b2081c01380ad00520be40ad83230ad2049c335802b008a033c0c54011802e0b3c00080ad096e000401483a10062005c16781e103b6009c056843b0442004401783430a7e010a008c01901d600a4000815b064600e4008803d065606a466e8c07006a021201cc0190052401c88a84e113de06ac3d78a85006b00b433b818a8063005c16781e103b6000400c80ad0052040c07d8101047a1dcc154821f03f200c403784b70926056c1918253222a068c01c8a84806300640f0802701f604043b981f9020600a400083a900620d9c0ad832304a644545af40318ad20ed4157832b08ba42a417540298002081c05680288057027c34d40298052006400b802700020eb41d3802b00620d9c232832306120be4194830f054e2df42f04031802e00a400083a71cf200ae170809502422be2014c017046e019c11980cb002e00041d380e120ae01f200cc283002f00640138001005200ac12f801709ae0cd43594017840200a41038001015a0064013802b04ae005c60f928700621b5c358815f00d900c600c8c1f06ee014c0364029840e009c01485e7002e00c4034802905ce080400c81df009e009c000803509ae166c03587552186060a01ac2010032307c01a406b84820a941118c748053080400c8029198e42ac41d40298052080400b82d30032307c013865c809f08040274069804e05f2027c019183e167401ac031004e2a740468035016608b2018c0290896006400b82b7000212242d88031075a11fc617403195ba1b7c101866e8053006400b80270216122402785b115ba08048308c1f01e61bb427084ed0ada39ac1dc82a6804301d40104019803200c408580190062003c18f8029040e009c4f7880f0dd2008c68f815b0b0620ec9438017056e112c02d847f00d5016e0ad80010f5201641558495067d00a600b80190062003c01480270a1e081c4ea86e88053003c014800f063e008c2c992330ffe077c2828069126100a618f8023004e1534290804903d2016c059802880b7112c8c190e88063006401384890062016c8fe809101120d3c8748c990456039a048c20700ef009c03a405b804e081c00c898100620064013805b22c6008202dc019009a11fc1038031002e0adc225806a809b0174011831f075a0002018c05d0032005c000837d0b26016c3d2849b03be0c740188077009a008a02dc05b040e009c65a8089a39e009c8fe84890032000401082e9074e0eb440f8eba80b7081c02e8019002e112c03b8023063e016c29982010112160c1dc8b8501060432044c001075a0e9c01391fd089612245f98a35103e1c6a02dc1df00b501de10380271969016e24d805d0002) (ReplayFast.packedGroup 6 0xfac482401f9bde131477d4011821e064c39287490e4e1c2438f9013000202345988ce91ace35a469485990b2a0e2c61f91dd23c20044338817116c6059c02a874d04f618442eb40038006002664791610a36379441c80528007000407687270dfa0e240018fbd1aca3d0c738921103a2010484c8f9d1d9630247d34003809200042cb8f451ce637bc0638d6680030064000801f000600a41a7805b0056009416f82e120ad000e00f803300060174011803b0002072c393876d01060ff41939090800700ac02e801f0066008c244827500120074000800303ea20dc037842d059604a45e7838708da0e32001c05d003e00cc011800903961c9c001803b003a078c3d287a109362f6c83f8c6503be009a019c001003e002400e81c100661a645e7403383c600dc200401f84de0024026800100ba00ac147801f03c2079c15b8237008a011c3ae872f0066065c01681c680670024015826f0002007c0f08237008e007475782a6803f00ac004801d000237ec08181ef03be007c11e834f23b201e4637924300ee36a402c8727072e2f6a00fc009003a07540f881ef00560a3c14180011bf603f4081826f046647b42e9810f008e47f46379161005a1c9c921899f11723e9a004c02b05aa0024015828b0002017401980230382007c8e2805f03c600de0f78fbb00da37b200fc1fd0516061418686a50d464084074801e80672f3c1be8606801300ac145800100e2017c2008795179d00060048071001212e400b831f00ba16c400e81df03c600f40118103000201340ef803d056e00ac16f82e1046e08c402280390eb21d2c01b819f009e01f476f8e171d2e3f0c7918033245101f60db8e2b1d563b5c05e841d0d6d013e78181b71d4900de0ff804f006e01fc48a8397006601f419e8e1d0c2a38e203fce9d036e3b9203ed1170e4e1c4438f873b00662f9413e8111053e44fc2aa911a806f1e4c86c8db71b4236e401b8614809f01342ac907f0f2643643198365017a169438f87250f9a404c3f081cf100e04f201ec26f0f321e7c83f8026801316c401e807d030a034c2448275002e002418f805d05b601fc02786130046126c0e081b3227a19dc770407fa3aa0b2203ec4b9003a01ee8c9802480f32f3c8b08079036e30f420d813080f32f3c8b08c55083631fa03bc0091d79016667b8fba808b0bf45fd8044809705ec2f9827324a201643c0402f9c5206d4685402798a207040d98ea2803f44ac27588228037012c00e40178042005c8e782970055005e01382e9003e2494031802f239e016c7f682cb0e82005c06c809b003601dc6dd8dd31b6633cc70385050232010418a80bf1c2a2fac8fa83a100f237fa03bc02f05d2007c013892500b6018c1658741002e026c00d91cf01b23fb4287818d0e4e1c2403b8d7721023c0203bc18d0e4e1c2437e871f05ba01dc8408ea680ef02fc18a804109863bcc0438bd08037067c70d8f071fb2259c7714017803e473c7f6802f004e0ba4031805b05961d0428481950e4e1bf438882d5124a0834287900723ea0df403b8017003632a403d8eeb1d420d64695407b8a12065439387090e3e404c03f88a320fe47748f083e10ce219cc178857902ce2d8c096812f01321d443a7874d02a21cdc2eb80dd0dea17bc13582511439006e1be8fed000605fc03d8d05003638d203dc37d0a12065439387090336006c03d8e370cea1024089407b8742477c719401b8a12065439190450e4e1c2438f9013071630fc8ee91e1246a006a00bc07723ea0df400f91cf1fda00bc01382e900c6016c16587410a12065438f9015124a01ec6c38d891b2a0e2c2ac85a30cea0c4c6cc8d910742161c00b8d9280f714240ca87270e2232a46d68dc919d6010482e4077803e473c7f6802f004e0ba4031805b05961d0428481950e4e1c4403b8d9d1952381203bc027239e0ba4017923323ea0df400f8509124a01dc68684c51c7501de01391cf05d2016c017923323ea0df400f8fed00c60b2c3a08509032a1c9c3888925195235d42628efe803f143c00f802705d2016c03184ed0a3e01dc1528577004101de29081550b1901d606c801880e707bc68f407185aa00aa037c2df00d101b683f8ef880d701ec02d4069906e0072033c2390055018e11d802a80bf0fc4010405b847e00aa02cc47f0bd50156329811105da0154124824702a23a1a02ac65305da1f2402a8753048a2d8a02ac1710389014e49a8391072e1032028cb2705aa0142027c04f159501460f1801c809f07b41eb80488003000405c404d80020822025c00106810036000800c809300040534045800205ca021c001156100fe0008548807300040684035800201ca018c00103d500be000828c805b000448c402b800216da014c0010635009e0008c6c804b000402f40218002153a00fc0010a95007600084a6803702c409d400f805a003c5c540198002185a00bc3af1979004604c80972021003e47781b7080500060008017002200641a7801b010200741d6800f0a4a15ac4388141047d0076000801700320d3c00d82e300221674013854d003a0fbc1668054803b006c0c080008037081c100801d003600640088027000211744e7860909ae1d54359401d803600740088027004100760088027089608040e9401b8036112c00c834f004e47f40088017003a0044085401b8032)) (q (ReplayFast.packedGroup 5 0xac00681e0801f032c11e400b8056000c11e400180022a145b387e5003d00260ef800a800f001c0158009000608e2004c02b000e077c16a8019001e000c004400b800214f4009800a801f00740f180010042022c005c02d01190026881801a800f0df400281e1005600241478bcf001a0724010801f051600740ea8006801300ac1478017000a0784015800d03920df4000800903fa0754003802916ce2a1428291170e4e1c2400b837d00160042003c04d0092000441a89ab018a49f44c488f700c2015c3d186570caa019427f85350ca61f3c761400583be00ac01f8025050623e2001c02b000a0a2c003800500060fc416c84d900b5001600e8007002a07840ea828323da000411980a3051e3fb4001801703fe0654393871103e601a4137802f00460b0434990a108fe009c014801116ce003c0024027935643a40138405132d008e8f68233000e000c00b820d000200d439a80bb006247cc00784051242008a018c2f7002223d2017c28f0466028c141801d03e607c400380030862040492e84830ba600d4272869309560cb200ac003000e08fc28885b3003a078441b803103aa0a8411780152279004e00081c1037e34b483f8d80800f000c00b823103be0b5400e81e3000e004c016804d05be0b84165820d020900b6000853d03863dbc83f8ef0800f08c4000810b05aa0074118823503be0b2c17082df000e022c22d872b00f5001e0268003002e08340008d1f03f61ad42b78cd9120625e40b38984800700ac0038021051e000c003834f047d001e003802a805300040c5401180020042003c0010052476425487250fc208cc0038003041a00dc01c806b005e0a3c8b080330086007c2208aab156628ac016861d00ae3e9c8208fba807300dc00380290466000c141803314ed00de00381fd009a000401482330006112c00c802f051e00cc3018ab3145605ac0168384806703342b887bf23d900be000802923b212a4393876d0586095c5429083003d00a60038001003201cc00181e0804f013491d88f5009645a2011c1170099007e00f81b50139007e0008970800f001c0154011805e070c4f84007800e0026145801c800f000c003800100b600742e090c3030a1c1c03a4007800220c400e4003800608d40154003800608c401540038002042c001802b00020b0c0878c6f0e3e1c9c809876d000e00240df927306490026087800105fe00041618324800f001c0df8dc31e8a077c0288ee8800f00046748d6700a2077c6944003801200040018cff1b1e001c73940038052000c024837d00020b0c08781930e4e1bf401582b7041a2494008801f000e37c40e88de30142) (ReplayFast.packedGroup 1 0x1000600141a78062800b00040018067005600140f180090031001616a801c8003001400c800d0056000c00780070002137c005400d800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28365 : (runProg 6 (evenMask 217) (s28365,get4 s28365 0) p28365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h40 h70 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5545 u26 26) u36 36) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2138,Z6291,Z2138,Z2138⟩,⟨(R u127 Z3056 127),(R Z7023 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4751 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1421,(R Z5739 u112 112),Z1421,Z1421⟩,⟨Z2349,Z6588,Z2349,Z2349⟩,⟨Z3210,(R Z7158 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z5069 u84 84) u112 112),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1629,(R Z5846 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R Z6739 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,Z7478,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5240 u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1926 40),(R Z6084 u70 70),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2837 127),(R Z6881 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,Z7709,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1268,(R Z5601 u106 106),Z1268,Z1268⟩,⟨Z2154,Z6436,Z2154,Z2154⟩,⟨Z3095,(R Z7057 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z331 79),(R Z4781 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1478,(R (R Z5763 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2365,Z6627,Z2365,Z2365⟩,⟨(R u63 Z3247 63),Z7301,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5134 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1733 u36 36),(R Z5956 u70 70),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6777 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,Z7629,Z3489,Z3489⟩⟩,⟨⟨Z936,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z936,Z936⟩,⟨Z1955,(R Z6120 u74 74),Z1955,Z1955⟩,⟨Z2912,(R Z6917 u70 70),Z2912,Z2912⟩,⟨Z3725,(R Z7746 u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4382 u26 26) u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R Z5649 u112 112),Z1341,Z1341⟩,⟨Z2236,Z6495,Z2236,Z2236⟩,⟨Z3116,(R Z7101 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5780 u36 36) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6687,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7350,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z713,(R (R Z5156 u36 36) u100 100),Z713,Z713⟩,⟨Z1808,Z6011,Z1808,Z1808⟩,⟨(R Z2673 u36 36),Z6825,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3572,Z7648,Z3572,Z3572⟩⟩,⟨⟨(R u18 Z985 18),(R (R Z5299 u84 84) u112 112),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2028 u104 104),(R (R Z6161 u74 74) u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,(R Z6971 u70 70),Z2965,Z2965⟩,⟨Z3765,Z7790,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4546,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1381,Z5706,Z1381,Z1381⟩,⟨Z2318,Z6552,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z7123 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4890 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u86 Z1544 86),(R Z5807 u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2525 113),(R (R Z6713 u70 70) u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u112 112),Z7396,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z749 79),Z5192,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,(R Z6054 u70 70),Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6843,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7678,Z3619,Z3619⟩⟩,⟨⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118),(R (R Z5471 u36 36) u100 100),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118)⟩,⟨Z2084,Z6256,Z2084,Z2084⟩,⟨Z3009,(R Z6991 u70 70),Z3009,Z3009⟩,⟨Z3823,(R Z7846 u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5549 u26 26) u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2142,Z6311,Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z7027 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z262,(R Z4761 u106 106),Z262,Z262⟩,⟨(R u76 Z1430 76),Z5751,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2353,(R Z6596 u118 118),Z2353,Z2353⟩,⟨Z3219,(R Z7162 u74 74),Z3219,Z3219⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z5102 u26 26),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u88 Z1649 88),(R Z5857 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6744 u74 74),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,(R Z6091 u70 70),Z1931,Z1931⟩,⟨(R u127 Z2847 127),(R (R Z6886 u70 70) u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3690,Z7722,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1283,(R (R Z5609 u36 36) u100 100),Z1283,Z1283⟩,⟨Z2191,Z6454,Z2191,Z2191⟩,⟨Z3100,(R Z7065 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z344 79),(R Z4825 u26 26),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,(R (R Z5767 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2372,Z6664,Z2372,Z2372⟩,⟨(R u127 Z3251 127),Z7320,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,(R Z5141 u106 106),Z669,Z669⟩,⟨Z1737,Z5970,Z1737,Z1737⟩,⟨(R u113 Z2633 113),Z6783,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z7633,Z3496,Z3496⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6131 u74 74),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R Z6922 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3732,(R Z7757 u118 118),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z113,(R Z4410 u26 26),Z113,Z113⟩,⟨Z1351,(R Z5659 u112 112),Z1351,Z1351⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,⟨Z3120,(R Z7108 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z449 65),(R Z4869 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1530,(R (R (R Z5784 u36 36) u100 100) u112 112),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6694 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7357,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5164,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R Z1813 u100 100),(R Z6022 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2695 u84 84),Z6829,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3585,Z7652,Z3585,Z3585⟩⟩,⟨⟨Z1023,(R Z5312 u84 84),Z1023,Z1023⟩,⟨(R u40 Z2034 40),(R Z6166 u74 74),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2986,(R Z6976 u70 70),Z2986,Z2986⟩,⟨Z3773,(R Z7815 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4558 u36 36) u100 100),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1390,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1390,Z1390⟩,⟨Z2328,Z6558,Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R Z7129 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4899 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1553,Z5814,Z1553,Z1553⟩,⟨(R u113 Z2529 113),(R Z6721 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,Z7424,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5224 u26 26) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1900,(R Z6064 u70 70),Z1900,Z1900⟩,⟨(R u113 Z2745 113),Z6847,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,Z7682,Z3635,Z3635⟩⟩,⟨⟨(R Z1150 u24 24),(R (R (R Z5511 u26 26) u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2104,Z6264,Z2104,Z2104⟩,⟨(R Z3015 u106 106),(R Z6996 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3848,(R Z7852 u118 118),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1248,(R (R Z5555 u26 26) u112 112),Z1248,Z1248⟩,⟨Z2146,Z6334,Z2146,Z2146⟩,⟨Z3075,(R Z7031 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R Z272 u22 22),Z4767,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u76 Z1439 76),(R (R Z5755 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2357,Z6610,Z2357,Z2357⟩,⟨(R Z3227 u118 118),(R Z7166 u74 74),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5111 u26 26) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5869 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6764,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z7585,Z3418,Z3418⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R (R Z5258 u36 36) u84 84) u100 100),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u40 Z1937 40),(R (R Z6096 u70 70) u118 118),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2855,(R (R Z6892 u70 70) u74 74),Z2855,Z2855⟩,⟨Z3696,Z7727,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4211 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1315,(R (R Z5615 u36 36) u100 100),Z1315,Z1315⟩,⟨Z2214,Z6470,Z2214,Z2214⟩,⟨Z3108,(R Z7071 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z364,(R (R Z4849 u36 36) u100 100),Z364,Z364⟩,⟨Z1496,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1496,Z1496⟩,⟨Z2394,Z6671,Z2394,Z2394⟩,⟨(R u127 Z3255 127),Z7333,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z683,Z5146,Z683,Z683⟩,⟨(R (R Z1762 u100 100) u106 106),Z5989,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2645,Z6807,Z2645,Z2645⟩,⟨Z3517,Z7638,Z3517,Z3517⟩⟩,⟨⟨Z969,(R (R Z5281 u84 84) u112 112),Z969,Z969⟩,⟨(R u40 Z1978 40),(R Z6147 u74 74),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),(R Z6929 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3742,(R Z7761 u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4430 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,(R (R Z5664 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2248,Z6538,Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R Z7113 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4881,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u86 Z1534 86),(R (R Z5788 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2509 49),Z6700,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7385,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5175 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z6027,Z1871,Z1871⟩,⟨(R (R Z2699 u84 84) u100 100),Z6834,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3595,Z7662,Z3595,Z3595⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5424 u26 26) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u40 Z2044 40),Z6236,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2990 u26 26),(R (R Z6980 u70 70) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3799,Z7836,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z194,(R Z4606 u112 112),Z194,Z194⟩,⟨Z1399,(R (R Z5714 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2339,(R Z6563 u118 118),Z2339,Z2339⟩,⟨Z3182,(R Z7134 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),(R Z5060 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7431,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5229 u26 26) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z6070 u70 70),Z1911,Z1911⟩,⟨(R Z2776 u22 22),Z6870,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3642,Z7686,Z3642,Z3642⟩⟩,⟨⟨(R u88 Z1158 88),(R (R Z5528 u26 26) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2109,Z6276,Z2109,Z2109⟩,⟨(R u63 Z3024 63),(R Z7000 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1262,(R (R Z5583 u26 26) u112 112),Z1262,Z1262⟩,⟨Z2150,Z6411,Z2150,Z2150⟩,⟨Z3087,(R Z7035 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1464,(R (R Z5759 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2361,Z6620,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R Z7171 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5123 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5915,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6773,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7604,Z3460,Z3460⟩⟩,⟨⟨Z922,(R (R Z5264 u84 84) u112 112),Z922,Z922⟩,⟨Z1941,(R Z6106 u74 74),Z1941,Z1941⟩,⟨(R u40 Z2873 40),(R (R Z6897 u70 70) u74 74),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3706,(R Z7732 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4251 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z5634 u106 106) u112 112),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2223,Z6482,Z2223,Z2223⟩,⟨Z3112,(R Z7079 u74 74),Z3112,Z3112⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4860 u36 36) u100 100),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1503,(R (R Z5776 u36 36) u100 100),Z1503,Z1503⟩,⟨(R Z2399 u106 106),Z6680,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3259 127),(R Z7341 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,(R (R Z5152 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1786 u36 36),Z5998,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6819,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3542,Z7642,Z3542,Z3542⟩⟩,⟨⟨Z978,(R (R Z5293 u84 84) u106 106),Z978,Z978⟩,⟨Z2022,(R Z6155 u74 74),Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R Z6943 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3759,Z7765,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4486 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1370,(R (R Z5671 u36 36) u100 100),Z1370,Z1370⟩,⟨(R (R Z2267 u12 12) u36 36),Z6547,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),(R Z7117 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4885 u106 106) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1539,(R (R Z5798 u106 106) u112 112),Z1539,Z1539⟩,⟨(R u49 Z2515 49),Z6708,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z7391,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5184,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1887,(R Z6038 u70 70),Z1887,Z1887⟩,⟨(R u49 Z2707 49),Z6838,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,Z7673,Z3614,Z3614⟩⟩,⟨⟨(R u86 Z1057 86),Z5455,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6248,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2998,(R Z6986 u70 70),Z2998,Z2998⟩,⟨Z3813,(R Z7842 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4714 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5722,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2344,Z6568,Z2344,Z2344⟩,⟨Z3197,(R (R Z7143 u74 74) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z600 76),(R Z5064 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5836,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6735 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3345,Z7450,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z767 15),(R Z5235 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1922,(R Z6079 u70 70),Z1922,Z1922⟩,⟨(R u63 Z2815 63),Z6875,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,Z7694,Z3649,Z3649⟩⟩,⟨⟨Z1167,(R (R Z5538 u26 26) u112 112),Z1167,Z1167⟩,⟨(R Z2133 u106 106),Z6284,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z7011 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1217 88),(R (R (R Z5546 u26 26) u36 36) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2139,Z6292,Z2139,Z2139⟩,⟨(R u127 Z3057 127),(R Z7024 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4754 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1423 76),(R Z5747 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2350,Z6591,Z2350,Z2350⟩,⟨Z3213,(R Z7159 u74 74),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z611 76),(R Z5071 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1630 u24 24),(R (R Z5847 u106 106) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6740 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,(R Z7486 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5243 u84 84) u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1927 40),(R Z6086 u70 70),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2840 127),Z6882,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3668,Z7718,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1273,(R Z5604 u112 112),Z1273,Z1273⟩,⟨Z2155,Z6440,Z2155,Z2155⟩,⟨Z3096,(R Z7058 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z334 79),(R Z4783 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1479,(R (R (R Z5764 u36 36) u100 100) u112 112),Z1479,Z1479⟩,⟨Z2366,Z6628,Z2366,Z2366⟩,⟨(R u127 Z3248 127),Z7304,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5135,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1734 u36 36),(R Z5960 u74 74),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2623 113),Z6778,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7630 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R Z939 u17 17),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6122 u74 74),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R Z6919 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3726,Z7754,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4390 u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,Z5651,Z1343,Z1343⟩,⟨Z2237,Z6496,Z2237,Z2237⟩,⟨Z3117,(R (R Z7105 u74 74) u118 118),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4865 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5781 u36 36) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6690,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7351 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z5158 u106 106),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1809,Z6016,Z1809,Z1809⟩,⟨Z2678,Z6826,Z2678,Z2678⟩,⟨Z3575,Z7649,Z3575,Z3575⟩⟩,⟨⟨(R u18 Z986 18),(R (R Z5303 u84 84) u112 112),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2029,(R (R Z6162 u74 74) u118 118),Z2029,Z2029⟩,⟨Z2966,(R Z6972 u70 70),Z2966,Z2966⟩,⟨Z3767,(R Z7794 u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4550,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1382,Z5707,Z1382,Z1382⟩,⟨Z2319,Z6554,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z7125 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4892,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1545,Z5810,Z1545,Z1545⟩,⟨(R u113 Z2526 113),(R Z6715 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7397 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R Z5211 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,(R Z6058 u70 70),Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z6844,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z7679,Z3620,Z3620⟩⟩,⟨⟨Z1129,(R (R Z5472 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2095,Z6258,Z2095,Z2095⟩,⟨(R Z3012 u106 106),(R Z6992 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3830,Z7847,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5550 u26 26) u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2143,Z6312,Z2143,Z2143⟩,⟨Z3068,(R Z7028 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R Z268 u22 22),Z4763,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u76 Z1432 76),Z5752,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2354,Z6599,Z2354,Z2354⟩,⟨Z3222,(R Z7163 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (R (R Z5105 u26 26) u36 36) u100 100),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u88 Z1650 88),(R Z5858 u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6745 u74 74),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3380,Z7573,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5254 u84 84) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,(R Z6092 u70 70),Z1934,Z1934⟩,⟨(R u127 Z2849 127),(R (R Z6889 u70 70) u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3691,Z7723,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4182,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1285,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1285,Z1285⟩,⟨Z2210,Z6455,Z2210,Z2210⟩,⟨Z3101,(R (R Z7066 u74 74) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4828 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1492,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1492,Z1492⟩,⟨Z2382,(R Z6666 u118 118),Z2382,Z2382⟩,⟨(R u127 Z3252 127),(R Z7330 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨Z1757,Z5982,Z1757,Z1757⟩,⟨(R u113 Z2634 113),Z6787,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z7634,Z3498,Z3498⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6132 u74 74),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u49 Z2932 49),(R Z6923 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,Z7758,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4418 u26 26),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,Z5660,Z1355,Z1355⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨Z3121,(R Z7109 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z450 65),Z4874,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1531 86),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6695 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7359,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5165 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R Z6023 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6830,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3589,Z7655,Z3589,Z3589⟩⟩,⟨⟨Z1037,(R Z5418 u26 26),Z1037,Z1037⟩,⟨(R u40 Z2038 40),(R Z6167 u74 74),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2987 u26 26),(R Z6977 u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3774,Z7833,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1392,(R (R Z5711 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2329,Z6559,Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R Z7131 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4900 u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6725 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,Z7428,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1901,(R Z6066 u70 70),Z1901,Z1901⟩,⟨(R Z2750 u118 118),Z6855,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3637,(R Z7683 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5514 u26 26) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2105,Z6270,Z2105,Z2105⟩,⟨(R Z3016 u106 106),(R Z6997 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3947 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5558 u26 26),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2147,Z6336,Z2147,Z2147⟩,⟨Z3082,(R (R Z7032 u70 70) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4770 u26 26) u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1442 u84 84),(R (R Z5756 u36 36) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2358,Z6612,Z2358,Z2358⟩,⟨(R Z3228 u118 118),(R Z7167 u74 74),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5114 u26 26),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5870 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6767,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3420,Z7587,Z3420,Z3420⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R Z5259 u84 84),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨(R u40 Z1938 40),(R Z6098 u70 70),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2859,(R (R Z6893 u70 70) u74 74),Z2859,Z2859⟩,⟨Z3697,Z7729,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1318,(R (R Z5616 u36 36) u100 100),Z1318,Z1318⟩,⟨Z2217,Z6472,Z2217,Z2217⟩,⟨Z3109,(R Z7074 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u40 Z366 40),(R Z4852 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1497,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1497,Z1497⟩,⟨(R (R Z2395 u106 106) u112 112),Z6672,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3256 127),Z7338,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,(R (R Z5148 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1763 u106 106),Z5991,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,Z6808,Z2647,Z2647⟩,⟨Z3536,Z7639,Z3536,Z3536⟩⟩,⟨⟨(R u18 Z972 18),(R Z5283 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2015,(R Z6148 u74 74),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z6931 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3749,Z7762,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4458,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1364,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1364,Z1364⟩,⟨Z2254,Z6539,Z2254,Z2254⟩,⟨(R u63 Z3128 63),(R Z7114 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4882,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u86 Z1535 86),Z5794,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2510 49),(R Z6703 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),Z7387,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5177 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,Z6028,Z1874,Z1874⟩,⟨Z2700,Z6835,Z2700,Z2700⟩,⟨Z3596,Z7664,Z3596,Z3596⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z5433 u36 36) u100 100),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u40 Z2045 40),Z6242,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2991 u26 26),(R Z6981 u70 70),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3800,Z7839,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4666 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1401,(R (R Z5715 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2341,(R Z6564 u118 118),Z2341,Z2341⟩,⟨Z3188,(R (R Z7135 u74 74) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),(R Z5061 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5824 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6730 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z7433,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5230 u26 26) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R Z6071 u70 70),Z1918,Z1918⟩,⟨(R Z2777 u22 22),Z6871,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3644,(R Z7687 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u88 Z1159 88),(R (R (R Z5532 u26 26) u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,Z6278,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z7006 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1264,(R Z5591 u106 106),Z1264,Z1264⟩,⟨Z2151,Z6412,Z2151,Z2151⟩,⟨Z3091,(R (R Z7036 u70 70) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z317 15),(R Z4775 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1465,(R (R Z5760 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2362,(R Z6622 u118 118),Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R (R Z7172 u74 74) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5125,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5947 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),Z6774,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3464,Z7611,Z3464,Z3464⟩⟩,⟨⟨Z924,(R Z5267 u84 84),Z924,Z924⟩,⟨Z1942,(R Z6108 u74 74),Z1942,Z1942⟩,⟨(R u88 Z2892 88),(R (R Z6898 u70 70) u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3718,Z7736,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4330 u36 36) u100 100),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5636 u106 106),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2224,Z6490,Z2224,Z2224⟩,⟨Z3113,(R (R Z7080 u74 74) u118 118),Z3113,Z3113⟩⟩,⟨⟨Z406,(R (R (R Z4861 u36 36) u100 100) u106 106),Z406,Z406⟩,⟨Z1504,(R (R Z5777 u36 36) u100 100),Z1504,Z1504⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6682 u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z7342,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,(R (R (R Z5153 u36 36) u100 100) u112 112),Z694,Z694⟩,⟨(R Z1787 u36 36),Z6000,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2669,Z6821,Z2669,Z2669⟩,⟨Z3553,Z7644,Z3553,Z3553⟩⟩,⟨⟨Z979,(R (R (R Z5294 u84 84) u106 106) u112 112),Z979,Z979⟩,⟨(R Z2024 u104 104),(R Z6156 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6945 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3760,(R Z7766 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4514 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1371,(R Z5692 u106 106),Z1371,Z1371⟩,⟨(R u76 Z2278 76),Z6548,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3151 127),(R Z7118 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4886 u106 106),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u86 Z1540 86),(R Z5800 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2518 49),(R Z6710 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z7392,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5186,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1891,(R Z6040 u70 70),Z1891,Z1891⟩,⟨(R u49 Z2712 49),Z6839,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3615,Z7674,Z3615,Z3615⟩⟩,⟨⟨(R u86 Z1058 86),(R (R Z5464 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6250,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z3002,(R Z6987 u70 70),Z3002,Z3002⟩,⟨Z3814,Z7843,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4718 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1416 u26 26),Z5723,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2345,Z6572,Z2345,Z2345⟩,⟨Z3200,(R Z7144 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z5066 u84 84) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1606,(R (R Z5839 u106 106) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R Z6736 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z7451 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z768 15),(R Z5236 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R Z6080 u70 70),Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6877,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3651,Z7696,Z3651,Z3651⟩⟩,⟨⟨Z1181,(R (R (R Z5542 u26 26) u36 36) u100 100),Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R Z6286 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),(R Z7013 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R (R Z5547 u26 26) u36 36) u100 100) u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2140,Z6302,Z2140,Z2140⟩,⟨(R u127 Z3061 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4757,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1424,(R Z5748 u112 112),Z1424,Z1424⟩,⟨Z2351,Z6592,Z2351,Z2351⟩,⟨Z3215,(R Z7160 u74 74),Z3215,Z3215⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z5072 u84 84),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R Z1631 u24 24),(R (R Z5848 u106 106) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6742 u74 74),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3375,Z7487,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5246 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z1928 40),(R Z6087 u70 70),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2841 127),(R Z6883 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3670,Z7719,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4134 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1274,Z5607,Z1274,Z1274⟩,⟨Z2156,Z6446,Z2156,Z2156⟩,⟨Z3097,(R Z7062 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z335 79),(R Z4815 u26 26),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1480,(R (R Z5765 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2367,Z6656,Z2367,Z2367⟩,⟨(R u127 Z3249 127),(R Z7305 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5136,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1735 u36 36),Z5966,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2624 113),Z6781,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z7631,Z3493,Z3493⟩⟩,⟨⟨(R Z941 u17 17),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6124 u74 74),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2921 49),(R Z6920 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3727,Z7755,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4394 u26 26) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1344,(R (R Z5653 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,⟨Z3118,(R Z7106 u74 74),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4866 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5782 u36 36) u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6691,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z7352,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5160,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1810,Z6019,Z1810,Z1810⟩,⟨Z2684,(R Z6827 u118 118),Z2684,Z2684⟩,⟨Z3578,(R Z7650 u118 118),Z3578,Z3578⟩⟩,⟨⟨Z990,(R (R Z5308 u84 84) u112 112),Z990,Z990⟩,⟨(R u40 Z2032 40),(R (R Z6163 u74 74) u118 118),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2976,(R Z6973 u70 70),Z2976,Z2976⟩,⟨Z3769,Z7803,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4554 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1388,(R (R Z5708 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2326,Z6555,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R (R Z7126 u74 74) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4894 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u86 Z1546 86),(R Z5812 u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2527 113),(R Z6719 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7420,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5222 u26 26) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z6062 u70 70),Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6845,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R Z7680 u118 118),Z3632,Z3632⟩⟩,⟨⟨Z1141,(R Z5509 u26 26),Z1141,Z1141⟩,⟨Z2096,Z6260,Z2096,Z2096⟩,⟨Z3013,(R Z6993 u70 70),Z3013,Z3013⟩,⟨Z3843,(R Z7848 u118 118),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,(R (R Z5552 u26 26) u106 106),Z1235,Z1235⟩,⟨Z2144,Z6316,Z2144,Z2144⟩,⟨Z3071,(R (R Z7029 u70 70) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z270 u22 22),(R Z4764 u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1433,(R (R Z5753 u36 36) u100 100),Z1433,Z1433⟩,⟨Z2355,Z6600,Z2355,Z2355⟩,⟨(R Z3224 u118 118),(R Z7164 u74 74),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z616 76),(R Z5106 u26 26),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1655,(R Z5859 u112 112),Z1655,Z1655⟩,⟨(R u113 Z2569 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,Z7577,Z3412,Z3412⟩⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R Z5256 u84 84),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨(R u40 Z1935 40),(R (R Z6094 u70 70) u118 118),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2850 127),(R (R Z6890 u70 70) u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3692,Z7724,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4198 u26 26) u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1286,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1286,Z1286⟩,⟨Z2211,Z6456,Z2211,Z2211⟩,⟨Z3105,(R Z7067 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z349,(R Z4831 u106 106),Z349,Z349⟩,⟨Z1493,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1493,Z1493⟩,⟨Z2383,(R Z6667 u118 118),Z2383,Z2383⟩,⟨(R u127 Z3253 127),Z7331,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,(R Z5144 u112 112),Z676,Z676⟩,⟨(R (R Z1759 u100 100) u106 106),Z5984,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2635 113),Z6790,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,Z7635,Z3506,Z3506⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5276 u36 36) u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6136 u74 74),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6926 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,Z7759,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4422,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,Z5661,Z1356,Z1356⟩,⟨Z2243,Z6535,Z2243,Z2243⟩,⟨Z3122,(R Z7110 u74 74),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z452 65),Z4875,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1532,(R (R Z5786 u36 36) u100 100),Z1532,Z1532⟩,⟨(R u40 Z2465 40),(R Z6696 u118 118),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3271 63),(R Z7360 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5173 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),(R Z6024 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6831,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3591,Z7659,Z3591,Z3591⟩⟩,⟨⟨Z1038,(R Z5419 u26 26),Z1038,Z1038⟩,⟨(R u40 Z2039 40),(R Z6168 u74 74),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2988 u26 26),(R Z6978 u70 70),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3793,Z7834,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4578 u36 36) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1393,(R (R Z5712 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2330,Z6560,Z2330,Z2330⟩,⟨Z3175,(R Z7132 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4901,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6727 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7429,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5226 u26 26) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1905,(R Z6067 u70 70),Z1905,Z1905⟩,⟨Z2767,(R Z6861 u118 118),Z2767,Z2767⟩,⟨Z3639,Z7684,Z3639,Z3639⟩⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z5522 u26 26) u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2107,Z6272,Z2107,Z2107⟩,⟨(R Z3017 u106 106),(R Z6998 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5571 u26 26) u106 106),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2148,Z6347,Z2148,Z2148⟩,⟨Z3085,(R Z7033 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z300,(R Z4772 u84 84),Z300,Z300⟩,⟨Z1447,(R (R (R Z5757 u36 36) u100 100) u112 112),Z1447,Z1447⟩,⟨Z2359,Z6616,Z2359,Z2359⟩,⟨(R Z3229 u118 118),(R Z7169 u74 74),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z5116,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5872,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6768,Z2594,Z2594⟩,⟨Z3452,Z7592,Z3452,Z3452⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z5260 u84 84),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R u40 Z1939 40),(R Z6099 u70 70),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u40 Z2862 40),(R (R Z6895 u70 70) u74 74),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3703,(R Z7730 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1321,Z5623,Z1321,Z1321⟩,⟨Z2218,Z6474,Z2218,Z2218⟩,⟨Z3110,(R Z7076 u74 74),Z3110,Z3110⟩⟩,⟨⟨(R u40 Z368 40),(R Z4855 u112 112),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1499,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1499,Z1499⟩,⟨(R (R Z2396 u106 106) u112 112),Z6676,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),Z7339,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,(R (R Z5149 u36 36) u100 100),Z689,Z689⟩,⟨Z1765,Z5992,Z1765,Z1765⟩,⟨Z2652,Z6817,Z2652,Z2652⟩,⟨Z3538,Z7640,Z3538,Z3538⟩⟩,⟨⟨(R u18 Z973 18),(R Z5284 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2016,(R Z6150 u74 74),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6934 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3756,Z7763,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1366,(R (R Z5669 u36 36) u100 100),Z1366,Z1366⟩,⟨(R Z2263 u36 36),Z6540,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3137 63),(R Z7115 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4883 u106 106),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u86 Z1537 86),(R Z5796 u106 106),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u49 Z2511 49),(R Z6704 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z7389,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5179 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1880,(R (R Z6030 u70 70) u74 74),Z1880,Z1880⟩,⟨(R u49 Z2705 49),Z6836,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3602,(R Z7665 u118 118),Z3602,Z3602⟩⟩,⟨⟨(R u86 Z1051 86),(R Z5436 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z2046 40),Z6244,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2992,(R Z6982 u70 70),Z2992,Z2992⟩,⟨Z3810,(R Z7840 u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4670 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1403,(R (R Z5716 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2342,Z6566,Z2342,Z2342⟩,⟨Z3194,(R Z7136 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),(R Z5062 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5834 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6732 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z7441,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5231 u26 26) u84 84) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R Z6072 u70 70),Z1919,Z1919⟩,⟨(R Z2778 u22 22),(R Z6872 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3645,Z7691,Z3645,Z3645⟩⟩,⟨⟨(R u88 Z1161 88),(R Z5533 u26 26),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),Z6280,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3036 63),(R Z7008 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4010 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1265,(R (R Z5598 u36 36) u100 100),Z1265,Z1265⟩,⟨Z2152,Z6416,Z2152,Z2152⟩,⟨Z3093,(R Z7053 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4777 u84 84) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1470,Z1470⟩,⟨Z2363,(R Z6623 u118 118),Z2363,Z2363⟩,⟨(R u63 Z3241 63),Z7294,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5128 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5954 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6775,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7622,Z3465,Z3465⟩⟩,⟨⟨Z934,(R (R (R Z5268 u36 36) u84 84) u100 100),Z934,Z934⟩,⟨Z1943,(R Z6110 u74 74),Z1943,Z1943⟩,⟨(R u88 Z2903 88),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3719,Z7738,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4370 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5637 u106 106),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2229,Z6491,Z2229,Z2229⟩,⟨Z3114,(R Z7081 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4862 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,(R (R Z5778 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2401,(R Z6683 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z7343,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R (R Z5154 u36 36) u100 100),Z695,Z695⟩,⟨(R Z1788 u36 36),Z6008,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),Z6823,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3559,Z7646,Z3559,Z3559⟩⟩,⟨⟨Z980,(R (R Z5296 u84 84) u106 106),Z980,Z980⟩,⟨(R Z2025 u104 104),(R Z6159 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6968 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3762,Z7767,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4515 u36 36) u100 100),Z141,Z141⟩,⟨Z1375,(R Z5698 u112 112),Z1375,Z1375⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6550,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3152 127),(R Z7119 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4887 u106 106),Z512,Z512⟩,⟨(R u86 Z1541 86),(R Z5801 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2521 49),(R Z6711 u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3297 127),Z7394,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5189 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,(R Z6042 u70 70),Z1892,Z1892⟩,⟨(R u49 Z2717 49),Z6840,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3616,Z7675,Z3616,Z3616⟩⟩,⟨⟨Z1075,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1075,Z1075⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6254,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3004,(R Z6989 u70 70),Z3004,Z3004⟩,⟨Z3816,(R Z7844 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5736 u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,⟨Z3201,(R (R Z7150 u74 74) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z608 76),(R Z5067 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1627 u24 24),(R (R Z5843 u106 106) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6737 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z7476,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1924,(R Z6082 u70 70),Z1924,Z1924⟩,⟨(R u63 Z2826 63),Z6878,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,Z7702,Z3661,Z3661⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5543 u26 26) u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2135,(R Z6288 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5548 u26 26) u36 36) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2141,Z6310,Z2141,Z2141⟩,⟨(R u127 Z3062 127),(R Z7026 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z249,(R (R Z4758 u36 36) u100 100),Z249,Z249⟩,⟨(R u76 Z1426 76),(R Z5749 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2352,(R Z6595 u118 118),Z2352,Z2352⟩,⟨Z3216,(R (R Z7161 u74 74) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z5095 u106 106),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u88 Z1643 88),(R (R Z5849 u106 106) u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2549 49),(R Z6743 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R Z7488 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5247 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,(R Z6088 u70 70),Z1930,Z1930⟩,⟨(R u127 Z2846 127),(R (R Z6885 u70 70) u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3689,Z7720,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z1282,(R (R Z5608 u36 36) u100 100),Z1282,Z1282⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,⟨Z3099,(R Z7063 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4816 u26 26) u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1490,(R (R Z5766 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2368,Z6660,Z2368,Z2368⟩,⟨(R u127 Z3250 127),Z7306,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5138 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u36 36),Z5968,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2632 113),Z6782,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z7632 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z963,(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),Z963,Z963⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6130 u74 74),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2927 49),(R Z6921 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3729,Z7756,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4398 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1345,(R Z5656 u106 106),Z1345,Z1345⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨Z3119,(R Z7107 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4867 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1527,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6692,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7356,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z5161 u112 112),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R Z1812 u100 100),Z6020,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),Z6828,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3579,Z7651,Z3579,Z3579⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z5309 u84 84) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2033 40),(R (R Z6164 u74 74) u118 118),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2977,(R Z6974 u70 70),Z2977,Z2977⟩,⟨Z3771,(R Z7810 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4556 u36 36) u100 100),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1389,(R (R Z5709 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2327,Z6556,Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R Z7127 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4897,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1549,(R Z5813 u112 112),Z1549,Z1549⟩,⟨(R u113 Z2528 113),(R Z6720 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7422,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5223 u26 26) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1899,(R Z6063 u70 70),Z1899,Z1899⟩,⟨(R u113 Z2744 113),(R Z6846 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,Z7681,Z3633,Z3633⟩⟩,⟨⟨Z1142,(R Z5510 u26 26),Z1142,Z1142⟩,⟨Z2102,Z6262,Z2102,Z2102⟩,⟨(R Z3014 u106 106),(R Z6995 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3847,Z7850,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3886,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1247,(R Z5554 u26 26),Z1247,Z1247⟩,⟨Z2145,Z6330,Z2145,Z2145⟩,⟨Z3073,(R Z7030 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R Z271 u22 22),Z4765,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u76 Z1436 76),(R (R (R Z5754 u36 36) u100 100) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2356,Z6608,Z2356,Z2356⟩,⟨(R Z3225 u118 118),(R (R Z7165 u74 74) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R (R Z5108 u26 26) u106 106),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5865 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6747 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,Z7584,Z3417,Z3417⟩⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R Z5257 u84 84),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨(R u40 Z1936 40),(R (R Z6095 u70 70) u118 118),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2852 127),(R (R Z6891 u70 70) u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3694,Z7726,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4199 u26 26) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1287,(R (R Z5614 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2212,Z6460,Z2212,Z2212⟩,⟨Z3106,(R Z7070 u74 74),Z3106,Z3106⟩⟩,⟨⟨Z353,(R (R Z4839 u36 36) u100 100),Z353,Z353⟩,⟨Z1495,(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),Z1495,Z1495⟩,⟨Z2384,(R Z6668 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z7332,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,Z5145,Z682,Z682⟩,⟨(R (R Z1760 u100 100) u106 106),Z5988,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z6792,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3510,Z7637,Z3510,Z3510⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5278 u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z6140 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6927 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,Z7760,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4426,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1357,(R (R Z5663 u36 36) u100 100),Z1357,Z1357⟩,⟨Z2245,Z6536,Z2245,Z2245⟩,⟨Z3123,(R Z7112 u74 74),Z3123,Z3123⟩⟩,⟨⟨(R Z455 u74 74),(R Z4876 u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1533,(R (R Z5787 u36 36) u100 100),Z1533,Z1533⟩,⟨Z2477,Z6699,Z2477,Z2477⟩,⟨(R u63 Z3272 63),Z7361,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5174 u106 106) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z6025,Z1817,Z1817⟩,⟨(R (R Z2698 u84 84) u100 100),Z6833,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3594,Z7661,Z3594,Z3594⟩⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R (R (R Z5421 u26 26) u36 36) u100 100),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u40 Z2040 40),Z6234,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2989 u26 26),(R Z6979 u70 70),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3794,(R Z7835 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4586 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1394,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1394,Z1394⟩,⟨Z2338,(R Z6562 u118 118),Z2338,Z2338⟩,⟨Z3177,(R Z7133 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4902,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5819 u106 106) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6728 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z7430,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5228 u26 26) u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1906,(R Z6068 u70 70),Z1906,Z1906⟩,⟨(R Z2775 u22 22),Z6862,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3641,(R Z7685 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u88 Z1156 88),(R (R Z5525 u26 26) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2108,Z6274,Z2108,Z2108⟩,⟨Z3018,(R (R Z6999 u70 70) u118 118),Z3018,Z3018⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5577 u26 26) u112 112),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2149,Z6410,Z2149,Z2149⟩,⟨Z3086,(R (R Z7034 u70 70) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z302 15),(R Z4773 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1452,(R (R Z5758 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2360,Z6619,Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R (R Z7170 u74 74) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5120 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5879 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6769,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7596,Z3456,Z3456⟩⟩,⟨⟨Z917,(R (R Z5261 u84 84) u106 106),Z917,Z917⟩,⟨(R u40 Z1940 40),(R Z6100 u70 70),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u40 Z2871 40),(R (R Z6896 u70 70) u74 74),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3704,Z7731,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4226 u84 84) u106 106),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1327,Z5631,Z1327,Z1327⟩,⟨Z2219,Z6480,Z2219,Z2219⟩,⟨Z3111,(R Z7078 u74 74),Z3111,Z3111⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4859 u36 36) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1500,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1500,Z1500⟩,⟨(R (R Z2397 u106 106) u112 112),Z6678,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z7340,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z690,(R (R (R Z5150 u36 36) u100 100) u106 106),Z690,Z690⟩,⟨Z1785,Z5996,Z1785,Z1785⟩,⟨Z2665,Z6818,Z2665,Z2665⟩,⟨Z3540,(R Z7641 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u18 Z974 18),(R (R Z5288 u84 84) u112 112),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2019,(R Z6152 u74 74),Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z6941 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3758,(R Z7764 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4466,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1369,(R (R Z5670 u36 36) u100 100),Z1369,Z1369⟩,⟨(R (R Z2264 u12 12) u36 36),Z6546,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3139 63),(R (R Z7116 u74 74) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4884 u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1538,(R Z5797 u106 106),Z1538,Z1538⟩,⟨(R u49 Z2514 49),Z6707,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7390 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5183 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,(R (R Z6032 u70 70) u74 74),Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R Z6837 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z7666,Z3613,Z3613⟩⟩,⟨⟨(R u86 Z1053 86),(R (R Z5454 u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z2050 40),Z6246,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2995,(R Z6983 u70 70),Z2995,Z2995⟩,⟨Z3811,Z7841,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4710 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1412,(R Z5718 u106 106),Z1412,Z1412⟩,⟨Z2343,Z6567,Z2343,Z2343⟩,⟨Z3195,(R Z7140 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5835,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6733 u74 74),Z2541,Z2541⟩,⟨Z3342,Z7448,Z3342,Z3342⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5234 u26 26) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,(R Z6078 u70 70),Z1920,Z1920⟩,⟨(R Z2779 u22 22),Z6873,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3647,Z7692,Z3647,Z3647⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z5535 u26 26) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),Z6282,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R Z7010 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4034 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,Z5599,Z1267,Z1267⟩,⟨Z2153,Z6428,Z2153,Z2153⟩,⟨Z3094,(R Z7056 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4780 u84 84) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1471,(R (R Z5762 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2364,(R Z6624 u118 118),Z2364,Z2364⟩,⟨(R u63 Z3242 63),Z7295,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5131 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z5955 u70 70),Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z6776,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z7626,Z3488,Z3488⟩⟩,⟨⟨Z935,(R (R (R Z5269 u36 36) u84 84) u100 100),Z935,Z935⟩,⟨Z1944,(R Z6112 u74 74),Z1944,Z1944⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6900 u70 70) u74 74),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3722,Z7743,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R Z4378 u26 26),Z88,Z88⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5648 u112 112),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2230,Z6494,Z2230,Z2230⟩,⟨Z3115,(R Z7097 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4863 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,(R (R (R Z5779 u36 36) u100 100) u112 112),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6684 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z7349,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z707,(R (R Z5155 u36 36) u100 100),Z707,Z707⟩,⟨(R Z1789 u36 36),Z6010,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),Z6824,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3560,Z7647,Z3560,Z3560⟩⟩,⟨⟨(R u18 Z984 18),(R (R Z5297 u84 84) u106 106),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2027 u104 104),(R Z6160 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z6970 u70 70),Z2961,Z2961⟩,⟨Z3763,(R Z7768 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4526 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1376,(R Z5704 u112 112),Z1376,Z1376⟩,⟨Z2295,Z6551,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z7120 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4888 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1543 86),Z5802,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6712 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3299 127),(R Z7395 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5191,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,(R Z6050 u70 70),Z1893,Z1893⟩,⟨(R u49 Z2719 49),Z6842,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7677,Z3618,Z3618⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2083,Z6255,Z2083,Z2083⟩,⟨Z3006,(R (R Z6990 u70 70) u118 118),Z3006,Z3006⟩,⟨Z3817,Z7845,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4730,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5737 u106 106),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2348,Z6584,Z2348,Z2348⟩,⟨Z3209,(R Z7151 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z609 76),(R Z5068 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1628 u24 24),(R Z5844 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6738 u74 74),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3359,(R Z7477 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z786 79),(R Z5238 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1925 40),(R Z6083 u70 70),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2834 127),Z6880,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3663,(R Z7703 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R (R (R Z5544 u26 26) u36 36) u100 100) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2137,Z6290,Z2137,Z2137⟩,⟨(R u127 Z3051 127),(R Z7015 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28365 ok28365)
