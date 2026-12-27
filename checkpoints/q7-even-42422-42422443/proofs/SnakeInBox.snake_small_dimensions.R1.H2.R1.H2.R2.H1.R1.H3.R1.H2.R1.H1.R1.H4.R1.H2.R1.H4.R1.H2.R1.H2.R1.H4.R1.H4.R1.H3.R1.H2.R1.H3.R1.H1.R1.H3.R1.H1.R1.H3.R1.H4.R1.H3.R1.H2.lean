import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s33745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 9002893904764476096550) (lf 57349)) (node (lf 1368103) (lf 8855301925681393827856) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 963882483328925760) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104127590605) (lf 1099000919389798492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033287691) (lf 3539327) (lf 891813888269008952) (lf 5033287691)) (node (lf 32439284424723) (lf 1135012667535654936) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076883) (lf 122608700391487) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023667) (lf 972854492306014220) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 981880387217866798) (lf 972886378143219782) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9298059818845317169180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 122610042732580) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609204256988) (lf 8117513229723985657876) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127537679366701088780) (lf 117660831105108) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953526433) (lf 112162266316852) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 122607895019576) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 990899676335603748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3490139) (lf 828755793951522858) (lf 1335431)) (node (lf 1400875) (lf 981863889644453904) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 112163608494152) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911055) (lf 8707529812508821061644) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206973497100812292) (lf 112161125957648) (lf 8707836081472738623544) (lf 1206973497100812292)) (node (lf 8929043885775664726162) (lf 1080977167783411736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 1004421473555382284) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753999134936) (lf 1062930883167944724) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 9003074076237361938520) (lf 99516339626117)) (node (lf 12416639157) (lf 8855401011470265925660) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294557) (lf 122606687060006) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 882796790993436708) (lf 2056383) (lf 2056383))) (node (node (lf 990878240020267148) (lf 819734300642705424) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 7084387493895012302902) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 122609103093820) (lf 7986815079) (lf 7986815079)) (node (lf 3260715) (lf 1098993765584617508) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1220741) (lf 3228009) (lf 828760194950823986) (lf 1220741)) (node (lf 1941645) (lf 112161863352344) (lf 1941645) (lf 1941645)) (node (lf 7449731143) (lf 8855419050058031251528) (lf 7449731143) (lf 7449731143)) (node (lf 7852679219) (lf 747674507984289804) (lf 7852679219) (lf 7852679219))) (node (node (lf 7526974222789667537028) (lf 13691543576) (lf 111057654333500) (lf 7526974222789667537028)) (node (lf 64325524332597) (lf 7084360458003596869660) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164759) (lf 882810540257738772) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980598971) (lf 801722101559345172) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 112163273834560) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 927853685101936686) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827035) (lf 1062972118746890278) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 1098971775351734308) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564827) (lf 7600761199080276983824) (lf 1564827) (lf 1564827)) (node (lf 127007486189767) (lf 981896881167351862) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040712) (lf 122608700686404) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522871) (lf 8117333095634495160358) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 909828284765143096) (lf 13355901063)) (node (lf 96218744414351) (lf 963870381587218456) (lf 96218744414351) (lf 96218744414351)) (node (lf 925713) (lf 1135039061183922288) (lf 925713) (lf 925713)) (node (lf 68727329169461) (lf 828739304229896204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 900809546141335580) (lf 7969903274725300846660) (lf 7600842263877932630150)) (node (lf 1098979476296319124) (lf 837755298235498524) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564384969) (lf 122606955348004) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419772) (lf 882786895388966932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 1080973874818842696) (lf 10537361555) (lf 10537361555)) (node (lf 11658900736126696718364) (lf 837768492375031860) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892581) (lf 860288695843356722) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 990893079265738788) (lf 3293453) (lf 3293453))) (node (node (lf 532513) (lf 918833289694183440) (lf 532513) (lf 532513)) (node (lf 7047028807) (lf 9298059835337991585850) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314408036) (lf 1062972121162809418) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 8117396146029278461990) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3277139) (lf 7969939287029645459494) (lf 548869)) (node (lf 127005875364007) (lf 900799095949033488) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 927847081992372288) (lf 129207314784459) (lf 129207314784459)) (node (lf 9298240007368016167116) (lf 1099008066416705644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9597722763) (lf 105564055560256) (lf 7969903268128231079992) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 963880277192015896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995625029) (lf 122604942032908) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 1062926485121990668) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 819754099167117364) (lf 9002983996548232970314) (lf 1220629)) (node (lf 1515577) (lf 981896879422521372) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 14966128676) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 972858890352525332) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 131952334995540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 1135019268364009524) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 909832140437930040) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 909835981346619428) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3408225) (lf 8117396148228301717546) (lf 1597579)) (node (lf 10994736881380318601250) (lf 810733698323546136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121509793800333) (lf 1135019269706186824) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 76969840771084) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720907) (lf 1080971122617221136) (lf 1098979471933636664) (lf 86321394720907)) (node (lf 33538930286643) (lf 131948912214040) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632852) (lf 1062972117002059788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753998905528) (lf 747678906030800916) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 98966046916740) (lf 1135007172595253302) (lf 98966046916740) (lf 98966046916740)) (node (lf 1531963) (lf 6862999539014284247086) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 1004411579695415334) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 972868784883023908) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 112159849906192) (lf 270351) (lf 270351)) (node (lf 918844288368394372) (lf 9297996782744185028662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6912794663) (lf 12818645052) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 1098997064119549988) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 97863514685490) (lf 13221666949)) (node (lf 61026049810471) (lf 900818886352863256) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998051014) (lf 963883583645859918) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 7969741114352389636108) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 117660831105048) (lf 990910671452045372) (lf 5301723147)) (node (lf 33538661720085) (lf 7896017197248293535772) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 1004418175557320724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 801722104512135188) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 107215269298240) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 981880382318870574) (lf 35738222026805) (lf 35738222026805)) (node (lf 1056861) (lf 122606955495466) (lf 1056861) (lf 1056861)) (node (lf 3187075) (lf 891810587452260388) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 7379481334988652527632) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 963870381587464246) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960491) (lf 1099000917779185732) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 801731997163995174) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9664774276) (lf 3187075) (lf 1062950674377441336) (lf 9664774276)) (node (lf 1433745) (lf 900822184887795736) (lf 1433745) (lf 1433745)) (node (lf 63227757764691) (lf 1135020364117213262) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676543674628493180980) (lf 972854491232043020) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1187981) (lf 963859940924637212) (lf 8117513256112264724548) (lf 1187981)) (node (lf 31339772796967) (lf 7379562406379015110684) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978131) (lf 122607894986788) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245805) (lf 972858889278554132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 13690896419) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 7379562419573154644020) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1004410480989077554) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 107756703416356) (lf 3457297) (lf 3457297))) (node (node (lf 105563922071696) (lf 8043591143241168617488) (lf 105563922071696) (lf 105563922071696)) (node (lf 57730333745221) (lf 9298086856935755857978) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639378441399517284) (lf 115461539561554) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342661) (lf 882796790993616934) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 972868785957175334) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 963882480107700240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456770) (lf 981890277923520576) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927727) (lf 6789068428839538032652) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 878287698908119056) (lf 9002920936257845018680) (lf 11476787339)) (node (lf 133602945179827) (lf 13690896408) (lf 133602945179827) (lf 133602945179827)) (node (lf 46734814781461) (lf 860288693293219852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 828743699055018004) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 1080962877555081268) (lf 9002984000946279481426) (lf 46731190542357)) (node (lf 4362543159) (lf 7896134290838605381660) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675162) (lf 134155384815652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 8707854076080038838292) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 1080981571400237142) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 9298086853637220974644) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 105015709335608) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 108858631045156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3539297) (lf 990885382684377130) (lf 1089541)) (node (lf 15772016811) (lf 112160655245336) (lf 15772016811) (lf 15772016811)) (node (lf 990904631520952460) (lf 8855365006862502707272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8657969257) (lf 972854491231846412) (lf 8657969257) (lf 8657969257))) (node (node (lf 86321394720901) (lf 107214061027352) (lf 945863679390810172) (lf 86321394720901)) (node (lf 33538661834789) (lf 1135024762163740696) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104419557713788998) (lf 860278798225293332) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389615723) (lf 8117315071340380995604) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691192343) (lf 927843788759089210) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 7084387489496965791790) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 1004418176765280294) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 1098969576328445988) (lf 8658067569) (lf 8658067569))) (node (node (lf 10551816850932691550222) (lf 981863889643962384) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1004411581708681284) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 134148204068900) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9002893911361545863218) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 963869282075574296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 119860458373204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 9002758782482003574796) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 138551552344088) (lf 120953259130940) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 6863008536317934354460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 122605479460884) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727732084829) (lf 7231952420594004721684) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330573028833030774804) (lf 981891934036115520) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 68723570860085) (lf 7084369478396991160372) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 972882534281707562) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1062947375842476068) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 7895990169053459496976) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 918839889582620730) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 1004423676470984774) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 8707664934791293583398) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13422952582) (lf 3416479) (lf 7748515317645549535288) (lf 13422952582)) (node (lf 1974465) (lf 1135009369000722456) (lf 1974465) (lf 1974465)) (node (lf 102158438020456222141603906) (lf 9298239990318203011150) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549861) (lf 7969876222341210996748) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 972885278631592004) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 7896071240443822080028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374922) (lf 122608700391460) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304224719069) (lf 7748515297854340235284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 131955086458947) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 7896071253637961613364) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 972882534818578482) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 120952453562404) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 7084387473004291375120) (lf 352291) (lf 352291)) (node (lf 14564270279) (lf 918844288031850560) (lf 14564270279) (lf 14564270279)) (node (lf 139104127639757) (lf 1099000918718709842) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260743) (lf 91266444918822) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 8707854085975643488294) (lf 1335429)) (node (lf 7046897703) (lf 927820693713305616) (lf 7046897703) (lf 7046897703)) (node (lf 8634058124478159274122) (lf 8855419045659984740416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 7748299120674179547148) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 878301992559493136) (lf 8707809059874974351416) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 138552156323864) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 1004410478438940684) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248985305) (lf 945837291111481364) (lf 17248985305) (lf 17248985305))) (node (node (lf 83417800140907063963435012) (lf 864791194952532022) (lf 990910672257384536) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 963856087936303132) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241869909) (lf 1004400584578973734) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 765703198936973348) (lf 2105535) (lf 2105535))) (node (node (lf 720662262378037388) (lf 1135039058432458864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910847266882) (lf 1135006070466052148) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443547845) (lf 1099000916973879352) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 990902974870536228) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 9002893906963499352106) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 981870486713761816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097415308) (lf 1080973869248577608) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541484) (lf 1098955282677268492) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537246853) (lf 102265520603160) (lf 1098986069003108412) (lf 10537246853)) (node (lf 64324987412517) (lf 7084333436405832597532) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 860285395295158292) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 6567806583544469602324) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 1135009371618508858) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 8855301942174068244526) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 1004423674323501094) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 909820588183601188) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 6641530507245635469328) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 900819986669961270) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584161895) (lf 1004418178778546244) (lf 7584161895) (lf 7584161895)) (node (lf 3424565) (lf 765703200144965670) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3539313) (lf 1098976173398753330) (lf 1630343)) (node (lf 16040452267) (lf 864791188308672536) (lf 16040452267) (lf 16040452267)) (node (lf 7583948817) (lf 1080981572004216918) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 7305739392490930634764) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 1099008059235991612) (lf 13892706443)) (node (lf 134702322573461) (lf 819740899725983772) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 1099000914557960212) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366077) (lf 8117396136133673811988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 1135014321366990912) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 9297978767246163886132) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 122606955855914) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 891813885987192868) (lf 3178765) (lf 3178765))) (node (node (lf 4362346521) (lf 6715425569931664982032) (lf 4362346521) (lf 4362346521)) (node (lf 4899528773) (lf 8855301948771138011194) (lf 4899528773) (lf 4899528773)) (node (lf 16846250187) (lf 1004418179181199434) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 7305739406784581795878) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812045835) (lf 3383707) (lf 8707746009480191049784) (lf 1812045835)) (node (lf 1466419) (lf 105558753935384) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 1080983764853276756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135041812513980596) (lf 909804097522712588) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403094675) (lf 864786796906020910) (lf 9003002007648207601732) (lf 10403094675)) (node (lf 101717107859607) (lf 7600959364060951412764) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 122609103093796) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975724) (lf 9002893894868871446548) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129237020685) (lf 1080977167783411747) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 900818887158333492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 1062972119552196658) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 891820483057057828) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 7600923328666862616592) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 8855337980866691924032) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 1062972122102333528) (lf 16175177957) (lf 16175177957)) (node (lf 3195211) (lf 7969876236634862157862) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 891803992664358950) (lf 90117)) (node (lf 3691372583) (lf 9298023783451228373008) (lf 3691372583) (lf 3691372583)) (node (lf 120410416455883) (lf 981896881838440512) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980484325) (lf 129757338239080) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885902347) (lf 89619861889040) (lf 8707755016679445807160) (lf 2885902347)) (node (lf 63225878470707) (lf 112163608395800) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369477) (lf 14966128703) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023655) (lf 8707836057283482812428) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1080959579020197934) (lf 1098987168515031110) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 927853683893977116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139035) (lf 120959097602084) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056891) (lf 945837292588253204) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 119852807913507) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17248559289) (lf 963882482523619380) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 882810542673657912) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 107759119400996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3539291) (lf 7231952432688632627242) (lf 1597575)) (node (lf 32438747488267) (lf 1080943082922999824) (lf 32438747488267) (lf 32438747488267)) (node (lf 121509793849485) (lf 963882483865796680) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 747674506507878412) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206980094371930122) (lf 107212048072720) (lf 990893080071340088) (lf 1206980094371930122)) (node (lf 8929061900174174208146) (lf 1135020364117164056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995510293) (lf 1004423672578670604) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753999134904) (lf 1098959680723779604) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 810733704834072708) (lf 981884785264377910) (lf 1098999263142936668) (lf 810733704834072708)) (node (lf 12953526455) (lf 8855419025868775440412) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 882810541465698342) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 891803990382395428) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489035404) (lf 837748699420622864) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840344261) (lf 918836590779252790) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 122609640030268) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 990910671452045348) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3309929) (lf 9002839868166017318962) (lf 1613957)) (node (lf 15839084684) (lf 1080959575597105176) (lf 15839084684) (lf 15839084684)) (node (lf 131405532717255) (lf 9298140907827865796680) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 7231871351402665394188) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 113262784528408) (lf 972892974139195452) (lf 3154255887)) (node (lf 31339638464533) (lf 7379508363183486566428) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1004410478975811604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 7231925398996240449556) (lf 16846315739) (lf 16846315739))) (node (node (lf 963870385950048390) (lf 927847087293972544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998078618) (lf 112161863663662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827031) (lf 1098983323579875366) (lf 1827031) (lf 1827031)) (node (lf 2105585) (lf 828760191729549348) (lf 2105585) (lf 2105585))) (node (node (lf 1826971) (lf 702640712344371216) (lf 1826971) (lf 1826971)) (node (lf 113812943986823) (lf 1135019268498227254) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 1062957277017636932) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 8707628905994274553894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 972878680487854136) (lf 13356032135)) (node (lf 131403384971431) (lf 1080963973643681816) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271052682723344) (lf 963883575726997582) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 13724936101522781798484) (lf 8707691942095406694412) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1187857) (lf 112161126055964) (lf 909834883848290372) (lf 1187857)) (node (lf 134152566751380) (lf 7896044218846057807900) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564376776) (lf 105015306240036) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658288700) (lf 891794094777925652) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 1135017068199903304) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 7896044232040197341236) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1004403883919212594) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 101162049536036) (lf 3326221) (lf 3326221))) (node (node (lf 10805813393) (lf 7600869285471334072336) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745223) (lf 112162668970042) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314408036) (lf 1099000918181838922) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 828753597881057318) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 90119) (lf 3293523) (lf 945847188192903206) (lf 90119)) (node (lf 127005338427527) (lf 8855337954478412857360) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410282221707) (lf 8855365002464456196160) (lf 120410282221707) (lf 120410282221707)) (node (lf 1957999) (lf 666609713080860684) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 13691543619) (lf 8117477220718175928376) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 1080973869248479256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045651) (lf 860278797688422412) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 1098955282677825548) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 837768497676632116) (lf 8117540285406610391122) (lf 29139004465171)) (node (lf 35737953558581) (lf 1080976071224852508) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407790235) (lf 129755190755364) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 8707836061681529323540) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 131948912214083) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 927840484922605620) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1004413779926663224) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 945864778902454308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3440993) (lf 828755796904312874) (lf 1335443)) (node (lf 10994736874783047434250) (lf 819740897712504856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886822541) (lf 927851480038883400) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211053) (lf 882782497342259212) (lf 7584211053) (lf 7584211053))) (node (node (lf 112709673787531) (lf 1134996725959720976) (lf 9003074058645175894072) (lf 112709673787531)) (node (lf 31339638579237) (lf 138546787287064) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1099000914021089292) (lf 1761367) (lf 1761367)) (node (lf 140753864687800) (lf 7231871355800711905300) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 810733704834072708) (lf 864793393975787578) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487979) (lf 6863008546213539004462) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 909832139229970470) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 990883183660941348) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 927820693310210064) (lf 221207) (lf 221207)) (node (lf 8412634141899923931268) (lf 7379562420672666271798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 14966128700) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 120953259130916) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1098976173398392882) (lf 1105927)) (node (lf 61026049810447) (lf 112162266054680) (lf 61026049810447) (lf 61026049810447)) (node (lf 999912930287337614) (lf 981897982155374670) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 8117315066942334484492) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 131952334995480) (lf 118754235842620) (lf 3154239495)) (node (lf 64325524299813) (lf 8043591149838238384156) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 1004421474092253204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 8707664924895688933396) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210772) (lf 963875884313002048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 1080959575597416494) (lf 35738222026781) (lf 35738222026781)) (node (lf 1056857) (lf 882810541734133802) (lf 1056857) (lf 1056857)) (node (lf 3219847) (lf 972875381952888868) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 918829991159250960) (lf 1564815) (lf 1564815)) (node (lf 127008023044231) (lf 1080963973643927606) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 1004413780866187334) (lf 7181262891) (lf 7181262891)) (node (lf 3244349) (lf 7231925408891845099558) (lf 3244349) (lf 3244349)))) (node (node (node (lf 109960827551876) (lf 3219847) (lf 1098979471933276216) (lf 109960827551876)) (node (lf 1974447) (lf 112162668757016) (lf 1974447) (lf 1974447)) (node (lf 63227623530515) (lf 8855401038958056620110) (lf 63227623530515) (lf 63227623530515)) (node (lf 16980549875) (lf 990868890009960460) (lf 16980549875) (lf 16980549875))) (node (node (lf 1319057) (lf 981874339434151964) (lf 945863680867319876) (lf 1319057)) (node (lf 65424633258007) (lf 918839887569354780) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278171) (lf 12818284580) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245789) (lf 81370840268820) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 13691543636) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 918839889179967540) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1004411580500721714) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 108856349261860) (lf 3490065) (lf 3490065))) (node (node (lf 1335331) (lf 8855247882485865283600) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1080966172667183162) (lf 7047159881) (lf 7047159881)) (node (lf 1639378441600868452) (lf 122609640210514) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162439) (lf 909818389160493094) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 8707836071577133973542) (lf 1106053)) (node (lf 1035927981061849222) (lf 981896878617214992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 1080969471202066496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 666609714691473420) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 878297594512916496) (lf 7969939296925250109496) (lf 11476885643)) (node (lf 102816485367955) (lf 117661435084824) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158293) (lf 1004403881369075724) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896665) (lf 81367887282196) (lf 16577896665) (lf 16577896665))) (node (node (lf 46732801155093) (lf 1080971125033140276) (lf 990907373722501202) (lf 46732801155093)) (node (lf 35737953558553) (lf 8043708243428550230044) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 860280998456541222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 9003001981259928535060) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 1135024764781297750) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 963869282075836468) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 122607895380024) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 1062958370958917668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 93465468174378) (lf 1409392645)) (node (lf 12550758539) (lf 927827290380009496) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 9298086864632337252424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577380161132323242088) (lf 990868890009763852) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537279629) (lf 107214463729688) (lf 972885277557686332) (lf 10537279629)) (node (lf 33538661834773) (lf 1080983764853276696) (lf 33538661834773) (lf 33538661834773)) (node (lf 12617969311018801217558) (lf 1004393986301149204) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8389615707) (lf 747678908983590932) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 102265520816186) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 837765193840148526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053652125) (lf 972882534013272102) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056893) (lf 828755793682972708) (lf 1056893) (lf 1056893))) (node (node (lf 1319067) (lf 1080943082922508304) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 9298023804341949300790) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 909834889686761540) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 1099008059235991588) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1171591) (lf 3408241) (lf 9002902918560800620594) (lf 1171591)) (node (lf 11142328850567594819598) (lf 981883680853491736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 647241) (lf 131955086458964) (lf 647241) (lf 647241)) (node (lf 16577880243) (lf 7231925394598193938444) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 1062970465587003452) (lf 9731956871)) (node (lf 93091568025198314593222676) (lf 7084369465202851627036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401673) (lf 1062954525352886292) (lf 5973401673) (lf 5973401673)) (node (lf 70926889558109) (lf 7453313349478921994260) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 1080969474624847936) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 918834391621746740) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 1004421475568648234) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 1098976173398310948) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 8043564121643404345360) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 7600923351756606799930) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 122608834904134) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 9002812839971183280166) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13422952580) (lf 3506557) (lf 7969876246530466807864) (lf 13422952580)) (node (lf 1974417) (lf 900825483422728216) (lf 1974417) (lf 1974417)) (node (lf 102158438002440724053245970) (lf 981902372551442516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549813) (lf 882782499758440460) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570256915) (lf 810743601377476654) (lf 8707836088069808390212) (lf 5570256915)) (node (lf 101717107957927) (lf 8855301932278463594524) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191374874) (lf 108864469516324) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224653533) (lf 7969876226739257507860) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618171440365453450) (lf 138552156643452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 8855301945472603127860) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1004421476105519154) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 6979813412) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 837748701165731856) (lf 417827) (lf 417827)) (node (lf 14564270277) (lf 7600959383852160712768) (lf 14564270277) (lf 14564270277)) (node (lf 16980484331) (lf 1004423677678944344) (lf 16980484331) (lf 16980484331)) (node (lf 3293511) (lf 1062940778772791334) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 9003001991155533185062) (lf 1597573)) (node (lf 7046897701) (lf 8855364976076177129488) (lf 7046897701) (lf 7046897701)) (node (lf 121509793849541) (lf 9298140903429819285568) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 7969660049559096819724) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 837759150552727568) (lf 9002956965054864048184) (lf 1155085)) (node (lf 133603213598867) (lf 113255335444504) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610181) (lf 1004411577950584844) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248985273) (lf 972858889278357524) (lf 17248985273) (lf 17248985273))) (node (node (lf 83418980840614172431630340) (lf 878307492667850806) (lf 8707854113463434182744) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 981870486714220572) (lf 3825639449) (lf 3825639449)) (node (lf 8389369947) (lf 860288695038050342) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 801731996492808228) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 702640708586242064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953868501719538221060) (lf 8855401024664405458996) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134156258156740) (lf 107764957872188) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424553) (lf 972892974139195428) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 8117540263416377835562) (lf 4630683653)) (node (lf 1400973) (lf 1080949679992307736) (lf 1400973) (lf 1400973)) (node (lf 1695823) (lf 1135017065582329928) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 6272640659568023879692) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 107214866432024) (lf 972886377069330492) (lf 112710479093893)) (node (lf 64324987412501) (lf 783712102706954268) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 1004400583371014164) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599027) (lf 6789167512429386874900) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 900825489529700416) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 918844286823890990) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763637916) (lf 105014501376038) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056833) (lf 945849385739436068) (lf 1056833) (lf 1056833))) (node (node (lf 1826977) (lf 6862891436130552741904) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 8855337975369133785142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 1004421477313478724) (lf 7047274569) (lf 7047274569)) (node (lf 3359031) (lf 7231889380094826070054) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 9003074055346641010738) (lf 11208351879)) (node (lf 11745419407) (lf 900819985864507416) (lf 11745419407) (lf 11745419407)) (node (lf 925769) (lf 1135024767532761174) (lf 925769) (lf 925769)) (node (lf 9224480056519836713138) (lf 7453313345080875483148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 864780749122306076) (lf 7969885260326791331908) (lf 11745222791)) (node (lf 134702591025301) (lf 7084387479601361141788) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 105014500835364) (lf 5973385241) (lf 5973385241)) (node (lf 68727329235005) (lf 828743702276407316) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 112163609141320) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 7084387492795500675124) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 1062972119015325738) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 909828284765110308) (lf 3195149) (lf 3195149))) (node (node (lf 270361) (lf 6862999522521609830416) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 9298023806540972556346) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250155) (lf 1004421477716131914) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 7453313359374526644262) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885787659) (lf 3441023) (lf 9002893914660080746552) (lf 2885787659)) (node (lf 32439284441139) (lf 963875879145439256) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 1135026961187029076) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 7969939272735994298380) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 878307492130979886) (lf 1062957271447568452) (lf 12013707411)) (node (lf 135802102669479) (lf 900805693018800156) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 115461539381284) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 8117459186528457113620) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569877) (lf 1080977173353726030) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 8855337974269622157364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 1098983324385181746) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 909834881834975268) (lf 3490073) (lf 3490073))) (node (node (lf 3557072901) (lf 864770298930003984) (lf 3557072901) (lf 3557072901)) (node (lf 50033081278475) (lf 9298059838636526469184) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091597) (lf 1099000919121363032) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244363) (lf 8117450189224807006246) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 909818391173873702) (lf 155653)) (node (lf 3154436103) (lf 918844284810625040) (lf 3154436103) (lf 3154436103)) (node (lf 129206509478091) (lf 1080976073640771648) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 134153237332072) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033385995) (lf 89620667195420) (lf 9002902921859335503928) (lf 5033385995)) (node (lf 92484965266054652776169490) (lf 927851479636181016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610195) (lf 1004384090159480844) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023639) (lf 9002983962463372509196) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 8117540281008563880010) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 112160655704092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 122610311200804) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 9002956945263654748180) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 119857706909780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 981896881033134132) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 1004410481391730744) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 1062957271447273508) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3318163) (lf 7453313361573549899818) (lf 1204363)) (node (lf 58827831894059) (lf 1134986279256752144) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 981896882375311432) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040714415) (lf 801717702841630732) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094170578948) (lf 963877532305375248) (lf 9003002001051137835064) (lf 1206980094170578948)) (node (lf 8929061901273685835922) (lf 117653516222488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 105012756545548) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153056760913395896) (lf 6567788569145960087572) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 85771907383428) (lf 1080963977066709046) (lf 1099008059235991656) (lf 85771907383428)) (node (lf 12953526453) (lf 9298140883638609985564) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1004410480183771174) (lf 8389369941) (lf 8389369941)) (node (lf 2023647) (lf 909818389160312868) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 864770297587499024) (lf 270363) (lf 270363)) (node (lf 112713432342661) (lf 7896044233139708969014) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 122610042732604) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 118754235842596) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 882803388063383602) (lf 10000375941)) (node (lf 1433647) (lf 819754091852234776) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 9298239987019668127816) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 7305658327697637818380) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 13086916632) (lf 990907372917112892) (lf 5301739535)) (node (lf 64325255864357) (lf 918833290499489820) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 1004411578487455764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 7305712375291212873748) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945346069) (lf 927848738507571264) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126004372998013082) (lf 1080976072432812078) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827023) (lf 1099000915765919782) (lf 1827023) (lf 1827023)) (node (lf 2105537) (lf 97860561813540) (lf 2105537) (lf 2105537))) (node (node (lf 1237135) (lf 8855139796094808195088) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 927841584434233398) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 1062972120760156228) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 9002776811174164250662) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490069639) (lf 3252619) (lf 990893079265771576) (lf 13490069639)) (node (lf 8781505959233624260750) (lf 1135007169977434136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 981897974504915022) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 891789696731414540) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224996691971784716) (lf 927831143905607708) (lf 9002920942854914785348) (lf 1224996691971784716)) (node (lf 134152768102548) (lf 8855274910680699322396) (lf 134152768102548) (lf 134152768102548)) (node (lf 1794139) (lf 122607492284452) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 909808493555843092) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 113263389204558) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 8855274923874838855732) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 122607492366386) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 1062950674377408548) (lf 3375377) (lf 3375377))) (node (node (lf 12953329821) (lf 810727103401459728) (lf 12953329821) (lf 12953329821)) (node (lf 5973286981) (lf 1080976073238118458) (lf 5973286981) (lf 5973286981)) (node (lf 1639371844329750628) (lf 1004421478253002834) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260741) (lf 8707691956389057855526) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3424597) (lf 9002956955159259398182) (lf 155655)) (node (lf 819750800901554310) (lf 927853683088670736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243915) (lf 9298086860234290741312) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584210991) (lf 6124985642184786214924) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 107212047581200) (lf 909828286778523704) (lf 11476770955)) (node (lf 102816619602099) (lf 1135017065582231576) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 1004393985764278284) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 747678904554389524) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496389) (lf 864790095440904244) (lf 972892975212986450) (lf 15944596496389)) (node (lf 3825655861) (lf 1135019266753396764) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675210) (lf 129757338239012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 9002983966861419020308) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 131954482479188) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 8043708256622689763380) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 945860937456959544) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 972886377069330468) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3490145) (lf 8707691958588081111082) (lf 1597587)) (node (lf 10994736881380117200906) (lf 837755296490422296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629901) (lf 7896134315027861192776) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194665) (lf 891789696731217932) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537246859) (lf 89620666875928) (lf 891820483057057852) (lf 10537246859)) (node (lf 31339638579221) (lf 981902372551442456) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 105013292859412) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 7748380189865518874644) (lf 2056315) (lf 2056315))) (node (node (lf 98966516703364) (lf 878307492936286266) (lf 98966516703364) (lf 98966516703364)) (node (lf 67624059232307) (lf 7379517380278345973806) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053766861) (lf 1004413778718703654) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445859000902036996286) (lf 91266444738596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 79170474541072) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 918839889314185270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 129757338239036) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 1098999263142838308) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 7969876243231931924530) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 927840484519739416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998050958) (lf 1080977173957705806) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 747674510937079820) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 131954482479128) (lf 1062968266563715132) (lf 5301723143)) (node (lf 64325524299797) (lf 8855247889082935050268) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 1004423673115541524) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 9002812830075578630164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330573028832560988180) (lf 963877535526600768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723839311931) (lf 9298239972726016966702) (lf 68723839311931) (lf 68723839311931)) (node (lf 729121) (lf 1004410480452206634) (lf 729121) (lf 729121)) (node (lf 3227907) (lf 990889780730806308) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 7600842263873569800208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 1135007169977679926) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 1004418178912763974) (lf 16040960235) (lf 16040960235)) (node (lf 3277117) (lf 7453286337776762372134) (lf 3277117) (lf 3277117)))) (node (node (node (lf 109960827551876) (lf 3375485) (lf 7305793459875714990136) (lf 109960827551876)) (node (lf 16174669969) (lf 102260219002904) (lf 16174669969) (lf 16174669969)) (node (lf 63228026216531) (lf 8855419053356566134862) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662517) (lf 76972793757708) (lf 16443662517) (lf 16443662517))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 9002956971651933814852) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 7600923335263932383260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694859) (lf 14965768228) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180253) (lf 1062930883168141332) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 119860458373155) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 7600923348458071916596) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1004413779524010034) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 111055640952868) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 9297969740255699828752) (lf 303139) (lf 303139)) (node (lf 119310502125765) (lf 1135009369000935482) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873101) (lf 1062972121699680338) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211591) (lf 972868784883204134) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 9002983976757023670310) (lf 1138821)) (node (lf 3825524773) (lf 1080976070419546128) (lf 3825524773) (lf 3825524773)) (node (lf 8634004080183119200394) (lf 1135012667535818816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 7231790286609372577804) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 810737552788455440) (lf 8117513249515194957880) (lf 13624369291)) (node (lf 133603213615283) (lf 119860458373144) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133264076869) (lf 122604942229516) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896633) (lf 882786895388770324) (lf 16577896633) (lf 16577896633))) (node (node (lf 29139004465157) (lf 1135006073083625524) (lf 9003002015344788996178) (lf 29139004465157)) (node (lf 3825655833) (lf 8855364982673246896156) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956382669815962) (lf 1004396186532397094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 1098959680724336660) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 1080983770423492698) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 981883680853753908) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1062972119954849848) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 1098987168514752548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 7969876238833885413418) (lf 2483134469)) (node (lf 15772115115) (lf 85767544340504) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472097464460) (lf 963880277192114248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 76972793561100) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479126669) (lf 100066497314840) (lf 990899676335603772) (lf 112710479126669)) (node (lf 64325524299827) (lf 1135026961187029016) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104419557713788950) (lf 860280997248581652) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389615675) (lf 8707610881700160389140) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659603) (lf 981886984287633466) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 8855274920576303972398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944780) (lf 1004421475300212774) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658067521) (lf 93462515236900) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 1134986279256260624) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 918844287360761910) (lf 47834057990151) (lf 47834057990151)) (node (lf 1108016365720617126) (lf 1004413780731969604) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309875) (lf 6567806593440074252326) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1237127) (lf 3457393) (lf 8117540267814424346674) (lf 1237127)) (node (lf 11745452199) (lf 1080962874132037656) (lf 11745452199) (lf 11745452199)) (node (lf 925775) (lf 138552156323924) (lf 925775) (lf 925775)) (node (lf 16846315731) (lf 828739301277106188) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 810737553593761820) (lf 129749620686908) (lf 13892722831)) (node (lf 101716973740181) (lf 918834390011133980) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 1062972117538930708) (lf 5973401625) (lf 5973401625)) (node (lf 70926889492541) (lf 7748461254658811691028) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946378259) (lf 1080971125838446656) (lf 1946378259) (lf 1946378259)) (node (lf 35738221977629) (lf 819754093865517108) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 1004423674591936554) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 101159096746020) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 8855220860888101011472) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 864793388674187322) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1062972120894373958) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 828753594928267302) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3539325) (lf 8117450199120411656248) (lf 1138699)) (node (lf 16174817425) (lf 112163071459352) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020455122562727954) (lf 1080981565829988436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443547829) (lf 9002893890470824935436) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570453523) (lf 819750800632234030) (lf 9002983993249698086980) (lf 5570453523)) (node (lf 101717107957911) (lf 9298023790048298139676) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388745191309338) (lf 122608834625572) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139104664527069) (lf 8117450179329202356244) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 113255335444515) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1004423675128807474) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 129749620326436) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 7379562399781945344016) (lf 1368227) (lf 1368227)) (node (lf 118760746303684) (lf 900825484228100160) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726093) (lf 118760074444888) (lf 15906726093) (lf 15906726093)) (node (lf 3342663) (lf 1098969576328626214) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1062940778773151782) (lf 1138823)) (node (lf 162734700691494) (lf 9298086833846011674640) (lf 162734700691494) (lf 162734700691494)) (node (lf 130305886871749) (lf 9298239982621621616704) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 8117234002149041668108) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 864780748316999696) (lf 8117540271112959230008) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 963883575726948376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 1004413776973873164) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443449529) (lf 990873288056274964) (lf 16443449529) (lf 16443449529))) (node (node (lf 83418980840616371454885892) (lf 112162401181750) (lf 1062968266563846232) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 1080949679992766492) (lf 4362543129) (lf 4362543129)) (node (lf 6241869853) (lf 1004403883113906214) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 828753594659684388) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084564) (lf 783705503086870544) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940559313576148996) (lf 8855419039062914973748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 122608700391484) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 990907372917112868) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 828760191998033970) (lf 4630814725)) (node (lf 1941675) (lf 1134992876326060056) (lf 1941675) (lf 1941675)) (node (lf 5302214727) (lf 8855401035659521736776) (lf 5302214727) (lf 5302214727)) (node (lf 8255348851) (lf 6567788564747913576460) (lf 8255348851) (lf 8255348851))) (node (node (lf 13758472325) (lf 105564055535640) (lf 108858631045180) (lf 13758472325)) (node (lf 33538930286629) (lf 6715425576528734748700) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 1004403881905946644) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 765693304540315668) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 900815588623450158) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763637916) (lf 122606687420454) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105597) (lf 972870983906312228) (lf 2105597) (lf 2105597))) (node (node (lf 1269911) (lf 7084252365015470014480) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 9298059833138968330294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161893) (lf 1004423676336767044) (lf 7584161893) (lf 7584161893)) (node (lf 3424567) (lf 7453250308979743342630) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3228021) (lf 882806686598266936) (lf 13355835527)) (node (lf 16040452263) (lf 112162400288792) (lf 16040452263) (lf 16040452263)) (node (lf 598033) (lf 1080983771027472474) (lf 598033) (lf 598033)) (node (lf 2007157) (lf 7969822179145682452492) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 864776894858919964) (lf 891820485338775620) (lf 13892706439)) (node (lf 101167217918100) (lf 7379535384781250838556) (lf 101167217918100) (lf 101167217918100)) (node (lf 5973286937) (lf 122606686879780) (lf 5973286937) (lf 5973286937)) (node (lf 68726792364093) (lf 8707691946493453205524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107127819) (lf 963880282359513160) (lf 6107127819) (lf 6107127819)) (node (lf 11658630518499585720348) (lf 7379535397975390371892) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 876579) (lf 1098983323848310826) (lf 876579) (lf 876579)) (node (lf 3244301) (lf 945857082320945188) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 7084360451406527102992) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 900822185693216826) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 1004423676739420234) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 7748461264554416341030) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3473791) (lf 7453376419664914595896) (lf 5033271307)) (node (lf 32439150206995) (lf 981890277923356696) (lf 32439150206995) (lf 32439150206995)) (node (lf 1089990970752647314) (lf 1135039055815114836) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 9002956940865608237068) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 112161864310830) (lf 1098986069003403332) (lf 14161191059)) (node (lf 100617327796375) (lf 8043681221830785957916) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 122609640030244) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606910172) (lf 9002902902068126203924) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569869) (lf 1135020366734786638) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 9298059832039456702516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1099000916571226162) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 945863679390810148) (lf 3375389) (lf 3375389))) (node (node (lf 6778429477) (lf 7896071233846752313360) (lf 6778429477) (lf 6778429477)) (node (lf 12175256455500754599946) (lf 927853686309896256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 122610311299164) (lf 16980517101) (lf 16980517101)) (node (lf 3260747) (lf 882796793409601574) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 8707773021182350671910) (lf 286725)) (node (lf 6912598055) (lf 7600959357463881646096) (lf 6912598055) (lf 6912598055)) (node (lf 113813212455051) (lf 1135019269169315904) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980484301) (lf 134155384815720) (lf 16980484301) (lf 16980484301))) (node (node (lf 5033517067) (lf 102265520676922) (lf 7748542339243313807416) (lf 5033517067)) (node (lf 92487031319406406334308386) (lf 109956800512024) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972369429) (lf 105012755988492) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023607) (lf 990868890815528972) (lf 2023607) (lf 2023607))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 972888577166475338) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 963882480913006620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 12818645028) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 8117540251321749930004) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663780156267462668) (lf 131948912214051) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 1080976072835465268) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1004411580903374904) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 1098986069003108388) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3375457) (lf 7969822195638356869162) (lf 1335435)) (node (lf 10994520702000933650442) (lf 9298239956233342550032) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306960629957) (lf 1080976074177642568) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855513644349823500462) (lf 828739301008506892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206980094371930116) (lf 981891930814890000) (lf 1062950674377801784) (lf 1206980094371930116)) (node (lf 1482805) (lf 119852807913496) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 122604942589964) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306548920) (lf 6789149498030877360148) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 98966516703378) (lf 1080971125167358006) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565532897460) (lf 9298239962830412316700) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 891817740720455718) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 945847186716147748) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 900799095143333904) (lf 270359) (lf 270359)) (node (lf 1026932878649893058) (lf 8855274924974350483510) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927751) (lf 122610311200828) (lf 7449927751) (lf 7449927751)) (node (lf 3440943) (lf 1062968266563715108) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 972875381952970802) (lf 13221601413)) (node (lf 25841409253391) (lf 864790088797028376) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 113263388557390) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 7453232280287582666764) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 117658683621400) (lf 115455700910140) (lf 3154239499)) (node (lf 64325255864341) (lf 810733700471226396) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1004413777510744084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 7969795161945964691476) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846101) (lf 105564055699520) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 927837186387722286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761945) (lf 860288695306485802) (lf 761945) (lf 761945)) (node (lf 3162371) (lf 882803388063301668) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 7084333429808762830864) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 8855364996966898057270) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 1098986074036666436) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 6789203551122010554406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490069637) (lf 3449251) (lf 101162049568824) (lf 13490069637)) (node (lf 1581231) (lf 864793387331960856) (lf 1581231) (lf 1581231)) (node (lf 50033618231379) (lf 1080977167783460942) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724904574675183108148) (lf 909804095509331980) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1187983) (lf 89620667334684) (lf 7969939303522319876164) (lf 1187983)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 105015708942372) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 945837291111677972) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127515) (lf 113263389466702) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 9297996781644673400884) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 882810542271004722) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 1098979471933243428) (lf 3408145) (lf 3408145))) (node (node (lf 12953329809) (lf 7896017190651223769104) (lf 12953329809) (lf 12953329809)) (node (lf 7047028805) (lf 1135019268766662714) (lf 7047028805) (lf 7047028805)) (node (lf 1639378441600868458) (lf 1004423677276291154) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293509) (lf 9002839861568947552294) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 8117540261217354580006) (lf 155659)) (node (lf 1035927981531652258) (lf 112159850397712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416439435) (lf 963875879145603136) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960495) (lf 6567707499954620760076) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624254603) (lf 734172510832263184) (lf 8707773031077955321912) (lf 13624254603)) (node (lf 100617462112403) (lf 113263388508184) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 1004400582834143244) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 801722100888141844) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 112162266964020) (lf 8707836095766389784658) (lf 29139004497941)) (node (lf 31339772813337) (lf 927827290783072284) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 134153237332004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889000144529899582) (lf 990873288862040084) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121506572230797) (lf 138549404860500) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 8855364995867386429492) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1004418177973239864) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 990900775847247908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 882798990016872490) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 864776894657298456) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097464516) (lf 8043708267617806041160) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8657969261) (lf 945832893064970252) (lf 8657969261) (lf 8657969261))) (node (node (lf 13758472331) (lf 95668450738200) (lf 909834881834975292) (lf 13758472331)) (node (lf 64325255864371) (lf 1080981565829988376) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 122605478903828) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615731) (lf 7969741118750436147220) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 112162669617210) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 8855256906177794457646) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733389981) (lf 945860936248999974) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105473) (lf 1062940778772611108) (lf 2105473) (lf 2105473))) (node (node (lf 516111) (lf 963849490866044944) (lf 516111) (lf 516111)) (node (lf 1026932878448541828) (lf 864791189650931766) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 134155384815676) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 129749620686884) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 882803390479368242) (lf 4764917767)) (node (lf 11142328850567594852390) (lf 98961684070424) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998018190) (lf 117661435084884) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 8707610877302113878028) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 138549404860440) (lf 1098997064119550012) (lf 5301985295)) (node (lf 64324987297813) (lf 9297969746852769595420) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 105013293416468) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 828743699323617300) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028833030774806) (lf 981890282822516800) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 33539064504349) (lf 6863008549512073887796) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337443753328672) (lf 1004411579963850794) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3252619) (lf 97863514603556) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 783705505637187600) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 7379562422871689527354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 1004421477447696454) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 8117369124431514189862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13422870660) (lf 3391869) (lf 7453367412465659838520) (lf 13422870660)) (node (lf 1581201) (lf 963872580610506776) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 9298140911126400680014) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664576181) (lf 7748515293456293724172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 1080971123422527516) (lf 8117540277710028996676) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 864776895999770652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 107764957872164) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224719085) (lf 1098959680723976212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 131955086876784) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 864790090139303988) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 1004418177570586674) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 118753161871396) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 819734302656217104) (lf 319523) (lf 319523)) (node (lf 13490512069) (lf 9298239979323086733370) (lf 13490512069) (lf 13490512069)) (node (lf 16175177963) (lf 1098993770618060882) (lf 16175177963) (lf 16175177963)) (node (lf 3227975) (lf 990883183661121574) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 990883184466690086) (lf 1204357)) (node (lf 7046750245) (lf 1135019265948090384) (lf 7046750245) (lf 7046750245)) (node (lf 8634058123378647646346) (lf 8855401031261475225664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194343) (lf 7305577262904345001996) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 819744752043212816) (lf 945857083797553208) (lf 13624500363)) (node (lf 102816619585683) (lf 131955086458904) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 882810539720867852) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577667257) (lf 891794094777729044) (lf 16577667257) (lf 16577667257))) (node (node (lf 46732801187861) (lf 837769597188259894) (lf 1098993765584797778) (lf 46732801187861)) (node (lf 4362543157) (lf 9298086840443081441308) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 860285396503117862) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 9003074038853966594068) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 1135026963804553306) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1080962874132299828) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1098983324787834936) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 972888576092618788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 882798992432857130) (lf 4630618117)) (node (lf 15771984011) (lf 963856087935844376) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 981894675970031688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248952557) (lf 1062926485121433612) (lf 17248952557) (lf 17248952557))) (node (node (lf 13758505101) (lf 107214597963800) (lf 107759119401020) (lf 13758505101)) (node (lf 29140480991253) (lf 1135039055815114776) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713690646) (lf 1004396185324437524) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8255266907) (lf 9002758786880050085908) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838921751) (lf 1080966176089964602) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 864786791604420654) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510666272924) (lf 990896932522786854) (lf 121510666272924) (lf 121510666272924)) (node (lf 1056881) (lf 882798990016725028) (lf 1056881) (lf 1056881))) (node (node (lf 1319055) (lf 6420169578360718196752) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 7600959378354602573878) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129454243913) (lf 945863686705791044) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326259) (lf 6789167522324991524902) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1368199) (lf 3482023) (lf 9002983983354093436978) (lf 1368199)) (node (lf 11745452175) (lf 837769590141796376) (lf 11745452175) (lf 11745452175)) (node (lf 647185) (lf 981902380201885782) (lf 647185) (lf 647185)) (node (lf 16846315699) (lf 7231952416195958210572) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 134148204068924) (lf 11745222795)) (node (lf 134702591025331) (lf 7600878299267658596380) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106505241) (lf 1098983322371915796) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329366109) (lf 7969822183543728963604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378251) (lf 1135012670153392192) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311925) (lf 8855256909476329340980) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 105014769811498) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 882806686598234148) (lf 3326211) (lf 3326211))) (node (node (lf 270365) (lf 9297942718657935556624) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 7896071256936496496698) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1099000917913403462) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 7231952430489609371686) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006739467) (lf 3359103) (lf 882806689014251576) (lf 1006739467)) (node (lf 131954281660560) (lf 927847081589604376) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 1135024762163740756) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664461493) (lf 891789699013197836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 837765199141748782) (lf 990899677141106756) (lf 10134659219)) (node (lf 135802102669491) (lf 918844285615931420) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388194831515674) (lf 111063492804644) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513900345131228) (lf 882786897804951572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537050976269) (lf 113260637093966) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 918844287226544180) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 122607492726834) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 134148203708452) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 918839886764048400) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 7896107289032050409536) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 122610042863704) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162443) (lf 7748515307749944885286) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1098969576328986662) (lf 1204359)) (node (lf 162734700691492) (lf 963849490866536464) (lf 162734700691492) (lf 162734700691492)) (node (lf 112713566560397) (lf 927853686846767176) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 666609717644263436) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 878307490117713936) (lf 972878681561825336) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 981897974504865816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 1004418175020449804) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248755897) (lf 81370840072212) (lf 17248755897) (lf 17248755897))) (node (node (lf 99516339626131) (lf 100066497560630) (lf 1098997064119681112) (lf 99516339626131)) (node (lf 106115288719541) (lf 1134992876326518812) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718605909) (lf 105014501015590) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 91263491948580) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084556) (lf 810727101253746704) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115941660810297348) (lf 9298239976024551850036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 122608834625596) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 115455700910116) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155205) (lf 3211625) (lf 7231952437086679138354) (lf 1155205)) (node (lf 15906201741) (lf 837765192095219736) (lf 15906201741) (lf 15906201741)) (node (lf 7449731147) (lf 9298122893429356281928) (lf 7449731147) (lf 7449731147)) (node (lf 7852679251) (lf 6789149493632830849036) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758603405) (lf 107215269134360) (lf 972888576092618812) (lf 13758603405)) (node (lf 33538930286613) (lf 6862999529118679597084) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 122605479100436) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 9002776801278559600660) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 112163072270400) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 9298059828740921819182) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 138553297830044) (lf 1062954526560845862) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249050865) (lf 990885382684229668) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 918820095554453520) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 112162400534582) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584161865) (lf 107764958167108) (lf 7584161865) (lf 7584161865)) (node (lf 3506487) (lf 7748398214159633039398) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 891813885987225656) (lf 11208417415)) (node (lf 16040452239) (lf 100061195714584) (lf 16040452239) (lf 16040452239)) (node (lf 7583899665) (lf 1135026966556016730) (lf 7583899665) (lf 7583899665)) (node (lf 68727329300533) (lf 8117396131735627300876) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892968591) (lf 878307490923020316) (lf 9002902928456405270596) (lf 13892968591)) (node (lf 134152768102578) (lf 918836589034422300) (lf 134152768102578) (lf 134152768102578)) (node (lf 12691760790363645214744) (lf 105014769303588) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 114852675792889672658419804) (lf 9002839851673342902292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 963880284506996808) (lf 6107389979) (lf 6107389979)) (node (lf 11658900734477227950108) (lf 918836590645035060) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106994141370981130044981282) (lf 1099000916034355242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 972878680487821348) (lf 3260685) (lf 3260685))) (node (node (lf 270353) (lf 7379508356586416799760) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 8855337977568157040698) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 122609103339594) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 7969822193439333613606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885804043) (lf 3506559) (lf 8117459206319666413624) (lf 2885804043)) (node (lf 63225878454323) (lf 1080969471201902616) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 9298239996915272777818) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 8117540246923703418892) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 95668451049518) (lf 8117540278809540624454) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8855337961075482624028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 118760074313764) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054703836) (lf 7969939277134040809492) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85835946946058649289785356) (lf 117653516222499) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 927853685504589876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 105015708975160) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 972885277557686308) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927598900822020) (lf 8043645186436697161744) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328513094792527882) (lf 112163071623232) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177933) (lf 1062972122370768988) (lf 16175177933) (lf 16175177933)) (node (lf 3293515) (lf 8707745999584586399782) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p33745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d6415877990ce1de23c3c787036149ce292922aa4e300ec1cf526f823a479c1cf479b90ce1e6a40ac7bf105e20523dec8670f7949b68068666a4d708bc19f526982ca0662933c667073e40363f388609fef3fdc806483f8b2e20fa093c16f024d499603185b307a9498e0fc86c10d760a92930c0db01ae00ba1cfc387073d497e2b780230421497639d854ea26705b4899525ba48a18e25d5cbab090a127c24d8ef097572eac249848f1de52eae77f84a721cd296e5d5831d14b5496618e831114552eae5398315175511ee1ca847a9fef496475684a71fed4966249848f1d55495e0ea834b24ab05640c15253892643a2928c4a7092643aa927c16f01a207323c1c7dd0f0548ae0f0922aa49b057c35c924b88ce13ca924c6c10681482e9058f7d1d2a12347c043ad80860eb2923d0f11e12128c88c52458c2e18542be524383ae149c2a752418166068291fcc13182e119c60c523d80ae48ee0208068a4733be487a848721d948de78990f90922445291ac3870076046c8f3839e88f7196423d523382c602b40cc52318e7e17f437c522f8a861a341e284c8a01b3adc8068491200148b666c8df10922372223dc10708f548ae39d854f235e0df2914c3930bba15f2913ceb11c9605dc7f75177808e45da1a1c36f0685489602b8068875f106c1d7522381fa11f2910c01b004601a290fd213242d487602081252437007c0345219890e124468083f319e1485e02b8212a42b15042a18476a42716c42d6872ca41f08bc1a0428983e60a22906c39501fa11ea862d20d09461244862520da41a483a908c6c10685483e85a90c507e6121c864520d893212340bd90b107e6430a905d20b1d32122474e520b894612447ce43858e820e12904c39508f5296e52d831114e5481e020806ea40b030c129434586de0d12901c36f0d820d12900c165033d47fe8fb91f8a3fb07c403d8226a3f7188c30f857c89bf12b426f439b870e0e6a8fcc1f100f608b28fbd15d0eb147d638d87110d5145461c585cb22a247ba8f9c03723d947c61b7864b0c9e0d028f7c1f1010e08b28f6c58b074147ae2c585c7070e07c403d8037045a1e741d047e7904a1f9a8f4c0f100720b3c249917322d6046a3b8c8250ee1479e3f487738f9e1dca8f2c56b0ada1b328a2c5b32289478e390871d0e36082418381c504c94786390871d041609928efc7410df9214e437887110a5477639a837aa3b70e1c2c5839ca3b3162436c85e8a3af45743c751d5a3761cf439651d3872215142a183d4a3a3021c11547af90d21eba8e7c57d0cd618228e6c10708fd0bbe1b482eea397133c26a8a90a3530d948d451c98722017406f83d4a38f133c26a8aaaa38b023c20951c382ce058c20951c18a86452c0178161039946fe2308455141946ce1b28737235a46cc8dec7d10f4b21e43d2477f90e21dfa8ddc6bd0d7615f2108c1f5042145160fa9144a3730db41c251b78d7e14c437e51b582b613d28d9c60d0406094a226c54501be11328d8c08f082d46be3ec882d905e20b28d6c369062246a28d5c7450d7619ac37c51a983c20dfa8d3c6b902be0cca8d2c54106de1b2c39641a38cb2041c15041a1834206cc0d1519b8abe466c2f451a3863a0c545d651a18b5201441de46ab812615c42b7856b047205a401746a78d561c4c353519fa3121e4a407c80f10f21dd2425c6d70bd11d3e3f1862d0e9e212c2f2519d8abe466e4238869106507fe0f6803503fd466631691978b8a17928cac1ed23270b2c0ff51918b8e17928c7c39d231b17a48c5c7e3231321944255187842e3f7a8c2c2cb22fb1b64334479da2fa1e728c1d17f20e546060f681fea2ff0f9c84f47f78fee45f643487dea2f7065c09251798b1e00ec25383a0a2ef10a41d75175892603c408e51738b220b3c0ff51718d220504263516f83ae06c42a7878510f2209a8b6c11d22d71e543b7c8510edd459627a81b1103621c43c3412d8fee21a43ac41278d7e1442039c12d002e049a038c073002601c22f5c39322c9179e2f585530bcd45a63808122a2cf17142f451658bba025c20a51638afa189c325872c8e0303e407b81cc889b189422643a9871e0ea237fc6ff0e221c0289ec1f905b244f28aac009000645528b0c54508991fce41287f2a2bf21a43fb47eb871e0eba3a4c7490fd5455e07d8128800f001c00282b522ad1ffe1c787fe9e73171c2e28f38a2bb21a43ce48098fda1fe23a8c7511011456e004800122b3168c1dd483f884e0eba3a5c74b107d455e195864105151ece3a887b28fdb1d2c3f651558b8a0ffa8a9c38f075945461ff87550f45453e2f487f710d2211a3ffc599075d1d563aa87fea29b1ec43cfc8650f3d1da642b8768a29704ec09f802ea29304f409c802ea28f1afc0b38510a28b018c10951438a82100c22641af835e06b435a83350dca45063e1887910d90df61b2837ca27f44fc240849520e144fe8398489212544f607d864f054144ee0da81bd033d44e60b18167082d44de2c18662a26b1c6438b818d03260732898c1b7037e067a897c3eb216d410e821912f22623ddc155904aa2671c6438882330689410e82182c105520af47a95131855e0b147a2512fa25e410e82182b505963d0a821cf670562410a897cf55207a0ae4835512da0ce18b4834512b88c22812894c0450255449e24184951e01) (ReplayFast.packedGroup 6 0x4cae13d91a68f8304dc3e0532981f60a72993c1410991487e2a7921f0dc51f061b3867f04f60bbc3e08876a64b0e541c9850ea647100c38887150a2606fc8b052b182b21ad49588184a64306fc28947ed8e9620ca3adc7ed0eb54c7e01b931d873a4c6e05093198ec61fa2988c1a12622067a98bc4db24914c5605f9200a6270164903531180820194974530f808204a295fd2bf06fd4c36023883e8d931b2411a8344a61701048f4802ea613433c77484a721654c1e0209305a3d201a2981c04307514c063bc87d506fd4bfe2fe8638a52f1afc94b52fd8786112a96fc1d709b6044496f9242a5f7010497cc70102514bde1e1844ea5eb04440c052f3903620a2978c37d030a4bbe3c087d8a5db4b041cf52eb845e480a19ac15906694ba60b08163005d0cd61a98334a5cf04c40a752e582ce067a971c64d24194b860b29202a5bf49d40a852dd8e261c6c37e52db8ec6213a96cc0bf0c0e48040cf86fd02c64b5e35e823904854b56344872ca5a7194c39652d1806e0292967c05900d54a861ac92a0a56b0d4c95a43358d6a0cd2966c59922a54b2e39a92c986fa4b1e372883990be1f4a25bc839102612da962c167252d4b0e93a814e90931d2c42452c18f321fa295fd281029d4af68a48304a5771b2c28a52b98bf215f295bc137096d4ad635a815906ce14a439981d7104e20a43e1877f10be0cd41998183030a1b94371917300f6171c32080ef0bca211c8ae87af0f1a08ac144867d0c2220da959c3f708691e1e3bf8786a5631b94957c78310e94ab60af86b906694aae0af84f4a553015c10852a78c3618e2952c597074d4a1e943837ca54704cc0a752a18e6a0df294fc1670a254a762d983d2a537056c29192998d6613d294bc4030a254a5693e919f0bd14a4e2038098a523100c22641af8d6a1b940d7886d0f4a0942947c40302e21b2c289528d877e112a945c11103054a2639c837ca50f1dac3ec52858e760df2941c607016e10e242cc7db10b11dde3bf8776a5031dec3ec527f82b61acc925526b84de01c2927c61304a548e635984f2a43f217c414520f816a066a902c43923db10cc2018538a3d3014c02a81cca3bb186422751d18b1e499a8e7c6190c7146d61df84c8a35b1acc8da51958e6614a42a7518f820e196415151858026007c09551738dc6162437251598b2a473a8a8c387231d22060fa921e90ff2eac91c487d8b224612425c589109521ee1b7926a90f315049274871810e45421d7c393075d21be1b5920490d70dcc907486986ca4772433c1ed23d121961c391ec90af172c8e8482f87124562412c03922e520862c891948fbb1cec8d6428583e60a121bfc36506fd09461b58250845307c4114422d83e208b2115c1f104550ee61c483b8877b0e241de42f186d20bc2129c36b04a509361b5824c87ff0e2c1ff42ed86d20bb2127c36b049d089e0f88226851707cc145428783e60a1a1bdc36506f50de61b2837886ef0d941bb439d870e0e721ccc38707310e861c383a088e70e3423943bb87120eea238c38d08e11e263ee87888fb71f743ed47c98fba1f223e0c7dd0f811eb63ee87ac836320bc0d84781905e1e023e7c82f10411dae417876a8ef720bc3bd40118f9e00423ccc7cf0f311d8e3e787628f6f1f3c3db4753904a1d4a3b0c8250ec1202e412880a90ab215c42a47a990ae1ea2406c86710191ee643387b89027219c409485f90e221ba40dc871103520de43c88368eaf21e43ab481990f220623e1c8790f851eee43c87ba90a3214442f481790a2205a3e6c8510f99201643288048ff721943fd47cb90ca1f2a3aec8650eb9200e43588028f1b21a43c6474790d21d1a403c869100d1c3e43e870e90ef2204387483b90fe1c3a41cc87b0e1d20de43b870e8abf20e42af4835906e157a419c8350abd1e36419855e8f1720ec2af41b18f1606c23c4c78d03611e163c481b08eaf1e140d840118eae00423a9c75300211d363a680108e8f1d1c008519383da16248c9525d80921faa199c36706650cd61b3833487fb0e2c1fe44018716100223ac38d08e9449e24e9126907f0e3c41f41278a82049a924c1e124b948a61b79248875b0e3c1d6438586da0e1290bc1f5242d45de1c79176a44707dc914521186de48428f7c395244546a639d91a8a3c3172c8f740db81b647828e1c393238547161c991c4a39b19648e651b1872646c28bcc38722f149f62c681fea34f0d9c8d351a1871246828a3c531228d09961b9826488a3151422843ab871e0eaa286c5410a190e9e1c783a688330e4c20c44138726104a208c3930821112e2a2844a88931514224444f8a8a113a180c37106010c161b88304860f0dc41834477872a11da1a3c36f068d0d061b78340867f0dbc19f421383ea084a107c1f5041d0a760fc829c854307e4150447f872a11fa23cc39508f108360fa820c87a70e441e944cb8a86132a264c5430991131e2a184c685ff0dc417f430386e20c0a152c1f905490a7e0fc829e854707e4151423983ee08e21eac39107a90f461c883d0879b0e441e643cf87220f3a20ac3930829105e1c9841688fb0e5423e44c38a86130a262c543098914562a085148a231504288450f8a82143a289c5410a2544e61c99138a4cb0e449325215872a48528b8c54322e1068e0fc81a2a4f701243ff52798082486c09152778296)) (q (ReplayFast.packedGroup 6 0x10ac20e8c8b1a5601f443e87970ec202940be8d1e90fb21f466d48679a26348c66d8867054e4e7c645841f1a564e542c69181233e459a9cac971272a34da9cfd38b19b616344b88d3710ce0a9c93e8793231217a49cac6dd1a3d350e00e80c095730e849ba87e892e30cb46588cdb10ce0a9c4b88ab91a4525c61968cb1009220fc69f93951a7618b49c5927b1a864e7c39587190c720ea492e857f19b607b44b885e5108e1e342d183ef1a4d4e561968cb119b6219c1538d131a46012441f841b085234fc6958c8b0b1a4e2c01a927d00fa4c4e3c787970f26457c3b0918907fe028422c85e49a270cb46588cdb10ce0a9c55cc593007a46043cb87e7073a0f5c1ec93131a4d23763cb876101490cb619688dd1a86129c6918d130b2e34fc9c58ab91a761e4c8c48cdb0b2234ce31685e49a270cb446e8d43094e348c24f8b591a65237619693a919b600e443382a71a26237469b8ab90f2e1dc4293811891bb4e549d6869d11b94eb69ca832d0ac216642ca8d3b1a4634fc2488d2f275a2ae43cb87e719b600e48ed53ad87ae0f74693939d89720f4e02c83d291bb0cb40848867273a23729d5c0870b9610029cecb59272b4ea443382a71a26336c01c8ab90f2e1dc408c832d1a66127469193b32755344e1968cdb007204446898d330932127469b8d2315724ecc2cc80430f2e322c1d787611a56346e03e80a49a271a74196810910ce346c0a38d3326d6237669184911a5e4e9c16e432da7522ae43ca885110ce0a9c66d80390f2e1dc408e88dd272a350c6898d3f27161e4c8c4832d1a3e0d642f45395865a219c153939f0cd20d6468f4d1399b600e49d48867054e344c69b8ab90f2e1dc408e832d06de1bd468f8d1786960d645f648dd91ba336a689d3a919b600e443382a715721e5c3b893ad02392ae666d803910fb21f446ec5871a7521f666d8867054e460236ac7e707410d8e24f8666865b347c9ce810906de06e40e0836d10fa345c9db8c8b033205dc56d832b1a2608f443e8d1706da4e7408481b903824edc0cc836f191605dc56d832b065a0dc4569828319b634ec2c38867054e00e48c087950f9a0d8446e837315721e3c0f683631a7e4e2c36a878d0b3e16849ca53b790fa345c9dc832b276d4ee69ce886719b634ec2c382a7007246043ca87cd06de0db41ae8bd50222299a9dbc23b1a254ece2cc917690fb21f46a18cdb1a76219c16b93b2a76b108c060487d99b634ec2c38867054e4e7401c91810f2a21443cb8771021219749cf82e3274e34bc8ba849302ee21f464582411a7d4e7638c872710ce32c49da82db06e20db435084cd1a76350c9cf82d51a2e347c1848cdb0b0e0a9c1b793b71a260cac5d0939d14ce09040988c8b029a00d43ba91810f761e5417888510f9a1c1433392df06b94ede9cf8cdb10ce0a9c11d823d191634fc93e86d90cc94ed666d8d3b2767086c68d53b18e321c9c35153af88561faa9d6c17b1a3d4eae64581771a3d4e7e320939f1a2d4ea607880ef1a5e345c9d3c36f06e24e96083865905494e8e2e88608a743011c3f5539f86de0dc431d863f054a041c69746658f2a2144332538b8b8e4e2c689539d9a7e347c390836f0e320db46a186f90db22f6a9cdd1890bc50eae21583aaa733000c002822d229a0a2a9cbc7970ec202829cac24f0f5a21da9c9c64f053d4e461a58b66a71f4b6c052538d80f602929c5c36f06e6170c2e28239012e34aa9c4c6cf0cf14e1e19593858b8e47e29c1c75d0f2544a60cb9128902b20549ad53818c9a1bd433c4abf95822afc1a68acea6ff16641d6520d897248329b8c64701ea11ca9b6c0fd02514dae2cc8b5987e60eb2433c36f06e20db49b88cdb16b2345c14f81a326524dac3278d2f19622d446a18867063a4db29b7c66710a21e525acccdb06e20db49b793711a3e0dc41b68b5106de2d3c390871906560d341a58d1316b22af411e86fd0a662d4a9b8c37106da0c9c9b8537d8cce4dee43193758f3246029b8d37106da4dd468d537986222dba9bbc64d23dd4dd61888315148d4dce1b8836d064d4dc69b58d1706e20db466d936f85564db61938d1aa6d70dbc1b8829f2652193c6588d43059e336a9b4c37106e64d9e02b820ca65b0d5c434436786ce1ad441b4b5d836e06fc9964a0b94162da41a68b5c94170d441ab8bce940f282c2308455140d282e505845718614b4e32b92d2a6cb1ad43725363816a078c0cf536182e21b2c288521f8e66487a068c0d101a600ba9afc1590d6a0cca9aec6070df94d6e33f813705e14d662948184a6af164c1cf52b186a64ac2147d149005e0a3c181535585260d0a9a9c45b08a62c5257fc45515fd4d460bd817d1c354d3e0a084caa69b146c51e534b83b6053a080c105020207329a4c73725bd4d1e0ec83570e6a0c641bd52f786de05940e651a781ba186497b47c982ca0d12204c1670812144a157c6b30e76057c27a882310321f6c3e4886d06f2469c15786e2a68b149426d922aa687189406f844ea527036494953418286073299fc04902514cf68de8250a50b0784942533b82ca4842975c16525d51efe117834485df04dc33f81b10f7e0bba3c2c78526731de40a45331a66205ac14e5337847e0d12998c1a326620a7a99ac10f03a2060a999c6b30dc91dee3bd87bea663195c288532f808201aa996c0bf0331) (ReplayFast.packedGroup 6 0x349e36086f88cef19dc37c4d03812a025c1a24cfb8d224d3a66bc05907a9334e03e85c5229e0ffa1afd18106be1f2e3e58792997308cc0b6833e96a703d4158828b16a6460265ac039065603bc11687a122ba1ecc3c7828b0aaa4602656c03d0b260e825d4c593174700f48c04b538f5e1e3a5a7c1d525e11b5636a88248f6303d43238474845304ac11487b096531bd4405c5950cf11ec619682171b5108a6095832d04520a1610b8ca4845304ac5b38229198200e46b382b10482370c2c691810f1e45743d7937b01de0cb419585c7169e0a12114c03d0b261ec415382dd05c646043cb87e7045232e41d0849d0d3a35c2114c03d0b260a9c8c0878f0f5e4574594880b045208ec65a422986562d4c11482270ab6003c1454b538656090466985c716a608b4007828496a7080c196480b807a164c15391810f1e1ebc8ae832d01de202c19582850516156c5a7c2030451202e11d849d10152ca61538ab98b261ede01e8ab88f630dbc3d88b2919720ac45b0832b0f6d2ca61b7836d05922d845b7834b158e02fc5c047b18f6232e4253849d1af635c49e9869d1ac121762e385e88f630cb41b882b10f621edc253849d10ba0ba45d180bf16a521962ca938090bb08ec6ae8d4710171a746a847b78b2600f465a93c91a4e334c2e185630ae646043c9918923b217a49c48cd68f630ac4196836f06e20dcc405412b96ce338c6778c871752339c3d8812b195a1edc253849d10ca343a3dbcceb056633bc196836f06e20dcc3db8cdf10170cac5948203169d1ede67582b301de34fa095cb6719de321c5d487b119d6339c671837106da1edc15a8d0f0d3a33fc095880b04f60d245d7480b99de33ac15a8d0f0d3a33fc0958ceb0e420dbc38c836d17aa0d541ab8ae117da065c12086fc82570114241849519f6340c07e819702551ede1b78ceb16ce338c6778c8717521ec411d8cdf06560dc45a7832d06e6080c59447b199d6339c67182a70f6e32b416d8d0f0b1e19046f787b119be4f246938d0b0b8621723d8cce705b6343c6f7858f008a0a9c675872106de1c6419587b101da202c09281970df62fb2405c36f06da1b6c681819715c20d645ea47b18656190414587b50f621ebc405879f10b636326f7c045091e128467d8d0301fa45ea6c6c6690db21b6c6858d0323c233dc43384e509f211d467d47b799c604241718ce70f6e1274432c69d19fd1ede07782a70f6e156c2aa8e0526de33aa3dbcceb054e03bc69f8cdf065600ec14587b710c934fe9e48d271a16170c2c5936e90cb1fa44328e049753321c69f8ce3065a0ba4184836f06e233ac6c682dd0476337c1958ba9175a065c68182410dba342a69fcce3061233ac69f8d8d85520cb4174836f06e22d3c195823b19bd34fe33982de975b0dbc1b8836d17422ea41ac8ad097470dbc1b8836d169e2d441a58abc95ab2b545d6834b1745333e18482de96cf4e9c6678d8d19de321c67d8b67054e34fc68782d9195a37bc2488241195a33ac11d8cdf1a16171c9b7c03b06de0db41d087e90fc61dcc8c4811d0bd20d64994c35317a934fe6678c871c0a333c9d38cfb1b1a321c5b382a719de4ca469f8cad1bd245f467553299c0a15cc6938cdf0b8e4e9c67d848f0c7e0a9c675885d8db219a442e918923b12d9e9d3836f06e20a74994829f01da193c5b34cdba7b221342f44b679a1e33ec6778cad19d6336c5b38e058482342a66dc7210e32090437c4b67894e00ec1b7836d059a1b648be8b6716ea21841a58cda9bd34f644304d8d999e33bc2c28d06999f36fc6c693cd274e0cb40f78ccf1bd24dbc1968e05279e4f6e10a8d90a7b31f9c8bc53d7802e009406053d58742462c2f253d3842a0cb26f7c0ed1bdd4f4631f8666a6df0b3c9b78824a79f0dbc1b8864f05ae0a7a9b7c63f09264dba9bdc23b1a9545f6249863f22f93636196836f06e24ca416a8d8d1b2f08546c14d8d86e20dbc99482a7007a4dec6c64d2786de0dcc6934d8d865a08541b8836f26520b541538d3f0c7609e46cb866706e20dbc99482d5274e09e46cb848f1b194f3610b832c8dab1b543cb4867884a219a9e5c03f01d201aa9e4c36f06e6174c69353c786e60db413b484b8b8e212a9e2c4e70801467e8cf85e4a787051c08d53c1816e09da9dfc32b2731202621e91551012456a9dec80907fd4eee06791b2a77316141ce87e1276f1d2c2e053ad8c9a48228a8c6d722a1365e1b88d97227a35829d4c64d0af94e7e2b982389bdf03c41b78371274e0a943278deea72b01ec03e8d4b1a3e36ca3f9c7f30f154e2e533831114ad36fe6df85870b0a33ba6dfcdbf0b26341a8d8c56b0c110cb69b4832c9a7f0dbc1b880fb054934ee3ac809c9a6f007c0944d2f8f2e34ae3f3839c9a4f023411c4d2380f6028268fc36f06e6344e2ee80970471336e3b8811c9963172c1ff4c8b8ada0a924b8c583057625c23f8c7510fe125c6320836290fb202c3cb48678ba246c2196c32d1962344c691886700921fac1968cb11a26348c433927b12e21c8439587190b2e34ec31c8d3f0dee18b49ca8c6090cf344c6918cdb10ce00d4645842b1a7e16349c59395229e344c6918cdb10ce00d4645842b1a7e4e2c0e089710e42107c2898d2b000634dc1968cb107fe100421e84e71a4e34bc1f791ef0aca0eb2433cd131a4625c469b88671a7e))) (q (q (ReplayFast.packedGroup 6 0x35649c68ca68103020402683ff0aba004205dce07018a18fc05d858f07421f9442887e90ec6198c33380f3084a380c36c8daa884b33443678dfd152a0a9c212817500e510962168421194e346c6ef40f38a82151427385230dae377c70193e7084a174420c8ca700ea0292062ce070b1e0e843f288510a8615046f58395239a35dc99686410b1e031205dce070b1e0e843f288510a86150405d8deb072a47346bb864127e63344062c2bb0ccd02ee703858f07421f9442887df100e18fc238847501e202ec07980c50cc503ce38b872506121a8a062c0cd0266076c26a873324ee153a05dce070b1e0e843ef88070c7e11d40788cd101e603b400780cd08e204cc3d88d770fca21443f4876319061c5c39285410a8a314463281db09aa1a8c331830905aa14a40a5807302521dd405d8757194e031404f542b80b2474aa0cc4a7091e506466854298e3e1c5c2a084290df214d2a13c4e70dae31eaa0fc5430a8a507aa12d41707b6374aa11c5410dea10b429a5421885649eaa0fc05907de0f3aa05c09b0376070c2a0810902f2066c273848d1635500e21394018b2e4972996d3f319a14c362b9847ea2f3150458f851d18f52ace2a085451547025c2ee8418953f193c1514a5388362ada3b7c6cf0a7103369968df70a86138c0668ddf153e0fc46e940cda81603346f5876f261a294c39487170a82108431c8aa308ce2aca54fd40b019a37ac21e876f8a82151454f8467153503369868a5327e633440668ca708525084a018dc0819b150490a854308f24fcc668864d1c0e11ec6bb82bb01da159452980cd0d9e14e40ba932d1bee00cc08c876f0fca45e45ac8dc0a65b5074a0080cd2816507c2a08a530d9e14e40dd81c308ce4cb40cc9421a61a294c3948717085a18e4551532d8e4a133438b86a92816507ca0e80cd265a36aaa0fc541099e2a9a996c2db0612197438f81c308ce293c996835114f229b4191913d0685507626693f8a8334fcc6f554178a8615141eb93e095671154559530d819a1b3c5298a958a8214d2066c0cd261a294ca05871f0e2e150429a8a951522119c6f592150c9a1be255bc5410a8a104c20880150ac61faa519c455152d03369868a530e521c5c2a2941719a2033429986391546500c6e084290836329c6ef8ab7146605dc6d54ab7887a374ca0584cf08aa114c6fb83ed15152a8e2a28a9b08aa2aa2066d30d0a8a2a8c394871708aa18e455b40c9819203343a35417a61a502c2a093f31bd6505c55a84671555505e529853300e619cc38f87170df14c36529930d2832109c21694171b82329c29986f5006e4fcc0398e071bd60a9c2c7863f091e19a480683a0a833150454a930d28164fcc54884671bd54c36668941915323344a0c8a530dea381ca0e930d1b82129c548541d9b5633440dd81c3194e06640bb8a30a833294c213842d1b82329ca0b8533280636ac0bb8a34a82f294c2108ddf28161514551843d08a6374c54683f1238e37da529ca531bfa1504a0b483990721b82a0bc51b2831294e6fe854114a6505c55a51578a8615049f74a53a83606ec0e18dab14a65074a0f819f008a342415891571aed507ea0e941b00e5507638f87170dfa36ac6fe81bb038633440ce817b0c0e28c2a0dc71f0e2e19cc37d4a39947214742948ab4a833149455354178a322aaa529cdfd0a82294c28c8a4ea82b193c33c54138376070c0ce518d8a8215148e2841108264f9c65385c30ad6007470191d31ba60e242c5918d23e5502e394871728165034a08c5ff0c71503e1f893e0a81b150c2a28a9d08aa2abaa05c5431525502601e8d08a80f4f9c31c54058a8628442a1854508ae3122a01c4a70922381ca00d3f11bd54ffe050875d0e994ff639c8378a65b078439d86b30a360d5c99693eb90721b8a9f1d3eb27c60e5c65385430a8a322410b8c8d00ae499402093fb87ea01ba9fcc7170e4a1a829fbc0fd08fd4f8e6428ca727d6328424e803b27c616141cf87e90f3232546448ba385922e8a9f5d3eb194d4fce2a1854127e54fd62478c9ea7e3193490a53ed833214da9f5d3e30b0a150c2a093eb19264fb41538c89007a4fc464282db05aa32ac647864124ce123c64f93f381fa11e29f8cc95191200f49f882d71956129c1cf87e90f3220829f8c1090d3a0b8a9f6cc89007a32249f58c93192a4f8c2c285430a824fb464282c90d3a32ac25392670c7e190464f8c8f27df0e548e653eda7d6324c64a93e30b0a0104644869d195604a416580fd193e18fc2479266a7d7086c64453e99936499464653e78a8215149f2c5d108214f8e2a1854507ae0f7464d93e180b20f3a373c7330dcd4f7e58f93d58a362c6a9a9c6cb02e20d129a6c35906a6299a964c7350d664b2294ec5c50b164f5257fc06325392be69a98aff15f128e69a68a38a7bb1d0c35453d98b060d8a9e2c07d27894c4e03e85c526251d7e08e876f0ebd1db608e8475100e1db29e9c2f305394f363a186a127931c8c31c400d88e600341de5389a33a34ca9b7c4650a2e4dba9c0c2cd02ee45d29bdc6bf0a194dbe286934f89ce31428b6c2c902ee45b48c052f18ba210528bec685098545ee0f68824a29f177420b4e058e8618e26f7c07d0141363629a81670a7d35ee0b385149ae31a142714d5d80fa17141ff4d51859a45f40bb88610ee245d269fc2f30425) (ReplayFast.packedGroup 6 0x353410b821b1a4a361402b82f308e3095410641358916139c31f858307164f143fe875510a21d443c5866308e211d42cf85a10b461b443698135096d16de245863f0766201c42d86630db636722d3c2d50abb067c091454988224fe229dc5430a8a34d49328dce89df0104276c05700dd13a62a185451a8a49946eb44698a8615049fb43f981f60a8a0aec2b91ac902062088081006a3412040ce0127e6379c31f804d0b06377403e808109d211a4a008dbd091e150c2a08545189e314462383a108de0fe40ae87de89d34fcc6f3804d0e521c5c2a185411bfe18e43168c5d18b2119c62940819c02026c21a93f31bce37742748dbd0b2e02045ac8df28103121404044e981360e5c218446983da3412220c5430a8a16942d18d3924ca3742208c09b009a104422084ef09d236f4218846882bb457c1c5815d07fd11a601b804d0b0a4fc46f3807d0716150c2a0854508d2313c6288c4712d20e84236846f07f21f7c0aec7470f1a012c1da815c88d300dc026858527e2379c03e87290e2e150c24184ed1bfe11a4233862d0c723162234c5c50b0a0e2c2a1854112da315c200846922be1d543ef88470f160e742db85e489db4fc46f3865d0136177c29d84ed0a923412276c5430376070c276846718b61ccc36f8873105a490c0cf8b068a93026c2a1854118ae317c23481bb038615040cf8da716120d4c1ad8b53170a0b646ba453ba7e2379c2a085450bfa14ec2338c4b08aa317229dc5430a8a312422a8c5889d313bc03e853b0a92161401b84e907ce0e743f487630a4e0292274c09b09d115269f8809b0e3e06ec0e185411b72139c9b78527033e2c2229dc09b086113be9f8809b1bb237746da8489086213a60dd81c30a82314428e819f1609110693d93f1013610d49b5844109d237cc6f380811be6136c26784ef283e3742277c5430a8a10f454e40818a861514a0f80811ba113a69f884e90a8e3792275d41f1b9913a693d85410a8a139c257848109d2507c6e7843d0a4a118463785fb18d913a603e941f1b9e340421e803507fa149c4008763013d12be27385410a8a31942a3843d283e373a220cddb0a8e3772208d3f1013606ec0e18ccd198e066c66484e7082233542c085c5278a457c42391670dba32fa208c411084b05f465f44118a822c6c58485250c0e2c921dbc58703fd0ece27387b082bb16748e98dd0828b193c07d82d9054503ce6d082b11a5a362c6b682f32279033621093e68177115461e407f8a8210b437a853a809b01fc6fb804d0a8e37f2026c0cd00fe37dc05d804d1b824fc46f58a531bbe0214a0f8dd2810b12b421e808481934ecc0dd81c30a8249ec9f640858a861514041c4db18c50206256843d18c501fe0268dc126d602ea026cdab1a12164c01e80bb27e237ac02684831bee1a746c993af057a34bc8c0404d80fe5024026407f8b263422026c0bb27e237ac02680ed01e203d46688d7705b24c3a026c0f3275e0e7c3ef83b31ba602ec2a184cd100e4fc46f5838d0a8215140268c65130631cc23a80c9076a19143a3807f0102020c0428424810302ec9f88deb0a82150c63984af019a04cc2a28c6503b6320c3c484410a9221da03fc0cd0a82150c63981330a8a31940ed8c831bfa01fc3c488312492115c22a8c11144209d463c407f8a82151403c8085194e377c027c4232389013607993af073e1f7c1d98dd301764fc46f58541009a013c27584ef1bfa377c2ae918d0d9e14d2027c43d019a076c403874901764fc46f5838d1906377c5598d5903e2032403f84730ab218ec32383bd1aee0204322804f22c9020605d85430a2e146c28e8c77163219cc97082a301f6504a03fc38d08da0512026c0f3275e0e7c3ef83b31ba603340ed80bb0a8613343f1918922be1d243f493f11bd60e3464187290e2e15042a28c6312ea04cc257804d0e8e0eec03a815d0aae169c0408ddf156610642098d590ba201ec03f8e030c72329c0d88c67084618bc6fe84e9107502060ae80cd03b602ec9f88deb071a320c27684e700fa02046fe8ca70f12508c43b8e030e6e1ccc2f0404d81764fc46f585450a86318c257846d019a04cc4ba81db071a320c02683b70f1a170c2088789036220c441185c909ce17146fe854f1c061ccc37a8c688b931adc6418ddf09ea2acc2a48d590b9220ea208c5410a8a13ac2778dfd1bbe15742084425884a377a1fdc0510b520eea1d9d3af07e250620a2c5410a8a0ed41d987470f1a01d41fd85c30832377a079d3af073e37dc3f487630fbe201c05d93f11bd6033464187170a861c942a0854509aa318c4bf8c730d5250bc63b851b1bfa14d429c855d02ea03cc6ef814519a20b6ca1694251aee10fe3238472828b1acc39984d503b6201c1c680f1028a11cc06486430f1210fc43b542f819a13542a1880701764fc46f586731726509423986471aee50b4668810f1632150c0dd81c3033a14cc627542d81f64c3aa12c0bb27e237ac07680f1261e3342a0cc0cd0a86138c61a84d51bed4ebe2a183d7284a138c6fb532d808e165c9d74e07808e20fca1440bb8176370468dc7170e4a1a84062c54301892a563fd8d5c818b0fcc27140bb9c0e5064a048e070b1e0e843f28851018a18fc05d8667059a36aa079cab301e51576277815f1bbe2acc21084231ab2380c8f58ca6884b2acc6ac40f38846)) (q (ReplayFast.packedGroup 6 0x17a467285230f6105765598ce114a633c401b85810d6e171c03d803702b9198e36b866290770e1c250884b231647ca3fec4251a191d462a185450b4a168c3a84793a82e0f7466247918fd21b463b18d228c8b147463f442581022acc21284718136090a212c035009a161c21287e90d6e11c2212c541010215142e88419004a01d400a80cd006a01343b18799014a0edc15381750246109466644718a8202042a285d10832009403a801527ce1074066804d198636f423887610f2e0edc153812888e300d4052817d1b390fee21e83fa87fb4c64052415d8a8220ea040c64501020ff40ae84710f22171403e838b0da201342c093f30f261ff493e8217054e25fc617919312ea368a617c58109d22c6e8cc8983887a211c8af8d5c92eb07b431f897492ff17142c085b90bca21343b08def01c625a24bac58127111ff61fe815d0f221b44238804d0b024664423884d22be1f9c6ae86b7087a21dc678464581020ff40ae84710f22171403e86d1009a160404d85410f2619143fe86cf19a617a44268761014a05d429b8433087a21dea0f8cf48ffb02041fe815d08e201342c086d10f2201f42a0853902ea02943b1884f23311e4e2a087970f261d843fe4645809a11c43c885c50c8a026c43b843292d3010490d81288c8b16042a085370a6a05d43678645109e17a243bc47124fa0a9c02685810da207b43c885c500fa0e2c064859900e605d429980a50c8a19e43ac884f0c7617942dc878c8f231b44026847119f221dc3c880f324f91e46026855d0b021e5c3c887e70e9601044b48db50b32454c1eb896d8c5a17024b4c5810d6d21de0268de31b424fcc6ec863f0b021b648c982cb0cc920ee3f487e30ec61ff68c480a50bd21dbe0ba876e8da300d467c8035006e11c402686d119e111c623880351a1911c66f0804108e234dc026804100fa01a403780e301421d8c3f487fd1b8a20262c286b68ffb4fcc6f685430a8a507c1f98dd51bf2021421e84ad153911c603e838b27e637b402682a708e20b546868d7903da00d41db80f50f1e1e5c3a387610096010403480e301411d466ea92651a8111c615393f31bda01340e487251b2a1b4c16c8dad1a1a0c0c6bc81ed0b0e00d41db80f50c8e2d4c3c7874706561ebc0258d5b05120ba42388d408da71c5c39286a28da3507c67a85b787c220220aec08107fa500c026815d0c8616dc2c28cf08c8700dc67845b781020ff40ae85b70fd201343b186d128064fcc11e86428da3150437a853902ea029403e8cf88b6f0574a01804d0d6e33c20aec5b728064fcc02685410b0e00d40ae86f50a7205d432287e90d6e36d46b48d9d00fa0ac40529383076d1ade1f3839c8c8b00d43b18799014a0edc03e80f38436085c079415d806a01342c3940302ba378c6e4807d0d6e1fa43b180a101c6085c91e8d4482bb00d402685870b6e191435b87e90f320edc165815c8c8b01342c381ed0b6e500c6da8db9096e35a41c5864705720edc3c7878d0b9608f46a645b7a806013438f81c322ae03ec2db823d068a190c0f68587006a19143c787970fce1adc6da8dc91b7212dc6a6838b0c7e172c3c646b78e2e150c392839d0d420f5c2714645876e191410d8217054e36649e98d448c8b0edc10d8217054e0b2c14e8d8105e63482321c5430a8a33c46888cfd19f233841c38585006e18fc24783a103e2172c3ef878d0b9316942d18cdd24ca33d22dbc64f05b22ca22d3c3e9073916860f0873b06fe46bc9244411a6320e721fec081009a331c03e83fd0822330c2c2803707ba0e743ef915f087a35741ff8cd50b9608f465b446f8376070c2a093ec882301342a4843d07c210442138cd50b0218b46ae93b70ff110462a185451892307c1f98ccb099e311a1feccc5009a15142a1809fa4ca32cc10b8cae810301342088081199a331c04f93f907fa167c66243fd99b2333466184a10b0600dc1d087df22be01f4237843d07f911be2508583006e0e843f288510a8615042738cc9072a47342378cba8a93150c2a285a50b4632cc9328cc488df190433186db197d027e02687170e4a1a8404f8cc909ce0fcc09a941f198904d62a0854507c210f4617409fa42a15945ac40818822346c0408411009a15249f98135070e161401b809f08de37646f184890c7e0e843ef855d0f1a07b467c455d8a8615142d285a31a5a49946e5446f806e01342c2807d08de00dc24493c50fee0e82237c04d0b0a4fcc6f884a10b3e0e846e687df22be10f41ff409f810210442a48135006e01342c293f3013615042a2855b013e37646f884a107421f94428859f1b9a10c421e8c4b0a3644da04fc4110aba378c0408549026a00dc026858509120e843f288510ab6027c28d8662801b156c2ab800c876b11bc1da87468b3f150c2a2940e813f00dc2c2848907421f9442887e90ec61f7c403809b0a82151423a800f01da027c2188c4a8abb02042088549026a00dc026858509120e843ef88070ab6026c38b81bb03861c9427383b308ea03b42ae8d7d0082169c351409f8082199c153812302ea115c04f455d8ab610440408549026a122401b804d0b0a0e843ef880709ce11d407687e510a2026c0dd81c30082199c153855c826b04d46da44b78a8615142d285a31a4a49946d841359b924fcc6dc804d0b06320426685b71ad233c40f681350b96) (q (ReplayFast.packedGroup 6 0x312c3228cdd1a82120c620803d0c5a4a7469643638a9215bc38b872509d211a41b1859f0d4111a62a185410c7e190462591cd0aa10d8e67a81ed09d2160c2a4856d0ad6046c2e483630102027c32284691882312c6e5838d0f1a172c2e28d4f047e37521b1cd2909d233d416785830daa36c43a8853b06c6218c3cc85ba8dab00e40f684a70da91726694858310b60ecc16783630a761d446d884a70ccd16ee0f6882507651526a158cf50b7615442a4821b0b9120ce0788487278516eea158d2900ae072439282790b760c0c10945bba85634a490b92a919ea0ecc01c82b70b0e091469488330c8a09546a7807b23021e3c8ae87af0456156c2dd4833807e34a4220c05712e90ece6948081013e0eac322411b8b3a16942d1811b28560ecc22085510562367a220c59d0b4a168ca158549088217222a4d42b0a9115462a1854518ad12de89e8d188883046c2d183b3057a367a08dc5a30b4a167408d853b088212dc2a88d290ea30fcc02184ec8aa3150c2a283ed079911062d185a50ea215442538491088213a22a8c8670b46169408d853b0aa21a7427445bb85ce0bcc6b580ef051115463a8803b0aa215642dd47518b46169408d853b10ce15442ac809f07664fcc34e803d189613a424785bb8b76499a08dc725099a1c5c08d86a08a9334a402b8d3e8237168c2d2811b08834fc4625411b98b6150c2a4811b09aa2e4a08dc5490882316c43385a30b4a15642ce941f1a52485c02b8d3f05ce35ac1d980f505121ed43b8811b0102027c322927b247a02d4039411b8072046a2a4c44118b6219c2d185a50aa20b6c1d9854901e200e4a0f80431a52367c02b916d00d203a4322455d8e521c5c31c4441896e0fa462d88670b4616942a885590aae150463f84411902027c2ae83b305b61d4401e8b95106616e428d939b0fc532062a88559190131fe63f8c8181e200ec91a839f0fbe201c26a847298ff020404f864518df0b6c634c19700e5316e2d185a518b613a49f88c691896120c25b4c5b8b461694242849f18b6312a634c5a30b4a4fc462584870902020422093b30c89316e9f9809e98af35ac9328d189897150c2a28d3124ca37325c6c7170e4a4dac35148678b4a168c2e4821b076520ce2a8839c8b93150c2a28d8724ca34722aec5c901e60204026859d0b4a168c1d984e90c8a1574a158d288daf4fcc698455d809a150c2a29265047e168c6b582b90a82219c2ae85590aae353c0438d9f065608b49cc915d0f1e2082322c5430a8a4fa22e4c09f05aa03ec04085c927c64cfc64c45c985aa12be07d804502510ece2a185450b9103ce04f8081009a15049f980f319fa32244339421284633e46788d050b0a12241cc87df100e0ecc672809f028a0204644871f03864cda079c09f0dae03cc09a94230e3e070c6d382b1106635d209ac09f0102191465140f38dae013404f80810a8212bc2f08867171a04d40794b8da7e61c7c0e18da3056235bc419d337028904d604084af0bc2013404f8833171a30f42738547026a373a61ec5430a8a4f825c6c04507ea01644bac0e900d10236022871f038603ec0a2802f011a0d12419c4af0dae027c04085e1008a0a9c34e812901f61d3e3a782ab057a35923a7cd810562358a257c6d7013e4fcc040804924f61074a108c9d193e12bc153869d192604a415580fb191d1b5e04f93f30b2a0204026874f12ea191464c8c9f1946012493d841d22a632742738833087a1b5c64d4975a7e615044339421284636d46dc8dbd09ce20cc2a088671b6a150c2a2843d1b62499410b8d24906715042a28b8d0ce631942928c6e8e9f027c040804d27c6086c10b94230e9e0eac68e869d0a8e34d23c9c489269d1d3e1d58d388daf0fb4257cca1090212ba2f0d3e319310eae074923c813f02040268c85195e178466a858707564cb4661803d073a1f7c8af854110ce331c2a185450dae156c11f8cb7010e0ffc21e809f19890eae1eb87931986165c02383aa8daf15044338cc70716161c0f685490fbe1e342e5823f196d17860268caf0b0e020464285410a8a30f43a78cd90bc2331c8e2897f0846330c66683e7007a45422f0c74f19b225d461e804d195e161c0f68549010232141c58835231220cc3c98cc31c0e333436b862d0bc120ce65781ed0e9e01342c38c3d0a9233644ba838b10661ec63a5896c8e9f0204642804d0e9e1e4c3d8859919851d3e61e874e988315042a2808f083130f62e285c7198e2acc65b47b187ae1e4c661804722a51d3e3d885df195e0204642804d0e521c5c2a085450e9e330c9d98ccd12fe331c27386390c5a31b4620843d0a8e33141f68cca92ff15042a2841f23891d3e2c3803d0e9e0e724bac5430a8218fc3208cc927de32ea3f6c5c10b8a1fb2425c83d0b8120ee1f183dd1b751ff63a491a08c8b4f8ca018c988c874a041bd415d8c8a2c9a040c04d0a8215140408ab3084a057406693e70ba2107420c80750c8620ec6aa8d4d101235243f487630ff920ee2a085450ba2106400e801527ce10740268cf110121fa43b18d2301c601a23fec17d014905760ae8425195d1ec69f88cc882bb1ff42128081009a057468287b10a8e34023d8c04d156633840ae8d050f62031467847b18b8e01ec2c08387006e20ec68893f319fa12248f991eb0fbe1fa43f18329100e1d8c8c48145014a) (ReplayFast.packedGroup 6 0x18b463340858a8e0d8c1f1842501da12b429d8109010203cc651855d14a63274042940c8a770d8c0768547095a14ec2a18545013e0ecc2af842718c6157422a8c748abf027c1d984250a8e150c0dd81c31946066c58c81771b4d14ee06485430a8a31243948717087a11546ee940718b110ae2a18b06884b03b42cc93f1084a0d8c9d9842b2741137e2cc93a0885725fc39487170a86151421586390a8e379c6ee8dff087f18b421e84ad18d5109607693b312fe4fc423683630a8215146ed8df31bca139c996855d1bf218b421e8c6c81db03b4236836307620fd404f84ef00191006256937081db109423683631076003429d8401087e455c32784df01da03c467e821b1b1e0bcc2a4c2d70541137e8ab83b30b0a00ec1cf87e5102e0d8c91a85490592137c6d1454989be33f221fc36308da100429d8425076620ec2c2803b073e1f9440b8549246a10fc1d98363056e16ea2a4c0ed0a92157a2ddd3f109be35ba21fc36308da100421283b31076161401d839f0fbe201c67280ef27e210fa200c53b076610942c2846d06c620ec2008d7301de48d415b8d00880314ec21283b308da0d8c41d858522ae379468080f1080248d221fc2b719fa12b421f455f81e203bc6b745518a3a28822a4c5430a82193423f453b801a11b41b183b10a86150429d864d08fe005c02b93fa8a7711b429d8de501e21094006803b0766161423682ab194234048b68da48a770ecc236836310760ec41fa854309aa30d2212c425096f4fc46dc4425884a0d8c2368dbb095a0ecc41d8543186a0d8c1d883f4884b02042128c9888db11b429d84b701021a742128c92896f11b41d98425096e161c01c93f126d636e46ce8c9901e245b229dc21b096f4dac678446d86c616141ee842508da12dc10d8ced191202040198177076603c415f926e896f1a746748425192602040198585076611b4078916d1b0111b6212836307ba16149f88c9f010200cc1d9839f0fd21e64040858527e233f45d18da28883110467282c91ac9110615b82b319d9109600682ab807e1102025cc6708ae288a006c00d1a6a012c040809f191a33749f98d31055611b46a2848f091634947038d388557003469a804b013e02046468cdd05564fcc698858706c610946a2863f096e34941ee854924cd12de6a293f31a621c7c38b854112fe381c9968d2d1a72350437b942688db1a7410d8d1c85570aac6a282cb1a410aae0e487250d3a347418282ab096d012e0258d45084b003469a869d1a3a086c66e408da6f22d52025c3b306c6023469283dd0a9216141cf87e510a2012c698863f0cce0b34690408d801a34d49b5804b1a620ecc0068d3506c615146a285830c7e0f840468d2d087a0fcc615408d86c60e2408d8ab3156e345420e81f11a82171c9c4404b876600341b181c90a861c942a08545072a11948e6830727e2485423c86d30ae6009418484191a5a10f46318bc50cfe04dc40a84b4801b1094006846d1a490036212836307c6046c2c285490a76020404f8c8d19ba07b436b83890a8612b4241895d12be0e7c3ef8749100e00341de878d009618fc3238d45011a346229dc5490b0a10941b183e30a860ecc1cf87e510a214ec69884ad186914ee2a185410a75152601e8cdc8a770e548e693f11a3225c46a24425884a0d8c1d884cd07e910962128c8d0a8e34e49d98e06884b10940408109013614ec6a0842708dd14ee04083b306c6150c2ef941d27e234c42ae84ad09d318b463a446d8086133438b8725259a1a82234c1ed104a475c42b44258a8e34e2200c2c91b490ece21293f108020ecc24e84911bca1a7410d8d8e876710949f88401076636e42438dbb0d3a086c6c244258802161c0f683b306c60e2408d85430a8215142128d251b920b3c2498db9072a473423c92151ad203b4012801f0ada18ec2b984191b6a485c173821105121ecc2af82550b963532212c4010072161c1d9810906c6150c2a084a707ba48b46a28395239a11e490a8d7d01da007c2b6863b056e109414482e70425109669587b488030ecc2008cf1094e3442200c40127e233f2200c3b3092233c21d9c3b30aca166490a84011a22124c67e440186c60ecc2b292150b3210042cb942914a611b4249846887670d8c5ac83ad00860ecc41f917714a61094274849f090e11b49f8846889d3161c6ed8ca1163637e2236c587193e376458d8dec88d3378c6558c2f1c11109690c8d0119fa127c9f88d108803100470084931bcd1006252848d1be10ece1d993f10802380424f8df28803129424c8dfa87670ecc24c848d1bc90ece6f384871be50d8e2008d9f08020ecc3228cf508020d8c2a4856d0b0e10921d9c4010a9215ac6208cf51b96161c1208dd52332213c3cc83b300720b248c04425884a11a401c916d27e2312c24884871b6214ec34e8b8c88d3150c2a080ed01e211fc62544018a8615149328cdd06c64fc42a2854324ca507c692859f0a7611a404f849d0b0a00ec62580f1080203a4236440188d2027c62580f10a8a150c932941f1a4a167c29d849d187a0f5c2c2803b073e1f8c8c487df0a9215ac200846d8c8a45b4690440183da457c2c2838702363104696823b1a2a172c043878d080211b427394051a7210b48cc8d4088d315142a19265187a0f5ca0f8d250b3e14ec1b185490ad604249f9808101e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd341ac89baa55f1734304503d9d9e40f415b8f54a5430d445ec529f8c0615f294ec85f0dbd19de916802e8953044c33084a88cdf1c7433785fd0cee491294bc10708f928165068a04a4ff1c743919137851a44dc1a1527788c2301293ac71d0e2a1be2938d18f22e149be2e2919aa4cf006401380c09a87004c6a15249823e06626e0c71d0e46370270dce9b006a386a542c45b1509490e1a282a2a46b0a3465c522d8e561ca407f8d5ea43308cc04c4e038722380a90ac51d1805474e8e991f3961a47ae1a68adea3a7361c1a58be697d30d2c5f440fd81fa0492176c13105d92b761a68adca39b16ac1ea4f519d420aec7a851c58c9e0a82701c3931c06454606a844a95e745445b98bd9069e2bca8d7c2b91d9546660f081d703b628ba8c9c5d70471463628e8527186d45de2d583cca2cb15848b2516f983a2bcc1a98bd88cdf19bc9184dcd9bbe3732573c34906aa0d5c573516d980a11545fe51658ac6189a8a8d151159a0d2c5b2515186aa0d245724e038ade380a045c5d50829022604580890399451e009801501c144de0de8302a20705046ee8306a0b300940925053a2824d927cac51d02b645ba7a5c05502852a1622a8a849e930fcc2174d2b852a34aa66bccd707e91dee3bd935a9dfb080c9ad477b8ef64d2a762c56d0ae6189a0a5c1d106f61f543ec87790f02052a703c303060204f41084d518e66043c2948d509bfb37f41834dbd8a5636f2701c5750c4d37fe93a854e9bfb06f41a34dfb851a0d0a6fbc1f503f20c026a8c1d10a9e20ac41487790efe052e6a8814a8da718843694df3852a0d0a6f5c72b0e521c040924045808a04926f1c4c7098604fc1e84ddf872a0e442614ddd83f20e5432c857c9baf0b347d44dd385763d2a6e8c4db03b6044493b92429b9b452c2644dcb82ce11f26c2c4c91b0a130a6e0c515037a132a5c6c131171936f63718183a55e060a4aec95d21fa0f8486f4dad8a624a7a3bbc77702912d0622b8b409b57009400f80e09b4f05041834da5826e12d26cfcda51b3e2b326d2c10f02222e5a6cfc1131639351619186a2918f231c6a28d9f1f61368e42f86e69b4301642254d9f85760b3c7a74d9587b23e0a6c9c7330a4a153a42dc1e310b5363e407814e9b0f14a41ac80a69b0b04ec23e4513837a0c1a286c5130a1a05ac9044857a502215a6a2c8c71d3d23264648d449aef135463a43a1807a0e826b9c701028535be39587290e460c1c19b81cc8c87076408783550c8605326afc1030399356e0b8816908f935660a0830480d7007c0354d5586b221a26a9c81b0fa50626080847c830f061c0d281888cef1c7438a867682a31de40988148829b05440d3814c9aa306ac0c14d4f859e129c55c4b8f971e115c4f54d4980be084a6a2cf951d2e0aec7a44d41a31e0c1a69fc055099534f629686f69a6f018c1084c0b88a6302a69ac457181534ce0538c129a633bdc4af8f149a5f005400e806e9a5b1a742cd4c8f80ae015418340a7a49246bc64740a3814e000c0514d2b82ca0d0a694c2630c4d348607f82a09a3b078c0cc4d1b80b20f4268cc11d001e02925a9c64716a532d61598cb4855f0d5c1574b8d89ba2e3268ac58d2331198e2c486628b4f00dc2d34d09806a45b266ec5891aa133562c08d3299a7075c9ac4881a6d22202412c1d71049157e28e855e819316140644cd180664e02665c58b22cd331e2c09198998b148493f4c818b263202661c35326bd10262978408996f07549504cb38a5a4a5a653c52f2589324e1c391f2991f1cec1bc4c8d8a82451a641c00d1a79320601e839c98ff31fc6408939069623c2640c34d06b2236263fc92b12ae0d4c46d4c6d87c20f9c7bc47b78b26128c3db422b80f6171c1154c5b89f2105a62bc519262d312e0f193109883101c06c844a987b01042cc83ef22a530be02c83f1240d2e8e3489326943708bc9a94a079436281a5cac1670a212e3618a934a96ab1c8c38e865b24892c6e03083ce960f175420c4a1b88ba116c2298a1a959314bc23e4ab78b560f4202ec05d0399283622e84531419294e22e845b142925fe4bf8c3b09b62a324bfc4d909ba2aaa4b8c9711d8e0ac474d497185920acc7a540d383c6034c0e6495f8942129c787495d87b20f9c88148c991920ae415b8efc91933b141679052918f231c82c82cf1d91231e15c82b71e29219e196821727b5218e96982a290b7151406a81cc90af07640a5483b83ea0e442d991ba904b14742a74817918e23242be481589b6149c78347b58f6a20545b7810f14f1205608b8111148d1ed65178ac102262bba3a8c34906962b2236bc45515d91b562ee80970a6614c420b46d38c3a15f2322c73d0d4117260f291b8896f121c24f849d096e37222ddcb1108aa2c822afc15b085511b60eb81828857075c0c24425a7ea32621dac7db235103ce6f18ab31abd03b616782bb19c903261ee9270810b0d8c1c481bb038615042a2846d01da4fc4212808519423794040803302120ecc064819b1be605e4079842b0a76376c55984131aa601d40f880a516122c0c1da87588a77139c58440f3810237cc0bc87290e2e1514a058b0f1bb6107431c84551639032639487170a8a294c06484271bb603cc6fc4085884a03b49f883630e521c5c2a28547010a327c6f3808114a6032421383b31bb237b4079c639087a) (ReplayFast.packedGroup 6 0x1c7499054dba62649f295dc1712575536636186c70af9535e30c9160a9ab035422754d38092454aa68c7230886132aa67c0190056049282cc01520b1316e25c84f918b615cc23b54cd84aa34daa65c2691a6d532602187ea900b20143f754c78c6a1cb29cec3f12739531601a88209007200c3fc54c38c323812a60c7430d0a1a82a55c059295552fe00f8124a97b0fcc038484b8e92212aa5dc04307de4b3aa5cc5e5296f155c2e05167908e459aa5ac0e9018152ce00a8068a96350a409254af80b24f2aa56c08f005d52ae1f7806ea45f0e3c1d1922ea8e310743f542898c8e0a2260fc53328e1178e36c85890bc528165028457183d52a633586710da54ae61b886870e59453e2f792b88b67025c8a7406380c616caa53c6850d45528ea5182cf05723b0a29dc1790a7516ce2d983d0a94b1a3426454a39d2a0aec7a354a1a5a60a7a9bec59126f9527e32a86510e59527625084a71d3945068a086e2a93720143f146498c96192439654998d66147c36f5497823e0484930524f819e493a605c3591815525634186810af9523618e948ca53f17cc94f54938e8a0c942e454918d0a0efc8da81c5089d523e6f7812d1ab952369a59281a50246a2a45c6bf0d761c6c27086450ce236141e291ba8def1cf437b5489877e4d0aa43c027082d37d6335864499ff0cb467f82171be9521634284c8a9070d645a746438632190aa40c5d1083151fe2d7872ca2d7282c8b5547d886a10c4a3dc59722a551e61a8835717a945ae5fd834917c104668b58118a1d743dc24690eaa50f077494380e4a8ef193423b54758c9e0a92a39c06d00a6016422754718c0e1bfaa37c1b7037e02cc68e924902420342a36c71d0e2218e26a0c141174645c469b8d40a8d719cc37f4085810a0132235c38d07fe20043aa801108d61e2aa34cd8d1a3a14faa30c39128c14d5604b8d1326aa00ba5e9caed17a60d4c6064b27869a2c9a131c26315b1519e39b87331839519625392ec8eb71d6c051543fa73241dc1ec90808b4f16142d34cdd80663372a09c233287d34a62eb8d28a69f164ca094d2b8d8a34aa6d6c6bf1b5935663488d589a6f16cc69b44098d8e102296cc53325b134fe02c8d3ea30f427c8c38f5e9c07380c9a75463a8c6086c10c8f28a8c73e9410a9010a8c316ac2be545fa3160e623c8c7910739517610c821b1e553f9e7f382171ecd516e7f090a3042e3d82701c2731c0550a600b801f00dd380e38e87151c0650a2a2cd1930485515e6028be506962c2aa2acff31eea085c86a5103a20645c2a29c45b08a63132a28c019004201baa27d0cb07ce42ca88bc217222d491e9238ab921e12ade02c8ab6a89b304c26d8a7e9c07380c39193e2a89721fc5d5849d09063c12a24d0cb1fda085c7b7544795de14746084e038ce6181c1378e0306121c7438a86fb0a2e1334a185445808620fa6f5c0411bd5510e2cb83aca883053c9408376a68316ac2218d1a95b3015ca054abb95b2080c55d47fd8ffa1f7a59bd43502ee3aaa599cb33166e0d2c55d5117a22e124478a522da05e42bc2348ee09c0719cc07580e707e2019c032871d0e2a181c13486fb1c064d0416a8677246648b4225840f0a6d48b638e823d04d2380c03380eb00ca039c38a86fb268219dca1f922d1d8a0c84152543f82da0d12a1cc48f094e50e4a1ec2171e0550ee755821724a3494487e5407a872501c7515439891e129c74c4ff5a1ae3fd410b8f76a86f3fa47b48217216d4d06395872905c61c046f584e1064206349a04eab9d2a3aac10b8ef6a86b390c71582171ce550ce8918fad042e406a7fdcffb1f02085c87b54318b424ebaa17c5ad041d5096a12936e9aef35dc55484cf155d35de26d8d76a8572ec418a8a7ea85319cc37c4d298b5a34a2a13c5c50b8e4092a12c85926b144565428a8a97772eec6134cb1810e32c27a0c48709324452780c49f092e12147804f3b9e823cdc2478f3a824f049c978542389424742a10cc5308aa311a976cba90b2600f497654198b1e3ec2a0bced11dbe123c76a52c197524b04640535f85ca4d7c16f54138b1616147d7540f9d3e3e7e2488f9ea81b161c2c6859321f5502e2d68210a81316b412e8210a137502425384912135502683d849320e1501e2488fa0a80b115460453fb8c7e19a29fbc7f707fd4fd67be8e9509263e1a615cc3908aa30aa9f6c12505c54e6e1a5939aa7d3256c22d896ea7cf2fc418e8a82a7c719cc32253db8b1a16047d2467783f219da6f1cab71bc6007c23e53d38076129c8e852978cb24a5a9e2c48f15714f0e38e87150df94ebe602845b17e14e8628e8c50a73705645a7539987ce0f84836538998a6149c58553818e561ca48bbc10108f1378e39185ab1bc645da0c4c72b0e5206229bccf01091e3bd2605c15b0a3a11b25f9cc0b17e62fe2605c45b18154dbe39c837e9777115460f4bb7977611545db535f81f604925f9c45517e520560888814a6bb06f404c535b902612ca9acc7390c654d3e38a8723266f19cc35153278806112a944c7390c6621649445319816e10ca98bc22f0f91060e35a815903054c46359815b0a4613ca0c1c1830dc94b364dd8a02a5430d445e8528b86ae4a824f8c71d0e2a14cc9ae49bd8a564a2a4ddc9bb137a0d4c4f85053a0a60cd2917d22f0af92bd61a7835115e94b1601f80c09377)) (q (ReplayFast.packedGroup 6 0xe4c1ca89491df64aec496815906a611444a684cf0a9e20a43bf89bc88a30e541c983910d0a37042658ddf038a1384228893d08a6251277dc9490a5205d4367802d071e006c1c889510a7233144a686851bbe22fc09284e102223bec77a83d91279331629481d70e66133c66292f30a9d55461c883932aa1556e8a88944a5eb09a491045fb8bf611544aa48a79d823b323c3c78725e9228e0d991b89123228c293851911224c94453555983ca0e129bdc393072a4dea4dec9bd117d555e27095558d0a377a6dec1170cc236f2889d11309223c3aaa9c023003601ba992c1672649554630c8448aa9f1354aa786851301553e26684d51bbe2602aa6c4d529194e4632a8476a1b30d6455f4ae7957e2b9c9c84f758d7e11f27a9ceed1eea0b3c86c42b5856a0b2c76642b59ea63a8c15a8e8e9ea70acc1668f528a0b1cb428295108ddb1bcc376872caa9710848b0549ba936118aaa4cedb20ee124484b55478cea1a9aaa2c3050b5e1a441e9521982da4862aa1c34d26c9528e2d7868507a5360ea518d8282a305443ea4da38a5235541ac8da30fa54ea61c883c5275253822e6c5cd0b9e1cb2881c3c50d22440aaa0c5952a7f193433c553d9e1a3a6c15c8ec6aa7718142fa857c9477367c51d811714a952ce58e8c131b0e31f295bc73d0d5145bea598e9aa0a713e429c4bef8e6614a48294b278cea166a572d16f164e2b941ac8bee964f0d2c5934d8f8cfe04cc6c792b6aa73369c0839170aa6f1f8c8c485e6901f119c40755359efe3e6c2488e9aaa6704eca7055318c9a11f2a06c7230e2a1aa29a7d40d269e3e142c08f82aa5f19ac338857ca0a31d14828552d95020d445335309a61254b4770849b1ddd54b624e849f2171203e09984d5029e203c2594bdb86b62f6a73dcef9092e3bd26a5cd4b1cf6123c742552b812e10caa94c0370739549e1ea856b08315496a2f85e6aa471a1c1834f4f9d3e0acc7a7552180760e7253cd39514f1547e21093a2aa3b1bd4a7d551b88ae2a82a8cc6192399545e39e86f90e361912a8ac45516d9214e36f863390a618ca6d3c6911b4d360e6c18f86a4cb13e494b45e38bc64992a89c5d909fe105aa88d49f08f9543e31f937caa1b166433c550b8c9a412e27c847c9d830ae416582cf1d813b3676682b70592412a766ceef05623b32a84c15906a60612a83c5630ae619e256dc19d2766066255fcabf15ce2bd456d5505817e067aa81c73b1b855406214925ca9f34e1c158915d0f1e49f296ac54325a9342696982a48edb1594304455581e2342416485550ed9536e1f7937e8f130da40988788946728cc54754b3a966129424c8fa8a9673eb424f8fa2a83306f41a154178e6a056c2918b4ea72b4e541378461135937ce3628df2a72b09c455453738ac24c062b68678a52b1d142e4509b8e8a53e2849c3250ce61a9a828c3230d0e1aa264bc58d192d3b5e84d94169cfb0fcc9814dc7928224fc0174dc3829a0764980428981ea0a226dbc72315b20c126d9c5d1082d35ce6b981cc9b3707dc1214d978862520421c4d83a946414415b8ef899a30f9c6684d758b26161c83b4d678ec2028a6afc5852831104601b91da813b00dc208809c9a97120c24d8e7c99df00d48c093830139334620880a2998341cc84984911dad325e01a94da975b42ec21e90be96cf15dc2b486088bc745c48a242e9974634dc6ac428786e204e46af82298d0e0c0a113d2e9033100166cd9373054e33bc196836f06e600146a58d13047a08ec6d98dc3192e17142c6927d272a00d494a87970d9e1b643b08dc727ee0294660817506a60b6c16c8bad05d2360a002ccef065a00141958d67044e371c9e78d96844f00141958d6716ce33bc01a837106de4e946db9373065a20843cb877119a2330416a8d96800b4dcc677836f06e200146b393a516ce36dc01a822705aa4f3c1438cc11b8e1e5c3b88cd0844f33bc6cb832c800b33bc1968d97044e4dcc677837306da00144238287006a325c114824101d20b6c6e182771b8e171c31485e2850f4dcc1538cef1b7e4602002d373054e33bc3d78d750aa6156c8c080050515089e9b982a719de0cb43c7915d0f5e08546c18d750ab60a2c143800f0406089a6bac7af22ba4dcc15391f9045a08a400782db1aea0a2a9b9ccef065a4dcc6cb53f7806605dc0524e018ec6213c8ec4de786a62f426bac6411b8d0ba61748d669a0b2c142948c54801b00346824d39a5b64e321d5c1f100f61d1a006c04d001a085c01c83ab1a71333600e94b299474fdc640400d809a085c042800d1c0235d41d583b3059e4df21d5cccd01020eac6514d758c8218fc6ba91571bcd487e2cb93a2808f107c02380c0903714a40eb921e8e0b146462b92f324991c0e28f924c895f4cec0b29201095e067225ac7050e06119c25a84f31023206c40854ff86e6188c39654fd83c602cc0cf416b82de05aaa56c03f295950463a19410a9f7165430454f986461722a71c3bf29c553de325864d172953ce0b892bb08f653caa7ac17129e71b2c1a1437d90ea1f6c1be51b58d0a13848da54f1a9920fd2a77c0bd086553b62cc83a6a9d718841e4844ea9d3063409254e78842521aa72c0e9086105ae0b5802ea9c7131426181c50e46113a963d2c706f5521ea43857ca9c31a1426354df8782188422754dd8e2a1a82990c4490896) (q (ReplayFast.packedGroup 6 0x1e9440c924f235a250c1fb91608a2707e40fa81f706820cfc38d85128c6718cc99948ff817e079497244718bbe11c247ed463230d23e6a4981f9064a533c16e48f7864223d60fc81f5051523ce4b2845512dd234e45e84d51295233644e889b0696223a45dcfe5214e22de10b8f6490b34d6442c93fc91673f7c10b909e916322c4475851911cd22c628e852713091dde3bb8269122522be0748b59086522a60e282649023204492647778eee008400c827300d121d605f85ff1b351dde3bb88d310ea22a460f88fc8eef22a445988f710ea234447c89030e7207e40ea877706960b8c16f8109061222ba3bbc8f30eee22a445988f711a223e4479835503aa240c39c88b1115f0dec3ec878124ae145c454887512361bfa454c87511a223e448388a911a60d6445b88f312421f643e887810f8622bc480856711ee330c45d88c582120aec46248af91a223e40ad8523137a22ba45bc9071152234c43a81f9119a0b8c45b82de919b21d40fc8cce915321d40fc88a906122334458c8d111f20c6445748a9920e247c47b86b511a223e41a689030e72241445788ff03b221a43e9885f0a4a1b9243ac8d111f222a4483887506b20d34469891f11ed21d648188a9120e197446888f90e7222c4469891f11ee241435a86e110ea1f6c9fe88d111f207e40fa8309115e0c4c14588f4916322a4483865d11a223e44588901128224f2458c8d111f2240c45489070cba1ce42b388f70d6a22c4874494190ea1f6c65b493d8a462532490c8d111f24d1c457491f83f207dc46f48a983ee2484454891e924f181c05f8d9a9243234413b491f8486246e30388fc9227008400c8068920b07dc2ef8243017e23f2477c32303f207d418082ff0e264bba468c021003209bc03448cd85be23ca3bbc10f115d07460e8877721b123160fc8ecd1eed159e0b8856691770d6429481d721b2302c23688f71202054c2b348b78a52075c08481f7064a23e46aa87d90f02436460588f726a62402459c1f903ee48a2458c52b11fd22a605b826911f9229630f826491470e543538687064d226638d871311460d0a449c297068d224600d874324b5223634986990e5921fe25184912129215e23089e4902f1c8ca6e47bb8d0616d23bdc989123e23fc8d989468eeb2de422e89e4805b2eac43f893d005901b6021806c8af31cd49f583788aeb0d5c586456f86a62dd22b3c1f903ee1b2c1a3455583aa074c44e43938a521b921c7c5150a1e1afc29f427582ee155209bc4cb09c5006e2b3801b04ea25042b3801b026e22cc4aa838f0726168428b845529ca259a2b3c26f24410e467ac843d1eb509d609b88b312aa1684230889084db3b6c3168edc826f246c1c888b312aa1dd4aa9955704da4bd400d827511322294449888d026e080c3bd426daaae488413688b312aa07848d487d50ef21ef42b38921254622da2b3c8b30af2159c2ba856f0f76205c77e88b08f7722cc4aa92e68eeb1dd44b0891b117622a23bac391124e22cc4aa95571322233433f813726961dd43dd82f104064bd448243958e861a821c8c8d1118a0c8c00d832107220e5467d88cd1322244c09988b312aa26340898857235123161c8839519f622cc4aa88c511a223344c88133131a1cec2d08dd10a2e146447793251329234613992209123145c44848bb87220e4c45d48c5a4aa006a461c67f1b4922ee8a8897a9167488497988b3116e0c4478648b39e1a1a1c979830912aa2504461831704da22cc92f9335096a231446892731175230e97988c308aa2332939c34d24e5079e3a281e723714bce910826f25e54cd639e9336a5e70c7400d52558e8a4bd492a52ef836a46e294ed15f196149568dc81b524be45363438304a2231ccc2a7510183b24dba6d2c4671b4925ee229845b12f543a69f58cb6a1bb0a3416e50d986a64952786c26f00353bee0d983449bbf02fc0d04dc7a53a20a26e0c48721d12b9e2408ef093030d64a0b40f58c8e03d24acc3eb21b925564ac84cd2aaa26042bc85670aea15bc4aa49bd86b24cd4977934692b3133caa788c492ab136c40b4951806a543a4a6c6b30e6a1b8a4a4c07d0b9608b24a2c1c30e5924b616d812885171a1c18040f581ea0cac145914d23c1246e071922091f711648cb47f787b210f4a9487f71ab9237e0b2833e917f0f641f39100913f0b2c1648f0c8f0f436457345fb8e663e5225ac28d06020bfc38d941888a3076418e936e805b3c34248911080531c6c37c4023837a04a468e401b913e11444ac92f511f60dac016802300520e3c00d8393128225140678dc7137a254449688df03ae17ec25a8433129a026c48d89490f0e22fa496c95500520e3c29980b51b2d12d64a8892d104e12d24a8c45112b2008c00d802d0052227c4a08dc712aa25441c785170a3a365c05a88de896b22fc26a81330046006c01680291b8e26f4228895912aa25442a784b5129124b6011801b005a00a444f89411b8e26f497a88fb128a033c1b5892d0ead26f6228895912aa254444f815302b6237c299936292ab14b49bd494187220e4c8a8492d826622fa44fc92d113d24f6266944a925b118422b89552aa22512228c941125a255422888df071e0e4caa8894508ae227c05a85ff086524b6496839107261154aad492d88c2227a48dc391072a33ec48d8131117d114629481d70e66) (ReplayFast.packedGroup 6 0x14a41c986e30bbe090c2368471121a0ae43d044718eee07d447b891904063fac7f78423127d11b632e81f902120aec171890c866b2344003817518fe0ed43c083350f861f444368cb703ee24ac35a873319a611c41c943358f9e1e04468800702ea31fc1da8777048a15a42bb81eb03ea07dc37388891256330c19a852919a6088c23691ad0136144c01980ef129e090c13b860912a6038c22a8d2312861d642018747040a3faa373c78103f207dc65b87d310be13d42948cd308da026c08482430bbe1b9c32e87ad85c6242c76088c51e8913d629484f48f43048c74947898e6218ca3c1c777048a07dc9e082428c1f2d9c2b3c0e9048514f629589468a2723440fb809b048613de2ff893e89eb32dc3e9885f0e6a05640fb954308e22d3a1dac8d1030b255c39d88cf063a4b7c4c741818bfe25ca003c8d103f207dc2b38341067e144c356815302ca06044ab8929132e23c41888007030a147427a4185876a208a003c7770302144c494820311a2255c0fc81f7067e05944788567132e0ca42b481f507ee001c12184f706aa245428e8783030a3cac490915d108e332c790950127660b8a0c2c78303f207dc2b383290af615a40fa81851f821e2432e82e32a0247bc7dd93c51f7d13de0fa81f71f723c7c7f98185a3c216348ae9166800f0ca40c08513125207dc1fb8777040623440fa8241000e3ee478f8e4123c247dc27b40078302144c49481f903ee0cfc0b288f104820fdc3bb820311a2255c0fa8355000e3c6471d817d09ee3f043b088530f2e2ea47dd4007830223444ab81f903ee0cfc0b288f106aa24541948513125209041fb877704060c440fa91e10b96021c3d18761000e061427b8e3d1c7e394465a82db1c1913de01a893d12e506160fa8e231e3a3cc40bb82db1d19001e19491e122ba1e3c3d087b30f461d840c088d112ae07e40fb833f02ca23c41aa8513125209041fb87770406159c0fa81851e36388c003817d127a14f448f418583f207d44108007006a38f20c0c1f903ee0cfc0b281530a2623443bb8185120e080c0c088db062213dc307824103f207dc1a0871d067e059446888db0e6a0fdc1ab88d50ace06fc48087ad0eee23741bf87d10f4a493c8b088e491bb0774481888e8f5b07e40fa81f71f9e3f047958fe10f06171c04386d9196a406c16d8eb08c1f159c30788ea89ef23440fc81f7067e05940c28513120e060446d83110eee159c475820302a60d043568329048613dc1fb860f8a361f746a9929889ef236c1ab88d503f207d40fb84f71c4638f471d8e47128238fc2e580870f42457465a87b30f1e383416d8e51000e208227bc8db06ae1ddc47581f903ea07dc47d8921006a23747de8fcd00f647e42a9860f16a633bc27b886f0f5a208a46ec03503ea07dc8f0807d12023f044298fbb11ba2ea2480c90111d524860fa81f71e32478479248fb91d607d43d1876111f6214c49089011e55248601a893d11c523ee8ae878f0f461d840fa88fb17520edc7fe48fb83ea07dc78c881f1e41214e00c883e903f00dc9c641818eee23440fc81f7067e05940c28513120e080c1a086ad0ace0ca40fa835906b6253c291818111f6090c40f892110a63c647928e2323c224fc3d184270ec23c8401b893c90a70d6c0fc81f503ee214c71e8e3b1c8e25042e5808722ba32d43c78e0d1752500c721485386b20d6c3bb8035127e17fc49e89530ec218343988797076e2084429494183ea07dc71d91e11c8d24f63bb824503ea07dc2ff827701c6348c050807d1f79248600d857b0ad215dc2b894e6903f07dc1ac8567129e148c1ad877703f20cfc0b28513120e080c19481f51f823cac725807b006a247c3c7879722ba1d844a491f9235a183c40f87a910de028248fc1f51e56392c1db901691f709043c1c567065207e42b481f503ee3cbc7e88fc320321e0c80385cb010e478465a915d1d6a1e3ca808ba91ffd06062b388d106b2253c291835b0a2607e40fb833f02ca241c2ef86d904861e240c08555016e24fa3c4c567065215ec0fc802b03ea07dc78c8fb51f823f142c693b31f7600f45a9847d1f7d060646881f70bbe090c2b3832903ea06047958f3127663c842c587831e4a478449f887122ba4c6442388fb11391e0e00d857b0ad215dc2b887828303006c2e381f70bbe090c04d8567065215ec0fc85690aee07d42b8858d03023f3c7e993b31f962ea43c7915d23c23f343c1c423290d06062b388d1129e07e40fb833f02a60d0435683290eee246c27988230f06060465a80c70f1222f248dc647277e2d4a483c91906b2235a0c2c8d10eee241c1018184920f07e40fb833f02ca0d0435685130ace2464491890711ad06160fa851311a20614153830d064e3f52483c1d50a46505c23892ca830b2344194856703f207dc19f816503ea3ee40a98777030a236c475873506220de43ec87d10f9e1e94927890110e24a62480c51f11cd06160fa8f1f03ee3ee40fc83410d5a0ca446881851fe624047f78905127e10842138feb1fd247848eb8ba8920b075496549018ace24020c2c567030a2406295852313090616468856703f207dc19f85df0486026c0a98185129e1cd4a41418583ea3fbc468856703f207dc19f81650bbe090c480809b02a606142aa8903816e14f2480c09b282e07dc0fc833f037e0d0438e87770efa)))) (q (q (ReplayFast.packedGroup 6 0x24d422b8cb31261061e0fc81f7000e48a4497815911c5048e4778777035e030c091889d04e60612091c777035e030c4778123111e09cc0c341238eee06040d792850fb21e043e8873b048e031c06580c3035205fc0fa81810eee091c0fc8fc9049607dc003922906d609140158571003224bc19888370cf6381c19081231182243c0878ea882ff07d478f81f91f92001c36781eb03ee181c1218ff3013602dc2e3858d02fe220c2f480ef007246243a641af91de07e40fa80070eee0dac12281f7043a09dc39f85fd0486026c1c981af076a075c1698756876b07e40fa8da711b623a491584d5115906be3be87d1085606ba1c9c0070a2e1bf435f88b0843b23bc0fc81f5000e1ddc1b5821d0c0e24fc0f092850fb206c4169c12f2a4508760fb8566835f4a1446d418191a206020c1c8f911ae0d3c48441818302060c0c2c185127d060e003873f04e617f444e8457239e250a0c0c18103f207dc003922903060d2c0d7873f04e617f44668457239e23920d7c18103060d2c0c3c8e3030b055c003418383ee3cd40fa8fb9042e40ca0c0c1810eee091413b81f903ee001c914889b0e7e17f422b91cf126106060fc81f7000e48a4139892f02af181c3c1411584061dda003c1870302045400388d102ae05d463f818504e60e2c3bb81eb0f06177c10e892b12a61ad40ac860d0e62060c2728523076a4ccc0d785bd0b7221cc43685cb0f9e1f0c2798cc30c8e115441a87fb1961060e071852903ae2fbc0c192b1275600cc3688800843b1e0c2ef8cb70fa6217c39a83930a521ad410e418591a206140abc187030204541fb800711a2055c4ab893911e209cc19a8999132e263c22a897d08b645444b183bf13261c1446741578302061c08a83f7000e23440ab8c7f066a09cc169894f128e11c44a981f508aa116c4a1893b22a222f41d883f1077e136c4a59463101d0b4e1a689350a3608720abc181030e02dc08a83f7000e234413987830bbe0b4c19a8157125624d435981e108da4b2a1dac77712a6253c306878882af1ad419a82730f06177c00c83b502ae0784965851728f9055e3bb8953129e24ec306873102ae16fc31943b5876a11c60f081db11790ed635a87830bbe0ed44a9873102ae4d9422a8873128620b48a89111077e234a1dac1f50f06177c3bb82450056006439a92cb250a145c3e992410862217c1f983ef0dc251240949151092e23dc4bb80cf0ef50b4e46882730f06177c0fa88db11b223b435a81e12596116c28b854711c210c41f99448830f060400388d10eee09140fb827710ea17fc63f82430136061c46d88f1111e1cd40619286845b1f643b580e4830f001c3bb824511a209dc0c0887503ee17fc121809b18fe15540c389391156056406180e511a2255c0fc87670ed21dfc3eb817f06ee0424184831705ba24520c3c8d1000e06040c38777113a030c4958555048a07dc13b85ff0486026c07287670efe14f4a84418791a215540038777048a09dc0c0887503ee17fc121809b18fe32dc3ec876b09ea0b4c44d4181922609cc4688777048a09dc0fb860e822b001c08a818711a231fc3bb82450302145c1da827729fa059c236834d045911b649c851b12690ed64688c7f10ea11c44b94181830e234463f81f7076a21d42368243030211c61a6892e88db25cc1a68154876b061c4688777048a09dc4688c7f0ad215dc0fb80b30486182419a83b5043b087449943b5869a0d244cb8915069a1ae495588230fb61f7447b8928843b22e418e84db0b41061e4688c7f03f215a42bb81f712ae24ac35a83510e66055c486821d0486177c0c382730c12251c19a894f2556207440c877910da1b7c32e82e305be042418488bd09b6053219ac1670a5e53f20c3c777048a13dc13b4115822a001c468818712ae236c495833502af1ddc12285170a36253c49f816710ea055a19ac8d112ae1ccc35a81f503ee087412185df26ca21cc3e792ab129e081c468852f127d087605f893e830f04540c388f1066a087494287d710aa07843bb81f704860ed40c089990c1a177c2b481f51332547c9448feb042e3db21dac1f70486177c3bb81f51fde3dc481889130492085c139935913310cd628b891329fa059c116c9970a32263a10ec0bf12e5061e08a92850fa6217c0c3821d045a02fc292896a843b045494287d310be061c10e822d8a4a239a10ec1f70486045494287d310be061c28b87d50f3607e42b4857703ea44ec489827329fa1824a91816701c61ddc0fa822d066a080c78f8feb1c8200d420e821d1fd2161c66843358a36248a116c31d062222d20c3c735022a001c0c386e50dc607dc2ef824303c24a143ec876b045a0cd405b88e2866b026c3bb888f05a7030c072422d83ee177c12180bf045a19740fc819705c6243c330896a845b07d4103cfef1ee2081610b90d0830f23443bb82450d661ad449a88d902ce24bc43a852f02af4d8c13b4155817e24ba08ac00711a21ddc0f5817518fe0ed419a81ad02b2055c0aa892b110e32dc29487d50fb21f443e987b90f021e9442f81870e161ac4357825304a2080c1038205045a245c3d1879f11ea23dc3a988350612242c0fd865f022a0b4a0c3c73503f207dc48286e30bbe1974121809b030e04243d6433591a2001c0ba8c7f076a00ac0fb8019066a1f1c3ec8873196e24ac35a8cc30e66) (ReplayFast.packedGroup 6 0xb3c8d745f78bda17dc21547838c0e51aa3c0c5f10c02197a041c4d508aa020a3bec4cd0efa115455484cf29c22aba3bec4cd1536133ca708a9c8ef700fc982476b8cea19b421547699a6e2e8a3b3c0fb05b204a2239c0f1092211ca3b2d35305491a26344813b09891d5e35f8d3c8e8f3c1c8938ef480c314bc0b3874680bb018402e46cb82e21b2c6fd47538abe066a3a6c67b03351d1e0f1920e85773ddc15d8f4485db1f143de82ec8e1f0374017470b817202b423640b5816a3472344c4c317461a24150470784d6344a382c7f307751b9e35f86f88dcb163c6f486668dc71c8c38a86a28dc316aca3f46df9022230a00dc01b26a91b4e00d952e8da3006ca9d46b980364a7a357c01b295919f600d94d882d7006c0b542278036089a33dc01b25d119de00d946e8cdf006ca45465f80365252319c01b292d184e00d92bc8c23006ca54460f8036453a2dec01b0ced16e600d866e8afb006c369457b80362d522bbc01b1895034600d80d0851f006c1474571803647ea2afc01b2615155600d92448a7b006c8ea453180364562289c01b238113de00d91ba89eb006c8b1447180364522236c01b229500be00d802e8857006c2be435186a24caa1dad1812706348a1c9c73f25fd0cc642485c0865f100c0ab42ef87ce54a2175cedb055f085c748428383b25102140c1131d210026004843284a700dc1cd424b865a341c10c8ce684931a1427093dc848f38fc10b8e60845b07044a2422583f207d4a9142238b161fda10ec041125907ae1ba8786835f0354aa541a9941a28120c3c4e1292106160b488928307164c6af4047811e011a0c0c41d243d05fe3408df482c31ceca33415f803609143bb926082ab0d6c6a8412386d20bba065c51b055d009e24f8f4080470d2457a401982c24922004c4390a5e1062003c12302aa001c00485fd04e609c40fb824301361ddc450893f0186077c11692848013002401380b300320554065891c803300240fc802b03ea0064343828b060e0c8401140cb81961ddc0bf8223004e038c091800902ea07e42b481f5003202cc0aa82031f923c7c720827b19de164c0af417f82461ddc0fa81f704063ee2013c009004e426c0aa891d004e055447c890f0196048c3bb81f903ea09ec1018fc882ab00244938006819707dc0fc8007245200240aa81f903ee001c91480cb0485048e4898123000e07dc00480b30486181c139826f03f248a449f892f0692243c70188f302af03548b041238036001c0fb80090166090c303857b0ad215dc2b89139290e045629894fc818f07743b287690f4a1f5c437870706fd009e3bb824504ed0026063826f001207e40fb80072452009c2308114804f031c013800903f207dc0039229126e23b41a78186822b226c447834f11f22252063c0c7001207e40fb80072452009c4a98115048624fc05b8122822b181c49f40c7801207e40fb80072452031c121860711c60d2c49740c783f207dc00392290012009c063834b126e0454091c461119904560fc81f7000e48a405b892e818f07e40fb800724520024013811511d9009e063800903f207dc003922904e217f41398243119a026c01381dd0eee030c11687dc804f09cc0fb80070bfa090c93382710c52031c004818103f248a43678777004e07d446d892b06560d3c1018fd11e36179c423884f22be1e645d48fcb008e10a47e68fcf0a3a4eaa063c00903f207dc0039229018e048c13885fd1232236c4958243069e243419081f90056011416e4123818e061400481f903ee001c91488ef0306245a08ac46111c602dc46640cb8c0e24ba063c1f7000e00240fc9229018e236446b834911ee2352063c1f7000e00240fc922906960d5448b88f7121500260fc81f7000e48a40918009122e235c06389190e76032c39f85fd0486026c9cd85170a3a1bf435f89228197001c0ab891c818f09bc138889708c22492004c21d030207e40fb80072452002446c8115018e24ac13782711136118449b40c78eee080c0fc81f7000e48a43bb928505a61f6449781ad0186032c063878102fd04560fc81f7000e48a446c81810eee07d43068613049224dc49882710bfa09cc4958243250a026c93387d90f0221c42af8feb080624d2004c21d0302001c367877706d607e40f581f5044a04547e48f1f065e0a0c13d81af0c1a184412581a9250a1f640d88131119617f47f9858d0bd2466c427800926e906a60d481f51e3e001c36781eb04e217f444482471fe506be0fc81f5022a3f2413d818106620cbc3bb8225043a0dac140839304a61eac17581b1035e04c413888bc85d71eac3d481b105d61c3a1c9c0070eee030c1c98607127e09bc450439383ea1ddc0c080cf1e3e001c367802703ee090c7f9858d0bd2211c427915f0f3232c45d48feb1fd203a4023428183f207d408a8fc905020a0c0c08331065e1ddc111822506d61cec94282d30fb21f4406180cb0f0220dc33e83931fe607d478f858d043a060400386cf03d6466c442817f11150e4e0fa8f1f000e07ac30382411c8200d444593fe85a74a148de8252848f16348cd421d83c2077c0eb88db04de223a0d7c73b0e6e06a64a9818791f224420afc7eb1fd1048e0fc81f7000e48a40918153030e181c12180b703522364447815f08ae23ac65988e48353054c0fc81f7000e48a40ac815b1136)) (q (ReplayFast.packedGroup 6 0x3b402683e719f20e643ef87e50e92457c42880f306c6021421e8d110192199a079c011009a0f9c06283990fca2144392809f01da08fc006821919d231bc9e88d10819b07c464440c98ab615641ff800b07750316008803b047e003402688090fc646240628ab3019a032410b80110b0a338408d8d0c8193031411f800d019a0fdc008803b009a20243f191890b0a02140648e0901e6046e3169190819301341d98363019208fc00680c5019a004401d804d10121f843a58585023604d407685c10dca18b43208820818b004401d804d10121f843a58585023604d4062811d12da378208ec0c5002200ec02688090fc21d2c2c2811b026a1704008803b009a20243ef8749023604d4076862d1a1a085c1b18085076610f470483bb0dca002c2ad8ca2818b10fc23580110076013440487df0e9204d41cb80ed047e003423783fb19ea167c68084b7091e344406280f1023a05d403f85e102ee33b2247c0110076013440487e510a203b440093d888df004409a80ed010a21d4688446b802200ec02688090fd21e64433443f809a33e410b804d076607c600880ed157104d600883e700990326008848f0b0a03243f487e50ee6214400884a7007603b411f800d0a8245d43b793fa818b01349f88085042e33f2008c0c500224fe2062c0c5026906ee9cb83b6826b08fc00681bb026a10b464c804d19e211ac6dd859f1b6207c46da843d01da08f41db8d4d253a1e3a09ac1bb026a090464c4135847e003404d8135021211ba0ddc46b1b76167c6d881f11b6a10f40dd80111b921f1c6e28589045610fa0d4c273035110fe39487170a8a013431c83e1087d08ae2e2843d0e521c5c2a283d7009a18e408d862d12f21e2c382875500160ffa0f8cab31a9a08fc00680cd1b8a171c0088dc903e2211c44341f19566353411f800d019a37142e380111b9216240f8804f193211ac6dd859f1b6206ec3e3915d0f1a08ac2ce85a9048a4aa469244eba4fa00d49cb446b8022507221fc62d18610046008804d010a085c6784011847e00349f8854526d6507c02193b30b3220fc8a983af07ae0134042855d023607bc21f8081006613ac0088dcf1bf2376c02885c50b0218b403e843d08d6319a275c4eb1bb237b41fd843d152a1fba008c23f001a507c021883f009a15742a180111baa0e363168d76802308fc00693f126d6507c9d98043107e16641d7804d22a6157421f8081090e03c41c68033010a07bc1eb80ed0a86151441a8051095a220c3fa801118c62e4c3ee877300fa0b5c4198d8a887f150c2a28ca11952327464f843f1935221e8ec8d9c90ef29e4555834d14d921d640093d2809f08fc00685410a8a013a433c0ed17511ec612a82428e4b33f49f98cae8b77133c26d8a8888832fdc26a8a7287d330d426a8a868393133c52841c381de04720ddc387071236c2076c725010a013410b81c90e4a1a74680844119ca193c153887501da33f4026823f001a2ca40dd8cf107d21ec20ddc10919da08fc00687290e2e150c0dd81c30a8a4ecc56d8877191212b431c81770b751ec6686858119fa1a746808487023633c401d839f0e9f1ec43f047258e4a34446d782c9088235f466c80fb054e08fc0069129010232aa392c7250882359467682cf197e03ec153823f001a02048948c948e4b1104153823f001a0b2c1668ce5195e03ec0409129191103b623293f127e603b20e4c74f039236646c082cb19d107263a784411ac60724392808504020c1489e886688830a9c22082b3056221d611f800d013e02046348c88888309e42208874910b121c441c3e30fe121d61538cbf047e00340408c6919291d3e3a78875110a1d3e042830910ce0c2439281c904020c143a78883110b0b1415e8dae91071d3c43acd11058233b23a7c309227a1d3c67282a919d921b6294851b1595219e433886d197a0af465f486d85860b246c0486799d232bc15f8cec8fe312b441a87f126e1215618d831714e5214e195891a90934c3420c439b81e2047601d811d23ce0e6a41ac4ad23411ff625687fc8fe700d49be40ed8a82150c07693ef0fe63322400c63f0c82200467e48218a8615046bc93ef1bd9203e334855b23b120068ab8ce48f5b1eb4580479389aa137461f471f88aa2c3a11fc7930a2e1c7c38b823f0df91f766b6843d1ad508fe11f86070f271e4c40087dd22f1200628c85410a4e149459247dd8f26150429493d48743163c93683a08f2708fc28b81bb0386541211fc5470a82151438f87170a2e208437e93e50df61f749f888351002145c0dd81c3033a1c7c38b88210df61bf40cf823f2406051493d854325c6203c2a0854527ca1a74411874f0f25203e4078820906f485457548358376070c99694010335208e5c28519170120862a087f68f27150467e8cf10f2633e2408d1cb1526136c627480f8a2e506a400cdbb1bca1e4c6ed47fb98ba146462947f78fee149428c8c5e8fef315428d8c508fe737c41678cfc8573139c2468c5081db03b466c8caf057232ea076c0ed1afa0adc68847dd8a821f5e3eb852727411f5e584851916091f1e31f86411b72455c6b447c58e461c54310861d0ed61a92125c86704951ece1968da9042e33aa3d6cadd15d11eae9a68a2d069a28ba3d4c34d014d1e8e18f8899226e0c0c38892ee8f431d1497782288f1318dca6347879ea2) (q (ReplayFast.packedGroup 6 0x2eb4864886d17211e2e238878b010925860de809908e125660de816f0cae0c1a4abc0950285255633d84b692a70b8c4a7c47b005924d634a893492970cec08182a492930d140b487c706810ae63eb82b911a624ca0b7c16f02da1b324a3c37108e200bc0428103060d25161f887ba92870094978494185c649a4152493f987614a457d493d862a2eca49dca7d14f62a046628a2e92732a9c28d8aaa926f2a1c5fa8bb9050704c414149358a821daa499cbff10221682498c0c50249050e08e8142917f24c445f90db07c243c2498c3e507be2562484c909167524be01d8e0a925b010ca55492b87ca45fa494c68d0b69232e34688ca924f3f5c7ab821720ed249610c821b1e41248e10a901e9243091c713491f82660a0a30dc61b15b1247629c8d9692370dbc0424919800e1b4c37c47298e52463458049178e32245639586388fdb1464592438b8e264f220f7cf911e463e242c081ef0b4a0e2c3f6491387e61a82169c6a326d61aa2067c0cf05a5106620c85010871244604a816b0831243ea4d91da921b3ca47c680871f2d242e7b680871ed520161fd843d1009172e7f29083211e021e2e58087087a4ef41fd45038a0614e2484c2031769241e2ec86cc920b135461148f391e60f7c1f28f7892070dc4215868b0456381a401c5a116d5118e21e8d5d1006118a480c093005d0f3e00683cf010923ee29b86e70a7d13ce28d84f291f31eac51e48f7870e08ac17148f596d229cc0898bf482bb0574294851b16451a9639187150d4923ce7bf83d91f1923c632f86a091df150436648ed98da36547c848eb8ae615ac1f9870091d316d4215434782d2021407f834691cf0ecc90448e5880e4582471cd9f14762aa2333c7450ccd1d5602f820c8337078c0cd4185830a1d52470c68b013d237640b940d0ed60c9a46dc68706424cd246cc73d06c5084e07982128d13068c34448d78946129c7d648d58946122a469c48b094e48da468d2d50d1a10aa3a9d53d0ea6374c7d448cfa94e138a040c08114f2135460748cd938627ec6c38a2491970f142da48c588ae2ff2040c4db0101230628c8525183522f60ed89a49173040490448b58a7e414c219449f893a127c24c90f88d1f157c1e8468b8d1e1a2c21548b188d61b4a456c5d9013d22ae3ff86a6914f1a5434d809e91431a5c34f809e913b449c86484a31dd1226e3a1876b1133197c3514897912a1c6c99a42b9a15e42d477082b92161225633988938e7a1be20cec1bf036e0672447c71b0e221a8a446c195031e021242bc857172d222e7908f2b09123c9a444cf8f1ef212247c54293852600ba402c80508c5050e0a18084910f41ac1678ece85370a6c21543cf897a0f3a163c2c71eed1c262c2843d22b60e72259d3dd0d4e165432f44b18cf602120d5c82b104e204c40c84b109661c240d544f38d66444441588271026206425981ab835613ca440c0531b4121d62cc953e90cf219c43a899f022e266a43ac111022626e2433c9ad13ca043c4e1486390c638dc2c08e3490c7161c2c68e88906747fc69148218cfa1e8a288c16b0a21206e04c802e9003116c400477180661dc43b08d18901303fc0a1480188a62f1a3fac4d51b0d11d62ad85c308ea139420c479389a61fd440083590f262ac2400c45b182d1fd622d8b208ebf348c1d5875881e303c40bb80330ebe028a200d27d10fa10023f7c33704851f7616790ce8f8f08ac150450b8a161e8e2ec84188a131424116478d8dba179a3c5c50b08311e2655f81eb0a522dd219ec33d04711dee03e84ea8ee710f4a4740ab81a200bc23f80ab0edf05ac20580988eab05b40174753aa7a0b3c15b90568e5b389c7b081791d211ca6294851b15f91c960b4802e8577229c15d8e928e2f5354a394705851a1e8a380d2230ba610ca376c3c507e918fe0af826480bf017c02d80848c3b06fc8e191390c3a113a239c63f08e51b9601281288943010411f448b8dca122c78284a11de1122e244848b1df11b969bc8f128dc3024c04246678d0e3512328c6b506a6206a324c1e524d1191e16794648c83105420985d90a2117c6042867b047d178634284e10d51017634881411a8254e401780d102da0212006c00d00b9173600693048b3f00343bd455f801a1b822aec00d0ea5156600687888a8b00344464543801a52822a0c00d0b99141600685048a7b0034a8844f5801a1bb225bc00d1ae5123e00692f888df0034684446b801a53fa21fc00d25f50a1e0068286885b00348bb4425801a218a044c00d01110ece006949e870f00343244363801a4ae211fc00d22d1034e00680d28457003496941f1801a4bda080c00d02010736006855e826b0034983411d801a47a2079c00d242503b60068880819b003429e40c9801a13d2062c00d0e01027e006872c810b00340e64081899e29ea03fc03f12e9013e006818b22d1013600681f50dd21bbc2f89213085500462b6865125520c1a006c0c501020314008839700fe003464293f3084a32ac0268085042e3222006c04f018a00441c3823f001a150c2a0804d013e16140cb8537085a011407d80c919f21c946868ce5019a191c2cf84e3045633d2064c0c90099033606280110e4a120c680407f819a013403f80c9842e0aac641407f818a0044064858b0b1e32bc11f800d032e08fc0068d0d00fe3442064c04f0022) (ReplayFast.packedGroup 6 0x105a52cc31b062e0c3452c4d878b2a182429885ad132534c639e86a298bf0824368495f9a62257c62f4d8396de360618e8a4e9afb293422a8a549af34aa42b0856d01e61bac33c404da6d24aa42b6804d101535ce18d831714e9263e3a0898e9adb06046a886449ad719e46b4cec5070d22b62ea88ac9acb2c7423089c29ac7253c3a94d5faa6253826aec45b18412ba63d18b0706c52a862d08b6917f629cc0aa8ae8950b4454542845315411ffe20d87fe9aab2b64a6a4d518b3251c26a6c5a116dd17662ea85d9114113e627c84789a8b171c4194c4d87ea549c66b84ff0abd28568df8a1508ae31325ddd2511ded2e3ea298bba96ff2dfc22a8b8693c72e3c230845513c535060f192689a7b05340ed8dfe9a4b308422d8c52964745b4a818a3290ab21545918b689a3330ec5fa8c3516f22a1c1ab891e97172e2c22a8b969a234f841e9862102ad3436a8394fa84c7015c13182129a131bac388421386c6084a680c17f0ae2264a67ec7d7162933e600380cc8b4f4c6c2d3405d80ba07e46d349ab936611544d54cf58d8208e2678cc8f064d175e2ed85d7114d33b618b831b14f128662308a1899d326a42308a9699cb0dc4343854093c32e1c23089e099c315848d84cab8c06226243ec03d195511ce7758f7321ae431c85b917b10fa11ca4afcd3112be128c8914cd98e7a2262669c44f0bd523861b888e099a3006440dc67b1035299618e831114c91ae60bf86b88d8f180c4c944138116105420986c7114d333e20a84130ae61d92664ce7f02ee3c1a661ce7302ee3bda27ace0309e932fe904802c997b0cdc9cf82a4851f1a1c1474cbb8ad6158c2b98700996b34bc2768612956713745594cb38ed61a925efc4f928ed2986040831d0622133c53047a997f231143d48bde83a304440e84caf957224be01b892e995700d401c8e149953380c2da80cc953b136c26784551539328e0b28a50994318b45724c9fa4c62252410c8a10f76535441047118e361c443504c9b9936344a264d0cd217639a423190be82771324261813b2a15327645a8438993753d45514aaf955e2ebc18a8a789933078c0d08199038213d44774bcf86b22f3a64ac45517a526260038069131210aa644ca0f08c2314a013c0271e023bba642d0b325823dba46bc49f2582527446b8ea29907136c47c49938e7a264a63fc08310ed041e0fb8107274a08cc0174b1f88aa26ec50e4b1995c22c7c1a68aee946b2c6426a8a3498df020c51a4c6d80961184634c5a113f5319e34d8934962b43bc9608fa2938b2c5422b89c498c715f42274791806e1e4262fd0fd094a43da62ecb0b180a361c6304c51a3ca03ca625d2c1280d30fe34586128edb15cc3b64c31802e486a611d16f2582127a60dcc1b05920ac47644c1ba0920adc7754c0d85e608ac5c84c0b970604cc5254bfd9c3600cc7184bf7806e508a5f7c2cb25811c260da81988c030f84384404d8c02013208dc58102352f8635d8f74844f001c11345e38bc6018a5edc3d9010d004632c80108d8b193c3b242958d8a0a525e3c1d72329152632785488f430c8c3d04bb9807a4d5a2fbc0070bed252e32b894a81e708040794bb5a75252125d9c35b1b792eb60eb8da29757440c5d1497d8b0a25f213ac03904e91a463488d408aef001c2bb428f9bee0a3a5c9c8c513ed06560ca818f0b3d2e462fc80070c1e15542da4b85a07643fc807808722092dd614882dc85370b241658ede82d305a414d4b67988e115c507449f96ce127c73d4b67a1de43d42528ef296b740d48708ff9010e436a5a9cb531da2121c8384b55a6a64fba4bcc58b1e7225e2486c90d1e792d4e241849d1da9106620c843294bb468c52e4b29991e251a592c4d90b752c8e18e8a4896430c0c6fb847096132a44582815518a92c0624688d521d9178e1f885e295fb19646ad918e8c2737dc3094af5846e10aa14dc00705360d12576c1030109281618e87ab14092b76236853d09952b6e82e83d920bd0a5614a8340959737bc96d919694bb29d41888a5c956713645484aaf863a0c4452f437ba67a0dea068c00701a12aae3a186a2947b474c51e493d927a2a02502c31d140a29c254dc967068107560ea8735258d2a564b888699dd23dbc15b904690731cd441c886895271bfc3738536853708d414d83428adf15bc5ad4a8d80462f6a544c46d098d29a65468a690f5229ca53ec34b17c129460498238947b2f445758353180d283691b88d324a6122a29ec1010a7926f64de8d04940b0d2c47c49bd8a4a149c5864999a8d249024cbcc0d181229dc576873325bd241648284d309ba2a4a482c9051505265634292b691a3234404f43db91920f6c6c149938cbe23c4374809e80bf017c10840b18c9a0b8a054c0a9016200ba4c8cf6f157242ca477c16711dd263e35f809e8963078c073806500ce12c24c6c133257d262602b87ba91df0704116816511dd261619d842492fb00dc668496592ca3d5478f82191ee525964b2821b042a3fc202ec37100b923761c3880a9013185430b88dc896f06f440484b705c522de45b8fe492f7162c4bcd45f0bc925de01a81ba92eb0104a58497387ca0f7c836496fa6ce0fc42da496d8c2a185c3b586e281e70cb4079496ba79a19c444847698ed2369a4b3c29505320c9a4b2cfd5042e419a4b1c007033e0684020867a90db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc449689e1087222d4016885689cb04a41134485842e3ffa15dc2691a6e03ac13a832707e2016403380e701d2205c02e93cd125a001c1218dc51202009404b843302ae0aec15a8b7e8577019c094427580ba016419082bb247609d21cdca1f135a1354634427587e21c449e6889500b201a401f803104ee30c466682a7125a4d3c1eb824305c6095c11793a5054a00b42b6863b073605d413a81e9077e121213ad421123a139432d92c126fa42e477c90ed04ea39d232dc86115ca12fe22a8a18890b30c466683f1125a050c66b8bbf252205ca1cdc39b258237bc9be87971df21dc473a439b90c20e6c7c28e951efa3e1c66e8e2a873747447d0839b1d450aee07580e701d224b402e83f10e22019c19088170b364f3402c8007048602740178237012e024c32f843302ae050c04283c5097e10ac32d82d5005a508204ec0c501fe0b8a02ec3f100b2001c15d80e701d6019c04e83270d0e01741348d371b8a1ae434d8ce50b2a03a4003823d04d2074424246b9804a2b0c042448584e61a6c67294fb0b2a06f433c92931ad1074635c85ab132501761f8809d064e1a1c35082bb00ce0164075800701ce09a469b8dc52266009402e823d0c8a03a42ef892d061204a411381d1056a0bd44a78879010a36e429c8095086107460128129000e03d44a7802d26120c1c23c8789025e258420581d081eb2dbc5b08b99158e07ac35a852903a9027615d806701d6039c074827301c6001c1f8892d00b20ec41eb8309054e0c848a2809d05b61a5434d867318ce19b416b8227078a16ac1e08ce10abe466411e8269117212c48f2816b028600942428c7315ca03d49608eab286a05dc22a88f916222b5c26d8d8e81eb54d49058caf189a03d2242c48518a512c665c91a51239121659b84851e6a3da47148f7300f616143d7448596662c643fa820318fe3ca204ec00707e2205c04e85f30d8d027615d83d707e2019c1908269047a451415380eb01ce03a413980e3000e24b402c88dd018a00bc03a905902ea12c433d94fd19a212dc25f842127460efc2bf9421013a12146779434890b12147c340f59e8e3df479b80f51ef52c7e960943691bb1c4440b9145054e09cc00383d7044e0b8c07f802f28264e94152802d0ada18ec2b985650c122cdc4308ae516322ccc22a88dd19ae101c0ab48dda28a0efca7081bd013210846d18203178921867498f6927a63dda04ec09d1a9512167bf84851ef9104e43087e7073250da15dc92d07e230c402c923b047a104c46e8277163e181c3028327000e0aec980869b0c0e1b44aa0838722e2379215dc687102e1c4465f82b505e62e0c132856d037e490a15ac2b5057532fe680856d078a32fc42b4d01800e2e0c368865b1a02335c94884789a030efc4f14b1f864e001c58f869b1a012c7e34388170e2219146708b83163e27825c1c2f304ca06fc8e4834524e12c7e15a93091911237620983f10e8618d42fe88dd114515d62ba8c0706b62baa2bac3550ae920e65258b8309aa200a3dfcb6b149655345c14413847a016491d8c31199a001c2ef83f1125a0c241909145082609dc3df865d0cea1a5434d867318ce15243368571013e0f141e08ce104ca1ab49048b5d037e21ec41c8c7315ca118458f483998a620e449ac461119920e663f88388f7f0b8c40b871104ca06fc0e287bf274a0a94a70856d2391104e1909145054e08f400383d70e8618d42ff85ef0bf224d447b88f1085615249d683c1082637e45df4df798e637dca1a8eab02ee47cc5754df998e637dc408904d21ce438407a9034977f2efc5488bff102204c4a464df7a58254d4657c49d09063ab4a1e8e9898e751246238c73093a120c7734c7791de066241cc08103c220e48e38c7698e742dc10b8fe894bf2f2452f84d5289124d63a186ed126a53025e6cc1b1ee50a0e51c94470a3a0a0c26a8c728feb2f2452f8bcd0fea2eba629cd7729651ebe657931b07310a2643e8def25821e3c3cb87af0ec2028473782891ca5311e749849d1ed111666238a0f08b2314a234d0fd21c640dc2348ef6966f4b0459b94368b4f51247148f731ed200dc2d34b37966e2c626fac17d02ee3bd26f8d22d2171070e7148f451d263da40e18f709bdf21f48c04ded8816100c6264de9aa6a4b0487882171ff1238637786e911c1256617a80ff05ee0214017854112b2027a6f2c6252399240617a80ff120202126f0c3c1080a10aa6edcc770a3631ca384c1bd0e111c1e38382429bb315943b24dd595ee309c54193491a49201631688049ba702fc30e4dcf9d8a08aa6e4c16b0a2926ae4d584612a35371634389469b7b1a5c4a383269b774ec407f82e09b7334144994db58bae08e25d4c2c9175136c639387190d4136be33a94f09b4b0a8c7628424944f289c22b8c7095db00bc07fc0ff15d912ee25f84bb07e9368e746817b1e552c0601f818b03221732506c5630471129639387190d5107465628a4b171207445af448b941a122c2528b009b431ba407985308ea71a1c35043db87b61d4a6cecedb1ec60adc8204d0186e616546728d011a19070e0bc81c29b33267c26a89e69ae708243dd4c359ae63662561c30702da2a7a524cb7916f629249a48ac28a13142429e4a87950e30d426a8d189b37116c5c34d9994960c745b54d95a38a193c48dc10301fe246c14f4d8b915a) (ReplayFast.packedGroup 6 0x2140a082f916fe0ad421983f30c8a1c4435083430e5e2e2c0f6944903d62afc96f8a4683db2e2c6bb84db08aa293204ec26900ba019407580e70aea019c003809d005e024c0428321096e13848be84ab01d217c42bb82270212025c2258075054e009c13980e307ae0c249b381ed28422c8c26d8a3283db05d460f8ac90c7607b40f786bb09d639b47338e41100a39920f6c1ef03da1aec2c684eb0eb6393473b8e8b1cf20e242d486d924dd1d6e31682171c8e3914728843d0db231c235dc6bb1c9e085c74446bb806a33bc0dd8591224907be3ad81ef1e5a38d435d8f9083df18b42c081ef0b46170441e884310821d243b091892342028c6638e468eb73e4c7978e370d771d6c8d045f181d6039c2ba806700ca0174003809d005e024c0428321096e13848be810727d915d607480270485152e23d848a8a6f3fdc11284fb042e2eea27dd439222d089679d94071ef2021c7bd4027847a019c032800701d6039c0748027044e03140178577280619ec02e809907ea4c3c2708224804f08f4013438f87ea165ca7842d185a24b0485690af1fd2021c817437795ca058464a85a11b8628e2168cf6b1e6a3da478f8bdb1ed906162d08c9481eb3af47548ee3010e3b92065c35917d1009e00385df00ce019407580e701d209cc02e83d701960fcc2cb8711102e113c15d883f0fd610741bb832709420d8c46c89610e5e02140b5842d030a0c9c18482d105e60ad407a838f004e21b21c7c1eb157e4b7c49d42d181d209cc16894491aee3fd47808c6f0a8e08167b88205244d0dde065859700ce017413980e901ce001c1f982bb0fd6107441f8817089e019407583d706120a9c190809d1e9600bc092814310f20b8c0a9816d085a11bc152872f0e7a15b431d921705a251246bb80811fea3c046378a5f05062d3c3f98f7085a346641398ae505a22e1422a8a39132e4dbc6e187d902f620b458b8d93161d0b4663f8f011906149ca1942bb8d0a52146e68d6d26b9032e13480ca857335dca128080819709cc003806700ca03ac07380e900ba0c241fa84e10d3e1a5c06582d10576180c37d86c10d7e1c7435d84f708ee113c3dd896f27ca0be417983210be20ad424582b916be2b1c1a58b6e85771a5c34f8541000e177c184860919c2159495488b9071e0c9c0398dbd091600941bb871d22ca112c68182a305750dde2a080070bbe0c2404f895902de0dda1c7c00706420274112802f024a112c90c82e30c4e11ba168c0070612145c29f84f50a6e0c9c039816b010a0bd415a883881971a5c34f8541000e177c07580e701d20c2430380cb0862089419382d100e61c74227878b004a0254282808509160bd41bbc2b5067e03d2168c0e701d603a421882250d2e1a7c00382730612027ca048deb1b7a0094620840b1a064e046d2848b05770ad407a4225800e0c8404e8957005d032e00384210a7205ac04c8085005e11c404e832680bb0174065822507e20e3c02c8069007e48ec6188ccd000e197449683d70612068428b8575078a0efc1218221299a175c3b586d3001214d46c68327033245c46d381cf09f609e454f88a7045e182c3c482bb289250dc5c983770faa1ee4168849d0a962d0c50780c306f51e2632d87890f5e301c53a87330226200e26d8d3c8f5f0d5c2d084db15311e2652584db1005196e5ff8c5506ae2e022bac69b0aea09dc1218de5046208bc45383870cb6544c3b8c44d1429190608b8113146115d6a8c8638871f01641128069007e48ec6188ccd000e032c34d869500ba0fc449683090aea1dc4193824304aa08c41178259153e229c1c38da7060e06f432d878917c21b4c37583c10c820e3a3c4c2751022512232dc4390cb63424366477180b224b41f8805d01960894666923b00d200fc2ba8c31000e1a6c1eb82a706422c9c339866d228a22442b888a7048608c411786cd08560f141e093ad0cb637dc22c465b886637b421c4575800e1a6c13b8d37048618e48e78db510125464070814103d235ba15dd44917022c7c62342758aea2dac56283591711089606583f100b2039c075806704ea0c9c15d814122e20894042810102d6357a15dc059019603a407380eb057608760338227018a087215dc2690575143e6dc87d710221d1c7fd849122150e6e3eb8838857734dc13a80e701d61284193806701d2032c02e83f1125a01641848007048637144808025012e024c21982bb275a0e3e28787d710723fec499889d224e25c215dc537275a0e3a13ac0e9019601740038275078a1dac2eb824284eb03a403380cb05b60164075822705ae19b4339805d125a2c9c15380e707e222e4134800707ae090c2eb842b07821aac64d8433102251a41c78cfc819701741f88059279a1c4413a83270d0e0aec0348277007e196c98b80cb028245c48c7839b060d032e02e83f1279a0aec13b87110cb64c5c02c8069007e48ec40b8275064e2364343830901960e6ea66824281970164034803f04ee30c41f8892d0e120c1c151894f0ada215c66b844d07ee068428b839b0a2e032c29789328197118463e8c791826032c5f546c793521354508465b87e209d415d81e900b201a401f805d279a09dc91d8c31199a205c388832711b224b42cd83090486095412b8231045e2eac32d82f50546253c042856d02e60f549488db88cb70ad402c8069007e)) (q (ReplayFast.packedGroup 6 0x90c21c825909fe0d8a10fc0c7004e25a41bc83f31a5a1a7c266805d04ee4d0c19385f10d0e30c4666800707ae0c24332803f055608ec034815f0462323c452856d08f6195c48c82250182065410f422584760aac4b48277268610bc28b82248ccb09dc1218433045e09642f6842505690de602e80c7064e17c401383790c6a25a419386870e8617fc60682b50bdb302c3df4023804607ac5ea4379804e08f413b8379092f30c424b437980ba009c13b9343047a090406383270be2333418483f5099a25a41bc92f12902181c2109353034211ac245918f0bd911ae49a8c5286f3009c02e82772686285406383270d0e01741fa869f0a82009c4b484cd04ee4d0c11e8241199a001c1eb83090c0e181421885170cca1b0c23583791bba17b21bcc96904ee4d0c112c9e3097e31b43308ff706f2445c11246c3a6861c746b982650cfa2d7448e466585e617b615a89e2897700fc155863e818f031c0138ccd000e0174270868522fa3734a428043097516e668b8b188ab300fc66681952769147e31c91cf011513ee234940727e911a67fb84fb08d1124ea248493042e447c886911d1d0233747844493a02a40248098eaf19ba3922234d43b1fed08c62b8826504621a2c47444598d021a0c3074379a0724394800808721bd0d761ae92c11f2e3e9c7c682231c610d767bf90e11ce2325c87940c7800e0d743a180c702a717f42dc8638818f0d740a980c70642009c666805d04d60de49b382e3247648748d38b0108b20fcca0093cc88b309ac3a18321054e001c1eb83f50d2e116431c82430b3618542aa8d2b04711166135823d25e218d42ac8b910d860ecc5df845908d24b0444588891e76080c5ed8bc31782147c7cc44698fee3fea22ccb411395105620a85630bb253c21bcc53f0eb60b8a0a9c321004e30c40a98c9f0bfa0d7601380c700ba0b5613b93431429054e0a980c700ba0b541f9838f27990b5602e80270642031c16a815308f60d742458bbe86bb30c46668d8d0a7e14d40ca8199036e47741ae85eb199d0d766bd92bb0d860a920a9c02704ee031c1908c3102a6010c1f9881700d2057c3f580570aca099411782a482a711ec02e8027018e054c13b934305aa087e245845882a709dc9a18321186233346c6853508f6286c15285730cae105428a412396b64b0448640c7804e30c4063860701ca181c3be946a81cb0c8464f40c78642009c02e830906f20b541ae80c700860fcc034881700ae014c22787bb01ca1d0c9e6822b0bed03961538c3104ee377c132823d047608bc23782a50e5e18ec25f821f15ca11844dd40c780ba11a41fa84cd06f20b541ae847b091609e419082a7004e001c1eb83090bfe09ac6ef859b087222449b3919903d2233404d859f0c76259c0a9849316662c6406187f50246039410180c7181d124ea1b92c110c111a61bc82d506ba11ec245802700ba09dc9a1804a86bb0de416a802718620c847a582a700ba0d7402183f30852109c20d878900d2205c224847b00ae11a4a2a94491aee18b473690c1192e3dca234c4bf0096020c24984b70db23a1464b910886bb0de416a8321054e009c02e830907ea1a7c1ae83f50d3e133428b8ccd000e0f5c18485ff04d618e48e7859b26ce185444889670472090c05f84230bda0b421aec3f5099a11ec28b8c31199a0f5c13b8245268619940ca879b084208f4636835d189637c47b4435d847a10846188277268619940ca8175048a11ec28b8c6d18961e2c12e846f06524fd423485871bde1e543e685a106b91e6e12180090b3623aa3c5c421047a14da332c2450a2e07a429c8a1b08de0a9412c825f0c76050c28085ed10c24b046f845ed8b422f4c22b92cc892f010c1f9806902be205c02b826486f31e2c013800705c60de43a1921d1602125c1f983a3279a17b447844978bfe10e21bcc02705c648ec029923d0f160c84153800700ba0f5c13b824526864874580837907e610e4302823d04ca15c431d84971fea50dc9608f7117ee38a224bc4970cca012a25fc4bf144d19963328525144d199629284bf88aa118450e404b897e012a24bcffb03064b0479f8e331e9a0caca94879d23f90de6013805d243a2c0413b93432476014c91e800706121ebc1d188170e2209943dd886b047a08c421a842b11e22a8c31d872f02ce04740e78665043f51246bb80811fea0de43ea879b28aa18b48688e6d043e125c3f94665a47a1ee4402882d0dba19943168a268ccb4f6c7d28e81223e199493e482da01e3e8c10b9118900b3e9c88e821720251ee60848d7701020dfc3ea8779153a21dc26a814902622f223d7c05d07e91e2e013877c8f130fcc21393cc8efb0b8c90e875b8082064c0c685cc8d77313c548891f17fd124e8908f0b1f4e3a0c887849312a113962d084e48d571aac7c08e9d27a63eb2355d2ed10fa4df487c45f189c22e8a2d4d219005d15d62ba8455289915d660484db14ed1396a028d32896f3e6c74d84931f51020e6bb80830ef90d0e270948483771f5c4088b84813b13ac01a81bb10b1009e033806501d6039c0038575013a0c9c343890103de02142388097013a0c9c033800701d6039c03285750d0e24040f78085027203a4272802683df06f418382550d564aa2013c0650aea039c0758067000e0274193890109420ad402e844b0d0e009c07482730612) (ReplayFast.packedGroup 6 0x23c4303805900de01041348d37125a08f407580e928520c24153832105c608744b18377030a075415293a50ada0f4c255828307d611ca141c45b15c9075603880e904d208f44968d3700b201bc020860704e60a9c075896306ee50a4697945126a60a5448e847d0da200b41e48a350f261fd41418204830b01c40748269047a24b469b805900de010430382a701d6258c1bb82e3285234bca2881d5054a4e942b6863b005a346c991818483ab181c4bf82a70bbe4d4c14a891d08fa1ca4368802d28661aac1e48a3517ea18f41ac81d486ef0ae41bb944f07ce39c46fa849f15763fe21bbcc23127e2c5215cd2471f49087e3948b14843b181c0d782bb1916346a053c21f064e133401180cb00b201bc020807104d234dc49680eb01ce03a413994290612138c25581411b4e12e4042821d26820ae405386070572145ca1842b9891610c4692421d8d3e261445040a7847a01c407482730a2e0aec10e847305721ea43188a69014e23d469e421d80e203a413980e3043a0ddc2d0952d02c234f416682c9021e38e47d8897d1f0d0dde13985a108b62dca15dcd4126a614e210fc02301960164037804105c60c8434f84cd00e209a469b892d01d6039c13984e3097a12e4042894b0d1e157c45084431c06087c118cd8d0916349210fc23d00e209a4074827328a20c2421886d10a2e2a6c118821e85730f9ca1b4231844a3fdc2d0845b182508962d0845b1762080c59c421f89f630ec5fa8bdd069a24da065c0232886032a10eca0b22d62df20f6caf906b2114c22d8c708197008ca1480cb06424c3c01181ed01962e8c1908687047a08749a9864500e2039c1398309117e087c6158d190896100c482421f929e4c2415a8a0b16f9087601181ed01962e8c190868700e203ac073842d005a19142ef8309117e07be68c8c3b16f22fd461b83570a8e153496441ed804601c407380eb04d2032c190869f09c60656343814119f6021457e850915b20c1a07ac7291541032e0118071064e08f4697945101961c4440b94d501ea1a148be8dcd290a01040de82e3068a4e9207ac8bf064e008c038826926ce08f407580e72852050c153807101d209cc6978c2b12a625d40c681671b2e520440881228197008c038826926ce0c9c11e80eb01ce03a4a148d2f28a21a7c34b8541013a032c02e85650c0603d44ba81cd240e059c47781891a7d03d613982e328d21d946d9929722a2122ca1040cb813a1a5c2668327054e008c038826926ce08f407580e904e6038ca148d2f28a20c2430380cb021225d40e6920702ea0cd40b28d3f08fa18ec07a895d11da06543f983a1286906560ca8161118234f422d8a7e832b05842d085191b86149455a40f581ea2c7c7b98e2912fa3da207ac0f517ea30ec1a68bdc81eb03d45398bf917f61cc42928d3c81eb168428c85251885032e30286070d2e1a7c26682a704e60c2417180c9019610c441080f50c763b1432c8403091652cc22d81858e521aaa07ac57d0eca365a065c273084214e48a88dcf0ec9032668e8d41037a4e94265409d8046138a02ec27319521822026cae508aa2be40658bf2804f002464e4023804e008c02e8273000e1a7434a869b07ea010c2cc8069009a18e444888090c9e323a026c5ff071d009e013806700ca03ac07380e900460174184869d0d2a0fd42cc80f5009a07dc11e85d7043a027419384a10be224040f7808505f211c404b823322a203a41eb94f1019235dc0f6818528aa18b45e6418581020d5454e871e819310d428b915101c603244b88af30b42545204ec23d03ee1a741fa859901ce03a4071865d07ae0c2415386730cda0b5c1908daf0ed6318c64d9367086a167428b853929ea02740af9455030a160431685c1108246242f285e7289a1ac42bc4185a18239b43bd8f7282bf2b942ba84550b72032c641409d81c60274064c4c9219a18b4865409d830a2b92026c02701d2090c07a802300ba1a741fa85990d361a54013806700ca03ac07380e901c6177c2a08d51107e001c10e9151057603246b4809d064e258402686b9128d01360268d86813b466434e83d706120a9c33982d706424d9c3dd860b0e3a0d04286815f1aee020415c8195013a3cd44858f1e813b085c7dc8e4100f602720caca9d18fd057e4868b8502be432c10b8fec82bf2b941bb845502f62c4c28c8b0e81eb09a4013c02300ba009c13b40c797ca30141a68c608107482c96090b51dc2123485840278d3a1a541fa80430b3201a4013866d0c9e33c2013c06900ae30c40af80070ae2229c13285db1311008e02e83d70612009c0038ccd018e0c9c2f88379010618a43a188a328da18e495384cd07e634b430d855512d218ec10f803f047611c49188a9b002203d428f8559017e122c0ca81eb00462dba0cad34f082650dca2a8ff512f6198c2e3903081eb08ec01f8969199a03d406081950916196c35d40f5817e10bc28b85371a9a008c7a994371fea25e432380f4843f001c31c92a7186233342aa824323260a642bd94f508f1020e10f805d004e09dc9a18379018e0c9c2f88687199a001c4b482250086125c034847104760954647847b0106124c25b804a844b01741fa821f818e009c4b4837907e61a7c266805d04ee4d0c19385f10d0e30c466680070612087c20a8ae90dce08943578559017e323c2a5846a844b))) (q (q (ReplayFast.packedGroup 6 0x19cc3888894826f449c09b849915cd04de8938dc10e8d048e7798eff09123c1a07ac89d216503c649c84d51bb5039624690e6819716dc3b940c9828233ec042847d09fa141c21840a7887210cc27f87a2813b10e498c8d131936100c6a0853880bb43dc55c8faa809b2f9c603834b1619009e2dc8b1926523052011c02300e203ac07380e9285234bca28804d004e1a5402e809d00820b6c2778b29064d0276013802326fe008ca14807101d2039c075804d004e017434e869b0d2a09a46978309013a0c9c0538db50485029e03882690ed203a41398d4129ea029c21c839b10221f5c69286411e0d029e6bc8307037a484429c409d804650a403880e901ce03ac026802700ba1a7413482731a5e514418486730cda0c8412193670bae36d43b58d4129ea14e423e84390a1e53ac5c7405d85ae152454f82f50fde0212013c04d004601c413480eb01ce03a4a148d2f28a2009c193868700ba010425084ef08e207c459482a3273e090a045cc1d0a36306202ec04d004601c413480e91a5e017439e82430df2176c67a405d804e0c9c011807104d203ac073809d00ba45c40a086910022356c042405d804601c404e804d004e0c9c343808b00ba09cc18480a7102237546dc8d631b35029e0118071009a009c1938687011601740748998813b008c0268027064e1a1c045805d00e209a407580e704e61a7c04e8141032a021425c8230811701c407580e701d250a4697945100860eb401784ed1652159408e87ef0545017601383270d0e0134011807104d203ac07380e92632022c05386450872145c1848c9d0a7245c4016850108062a1c04293e100ba0bd41ed40a7804601c4026931901d210e401383270d0e09a407580e71a5e514434f8d2d014e14b457484e329d605040ca80cd273a5342053c02300e203a407380eb04d20134013832701164c6421c809d02820214280853881174c646a08d13048501766a684dd149d009e0138321009a008ca1480c912ea029c011804d0642009c064897500e20a9c139830900ba4c0c29f808b1566116c62e408b91ae308202ec02300e2009c0268321019225d41349367054e03a469794510612022c065892d08724c6464e85170a72100c139802d185601740ea81ec80bb00b41398991030a0172065c68522fa37340218c9c811725d4038826901d6039c07494291a5e050c0458242819301c4153826901d603a4a148d2f28a2090c0648041039a063401781bd02ca0164a428d13086a4c0c45f881106b903260cc808b997a0b8a013c04d004650a40458027014f0394171408b8d2e1a7c038826901d6039c07494291a5e514402081cd185e25d4121816502ce464c56e84e2804f008c01393030d3e1334190804d00e209a407580e904e650a46978309011614fc62e8d251baa16fc4af408b9a82516404540278d3e0c84026802300e203ac0749429004e24b4617931908724d0445084ff0a72022e47b8940804f1a5c026802300e209a407580e701d209cca148d2f28a2009c02183ad005e15842b1856500aa04740538627011622844ba850b031a10d2053c44b080611f409b408b8642189c450894b05c5009e34b802300e209a41909367009a03ac07380e9285234bca288309164e4c6421c85d91042009c6f5818d0399009e03880e908724c64013840309c614e406482e2804f01c407484390a2e1334134936704e634bc013800900ba23b40c2846909c9017627d85a117e90136011804d00b201bc02080a70d2a1a6c2a0869d28a216540e8892d047a01c413480e92852017419386792a8215b48b883d280bb09cc34a869b0a821a742ca81d129f634dc32e80e306120a9c33682d70642319ca308c9900ba07b40458157035e0f24282837705720f9c87790e71de639c424680f0811712c4141405d9a6e177c13980e30196055c20181af0792087c4bf8081164a2eb457d404d814e1a5434d8541004601c434e8595047a039c0748273285234bca2883ad117e01346c385312a3a53ec02e856d0f761ba4193930f18c6022c5d181a10a1a06ea026c0a70d3a165401183ad117e01c434d869504d2181c07a82db009903d62ca85df00e203ac07380e904e60c241938679174635a4327844b0806323c21081ef12c62c9407a404d8c0e029c34e859500460eb445f8071047a09a407380e904e65144153866d05ae0c846338c6326ce1eec38e8341024649040268c85163e311c0e1412380e209a49b38607117e08f4074827301c650a42108123043a45f456480ca843b2c9461541eda89e0f9489741d587ca0fac6618af8830b07b45f940cb81962c7c79a8e2900f6169a065cbf315f20d645de8c33188a4eec59f40a7804601c406594a3014e191402c806f008208f413480e9285234bc0c281d5064e09cc6708d1b07a6205c0ab869126a636ca0ead4a306420b8c0ea821d0e7a0aee93186fa843b09cc6708d1b102e055c6d98dd92745075627a9468830b008c03880a701960164037804104d234dca51892d047a177c07580e701d209cca2883090c0e18142fa88f10e22061419381d512c6087415d83770d221da48b883450532356a1bbc79307ca50da15dd44f08b62b94a598dfd068a0a646ad802c843b0c2452482b505ea021457e9171005a4f8499181ee83ab181c21082bb0d2234420c2c07104e6181440b85f528a2) (ReplayFast.packedGroup 6 0x1b602b806c8d63113469b86b08b2344cc017458396c61d445b8426184c20832238c68b08e101ae00b806a830716440c18f870b063e0a3bec0d9089d0b3e77082cf21711dce5848b8082bb116c0ae476988b611744f5476586de0a723a3c16b0a291cbe01780d911c91a3e3478a008e5316ac1e9471f887e0662357c0d90d5e112a387c00727ae1aba372c6e5034118ce31986aa8b7726e42308acc8b6316c42dd412182422552376c19f24022942372c12901f2067a370c63d04611b0e05680b9005d1aee17982b48d732dbc5ea834f15dd1ac6225844901ba502a355c1bf036e0662238c631025211c407d830686770bd417b833b045a02122e9c7ad0ba62f3c19483530f591a7e7b992ed216d15bea96834906ae29c20f5c56f157e07ac546468f88aa11844fc467d988a1154619456f83d615bc55f40d981b21c3a33bcb6b15d60d3c5e8466594a644ac613466396aa463a32dcbf106aa2bda32cc7150b6903d609b80f48caf11544e0465586da099c6b44127824e4f92323c3c91251143623b920912861432320c46113bd13ee27d88568c7b064c0c680848c770b241658ef88c6300543724627813211b230dc6770c6609da307c6570f910cee042833b0371182e35f93908bcb05dc7434591830616442c390fc8bb3314410845d394fa2fea2dfd479182a0d245f645bb958e14a45c08607173116e613282768b6f31545ff834d17c5169e9a992970b4d16c62938525158a181c56745a786820cfc32a8d5a8b3b49ac002458f864a00122bdc57b183616742c7457b98360b242bd459d856e085c7e4458f9d52085c749457b856215d610b8ea488f3068c15a415582aa00121a2c71b0e461c9c46842d192360a820e8d343228a037a0aac15507ae49aa0aac005064600140aa926a81634a5c058847c82ab0c24002836d064a09bc1c1826712d230c4666936703a213341f8869d0d2e13842a0826f047a055442b84fb241211ec32a84790682278c11e89e10c0e100c65382d10aea11841a2899e8aeb2b345cf835316c90d16230873725be26e20aac26704de0db411e8241056a0a843e3829d0346195c2b686270c924d4c1a281bf089636cc303842109164e546b28155144a118463e455f902e1f1c15a41d187ea0014133936704de30c4192896907060db4003855f0b2a1a542a4854103a2202caa08d69077e15d42bd8d770af24e5423084d5143d15ee4b894488af3118426784db135d15d642b8de90acb35dc2308d988abf001c350855f0d021a0c368455f93c2322415a81a30059156604b83390471153618e8a6b069a2a62239c4730bc9152e15482bd19c514de75282191d91145633e85148a3f4eb428a450f89ee1be2048c0910dc1142e517831515a514165778c110a463052272c45d13b913269048ed68983339c1588d60897b1d0c003866b0ce2155431c44b792da18e2259c3c10792138a22cc4590d4512c63998dc7222112869c5831d062a2e8224fc00712da381224bc1df2221124e2e383cc88e7462c1ce4153800e1cfc0a9430186020bfc34581c50ba22582237c1c512c111ae38d85b488d3077c0eb899a88833d647998f1d010e3d6a218c5ef096510b622084dd09a629ea20ad03d1afe150a149d41305260d02060c0b9015a184a044c0890181104e14581ee87d340848308fd5010e417a1edcb0517fe0d2c5f143cd8b1a467c8c043b58b760fa21bdc35506f50e862c6919087371eac47c8a81069629c21caca651279017e079805e871f130445c428380c60a0a1bcd40d1c090dde7b192c120ed0d7695a8bc685733d7c9609072850b1a2c18242839ab20f3458d85af0609037e31280df04c9023e04787a28463004ca5f42258ba61d148dc8ce504473bec237421f8b0a162c853421d81fe0a920f7ca5903de291c1888a4483df0c7418a8b5083ab45146a49484839745c48a284c3098a16c46a441c385d2083469b820f027e52920ddc8871ea906e607f82a282bf15f4224412b8a4e14943f6409da542301a011c34906ae2f9a002c02306e20c9c153836f0e5607040dc93cf0d3a19d416d86730cda33fc0dd827301d23474002892d29aa057c3d9400583823474139832d038e0dbc1b88373000a36fc1f2809d10224b0448491b502be33aa04ec0e306e604ac11e809c8377001c395837300e209dc0dd94c919fe1cac38c86390c1e1bb440841b980460dc419382a70e4206e40e580e90386090c44a8db100460dc4193836f06e6075402181ee83ab347c0748273054e0dbc002821d03aa116c063421d800a0cb41b88373043a242496083f119e6342c1118cf68387008c1b88327054e06e40e587190e4e08f40e189132549070e07480e300460dc419382a7000a36fc0e183e7194a341c6ab8037076908761968285190d072e39581cb0e321c9c1b98ccd00e209dc1eb839507e20fcc8ee8639000a4bc411e832d2582337c679808719ed06e6011836f0e561c643938373037603a40dc82431a3e4c6402186a103df0fcc6978a0d22a506e601183730e5606ec11e86050c0e06e46d841c3800a4b04095858f1a1d06e60118371064e0a9c1848b59099a03a40718dbf025600140ea827306de06e40e081c30842067c14141c384e610c428b81c283ab0f9c6d441c3865a0dc41b9822482570014960812b0f22337a0ddd41104ed065615b9044830b)) (q (ReplayFast.packedGroup 6 0x3984853877b2119152e45c8ec511cd14565e6869e8a1b162466d4195832a3da2283c2151ff913ee60d8f4f1799041608280950a0e2122169c2d328b5123681d90c920aa446c7d1910b0b8e1eca23cc7210df111c604280ff0f550b4e7d58215202d07860f082d288d71d6c93c409d8b5e0f52011c023013911a64ff851b1405116637c846b0a1d10c65d18688824f143409343fd88f2122a19fc68f08c234d2169c1df11790b063b287c685030ad427d4265856a215a12dc48d20e10896234948484471a1c160420b89063a62102c7130cb1075689d84c6839f0cfc65c87248387070c46540df88de2972041c7470a71017602e858f0482020c02e85ff02aa109c30385f50c0a10741d280df039e1a6c40581d50caa037403441d5847a202c8f88241034209dc0f58373089a0e1c163804b097e09742958204839f0b6c40581cf06da0e043d18072839f001c16d869b04ee0dcc1c3825d08e20c9a0c0c2cd1d39037e02e80830bea00141c18605000e037c4784083810609c43c5805c81bf017404182710f25035e1fe95288107001402ec1d501ae0e9420e84270bea020c2ca805d000e19b43b5865f01be1d1416940df8bfe1654120823d000e09dc2b880df05ba06840c081e9039e30c431f41cf86e6096c10580ff0b520a9206fc277000e487430d87ad0416099206bc1d50bea181c04185950cba0174120823d000e19b43b5865f01ae099ca49874523721aa40e781b5036e133411182dd01be0f04666843081bf17d42ff86070bbe001c1428d370b5a03cc356844f058e012c25f852b0961035e00380830b2a017433681d50bfe09dc2b88607048208f411282dd03020a0406f826501ae152c218c91d18621b12140c23d00ba090404181d50c0e17fc2fa800704ee089416e81810b2a19b42b883730cbe19742ef825b228a333461886c507ea113c48e84cd0d3215146cb8c770d5a145c0e784b1097d089600385950cda15c491e82650a9648720eac0830b2a0174120800703aa18dc13585ef04e218d4218889b07e61334124866d0ce60a9c1eb83f1199a30c43dd9209247a03cc9b390dd044a068414092c108b2086c51e905c88b326f487b4281a41616dc6828f70844b133428b853f2a261aaca6b8b930b42153491541d580ba075404182250ce616549d18770844b0b7433994fb0b9e1654957827706da30c411241d580ba0754111d4932439075602e80830ce649ec13b83730e1e1e6a0c0c6050bea195c1488c5e8107001c041863708b1020e11e805d05ca487416f82e501f6020c13b86e3000e186c91e826481071b8c44793b10e8a199c11191b880bb01740ea86050bea001c3a2865f0d52017494a800703aa17d43028745237206cc32f826706da17fc303824107ae2264405954126e6193c1c38e07285e020c1f980730302482c42b8d6519da1cb20c0c57b258216c47fd40838842145429c405d847a17e40ea8607101647c432795410bfe17d43028241050216fc003865f04ee0f5c4b481a103d601740c083a5089a0b044f181ef2079017602e903d10d204dc676405d8b62020c02e875120c916fe13b88650842109c2268277000e4dcca0683f519ae178c45487ae850309dc1b98699101647c41c3825d0c4a0a022b7c1eb12c90a06405864f051607bc4b489e3207a15ec2df82810add17e635381d50bfe09dc4b481bb13c610561f8934283ab10540ea8595000e10c468685f30cbe4ada20ac6a503aa001c34c869312d210541b682710e1e1ba42a284c18c22285220ac595047a001c2fc826b0bfa17bc31a880b26e6193c8f88387120613040f784148d4b075434c89e10bfa18d4405824b070d17e60038d0d04ee17cc37488b087830f0463141d583aa17bc00385f90c6e22620eac1d50e8a172403987dc83ab001c0ea85ed8be6180c66c41d58fba1f5c13b8241047a1db46708073227644c43e483f9208608a43f686a504ca07542f647ed89c217b23e4c88f0f911f5e3eb87dd837627823ebc53f04ee0dcc3ad453b8342432473490c3217e14ec77447cd95e20d3c5eb45918736136c0134297852e1642237c46f22991eb60d09131023e206a387d4fb0d321a4c2a046f38be61bcc65547018ae61c02027c1c1009d18ce6a1870e8a97001c31944c18a96130207cc0f929d104de26681368f57024c65e411582ce0452147c321051d1a363d685170f55037606e92fc84c3016c13043c58d1a0f12323c6210c8d15662ee85588f7f0db44c747b98166350200dc1f700351c062b58700809f06cc02747b38562214a3d7c4e117691eb61cb88d28f570e5c46a47a982564f7a3d1d131091e06823cec3c30e5d1a2e2378284808b02fc022465785221a2c18285711151189e845907f2052021c7f043c387861df2234c1bd038a189a163c9c508c20b1a181c2c502fa05ec70842c78cae2712162cecf20ca05e472a42c188de0c0a14fc1db08d1040e150829f0206480a14dcb8916d60d345af41bb83760b1414d82c71d250a6e16082bf1d4506ee0dd829b1ece0b3474843458e260d121fec03707f91e6e1fa805924751d4610d8f70858b0b0c15e82c51ddd05a61508169053d130e3a8889f1bae3a6a1e2c3c509851e5695281548f270fcc0aa478b82aa165ca64478987821884224416382c602623b4d27713ed1d4677487dd1edd19063b4864116f5) (q (ReplayFast.packedGroup 6 0x17cc32f8673000a34c22e1c5b3009a1afc41b85c315d61cf45e8834f16d619cc54985fd275d17a63bc8b8c8b8716cc02686bf18061c6c5758bd1069e2dac003866f07b64f8c46d8c01099a1b7c56a45b38b6647ac57545b386b2379a109d1f5281a084a2abcc2917e20d5c96044af8b2e2d6222fc0572795105e02e807087f3099c00243bb8c92001219dc59d0c6e0172027d18500a6004c02781910239029603d879f0eba46249c280a506a621720cbc3f9022a065c19d90a7055622da19dc3ed022a0fe40cb90791cc600dc3bd817506760eec3f48763103e4b44816807d211e1b544b481a087770fe408a83ed032e41e410f86b7214d0cee83c90a701c625f20cbc19707f20fb419d8e5720ee0454367817504860eec07180a30ec6213c20b43bb822a0fe40cb83ba882f18b42f343bb87da41dcaac87711eae085c7eb825504ed0cee1fc83ed032e41dc82e877b2ab2045405f87710c5a2e1c60283490f462f920cbc3f90ef6556408a86cf067602cc05f819707761dc413b92eb0c5a179c5c38c0517ca21341a487e719023d521ddc0b901660fe41f683d7259e4e620cbc33b017202fc05983f9022a087c3bd9067032e3b6c1dd83d70ee219921ddd5210fd21e645d48f62832f55640cb819126da428c257909709121d9219dc3f9022a087c19d876d07da1b3c0ba84171cc200dc35e908d0e8e40ac36a93c30342428c2e187df0fd21f8c3a487632312029405185e90bce002c2ab845f077610e42d943bb991a53dc9068457077642022e1cd911926122484b93770d7e151220bc11504860fe408a821f06760fb436781750b8617a4423884d0e92457c3f3841707ee1af421984730c02455472c843b07e22adc39f8b8e882f0cec3b683f9022a087c1f686cf0f5e1b542ee8097278644c40d084390f26323420b45c387f2045410f833b0eda1dec1f686cf0b8617143d587af0daa4f0c89881a1087218c43d6879319191ebe72d83e70c5a54dca9447ad8872105c84547ab8b8a170c19d876d07f21dec08a83ed0d9e145c9e19131034210e43188793191a105c84384890f551e4e232864d0f26483466947939b5a4ddc843433b8eda0fe408a83ed0d9e1e4c8509073213e162c4ca87ad1cba0cec0d092e309061eaa3d6c3ed07f21e4c83981152142162c84f823b1ebe409c01e85c708e51eae2c583e70c5a54923c9c1150f264b7495b47938a664adc34288108edb045438fc0291a610cee36781750d7a422436a833b204d1af603e8ccb25b64b42351c63124650fe61fc877b2ab207ba1fcc77b022a001c39e86870d4619c4335871f0d821af437584f70f5608243c9863107f22c8405c876c8f571a1c060913b22991e4e92087710c491c7e39e86870d4619ac338811506e21dec003809f0aaa15c42be871f1a524b843c98229153e007ca05479385fa090c05c80ad16411c7e3438371018245340de81b5038a1c7a3bdc115112d1c2e26380070e161c222bbce911eae12447ae41158aee17f41f681550c0e001c69780710482078c08a8db3171e22043bd478b8e7a368466c422783c6019c03282268ef708b44b1457780ba02cc3bd86f50aed1dee00386030be617f41f6815519b10fb61f6860728020fb43c5805d288a49021f6c79307da16643bd47a384764b821f6c79307da0b8c2cc94c887db1e4c2cc800724f6012405f853313e2454c96e913122761d9c99d84350486177468982550dfe0fb43d18aa302fe37823d1c5990092454c93d8533191a53dc91792e28dff113c2da8aa329ee488a23cc6ff0c7a44d423c4793983e39f4a8b478b8c0e4a922dcc23b0b7100a638980288f0f4f1c3ad477b817e02e43f5463b88ba283a167c63b059d1dc6003873f24ea185430b86d28e7f1cfc31c476d8342090c318823886c30d8401c87cb23011d965ff8be306922e023a8c28319f50cee19d881e8e8f4e3419dd2db10b90b4ea2d945d05a50b4619d82d084171d1c24e820a8e8f3df42438e9488e718b41f384728e5b068c9b093308e4b06f40f2836d0e4a0664074859e8e4b06f40f2836d04de04d20e8c22f03a11c860ad924a8df306e46d582a28de709cc03846a5863a0dfa2fbc6a30c721a0434185f68d3f2acc610469b86460012347d2c11cae41e464b906e8d131f14227466784e628cc18e916c8cb70c2452e82e91021196652e84b51869094e32c8ab911e63d7c7ac8e271e3a3d743fe82528cb341cc81f8fd720da41c44b987f08caf04840924655800e1daa31fc87d125d18de13780048c6b3d947138f671eae3d6c7aa80370b8a38040504483a27e41d484a84832139189694a82768c370404a8542e38a66068215dc2bb05c517fe02980e08bf3016499742fb85f6083a2f7c131176d02ee05d8c2c8bc7178c9a88cc88bc73ba473481792191176e22d8b0a859f0b3c7b4445388a631aa287d11d0a1e3a0222cd27508b10346068863c8b9f14e43b7853e8b7f2d4c660459b8d4e4adc33c450f9f4a1dec883433d800e166c287430d8d321a4c2a085310e1e18843748544845b1bd4379408d811a0c5c1868bae8127024c11685db067916de32d8b768a0b07040df85048b5f50fc10a88ec8b5b3acc80584911ff9152e3c3905b1f660adc78b45058202152a067c7a90a3a149c5a48c7918ca141430680ce8b531664a69457ba0ea21fc76c454d9ec6) (ReplayFast.packedGroup 6 0xa9c3a4843108f63f7425683b9087a51c47ed40cf8b2e085c8159081010e51c484640cb924e039c07580e901c6092c07f81f9005e248403a8037018e3d8c2c2931c818f00dc98d8c80812318b445b40818d1e18d200dc01b004f15b413492a88037006c033806503ea006407480eb01ce09cc07183d704d24d9c9548d37050e15841e085f1005e01d40138cb9010208f4689854d012222bc05589771cba0e3473140ab9eca389c7ac8f5b0c5a118a048c0e30a9a079c13987eb0d1e2dfc7b28f55112e18b4063408181d203ac134936703ea019c0138223048601940738287005e34dc2f892a90ad6158434381e7003650249b480190102166c09486a30b6213341f98d4d099223849b9408184e6236c16e951f12c624c2013c06703ea019407580e701d209a49b38287005e4aa42b083c10ad6079ca0493690402006413982fd010a024443c816d0cf606e446d83db0b9e05bc2a28081004e1644095909c8103033c832401b84d2019c0fa806501d6039c9b38287005e4aa42b0856d0d0e0a9c0f3940926d200642cd812907e61a8c0dd86990a8a4dcc36086eb084a4a0c300903c803309bc00380ab01d603a4134806700ca0c2407380e301a21a9c8fa940d094a197406f82a72a8e0614336801b0cf60064017822728260b641218221012e08dc21581c31172050c6e4828b1a6e0204287821b1f2e3e3471880cb1f4d0206040831d023e133c8e38a6d154e21dc0a9411f95622ab4537834d02a5006e090830901a21a9c06f866d01560614252940d23ea03ac074826900ce019407385390a7e05ac042801b125a106c6e488b9071e373411281c3046e1daa00dc309094a061429c816b010a14fc8fa8269024a10cc236828f00362abc530818506121294498811e824303440558309094a03ac074826900ce01940738963126204841fa84391a6e196ca314121815603a403380d10612037caa387eb086a5034073892d089e03ac0328963030a12948fa82690306040414395330a222abc5518347024229842f187a9043244620c1c0ab01d2019c068830901be551c3f58435281a039c496844f00ca03ac4b186a70cda06148fa8269005e504c205840d08fa197c21583c50d5208141008120824f3e742438e9c824309cc09085e30f52432488c8ca12235048613985911aee033c869862d21a1037e18480d10d4e50348fa80ab01d603a4134806700ca039c0f7828705d223641b1802f0242037c43a892d0a22113c094874d048644cc04b81eb086a14ec093808082430c2406891f5281a07bc033806501d6039c14388d901d209a434381210d4d049e139831d062e35f2090c02f0252048411992690b9d034605580eb01d209a403380650612039c13983f107e603440f783710d0e0a1c01780df0d46049439e8d310cd619c43758c630486098c1198da5051504962e7952b0a7d04869b98a9f1c0d037e21c8c3481a302ac18484e107e60fc4033806501d2039c06880df0cda0b9206fc26901bd047e18484390b9e14e4017828f26a636ec1ca865d0942194492c850a81bf0c241218b2705ba318c333870108661564488801a81a30c2407580e701a2049412580c481a303a4073811f005e0344336867518c6090c04b84330ccd034608f802f01d603a44b1830901ce1b8c9d880d102420b7c14882fd04862c9c3dd8af481570c2407580e700ca019c0038127015619b435393b105be0b949af84e105220482055c06700ca0c2411e80ab01be049c0c180070c0a181c07580e904d2039c36883c1045a1a9ca0684a503860a2416e822701fe00bc2e7834b12c90a2616c80c50602195a116c00700ce019407480eb01ce0fc427087bb0e561b8c11682dd060204846f5422d800e03a407580e700ca019c16c85bd044e1dbc2e78965004e04ac1694183800e0a5414986d10e3a25148fa412781be181430385f5000e08f4055830901d201940338273082607bc8a6846f2a3e44ec2b78297053219e444c40df847a02ac18480e7024e037c2ca86a70dc60fc4227866681bf001c033830901d209cc9d180de824f001c11e80ab061203a4073806704e617cc301822d0e7a336429885e10ce619ac37483c1024e1a2c0f740ab800e09a41848273255215842b580ab0f161822055c067000e019407580e7061203a41349367050e00bc03a8d370be24aa42b6856b0ac20b9c9b480e307ae1dbc30380ab07361a9c44c83f32266060c1ed812905461a8c0dd82890b9e07ac2d88f7087b70b7c172935f05fa03444b1439b80ce001c03280eb01ce0c24074826926ce0a1c0178075255215842b683c11a6e080413980e310160a9c91a85d90d320fd441f8963024a0d2c0678e6b1ee225dc868434b84e60e6c5728027063a205436b42fb8e361c4c07982fa85831c4c17b82c082a71ad4399851b22824ab2026c04d02a60d2c2e1415382a629aa15dc05d112d054e33b8309009a054c56a81310b860d2c39d8dd117c505562fe879482a719dc1908600809b0f6c2d9804d0e7a18043398153137e28c41398aeb09b6192430185ed06120c840aa925d0fd6168400b85170575054e30085b3009a054c23094568cef16cc0268601112e17b62d9804d0c0219cc00385ec8c9319cc39e8a928c0319dc3008adf06922b12300c34b06aa2d7a2e1caeb17a20d3c5b585b3009a001c2e188950c06))))) (q (q (q (ReplayFast.packedGroup 6 0x3be7ab83e71ec5034e2e5902c819f033c07493c6819f1c641208914812b487406780e90129033e067807100ba090c0c8818b01fe167a067c23d04764a54121811f01de10e4020809500d20164666923d00e2034c135811b04721bb41b78659019e0fd208dc0070235034e08f80ef0872010404a806900b20b5204ac11f227603bc02082730006078c069806f09da480421c8059028a0bfc1378a5d287e309c048809481a7165408f913b0082000c27681e32402051417f819f038201bc02c913101de001c137812118c6034c33681ee8243047c89d8041000613b40f19201028a0bfc0cf8167038234bc0778d9714ba034a08fc007031a064c08f8787000650a4697824b0399047e003827300e233343ad837306de017412182390237158c2b9889081df01042d4800300d2015402980ef0c7a500c07fc917278d03be2d4800326d603bc02e837881df01042d4800300d2014c91e927b0b3230f400380df086a4a5413b824304b2177432f86fe81a744ec07780df22760104a14806f00e213b402c80d302ca059c0a293770252120c153825281df010461780df285201bc0388d7109c604a406984cb0cda372a06fc00300b9033e001875b008201a4029800707e20fcc0c880cf12d219d43368c6300ba001c21c88911429033e001875b07e60104034805300aa48f426682d312ca06440f2805d019e1b7436d90aa819f042421c8479180e540c54c4095a0ee410483380951ec5032ea7a81eb0a5e0682063c20b2a69031610a821b0b59028622383f48133465c03e938e80a3086410d8f22809b249449340038c6e000a00dc36d01d6039c21f401984560b42001c019009a0144001892d01424202001c003003203a407183d7003639847b1907719021fa43b18067047a40aa04ac2b12581019e01a8d228037006c00c80e91242000c00c80e307ae019c7ab80370b0a0e743f48763047a01d66918f3280cf085c028c04d0006006c00c80e901c60f5c71f8fd9125a08f4032404d8006013400d801901d2038c0288e3f1fc63c747e3823d1faa3edc158807b12ed019678e8fb700f63f8c2c3809480a3006c00c80e91242013400c805101324102028c003047a00640288f33042e40aa028c01b12ca01ec02883890762006c00c80e307ae0cac03a8065124e00dc98f85531065019603380e90006013400d80070b2e0c041f9801900ca001c139826904de073c06280c7166228fc59581d902a24402063c2031742295c0ec91010faa1de40a4812f026652145d240c5966a080c5d340038036006400188ba80eb01ec01980ef02ee0eac69d4003800624b41f9804d0036006407480eb01ce019403383d700ea41047e38099842e3d0a03ac92103e6038c055838900ea01ec0628fe31e3a18b42c085a312ee00d404c827f1a89031603d838900a203147b1803509d61d7c13e8d44818b18b42c080c6815742047ec80a1842e3d6203ac0e300ea0cb47f18f1d1f6e3f7c31681f708c63f6c04b802f018a04047538fdd056e121c200407581c602846c8902b1ec6427c0fb8075054e123c6ce40759b2213ac93e80750f1e00bc3a48101106a425a050c21719ce3d7c79980ab03ee025c01780c502023a444428f5c8007006c00c80e90006248204cc5c7233a4642040c62d1ec5000e00c804d003603ac073806500ce038c1eb808103ee0264001807500fa00bc050821f073a1fa43b180a3019e0314065912d02ee09b2065c0eb01ce02040fb809900ea00bc03e80cf02020314001800f043e0e743f191890fbe201c07180d101963d8c7b285771eba3354487843b08e9032e071821f073a1fa43b180a30fc6462496088bb0196179a068d08d1fb6085c7ad40cf9a3e3622065c35b2079028600d8019124d0266071809d124d02060718081013a41e481f902320ee046c423915d270e4172040c00300f640ac7db9023205a16142d2874f0739013600d801901d203ac073806500ce038c1eb81f9014224b4026808101a2026403a802f01fe324403d8d46818f046c2d28330813b087c98f4099a69e248404ad31f124d020602680a1125a0fc400d801901d203ac073806500ce038c1eb809501021c9c0e393a7098d02066ac81f901fe00bc03a9219054a0a7432782a701010256074801901420fc4496804d012a10cc40840959cba427c850908920e616142e2803708e50136050892d07e207e400d801901d203ac073806500ce0f5c0268269047a092c07f802f2432058c04c81bd013a055c39187150e3a36dc10e829d0c9e025427a86fa812b01d407185cf012902760638d59013a0c12063c21d274a15b432984c707a9013607580e701c603a400c80a1125a019c032824b03f203fc017804d07e2108403a801b07ae0256490892705a6031c2a38f5e809b03ac073806700ca034412581f901fe00bc04a85d1003609cc13780cb0c12065c901804d12c9032e05083f10b2a1a9a050c0cb00360064032806707ae033c07380eb01d2038c05040d183f2347c04b8aec814307e4125892101fe00bc03a8097117602840558f62814300d405087590ec61d2442780d11fc642041fd908c81a3085c68a8fda819f08f4065c01b003203a4032806707ae159c06583f31242032c2cb80eb01ce092c06794710881033e0fc80ff005e01d42cb80e3006a033c7f18fd91fbe168c05089770eb2) (ReplayFast.packedGroup 6 0x50c082801b000a0e0c1c082a5037e006403883f30d3a1a5c0678264820b00141c08143054a06fc0de803f00e201746668c310036070c34e830309c20c349c0810502ce0a02186c07107e60996245827104c90c0e0de803f00ba1a6c14e872d02ca2c1c140cf490111070e38e8005028630c4133827104763b148b281c306820c8c15041c3828600fc0028381054a06fc0de82ef04e2099c04482ab00e20fcc6668c3100360c0c0b9852d09fa19e4140407580ea070a0dcc0750371081603a8204843b01d410e430580ea216a109c07504250c0e03a86f8803301d400c430180ea186a17fc07506190bf603a846a85f301d4238408980ea0222179c0750dc1064e03a819285df01d4446405f80ea017a175c07511cd0b9e03a8d8a85c301d42eb42d980ea22b216ac07519f10b4603a853c859b01d447b42c580ea229a160c07511410ade03a8754801b01d400642a580ea167a14dc0750ab90a6603a8544852f01d42a1425780ea0e1a11fc075047d040603a8100839b01d40e6413580ea04d208ec0750239033603a80cc813f01d404f408580ea02120a1c07100ba090c03a800507020a5c2e680711862095c34d84e10285095e12b9146852f01c41f9805d199a001414b841908661774121425d84ba2b6200dc0050b1e006c4b4429784e2285214acc7918fa304c4c08b1c85271ea428e85270a5231ea148c0751d8a0eca147c2c31ded0a2e1a7822c8513040c91442879a6e502ca6a427f8c3e32ca13ec273082d09b6139805c835306a45c74263999a4b12129c07503ca02e4289424d80ea35aa0e3c2cd0db2071a125c2c900720d7a0ffc2b103fd08de2c782e0845b3bac07c8ee100863a4c1168217244a3aa207cc0f91dda3bac11b8e1300ee1f8c8c487e10e9618b41f3858b297108de77580f91dda18b41f3858b1d2632043f19189232208ec75e422d9d2618dc775821b1d9d03e607c8ee11d263bac10d82171d9e3aa431b805d00d903e67758e930b0e0904709823d1d7a01ec1f3931f01c6105a051c2bd05520afc747409d83ca0c9a048c0750dea1c3a03ac075049501de2c282ee80eb0db40024065854e49e2012c0e901c6249c4908037004a0f9c11987e90ec601dc11e8065042e01d203bc3e7006e038c45d8091121e10ec008402581d224841258003285234bca2880e701d6038c03b823d004a10e4219809d008203e204ecf63124e092c1168d4f215208dc30d9549157101de7b18d75124e00dc815807b1a464c7c3b1943f12561fa46178cad045a129caa490a909724eb2012cf63124e03a44908037000609cc07188bb004a08cc5418c27013a4b043f4862b0c5e01dc03d826f04d21d8c5f88b3b014607641bd40259ec6249ca1f892b185e08b411b8ab90a9a1edcaa4802505a508de1168f6305922592119cc81073a16147b1422d85d63a9a115cd371aa9089e02b84ef000648ea112c4310cc5088e3a192a6841703642254205800a0e042e64025897213e40128c5a83f318b40bdd4b708e505e60fc817b02f239b20fcc5e521a107d60f2819883e71b642c4880e81ff160407f41c7838e156c28641eb800601a20e7c6db1e21071e2c48669201a324a0e1c2f90ea903e607c81cc83830c848a641b9885613dc2a086fc83070bcc2a440cf8382060a027c0cf009d05462908720804300840a840c98a4a03220d8c7230581067e1cb863e83270a9c2af418d807e1aba0c2c36f1291060e0d9850882ab0dd4502415180260f0a091c1370245053e359851b09e1008e011829a825f14bc47f40ef8da61bda064c1db09b6444205dc303058a397c0bb8ed88157037c05540b7986a236c52e40ab82aa256c30185f319b2055405580790ce6065c2db40ab8bfa256c30185f30f16259203cc27104de1992008c27300062e3c05b80bb0b3a03ac0738269285201e41b881411ab20a0c3a884ed0022010c0644079800609cc1378bf3150a01e418e91a9100217a43ea407981de09a49b3800304e609bc5f98a85063a0764a288d2f0b3a2e3c05b80bb0956038c8d487d50ef201e4021812f08da1334a42407997e60c748d487d10f4a1f640ec83651242249c0a880371176027405591db00ee01e403d87df03621d2409891a1049a2cb2077c26926ce000c139826f17e62a1418e8d2f2852039c075859d171e02dc05d80e3125a01641e8806f0ada248402080ef029e054421c9319209616fc6154151924e2e3c303867d12ca0d5c1ac897d06ed053e8d487d50ef20764266812f8bde053a077c927049615ac5c7812f01de24ac76d8d4f09720f3c854815108322ae430382a726e502ee05d800304de09cc542831d17e502ee001827304de2fcc54281d90176060c0b7d281254502ee0b780ba83072a141da84d702df116c229416d80ba530a0b5c32504ed058e4d384611515054e2308bf882a316b4aa48215281e3e0a0a4c5071f0504be1f3804c825b04b439c873518c104b66028731180d047e31081570f1201c208dc11f1e2e049477c811b0b163c54751803d08e64b0410b821b0b8e3adc76f8ebf00ae095435d820c823f037c08f4067996204b403340ff8c5a03fc663412b8b2e107406f83a6824b3c547518043042e3adc02b812500dd04a61388004824b085c75b800300864892090c5a3276d047e7518f150436167476f411b87ce3c5207fc5a30661)) (q (ReplayFast.packedGroup 6 0x10c034805712c90b46163811113550b2e202815e8583010c276859d12c90ae600d8964856f03cc0f542ad845a40f416182ad1e890abe024876683d707ac037407b8dd201ea11cc267047203ea152c0730f6a01da151c28712560fac83b4287a0c60a94001828700de010c8c182a2854b418c7af807107ae0a8c91288b285473d7c021804105720b2403b42879ebe015c459425b8af621fc12d42859b3e01cc1164233853a183c15041af854e06bc0dd41cf88c231820bdc2c90596046a05dc1e30e9902ae11686d9039d01e669c919080ef3a4476d80771da2010c10b8ea700ae02ac037407780ee01e476e407780ee18b476d407781763aec03b823b1c2102ee748803d0b2601dc70882411dba171c2398eda80ef3b6c01b858507ce01dc3f0874b00f205ec76e40ab8086000c91282af1d4d01ee377809e80f3037c03c82831da101e61208e11047a3aec03d8e91006a3b6c2c38ecf00f202ac06b8233258202ec3ef834f084245748f08ed281570f9c76d4079a54a3b4476d83e7254a3b4403c80ab1d22155c767428381be510a140c20310de1c3417842538dd61bc404f42118a4a2a42104d24f151d07560ea8b0b08c2176c57b8003137d07560ea8af704e611744df41d583aa05b458141d584e6115c4df416d84e605b20e5c983198d07267f390a8833b3f1c10b9040831330c403884e1275905ce10c8f30828b1d14467414191da013410d83d902e503ee02e824281e7014c02a82f281c345f43268d8481b74dfc35340cd81e60842017c115005d02e60038554815b136c0e4409d848a1ddc2b8402f805e4b8411d802f267619cca16802f02ca07d40028196805f065c34a80070cd619c4339873d005e02742b88267013e033419386eb0412038204ec02f0ce60274318824305c208e204ec02f000e19ac33881a105c61bac16286110aaa18dc50a402f8d3a1a5439e91b7000e02cc05c80ad005e2a246189530805f02fc0e580b3000e00bc26082c4805f1cf48db947707da19cc338934f017e08ec0e580b3013a1a7400386eb09ee00bc0a0909b272612344118969152900be38e823b015a02e4059800704ce036c193802f0412478c07d819d0b7102761fc809c81c3068489d8145060d0276070873d013a05040f292d9102105063758673028209dc0e581a10c624b5a0a0c67303c602cc35192d681c31cf404e86fd0a66204204ec69d0d2a1cf48db80070cd619c43398141064e02740ea86110ae236146f183c707da09bc35180e10f36062438541d58d3a19ac39e91b70d2a36143398671000e050404e8327013e033437583c9079609bc13386a301c20b4412981d4828336140a0869122e215c494b809f10760c1a114c63b1841072e12084bc8387059c28f41af80320ad20c0c0e90c6502c6124881080c3018400380b104e20182058c0b10612297434393dc81630c2461a946d07162aac4b6829880c3004c1848624802709bc00940278d0e184a009c013000609cc9f393af08b60c7454b4013804e0c2400181c30d0e32d402080610086004c69780e9016206046cb8269050d060618480030d0e32d40099409035e0042058c0030d0e32d402080e90501009e184800303861a1c65a804100c2010c0748007086602c40138d5909c60604a3140278612000c3438cb5008250a407481e30e1249a41148027054502c60018687196a010c02080132852039c07481e311b649a4593828128120b940588b750396241c14c41cb8006072c57f8c6300210a06384914c8387000c0e1845b14b5060642a84d9030210b2132c4dd09a62a920e1c273285609cc18e831114c5046601c8119230106360c689cf08ba2cf402e81c2830f18640c341c3831a273c23084571696530c5a341b982fe25aa0ccc0590ef9063613982691696000c22d8b3c83030c5c6c0415d9386115c5874127824e120424c8e9882b34b742da81b88293056419940b5800634bc00d8397004a0524003826f0c0a17d4303896502ba296c42a8285187e12d40de8041016a174a0aec01b0292181c13780e9072e00940018273000e0f9c1ec8173185e06040f78d592a8a0a0c3948709065e06bc0ae82d2830330bc00d82dd05ca193c36884b3002105261cb80070036105c1398003004a05241f383d902e630bc1378a5d186a0b9417f828282e716bc801414980f24f9a0a1c0cf12410136493804d0291036606c821504364072067c0cf042a086c72640d99f5e086479740cf9c6a0864711401b8b1e0014137801a8113383470582171c3d006e00d800507060c242668071199a0fc41f9805d019e473c04480d9034210e40a1869d0ee6278419183fc81b30014044807107e601741c180cf239e0fc41eb8ccd1862006c1c08007007e0aac152818d04761df406c80dd2786374c34e8263264e0a4c0b982071ff650cc2d3868d17de060442b4143a5ba4f0c22487bf05cd041630e81f48113001c002838100e20fc4067808907e601741c1801b020a06641919343056e1a74696845923da23ea082c007000a0e0403883f1019e022402e9343037e112c22785d5020a328c1214105819e01c41f881bf0896113c280871d00ba1a744498538811330c4038803f054a06340de818f01ba108c04440cf80e20fcc02e83f1000a0e0c1c0814305560a940de81bf020a033c177869d05821eec19e8502819f) (q (ReplayFast.packedGroup 6 0x16c0dc419998b211845084019800a04941c08018828b0c94339805d028a424a0a0c51b092d04360869173159503c61eb807107ae18dc0a0827301e10506a6a825d028250fa0c9c45d08b626ca0c8c5511385062e297928e830f0b04148417f996e354c94d4165a516059209ac0e90316064409a406d8dc601b20b9ceab059250da0b3cd13086d05965b9834d16c904fe0038743048212da03ac1f7053900860de8074803f007c010412b95b60fa2093c753032504861f0812081ff0fac07f40d981b222ea08ac3090825040620186b081ef0a4c16940f3839204ac10d8172817701dc05d821b04323a3205dce9f042a3aca059c4af01be01c4134859d016608ac00840b581e6481a059c0b5009902a60548f0f1dee122478140a9a1d6128c8894081843a08da00bc0811ec9003608a8273027e06a40b28167020253540ab840f27d2078c0068517060a02a400b80f7016602ea054c0a9024d040628b813f022a05940b3871d02022e52093c1e3053504060f181a901aa040428b80b30336001c0934165822a09cc0ea93890a4e357208ac1a90cca18640b282290a4e075408a873e82cb059422e8c290a4a30820b2ca170a4a283a09fc16504e604fc22d87fa82cb04fc22e8a130a32283a09fcc250a323082095c9231f6102c6058812b19d1047608e81ea825702c454b845b00062a0a093cd2f039902de0b2828d10f502c6138812706121bcc13989a914ea077454880b1016e2a642928d932456209c1a687a514d609ac32c8a4102da080410440b7816e049e37982731352115c5478619024e017439f412794ea04ac09385a08257204437982731352115c0c38a8e824f084454c40f981f20fcc02188aa81f339f4a7686a681df091495440e181d2098a06dc287093a01da044c077059241a2037c2c3057a03e2035c45d17f100ce1d183f48063001c105402b8ac215b4341859a800300c40cf82e300560004093936b07e600cc1d4841b0dc601ac0ab94bb089101ae015806f033e0b8c000812726d61b8c70283f301e100ce037819f05c6000409383f326d600ac0188b591cfa15842b185690dc6223c0778033086a3814035840301e101ae5ac85691cfa0fcc14980f100d6007c0cc406b8e5e02ec0354033806600e401a8e1c806738cc0198e9c80df067c1718001095e049a036c7430bed000603780df033e0b8c266802b00de1a9c2cc806d05e20fbc17785a3000e0f5c000830d027e1604316864d0b82224441e8749077a12ac6bb406f805613340cf80db05c501b6015803900ee00d410d8e1e8057067c17180010056022403780e107ae0fbc093806d027e00d470c8e1f1c2e388443184ad025504fe00082f1060e0c3417784ad0b0204ae31685a310960ef2036c089024e00ac0cf82e301c20fbc8be806f00da00e41788307061a0bbc256848709d1049e70d803917f90386044802b00da067c171803126fe0eb41d488170ac215a4078947302ae09b420394a315120f4a037c03101c2037c03740e1833e0b8c036812b011200ac2c78031110251ec00189e3288a012c0fd812717f902260cf81b305c500ae0cf82e30366067c171892d006200aca42813f03d500ae0cf82e30b1e022407087110056027c092c745000900ae044806d0056000ca6a80f08057067c171808902fe1c4c175802b0d0211dc34d858f01c2068c036806b07ae049402e89e1033e0b8c01887eb0afe2324463854b0b4618b42e0883d0e92456c21d8a14824b0e8c47882cb0812012c4f182c7097e045c330812484db5354008417f833e0b8c2c7808901c21914342817f0e7a0bac23b802b04da4c0c0018c3084db1cf43c0875681c30b1434a887529b61afc070860a811301b40cf82e300621c8c38a88170b324dfc32694db00060274003857d04ee081466683811b9a1412036c19f05c6163c003806d04da18540448321102e1b4c43a408984da1c8c3a18273033e0b8c0448311297a1a82188c5990c9e02e2044c19f05c61a6c0369217062200e401a80888623067c171826d0c320c9c18882ee864f0fbc55b4311860e067c17182f104da1a6c03692170c5200c42d183111d1e3a34190881717fa16641f188830fd620d40938749084e20f418685810b810c8613994bc8623067c17182f10d3601b490b80331c4a388c442801b1c610c3671b80331d4109b63a1826d0c710c1e74c80331c5d0bc674f80331c690bbe71680331d2d09b60cf82e3006209b4a3d406d84e6001c2b0856d0c2e01b402e889080db01b4a5d87ba85c721f471580331d290a46148847c858336ac080429d85c21b4a103c73506fa25320dccd37285e113a0d9c637297903c60088a0680d30b8c16083f30b1e1a6c1f780030086001c0348c31040a00144b4805500ae0e0c116834301e206cc103827105e206e4095820a840f0e0c41f8271037308b4471944928aa15943168193238a2f320d9c16503420a7441f8271289235dca2a85650c5a13ea078c2c107de000c021806900aa0d0c2c78969045a014c02b820507e6001c99681b302ce0bbc181888105e206e4a248207093203c2178c2f128910c0e20f861c85e3081c24c804a83670b041f78003008601a402a83430b1e25a41168005070608140d98d43008e10a413882671102141417842ff808607aa179c05703d50bc600182c7218a012a171c2c10006) (ReplayFast.packedGroup 6 0x772006c069216e3dcc01b800d0676419c00c819303cd0066006833b20ce09f403490b701d600640ea8f73045a018c037817921ae02440f692c0801b01a485b80eb1cda00640ea8f7321aa00f41168179001a325c960806584024302006c03d003207541168117001900f603490b71ee600dc0c980652581006603490b701d63dcc01b81f7087210cc10092c1054e0bf403490b701d63dcc01e859303ee10e42198201073a1f7c40392c1054e43541218097006e08b403784fb20ce006c865849d04120fd400c815d009618a4932810b12f611d48634019888a110c00c4209806e01c2100c069216e3dcc01b83d703da03c40c9859d045a018c83382c321ae2ae424890c709722f7a0fbc069216e3dcc01b833b01be419c0f381ed01e2064c116806f0f6e2ae486884910842431c9ce84b9023e4f820f3c33b258207660ee806e80cf01a4033419380d20762075c0eb00d2079c85b40eb847601a401b8193216e3dcc01e80eb20ce0cec86a91db0fbe1d2496082a7045a006c865849d0a2a07dc85e83f5044a117c86388351fe107de01f819e81d73dcc03490b7006e064c03792c081cf107c50a406380c608b2071c22d00d242dc031cd4f1ee500de03490b701ce43542c5806301d239b4058863720ce038c7b981dd006e08b4037918115721e5c0888d6681cf42dc0748e6d01c608f48198f730b261e44033c0b303d9018e31b896501c6039c860800300c603a473684331ee608f4033903280c710ec21e80632179039e85b80e721aa1084868833b20ce089c7b9822d00de1eda073c0e9216e177c21c822701ce03ac31b822d1ee6419c6a7806f21ae2ae41808491218d079e1cb822712ca0ae431b81e38f3616720eec22712c907661eb85f901e1070e2998dde8047008c060418983de47d41b140c184fa0de2011c27d298609cc379827d199a0fcc01180bf001203ea011c27304fa30c40cb8271071607340c482ab018208ec4b282330045062613986f304fa30c40cb8271071651b41f981cd048617ac61a87430bc22aac0e1800d12d2062429a810883a7087ca904051809a01441ee85a3277104ae59282650769034e01f94af0e2d00e6220812b00720b2413e86290882034ca1383cc832700fc0c941cd84fa127a0e4c27d0445064e1eb92cf01e1024e02082b680430084049808482c7064c0b140a3855a028c03b82c905663d0a011c02311be09d2004ccbb0011071e021811c83730bd46ca410f801a02c408881d481fb02c408781d4810703f41188082836b167400189688367010c17941a384aa1a6c9b3419f80b207aa0a6c4a7038d05266768d82828b010411881ea821b4b8c23d82de805b00b4061401d803a2b0451483131579007600e8a2f061628aa00ec319061e2b4a00ac01d002a07aa084c25b00ed020618f8080818704240868145144a05240398867018608b20a4c145144a017439b810d13860dd453c8267031a18340a68a1f09aa2f1c41588270f7a05244f9870513de0c5477e41498f860d4c35a8367029219fc13c87a113dd053602e845b14121d1419285e0828b0534360819f028a22520cfc14d021a0dd453c81db00ba219c4f28267031a33b4306819b06760c8c8d589ef051204c41018221049e4ce43d3414d821a01740a683250576116c504414d93e6270c039886705162792086c74500ba524c08489e50e6e099c94a909b031a33b419d89ef0c1a116c504810d033e00bc693889309c227cc35687c1143d0436084837514f20794133818d213627bc101949313ca33b4512800d025e02fc510810d13e625a4934410d84f60bb41a8410988c20172061c9c306b6279202ec1c90e8a030c0a68b97021201740038ced021a0cec0d98c7d0dce1afc16286110095030e02e8b1d18f2056c0e4814d172e042451181d31552238c676810d06462f2c09883690f0a030c0d141b3829a2e5c02e8b1d06b60a1455441a384ce06320a6c109144605346098325036631f433981a3037106ce55481091446117461c804b0e66053460983250e8a0a9c02e8b1d130e262c13391b9031a06d41b580c3236a31d46bb813306ba06cc7ca8beb29e631e20e4c14d18250176084805d03ba304a02ec109144606e4133818d00ba31f4084804b001a04bc63c8aa9039235dc39291b4839304245118141104e1e9441587bd0212288c84d929517960c24098828080bb0424511800d08ba30e429980bf00ba0fb421c41b38bf600342018c78829b04240ee414b8a5e078a084c1090019043603988e300ed026e04d92b2821309bc5548c1303b2072463c810918fa1cec0f3810d163a209441887db0d4904360178c1e8213079c0e48c790d66304c39a86cf1552076407181cd06fe1f543ec87d30ef21f3c42f8109163a0a541ac852302fe06cc086814a8213304c554814d0212377c28b85a08393304c0e4833503ee079ca5941f783ee2e5c296878283ef079c19a8b1d18262aa439d864283cf2aa426e80031871078e1df8403264107765548a2306ea06e402581dd291a288c0dc804b06ea04cc63a948904ed077613b94891aed073660981c9863a2aa20dcc45d187106ce0bf931109ce4b220d4ca55062a2d5a0d1c1e700ba1c7a0cfc02f2a2d066e039886700ed00360cd819f17fe02c418e869f001a16820cfc26f04e232220cdc00316ce05b4644405b841a)))) (q (q (ReplayFast.packedGroup 6 0x1b0414b8037003a02341eb82330c1603d409b80c7024625c458a92c101c90276338866b003a19cc2cd815325b900763358671046e007203ad449093a50da00ec01d011a19cc0178073045a28ec039822d08c2090200ec0bd017201d4339802f00e60074057808d022619ac338809d044219cc18d80770d3a0c8c1c080ad1529040e15b8066817319ac338801d0172088413a40bd8cd619c400e80b9044219cc130407580ea02be3358671003a02e40ee40ad82060a84690829f05f101d626680ad0ce619ac00e8671013a1c8c2cd80b904421cf41c0811700ea05a413f80bd015e14b40c3824e82d31bd412141178cd619c439180b9044216ac6c2852d04c502b6046801d0cd619c405c82731aed0076375808d0ce600bc39e809f058a0a643428073003a0a1c03b80ad022e133c26d8a36803b19cc017801d00e61cf4375809f0d0a1a0c14c83630cd619c40c282bf055205a4133820f0a6d0616339802f00e609c40468267041e02b40c2824108c228ea0c2cf0904323aba00ec6710dd61cf43398185003a1bac39e809f0d0a0a64162808d0ce600bc2c184cf03120a1a00ec6710dd61cf404f868505320b141b1808d0ce600bc00e834906aa06145718ad106160a1c26882d8803b1bac39e809f0d0a1a0c14c82c506c6023433586710ce600bc0c281690f9a01cc15287b505520074763834f09a2299a046c1910e7a08d433980c3058a0d8c017808d033611841c9805c846b19ac33880b90442012a118c073057106161b1809f030a08d4118423781720e4a0c8c6730322082c38e846100ba0b4411b41918322030e13880c2832300bc360867305661afc37486eb0e3a0e4c0c8805c856701cc159419183220d241aa8ae0832300340c8862d21a50646230819085b30d241aa8a2c846f19cc11b40478606011a11ec27d04790a8e2b182a285a3037c70242cb82a6477a163c15324e90b0613e86388577054c90241cf82a622d203ec1cf00f90a8e2b982a28573090411642b788ce025a0a9c0df006d053e0a9814e800f188c00341dd813a0872084cdf30d920772054d20b0212086c054406b80d6042a0acd3c302b10ace3da86b9045909fe01780e080430ac47614007800e09fa001c0030041039e00180e6812b000c04a41638006058a156c00305a1020e0038082805b000c01640c38006030a0ccc0030331066e001819a8323000c0c841878006061a151c007059508e60018238853f000c6d5429d800e1b0a07dc00301f505660038158840b000c102416b800605aa14dc0030b710a5600386888527000c2ff4291800611a20f0c00303c10a36001833e8517001c3ce428980061e6a142c0030ed10a0600185ba84f7000c3204279800e1df213bc00313c109d600189aa84e7000c2bc426f800e0d12136c003053d09a600184e482bf001c0af4265800612fa131c0031429098600189e284b7000c363425780060b1a129c0031861012e001804a849f001c54442418006219a11ec007112108de0018774808f000c0234233800e19ba118c0070cbd08ae00191468453000c6a14223800e3732110c0070af9087e0018968843b000c13b41e9800607a2108c0031359083600189b28417000c4f242098006276a100c00313d907de00189dc83df000c4ec41ed8006279a0f3c003133d078e00189a283bb001c21541d98006274a0d0c003136d067e00189d68327000c4e541798006271a0aec0031399055e00189b4829f000c4fa414d8006269a095c0031391043e00189fa8217000c50040f3800627aa078c003142103ae00189d081d3000c4ce40e3800626ba06bc00313410356001899a819f000c4ea40b58006269204bc00313f9024600189f6811f000c501407d8006285a038c00313d101be00189b080cf000c4ff406587ee053a031c4cd0b420a9201ed08d0c5a423a01bc00300e1008612a82fb04ee0c7c1c0838304c250bc010402584fa51b200cc03f033e0fd2009c2d30a8e23f2008c42f011e10e2001c0030c6e004c371826d0d4e30bc012926b00220b9442a40118c6e006400986e304da1a9c0598c2f004a09a4008822b01d20364067804d01e602ec0a683e701c5009601280198c6e004c49686e304d9004e0748063000649ac01b803d002603c49f34013806e00f400980190c6e532c617810f017500f60018019016600f4032934100c610e405a80150d261a6414c825305b2095c27f80a70d9a1ee490240658032018c001926b016650a4032803701e2296c67d84e2806f018c012c637006e009402b940904d900dea658024803300440318637000609a4935822b0032000c012803727cd00660019451285209a411580d500c6006432680650c0a1b442be8647228611fa032c03d2a1610e200cc00328a209a4115926b01aa018c31b806505d253aca068157080a1dac0f782a300310196134822b00c618dc01280030256518a031c00326fd00f69bf8432806f01341f294628033000c8b88a5b004900367b98069216e0064960800d03b2419a006c069006e006c0f180eb001a01a485b8f7300324b04153803700c613ec1dd90d718622a7a00cc3d7003216748334019801a03ac01b81930342006486a8069216e39b47b9806f192e019200cc06701d639b40068019034209f403490b700c6435c37a85952a3e430403e81751ee6164c06b40198676) (ReplayFast.packedGroup 6 0x9e18d812080370024353400b8076009c06f800b0112011401d400b809e002c01d83d700362ee43f48799004e01dc5d4800c809f006c316805c80830e5c1fa403b8016006c013807701be3d947b1803180760f5c2c5839f0fc21d2c0fc402780360024143800b07ae0104013858b044e07ac02c804f1e3a3d641cc87df0fca1f8c3a48851231220d48d080311eba12ac9718f6703e63d52027c031008b0f5c00d92ed001500c6153821e804f02541eb801b0016002406f8f6517721fa43cc87df0e92010414390ab044e07ac7f280592106009c41a91a1213212ac0864027808207ac834804f298a398a00dc00b00120a1c013849b092a006c04990a48037002404a80268013002401880b3008a1ec401a803100c200541f980b3014e015c1338745019900261f980b300c200c421c8093002a006c05d804502460024121404581660fcc03080310872024c00d83f1082a01cc01a403184a602cc00d806107e200fc05f82ab00fe014c022803105164c9c21193c30079011600d82ab00c202fc1298045024602ea039c073089e06dc5ae8385057501ce38a85c90576004416340618162006c059806107e2039420a803500e64a540618745003a07540a291b900fa14fc08881b70156112c22794df0236175432a4073806a039405880f1063601cc020807701a603f422581bf03e901ce01a825304f200c438a80d30b9201ca069c03500ee041407e40618036039420a83f1099a0f5c270811f01a601fc06f80610451034e069801d252a26f411d82ab0a7e060431340d3816200bc0f0898d003a0452025c0d30095048e091804a827f079c23080a881cf091401a40d381a614ac0734137a52200d2096c2db032d0006000814e8007000400141298002058a091c001055900b6000802c824300040d4411f8002066202ec00100b90466000816480d70004035407d800201f208bc00104990456000812c821700040b540ff80020a6a07bc001051903d6000828081e7000413d40f1800209da076c00104e9022e000808a81cf000413240e58002098a06dc00104c1034e00082568097000402540d180020582067c0011aed032e000923e818b000410640c180022b3205ec00116ad02e60008a42815f000408540ad800203ca054c00114a902760008b9a813300045d8409180022f62046c0011831021e00080ce810700045cf408180022cba03cc00114fd01b60008c1680c700045a2405f80023072028c0011699011e0008b9c806b000410e402585961d043258158804700fc070818f0409007e2c786a6800300741388005008e008c01a827d003e10e40e784330a7214040008517004603040e680628003008c0f48037004a007c3148309039a1d0c0e480c10292087c1f8805f018a013400080bb00a23e7a023c035008e00140364047806a00dc1688617008e0e9420d80230746020c11e8539003e19b418880cb00d1011e01a803702da007c13e843500f20b44188804680f300d400f803704fa10d41d1806d047a01e44b3870680f300d401b801f04fa10d40b68046804704a40114047803e09f41358c9b048500f629c80f680730d8c16280ed05a500d60948271006e092401a80b100464664017803904b605bc0784039806a02c40119199005e00dc0b691a908ae1f54624877909aa4a8a01ac1cd1869009e06d800a803f00dc03f816d03920054149805904a61d0c160823b15b20f5c01f8271000a008c09f86e3004e07a46f594b5238a045403b800b072e09f431481d300721fa43f184230f324624169896517521e347b24017859a0202007c17727ee003c08c400b801600dc00b80df1eae01341558d7520f241dc3168e57006a007c0ea905d02fa05dc83a809300ed007e72b825d02ea026403c906f204617aca66844f044e1aaa00bc0df1eae35d483c804d0556395c21c8433002e408c12a905d1a264aa49b38093065215842b690dd00ee05dc12586cf0db219e483d40179eae00d483b862d1aea0e8403c8493108e45749c2834f20b9004e137822280170244143808d0506002c4968017002600f47ad908d20fa396c2c683eb0b4603442e0884510821e648c483b72322179c15390250d9e095403492a9298a15b4a8690908027030400f81b304c6106c009401f806e0bfca06801e802f24b400b8047083e060401180e7038e4d0c0f2821c802f24b40058f5b050e42341f5858d050600f483e85a30b8221048c4823b07424092005c2870506171404380171ec6160449683eb07ee0e447ac85a3024217043fc883d07fe1d24005882e810f021c2c680690366091c64b8035262607fca6282c9033a02741578076810f24b4143808701fe085c1558fd8810f08ec496908120560f7c04382ab1fc5027685481cb125a4212048c3f3006d023614181b301b101ee00886a6805f01ec017809080f7024422e8bf0805f23140b68284805309a45b481f708ae11845b6816d16e5007601b801101be224c447802900361912008c0ad07260274056829926d61a7400e808d0ce600bc00882330c1601cc0544011813a02b414c86bf0d2601ec9b5801d015e00445c740af813a02b414c86bf0ce21a4c16a807b26d6007439e811f1a5e0b9c0698438815b00740a993c2813b054c00e93c302a6007433586710e7a027449681b302b102760178673013a01cc162873d0d36)) (q (ReplayFast.packedGroup 6 0x131400b8a95019e09cc061402184a600ec8e282f700622a7a00fc58f004d005e00e94148023004443a400f80ee0702006c7b112c9000e01b800307de00340008035000a4d0c030831d01d90036010858f00e200dc00182ff00a606cc02183ef00420a9c06f801700c203640a180f90436085464b83a3200a47d43a29295003e0074a068295075e012c01c4003800600dc038828880070084001858f05c9000e01280210006163c0264003806e01c406f934f004a005c01082a71bde1e5c3b08023001a3bdc87d90f11ce6000c0308147001d000e16b8003209e53e481b4023804200dc00b8022804b0084153803707ae4b02011c21b00c2000c07d4021804e008c0108025043e0b3a012c21f0042009c0bd80688043009c0388253004206cc99f8025000a01a416482b1005a41442a4402580c20b0c05d4021843e008c013802100c2086c14740218046009c1298173030600841648194804300841164023804e07ec0fe803704a6005c1cb8023057a0b241588061000a04941c0821f02f6009401681b100762a7c07d803180e200dc19c8337013e0214050825904560472016c5751835009601b80df07ae094c0c18e0f1d9610443f180a503463ae2011c21f072e00dc03880df004608b40068025299a515403a8030804b00dc03883f4804700dc07d8017806600dc0058009002e0014092807f0556099c02c802300ba0fd419d841f074603740128325022d008e0198037001600141ba82ab002e0cec0708135004605d4016803f09be4d3c7fd8eab007a05cc36e8360807f01a4a1b402d806e002403f80590081005e019803700160024002812500fe0e0402a8053005a038409a81f1102e005a016c07f00b2014c0198037001600141c0823b001200fc05f8045004e08fc0bd82b500d208940164045806600dc2c7800a807b121487d4033806e086c184800904a601fc1558053001a0af40138007006601ec3539493007a025411d806e806701fc02980090556086c00682bd004e4144003c309006a001c07f402b84ce004a014c74500ae01c41094013803a00a4009846100a100a601480b908c2004a014c035005201841928027031a044c3998525100500a60098309062a00a42308080805300d482884cd005600da009c035003a067c02480130a52146c0d0812f03b1004e014804f0092021c39b845b006604ac022854f10561de400980eb00be4a8a009c4e100ca101c009405f861200aa019c45508c20572009c3bf07ea0a8c01983a50025017621483f4805700ac01a800911fa4aa400a82ab26ce15ac38282388057017400488fd00564aa202ec035004e094c10f800909862a5419191c4809f077c0ed80288093018c2308192808b136c0c6402f80e60122000c001005e1184000810f09b600a2017c05d09b601e2000c01d005e000407b804503be118402f808d011601e40a086b300ba20ac41387791026203440c804f00da032c0d5806b0e064a8c27884a907620264048830907ee009c93f8448808b10ec06880af011e019c14886b3021e01140bc860d03c2153c41387a51032013c04b81030e0613c491c8871035a0942022c0670d6611349a1948907ee0ec404b810309e613c40d38044805f03dc09b802e80ef04e409e829d0e1101ae26788c28003000422d806a80e751d402d406f8d8a016e16e80a3004d005e0d78017004d01260dd82e5004d011e3828026805302c402d80b5009201bc01480d5008e054c367817f130214e404d405b809201bc108801d02ae1acc0628731005203540ad826d198a2ecc071802704ce03143a2810b0bc2116c0a640498052035400e81570092009c1ad82308093054c00e81570052035407681290162100c06e878900920d4c0f1817126a61b2ca7a92bb0212041c1d194ee809302c40768049064a04044b24049803a055c01480d5018a02d41ac80ed025214a491580b1080608440328272805300740ab802900920842014c029025e02c2014c029008f00740ab402980de01dc06280b10d9e00dc0a98073004e03b431682110cc2011c13392950052426c07480d7040601f402d901e80fb4dcc10786950d3a40441398065077e04ea023c073004e198428d80b503c2011c103407780de0844076851b0d6600dc062873700e6009c330949910e61f3c02780e304e6119c25881a5247101ce058807302ae307c09681c280e70844a498049818a011c05a8525250a48ac07681290fb202c4139814b0f9e013c037404781da02d41a681e306ae009c01a80b703a101169ad881c805302fc0f293151bbe1b94024826702ce090a013c04501e6011c0148073015202b400e808303be02f4013813100ba032426d92c280e700248284047803a020c06d80f301e20dd40398359023203040c580a9008e017462b84db104e2064027809d02665232039c01d010601749a280a880e3002401b4061801600da022c4610416011400e8200808b011403880f301e2036c201806100cb46d40e2928c80c303c4022807101b6100c030804500e203c406d84030a4a07b42678065025e03d40eb8bc710521dfc12090d880cb00a4915834d00c353cc104404581b61acc079813f0192136c415882710262064022804f03da054446180f5213607ba027c4e1236a538c1df81c508ca01942254045827e032441887db08a200a201dc1c50371) (q (ReplayFast.packedGroup 3 0x2ec47e814714f2127424c804d05a616641f780430ffe057c091400580560014023801e800b005407782ab0ad608e2001c0df0005000606f80050016004406f800500121a9c005801d0002039c003809504a608ec00b8019001a00bc0078154800f001c013400d801a004a007c00f004d007e1229366803309540094017845e004a003c253001200d407d84bb0556097c0034011862e0002002c59d0007002400180110031000e001800507060e0400f82a7036a00240088243002a094c00b802101860b84063953129ea08e200bc2530706049a008c00507060e0400f82a7036a00244968253038e06f409380110b32) (ReplayFast.packedGroup 1 0xdc000800500064a52002c1450002000c94a800300160014000802901760afc4b240058006006c000805b0c9e002c0048375000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33745 : (runProg 6 (evenMask 217) (s33745,get4 s33745 0) p33745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h48 h68 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z7361,(R u1 Z3 1)⟩,⟨Z917,Z4856,Z917,Z917⟩,⟨(R Z1896 u38 38),(R Z5719 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2796,Z6700,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z207 1),Z3886,(R Z7657 u116 116),(R u1 Z207 1)⟩,⟨Z1247,(R Z5011 u76 76),Z1247,Z1247⟩,⟨Z2137,Z5914,Z2137,Z2137⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7028 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4350,(R Z7788 u116 116),(R u65 Z447 65)⟩,⟨Z1389,Z5156,Z1389,Z1389⟩,⟨Z2330,(R Z6216 u82 82),Z2330,Z2330⟩,⟨(R Z3229 u94 94),Z7159,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z693,(R Z4652 u106 106),Z693,Z693⟩,⟨(R u88 Z1649 88),(R (R Z5552 u38 38) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2542 49),(R Z6452 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7253 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7423 u94 94),(R u65 Z26 65)⟩,⟨Z1023,(R Z4884 u106 106),Z1023,Z1023⟩,⟨Z1958,(R (R Z5754 u38 38) u106 106),Z1958,Z1958⟩,⟨(R u127 Z2849 127),Z6899,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4014 u38 38),Z7680,(R (R Z270 u22 22) u38 38)⟩,⟨Z1285,(R Z5033 u76 76),Z1285,Z1285⟩,⟨Z2153,Z6084,Z2153,Z2153⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z7051 u82 82),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨Z502,Z4448,Z7848,Z502⟩,⟨(R u124 Z1424 124),Z5180,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2355,(R Z6252 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R Z7178 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4738 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1737 u38 38),Z5587,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2596 49),(R Z6504 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3522,(R Z7282 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3795,(R Z7575 u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4957 u38 38) u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z1983 40),Z5780,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2921 49),(R Z6921 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z295,(R (R Z4086 u38 38) u76 76),(R (R Z7709 u94 94) u116 116),Z295⟩,⟨Z1301,Z5104,Z1301,Z1301⟩,⟨Z2231,Z6130,Z2231,Z2231⟩,⟨(R u127 Z3154 127),(R Z7096 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4520 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),(R Z5473 u38 38),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6288,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7201 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4760,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,(R Z5620 u38 38),Z1797,Z1797⟩,⟨(R Z2668 u60 60),(R Z6560 u116 116),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3579,Z7303,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R Z7635 u94 94),(R u65 Z129 65)⟩,⟨Z1167,(R Z4985 u76 76),Z1167,Z1167⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5815 u38 38),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2984,(R Z6979 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z349,Z4150,Z7743,Z349⟩,⟨(R Z1337 u94 94),(R Z5131 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u124 Z2276 124),(R Z6176 u82 82),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3199,(R Z7118 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),Z4580,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1526 u22 22),(R Z5525 u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2525 113),Z6402,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R Z7234 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4817 u38 38),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1824 40),Z5671,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2774 u38 38),Z6624,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3633,Z7339,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3703,Z7383,(R u1 Z7 1)⟩,⟨Z961,(R Z4861 u106 106),Z961,Z961⟩,⟨Z1905,(R Z5725 u106 106),Z1905,Z1905⟩,⟨Z2800,Z6712,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z221 65),Z3931,Z7662,(R u65 Z221 65)⟩,⟨Z1259,(R Z5015 u76 76),Z1259,Z1259⟩,⟨Z2141,(R Z6036 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R Z7034 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4370,Z7811,Z459⟩,⟨Z1394,(R Z5160 u38 38),Z1394,Z1394⟩,⟨Z2340,(R (R Z6224 u82 82) u116 116),Z2340,Z2340⟩,⟨(R u63 Z3237 63),(R Z7164 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R Z4662 u106 106),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5558 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6462,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R Z7257 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7430,(R u65 Z30 65)⟩,⟨(R Z1045 u22 22),(R Z4907 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1968,(R Z5760 u38 38),Z1968,Z1968⟩,⟨Z2859,(R (R Z6906 u82 82) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z275,Z4040,(R Z7686 u116 116),Z275⟩,⟨Z1289,(R (R Z5039 u76 76) u106 106),Z1289,Z1289⟩,⟨Z2159,Z6096,Z2159,Z2159⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z7057 u94 94),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4466,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨(R u48 Z2364 48),Z6260,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3260 127),(R Z7183 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4742 u38 38) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1760 u106 106),Z5597,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2610 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R Z7286 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R (R Z7585 u94 94) u116 116),(R u65 Z70 65)⟩,⟨Z1142,(R Z4969 u76 76),Z1142,Z1142⟩,⟨(R Z2024 u104 104),(R Z5790 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z6927,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4100 u76 76),(R Z7723 u94 94),(R u15 Z315 15)⟩,⟨Z1305,Z5109,Z1305,Z1305⟩,⟨Z2240,Z6148,Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R Z7104 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4528 u106 106),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1501,(R Z5489 u106 106),Z1501,Z1501⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6308 u94 94),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3318,(R Z7218 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z4803,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R Z5632 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2713 49),Z6568,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3596,(R Z7321 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),Z3866,(R Z7641 u94 94),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4992 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2086,(R Z5822 u106 106),Z2086,Z2086⟩,⟨Z2990,(R Z6987 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4166,Z7755,(R u88 (R u68 Z391 68) 88)⟩,⟨Z1343,Z5138,Z1343,Z1343⟩,⟨Z2301,(R Z6188 u82 82),Z2301,Z2301⟩,⟨Z3208,(R Z7123 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4593 u38 38) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5532,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z6412,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R (R Z7238 u82 82) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4821,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1832,Z5686,Z1832,Z1832⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6662 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3641,(R Z7343 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z7389 u116 116),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z4870 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1918,(R Z5733 u106 106),Z1918,Z1918⟩,⟨(R u63 Z2824 63),Z6889,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3980,Z7666,(R u65 Z232 65)⟩,⟨Z1265,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1265,Z1265⟩,⟨Z2145,Z6054,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z7041 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4410,Z7836,Z472⟩,⟨(R u20 Z1399 20),Z5166,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2344,(R Z6232 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z7168,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4684,Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5565,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6482 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R (R Z7262 u82 82) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7440 u94 94),Z35⟩,⟨(R u86 Z1053 86),(R (R Z4912 u38 38) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z1972 u104 104),Z5765,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2876 40),(R Z6912 u82 82),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z284,(R Z4064 u76 76),(R Z7691 u94 94),Z284⟩,⟨Z1293,(R Z5046 u76 76),Z1293,Z1293⟩,⟨(R Z2210 u47 47),Z6106,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3126 63),Z7064,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4482,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,Z5443,Z1465,Z1465⟩,⟨Z2384,Z6272,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7187 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4746 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6536,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,(R (R Z7291 u82 82) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7596,(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z4973 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R (R Z5797 u38 38) u106 106),Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6931,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4120 u76 76),(R (R Z7727 u94 94) u116 116),(R u79 Z328 79)⟩,⟨Z1311,Z5115,Z1311,Z1311⟩,⟨Z2246,(R Z6160 u116 116),Z2246,Z2246⟩,⟨Z3183,Z7108,Z3183,Z3183⟩⟩,⟨⟨(R Z591 u4 4),Z4536,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1507,Z5510,Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z6330,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7225 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),Z4807,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,(R Z5654 u38 38),Z1814,Z1814⟩,⟨(R u113 Z2732 113),Z6588,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,Z7330,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z3875,Z7646,(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5001 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2104,Z5836,Z2104,Z2104⟩,⟨(R u124 Z3002 124),Z6996,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,(R Z7760 u116 116),(R u1 Z415 1)⟩,⟨Z1366,Z5142,Z1366,Z1366⟩,⟨(R Z2316 u47 47),(R Z6196 u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3215,Z7131,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R Z4611 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5536,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6430,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R (R Z7244 u82 82) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4838,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u68 Z1853 68),(R Z5708 u38 38),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2787,Z6672,Z2787,Z2787⟩,⟨Z3647,(R (R Z7350 u94 94) u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7393,(R u65 Z22 65)⟩,⟨(R u20 Z979 20),(R Z4876 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1923,Z5744,Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6895,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z4000,Z7676,Z244⟩,⟨Z1274,(R (R Z5028 u38 38) u76 76),Z1274,Z1274⟩,⟨Z2149,Z6064,Z2149,Z2149⟩,⟨(R u124 Z3109 124),(R Z7047 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z480,Z4426,(R Z7843 u116 116),Z480⟩,⟨Z1406,(R Z5172 u106 106),Z1406,Z1406⟩,⟨(R u48 Z2349 48),Z6244,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3252 127),(R Z7173 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4726,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1733 u38 38),(R Z5571 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2575 113),Z6492,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z7268 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,Z7452,(R u1 Z43 1)⟩,⟨Z1075,(R Z4916 u76 76),Z1075,Z1075⟩,⟨(R Z1976 u104 104),(R Z5771 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6916 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4074 u76 76),(R Z7696 u94 94),(R u86 Z290 86)⟩,⟨Z1297,Z5091,Z1297,Z1297⟩,⟨Z2217,Z6118,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z7069,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4510,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,Z5461,Z1491,Z1491⟩,⟨(R (R Z2397 u106 106) u112 112),Z6280,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7194 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4754,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,(R Z5610 u106 106),Z1786,Z1786⟩,⟨(R u20 Z2654 20),Z6548,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3566,(R Z7296 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3832,(R Z7631 u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 Z1159 88),(R Z4980 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2040 40),(R Z5804 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),Z6973,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4142,(R Z7732 u94 94),(R u79 Z341 79)⟩,⟨Z1324,(R Z5120 u106 106),Z1324,Z1324⟩,⟨(R u48 Z2253 48),Z6168,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3195,Z7114,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4552,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,Z5520,Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R Z6340 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R Z7229 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z764 15),Z4813,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1819 40),Z5660,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2743 113),Z6608,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,Z7334,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3881,Z7650,(R u1 Z199 1)⟩,⟨Z1235,(R (R Z5005 u76 76) u106 106),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z5844 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3016 u106 106),(R Z7013 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4326,Z7765,(R u65 Z437 65)⟩,⟨Z1375,Z5149,Z1375,Z1375⟩,⟨Z2326,(R Z6204 u82 82),Z2326,Z2326⟩,⟨(R Z3225 u94 94),Z7136,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z689,Z4637,Z689,Z689⟩,⟨(R Z1628 u24 24),(R Z5544 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),Z6444,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R Z7248 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4851,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z5714,Z1885,Z1885⟩,⟨(R u86 Z2792 86),Z6684,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3663,Z7357,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7367 u116 116),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),Z4858,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1899,(R Z5720 u38 38),Z1899,Z1899⟩,⟨(R u86 Z2797 86),(R Z6704 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3895,Z7658,(R u1 Z211 1)⟩,⟨Z1248,(R (R Z5012 u38 38) u76 76),Z1248,Z1248⟩,⟨Z2138,(R Z5942 u116 116),Z2138,Z2138⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7029,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4358,(R Z7795 u116 116),(R u65 Z449 65)⟩,⟨Z1390,(R Z5157 u38 38),Z1390,Z1390⟩,⟨Z2331,(R Z6218 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3232 63),(R Z7160 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,(R Z4653 u106 106),Z694,Z694⟩,⟨(R u88 Z1650 88),(R Z5553 u38 38),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2543 49),Z6454,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R (R Z7254 u82 82) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7424,(R u65 Z27 65)⟩,⟨Z1037,(R Z4886 u106 106),Z1037,Z1037⟩,⟨Z1959,(R Z5755 u38 38),Z1959,Z1959⟩,⟨(R u127 Z2850 127),(R Z6901 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4024 u106 106),(R Z7682 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1286,(R Z5035 u76 76),Z1286,Z1286⟩,⟨Z2154,Z6088,Z2154,Z2154⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7052 u82 82),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4450,(R Z7850 u116 116),(R Z506 u76 76)⟩,⟨(R u124 Z1427 124),Z5184,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2358,Z6254,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7179 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4739 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1750,(R Z5589 u38 38),Z1750,Z1750⟩,⟨(R u49 Z2597 49),(R Z6512 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,(R Z7283 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3799,Z7577,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4963 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2015,Z5782,Z2015,Z2015⟩,⟨(R u49 Z2926 49),Z6922,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4092 u76 76),(R Z7718 u94 94),(R u15 Z308 15)⟩,⟨Z1302,Z5105,Z1302,Z1302⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨(R u127 Z3162 127),Z7097,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4522,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1496 u94 94),(R (R Z5474 u38 38) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6290,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7215 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4761 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1798,(R Z5624 u38 38),Z1798,Z1798⟩,⟨Z2700,Z6562,Z2700,Z2700⟩,⟨Z3589,Z7305,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R Z7638 u94 94),(R u65 Z130 65)⟩,⟨Z1168,(R Z4988 u76 76),Z1168,Z1168⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z5817 u106 106),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R Z2986 u60 60),Z6980,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z353,(R Z4154 u38 38),(R Z7745 u116 116),Z353⟩,⟨(R (R Z1339 u82 82) u94 94),Z5132,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6182 u82 82),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3200,(R Z7119 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4586,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨(R u113 Z2526 113),Z6404,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R (R Z7235 u82 82) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z786 79),Z4818,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1826,(R (R Z5673 u38 38) u106 106),Z1826,Z1826⟩,⟨(R Z2775 u22 22),Z6628,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3635,(R Z7340 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R Z7385 u116 116),(R u1 Z8 1)⟩,⟨Z962,Z4865,Z962,Z962⟩,⟨Z1906,Z5729,Z1906,Z1906⟩,⟨Z2806,(R Z6884 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),(R Z3939 u38 38),Z7663,(R u65 Z225 65)⟩,⟨Z1260,(R Z5018 u76 76),Z1260,Z1260⟩,⟨Z2142,Z6038,Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z7035 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z465,Z4374,Z7833,Z465⟩,⟨Z1395,(R Z5162 u38 38),Z1395,Z1395⟩,⟨Z2341,(R Z6226 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3238 63),Z7165,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R Z4663 u106 106),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5559 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6464,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R Z7259 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7431 u116 116),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R Z4908 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1969,(R Z5761 u106 106),Z1969,Z1969⟩,⟨(R u40 Z2862 40),(R Z6907 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z277,Z4046,Z7687,Z277⟩,⟨Z1290,(R (R Z5041 u76 76) u106 106),Z1290,Z1290⟩,⟨Z2189,Z6100,Z2189,Z2189⟩,⟨(R u124 (R Z3123 u116 116) 124),Z7058,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4470,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1452,Z5431,Z1452,Z1452⟩,⟨Z2367,Z6262,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z7184 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4743 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1761,Z5598,Z1761,Z1761⟩,⟨(R u113 Z2632 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R (R Z7287 u82 82) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z7587 u94 94),Z88⟩,⟨Z1145,(R (R Z4970 u38 38) u76 76),Z1145,Z1145⟩,⟨(R Z2025 u104 104),(R Z5791 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),Z6928,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4110 u76 76),(R (R Z7724 u94 94) u116 116),(R u15 Z317 15)⟩,⟨Z1306,Z5110,Z1306,Z1306⟩,⟨Z2241,Z6152,Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7105,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z588,Z4530,Z588,Z588⟩,⟨Z1503,(R Z5491 u106 106),Z1503,Z1503⟩,⟨(R u48 (R u40 Z2471 40) 48),Z6310,(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3320,(R Z7222 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R Z4804 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1811,(R Z5635 u106 106),Z1811,Z1811⟩,⟨(R u49 Z2719 49),Z6572,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3601,Z7322,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3868,(R Z7642 u94 94),(R (R u68 Z189 68) u76 76)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4993 u38 38) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2093,Z5825,Z2093,Z2093⟩,⟨(R u124 Z2992 124),(R Z6988 u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4170,(R Z7756 u116 116),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1357,(R Z5139 u38 38),Z1357,Z1357⟩,⟨Z2302,(R (R Z6190 u82 82) u94 94),Z2302,Z2302⟩,⟨Z3209,(R (R Z7125 u94 94) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4594 u38 38) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5533 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6416,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z7239 u82 82) u94 94),Z3397,Z3397⟩⟩,⟨⟨Z811,Z4823,Z811,Z811⟩,⟨(R u40 Z1835 40),(R Z5690 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6664 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3642,(R Z7345 u94 94),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7390,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z4871 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R Z5735 u106 106),Z1919,Z1919⟩,⟨(R u63 Z2826 63),(R Z6890 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3992,Z7673,(R u65 Z237 65)⟩,⟨Z1267,(R (R Z5023 u38 38) u76 76),Z1267,Z1267⟩,⟨Z2146,Z6056,Z2146,Z2146⟩,⟨(R u124 Z3100 124),(R (R Z7042 u82 82) u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z475,Z4412,(R Z7837 u116 116),Z475⟩,⟨Z1400,Z5167,Z1400,Z1400⟩,⟨Z2345,Z6234,Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z7169,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z4690,Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6484 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7263 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R (R Z7441 u94 94) u116 116),(R u1 Z40 1)⟩,⟨(R u86 Z1057 86),(R Z4913 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1973 u104 104),Z5767,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6913 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4068 u76 76),(R Z7692 u94 94),(R u86 Z287 86)⟩,⟨Z1294,(R Z5048 u76 76),Z1294,Z1294⟩,⟨(R Z2211 u47 47),Z6108,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3127 63),(R Z7065 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4486 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R Z5447 u106 106),Z1470,Z1470⟩,⟨Z2394,Z6274,Z2394,Z2394⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7190 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4748 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,Z5607,Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z6538,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,(R Z7292 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3827,Z7604,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1154 u24 24),(R Z4974 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z5799 u38 38) u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u113 Z2953 113),Z6961,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4130,(R Z7728 u94 94),(R u79 Z331 79)⟩,⟨Z1314,Z5116,Z1314,Z1314⟩,⟨(R u48 Z2247 48),Z6162,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3189,Z7110,Z3189,Z3189⟩⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨Z1510,(R Z5512 u38 38),Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6332,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z7226 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),Z4808,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5655,Z1815,Z1815⟩,⟨(R u113 Z2733 113),(R Z6592 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,Z7331,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3878,Z7647,(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5002 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2107,(R Z5838 u106 106),Z2107,Z2107⟩,⟨(R u124 Z3004 124),(R Z6998 u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u1 Z424 1),Z4314,Z7761,(R u1 Z424 1)⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨(R Z2318 u47 47),(R Z6198 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3217,Z7132,Z3217,Z3217⟩⟩,⟨⟨Z669,(R Z4618 u38 38),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5539,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6432,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4842 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u68 Z1859 68),Z5709,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u86 Z2788 86),Z6676,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3649,(R Z7351 u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7394,(R u65 Z23 65)⟩,⟨(R u20 Z985 20),Z4880,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1955,Z5746,Z1955,Z1955⟩,⟨(R u127 Z2841 127),Z6896,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z4002,Z7677,Z247⟩,⟨Z1280,(R (R Z5029 u76 76) u106 106),Z1280,Z1280⟩,⟨Z2150,Z6068,Z2150,Z2150⟩,⟨(R u124 Z3110 124),(R Z7048 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z483,Z4428,Z7844,Z483⟩,⟨(R u20 Z1408 20),(R Z5173 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u48 Z2351 48),Z6246,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3253 127),(R Z7175 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,(R Z4733 u76 76),Z719,Z719⟩,⟨(R Z1734 u38 38),Z5574,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6494 u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3510,(R Z7278 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,Z7479,(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4918 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1977,(R Z5773 u106 106),Z1977,Z1977⟩,⟨Z2912,Z6917,Z2912,Z2912⟩⟩,⟨⟨Z291,(R Z4076 u76 76),(R Z7700 u94 94),Z291⟩,⟨Z1298,(R Z5095 u106 106),Z1298,Z1298⟩,⟨Z2219,Z6120,Z2219,Z2219⟩,⟨(R u127 Z3151 127),Z7070,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4514,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R Z5464 u38 38),Z1492,Z1492⟩,⟨(R Z2398 u112 112),(R Z6282 u116 116),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7196 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4756,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,Z5614,Z1788,Z1788⟩,⟨(R u20 Z2657 20),Z6552,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3572,Z7297,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,Z7632,(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R Z4981 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5806 u38 38),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2961,Z6974,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z4146,Z7736,(R u79 Z343 79)⟩,⟨Z1330,Z5127,Z1330,Z1330⟩,⟨(R u48 Z2255 48),(R Z6170 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3196,(R Z7115 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R Z4554 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z5521,Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z6344,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3373,(R Z7230 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4814,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1820,Z5662,Z1820,Z1820⟩,⟨(R u113 Z2744 113),Z6612,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,Z7335,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3883,Z7651,(R u1 Z200 1)⟩,⟨Z1236,(R Z5006 u76 76),Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R Z5846 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,Z7022,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R Z7766 u116 116),(R u65 Z440 65)⟩,⟨Z1376,(R Z5150 u106 106),Z1376,Z1376⟩,⟨Z2327,(R Z6210 u82 82),Z2327,Z2327⟩,⟨(R Z3226 u94 94),Z7141,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z690,Z4640,Z690,Z690⟩,⟨Z1629,Z5548,Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6446,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R Z7249 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u20 Z878 20),(R Z4852 u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1886,Z5716,Z1886,Z1886⟩,⟨Z2793,Z6688,Z2793,Z2793⟩,⟨Z3665,Z7358,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7374 u116 116),(R u1 Z5 1)⟩,⟨(R u20 Z923 20),(R Z4859 u38 38),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1900,(R Z5722 u38 38),Z1900,Z1900⟩,⟨(R u86 Z2798 86),(R Z6706 u116 116),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u1 Z212 1),Z3903,Z7659,(R u1 Z212 1)⟩,⟨Z1256,(R Z5013 u76 76),Z1256,Z1256⟩,⟨Z2139,Z6032,Z2139,Z2139⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7030,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,Z7808,(R u65 Z450 65)⟩,⟨Z1392,(R (R Z5158 u38 38) u106 106),Z1392,Z1392⟩,⟨Z2338,(R Z6220 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3233 63),Z7162,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,(R Z4654 u106 106),Z695,Z695⟩,⟨(R Z1655 u94 94),(R Z5554 u38 38),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2544 49),Z6456,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R Z7255 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7426,(R u65 Z28 65)⟩,⟨Z1038,(R Z4888 u106 106),Z1038,Z1038⟩,⟨Z1960,(R Z5756 u38 38),Z1960,Z1960⟩,⟨(R u127 Z2852 127),(R Z6904 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4028,Z7684,(R (R Z272 u22 22) u38 38)⟩,⟨Z1287,(R (R Z5036 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2155,(R Z6090 u116 116),Z2155,Z2155⟩,⟨(R u124 Z3120 124),Z7055,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4458,(R Z7852 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R u124 Z1433 124),Z5186,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u48 Z2360 48),Z6256,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3258 127),(R Z7180 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4740 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1751,Z5592,Z1751,Z1751⟩,⟨(R u49 Z2598 49),(R Z6516 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R (R Z7284 u82 82) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R Z7578 u94 94),(R u65 Z66 65)⟩,⟨Z1129,(R Z4966 u76 76),Z1129,Z1129⟩,⟨Z2016,Z5787,Z2016,Z2016⟩,⟨(R u49 Z2929 49),Z6923,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4096 u76 76) u106 106),(R Z7719 u94 94),(R u15 Z309 15)⟩,⟨Z1303,(R Z5106 u38 38),Z1303,Z1303⟩,⟨Z2237,Z6136,Z2237,Z2237⟩,⟨(R u127 Z3163 127),Z7098,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z569,Z4524,Z569,Z569⟩,⟨(R Z1497 u94 94),(R Z5478 u38 38),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6292,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7216 u82 82) u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4765,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,(R Z5625 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2706 49),Z6564,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,Z7306,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R Z7639 u94 94),(R u68 Z174 68)⟩,⟨Z1181,(R Z4990 u76 76),Z1181,Z1181⟩,⟨Z2083,(R Z5818 u106 106),Z2083,Z2083⟩,⟨(R Z2987 u60 60),(R Z6983 u94 94),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4158,Z7747,(R (R Z374 u4 4) u24 24)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5135,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2295,(R Z6184 u82 82),Z2295,Z2295⟩,⟨Z3201,(R Z7120 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z4590 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5529,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6408 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R Z7236 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z787 79),(R Z4819 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1829 40),(R Z5677 u38 38),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6656,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3637,Z7341,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,Z7387,(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R Z4868 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1907,Z5731,Z1907,Z1907⟩,⟨(R u63 Z2815 63),Z6885,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3976 u76 76),(R Z7664 u116 116),(R u65 Z226 65)⟩,⟨Z1262,(R Z5020 u76 76),Z1262,Z1262⟩,⟨Z2143,Z6040,Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z7037 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z470,Z4378,(R Z7834 u116 116),Z470⟩,⟨(R u20 Z1396 20),(R Z5164 u38 38),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2342,(R Z6228 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7166,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4664 u106 106),Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5561,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6470,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z7260 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7432,(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R Z4909 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1970,Z5762,Z1970,Z1970⟩,⟨(R u40 Z2871 40),(R Z6908 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4050 u76 76),(R Z7688 u94 94),(R u86 Z281 86)⟩,⟨Z1291,(R Z5042 u76 76),Z1291,Z1291⟩,⟨Z2191,(R Z6102 u82 82),Z2191,Z2191⟩,⟨Z3124,Z7062,Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4472,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1454,Z5433,Z1454,Z1454⟩,⟨Z2382,Z6264,Z2382,Z2382⟩,⟨(R u127 Z3263 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4744 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u106 106),(R Z5599 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),(R Z6528 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R Z7289 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,Z7592,(R u1 Z101 1)⟩,⟨(R Z1150 u24 24),(R Z4971 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5793 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6929 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4112 u76 76),(R Z7725 u94 94),(R u15 Z318 15)⟩,⟨Z1307,Z5112,Z1307,Z1307⟩,⟨Z2242,Z6156,Z2242,Z2242⟩,⟨Z3175,Z7106,Z3175,Z3175⟩⟩,⟨⟨(R Z589 u4 4),Z4532,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1504,Z5507,Z1504,Z1504⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6312,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3321,(R Z7223 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4805,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R Z5637 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2727 113),Z6580,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3602,Z7324,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3873,Z7643,(R (R u68 Z190 68) u84 84)⟩,⟨(R u88 Z1218 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2095,Z5829,Z2095,Z2095⟩,⟨(R u124 Z2995 124),(R (R Z6989 u94 94) u116 116),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z406,Z4178,Z7758,Z406⟩,⟨Z1362,Z5140,Z1362,Z1362⟩,⟨Z2312,(R (R Z6192 u82 82) u94 94),Z2312,Z2312⟩,⟨Z3211,(R Z7126 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),(R Z4601 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5534,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6420,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z7240 u82 82) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4825,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1846,(R Z5692 u106 106),Z1846,Z1846⟩,⟨Z2782,Z6668,Z2782,Z2782⟩,⟨Z3644,(R Z7348 u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7391,(R u65 Z20 65)⟩,⟨(R u20 Z972 20),(R Z4873 u38 38),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1920,(R Z5737 u106 106),Z1920,Z1920⟩,⟨(R u127 Z2834 127),Z6891,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3994,Z7674,(R u65 Z238 65)⟩,⟨Z1268,(R (R Z5024 u38 38) u76 76),Z1268,Z1268⟩,⟨Z2147,(R Z6060 u94 94),Z2147,Z2147⟩,⟨(R u124 Z3101 124),(R Z7043 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z476,Z4418,Z7839,Z476⟩,⟨(R u20 Z1402 20),Z5169,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2347,Z6236,Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R Z7171 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,Z4700,Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6488,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R Z7264 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,Z7448,(R u1 Z41 1)⟩,⟨(R u86 Z1058 86),(R (R Z4914 u76 76) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1974 u104 104),(R Z5768 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2889 88),(R (R Z6914 u82 82) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z288,(R Z4070 u76 76),(R Z7693 u94 94),Z288⟩,⟨Z1295,(R Z5050 u76 76),Z1295,Z1295⟩,⟨(R Z2212 u47 47),Z6110,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3128 63),Z7066,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4494,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,Z5451,Z1471,Z1471⟩,⟨(R (R Z2395 u106 106) u112 112),Z6276,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4750 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R Z5608 u38 38),Z1783,Z1783⟩,⟨(R Z2645 u116 116),Z6540,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3560,Z7294,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,Z7623,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 Z1156 88),(R Z4976 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5801 u38 38) u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u113 Z2955 113),(R Z6971 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4134,(R (R Z7730 u94 94) u116 116),(R u79 Z335 79)⟩,⟨Z1317,(R Z5118 u38 38),Z1317,Z1317⟩,⟨(R u48 Z2249 48),Z6164,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3192,Z7112,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z619 15),Z4544,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1512,(R Z5514 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2511 49),Z6336,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R (R Z7227 u82 82) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),Z4810,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z5656 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z6596,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R Z7332 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7648,Z194⟩,⟨(R u88 Z1228 88),(R (R Z5003 u38 38) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2108,(R Z5840 u106 106),Z2108,Z2108⟩,⟨(R u124 Z3006 124),Z7000,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4318,Z7762,(R u1 Z426 1)⟩,⟨Z1370,Z5147,Z1370,Z1370⟩,⟨(R Z2319 u47 47),(R Z6200 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3220,Z7133,Z3220,Z3220⟩⟩,⟨⟨Z671,(R Z4621 u106 106),Z671,Z671⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6436,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R (R Z7246 u82 82) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4849,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5710 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u86 Z2789 86),(R Z6678 u116 116),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3651,(R Z7352 u94 94),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R Z7395 u116 116),(R u65 Z24 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z4882,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z1956,Z5751,Z1956,Z1956⟩,⟨(R u127 Z2846 127),Z6897,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4006,Z7678,(R Z268 u22 22)⟩,⟨Z1282,(R Z5030 u76 76),Z1282,Z1282⟩,⟨Z2151,Z6072,Z2151,Z2151⟩,⟨(R u124 Z3113 124),(R Z7049 u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z484,(R Z4434 u38 38),(R Z7846 u116 116),Z484⟩,⟨(R u20 Z1411 20),(R Z5175 u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u48 Z2352 48),Z6248,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3254 127),(R Z7176 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4736 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1735 u38 38),Z5578,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,(R Z6496 u94 94),Z2594,Z2594⟩,⟨Z3517,(R Z7279 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R Z7567 u94 94),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4920 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z1978 40),Z5776,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2917 49),Z6919,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4078 u76 76),(R (R Z7702 u94 94) u116 116),(R u86 Z292 86)⟩,⟨Z1299,Z5102,Z1299,Z1299⟩,⟨Z2224,Z6124,Z2224,Z2224⟩,⟨(R u127 Z3152 127),(R Z7071 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4516,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R Z5466 u106 106),Z1493,Z1493⟩,⟨(R Z2399 u106 106),(R Z6284 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7197 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4757,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨(R u20 Z2660 20),Z6556,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3575,Z7299,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R Z7633 u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R Z4982 u38 38) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5808 u38 38),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2965,Z6977,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4147,(R Z7738 u116 116),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5128,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u48 Z2260 48),(R Z6172 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3197,Z7116,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z633 15),Z4566,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1521 u22 22),Z5522,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2520 49),Z6346,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3375,(R Z7232 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z766 15),Z4815,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,(R Z5665 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z6616,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,Z7337,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3884,Z7652,(R u1 Z201 1)⟩,⟨Z1241,(R Z5007 u76 76),Z1241,Z1241⟩,⟨(R Z2134 u106 106),(R Z5851 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),Z7026,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4334 u38 38),(R Z7767 u116 116),(R u65 Z441 65)⟩,⟨Z1381,Z5152,Z1381,Z1381⟩,⟨Z2328,(R Z6212 u82 82),Z2328,Z2328⟩,⟨(R Z3227 u94 94),Z7144,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z691,Z4646,Z691,Z691⟩,⟨(R Z1630 u24 24),Z5550,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z6448,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R Z7251 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z879 20),Z4853,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1893 u38 38),(R Z5717 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2794 86),(R Z6692 u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3666,(R Z7359 u116 116),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,Z7375,(R u1 Z6 1)⟩,⟨(R u20 Z924 20),Z4860,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1901,(R Z5724 u38 38),Z1901,Z1901⟩,⟨(R u86 Z2799 86),(R Z6708 u116 116),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3927,Z7661,(R u1 Z213 1)⟩,⟨Z1257,(R (R Z5014 u76 76) u106 106),Z1257,Z1257⟩,⟨Z2140,(R Z6034 u82 82),Z2140,Z2140⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7031 u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R Z7809 u116 116),(R u65 Z452 65)⟩,⟨Z1393,(R Z5159 u38 38),Z1393,Z1393⟩,⟨Z2339,(R (R Z6222 u82 82) u116 116),Z2339,Z2339⟩,⟨(R u63 Z3234 63),Z7163,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z696,(R Z4661 u106 106),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5556 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z6460,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R Z7256 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7429,(R u65 Z29 65)⟩,⟨(R Z1044 u22 22),Z4902,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1967,(R Z5758 u38 38),Z1967,Z1967⟩,⟨Z2855,(R Z6905 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4032,(R Z7685 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1288,(R (R Z5037 u76 76) u106 106),Z1288,Z1288⟩,⟨Z2156,(R Z6092 u116 116),Z2156,Z2156⟩,⟨(R u124 (R Z3121 u116 116) 124),Z7056,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4460,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5191,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u48 Z2361 48),Z6258,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3259 127),(R Z7182 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4741 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1759 u106 106),Z5595,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2606 49),(R Z6520 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3539,(R Z7285 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R Z7583 u94 94),(R u65 Z68 65)⟩,⟨Z1141,(R Z4968 u76 76),Z1141,Z1141⟩,⟨Z2022,(R (R Z5789 u38 38) u106 106),Z2022,Z2022⟩,⟨(R u49 Z2932 49),Z6924,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4098 u76 76),(R (R Z7720 u94 94) u116 116),(R u15 Z314 15)⟩,⟨Z1304,(R Z5108 u106 106),Z1304,Z1304⟩,⟨Z2238,Z6140,Z2238,Z2238⟩,⟨(R u127 Z3164 127),Z7102,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z581,(R Z4526 u106 106),Z581,Z581⟩,⟨Z1499,(R Z5481 u106 106),Z1499,Z1499⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6302,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3317,(R Z7217 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4802,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1800,Z5629,Z1800,Z1800⟩,⟨(R u49 Z2707 49),Z6566,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,Z7320,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3861,(R (R Z7640 u94 94) u116 116),(R u68 Z180 68)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4991 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2084,(R Z5820 u106 106),Z2084,Z2084⟩,⟨(R Z2989 u60 60),(R Z6984 u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4162 u106 106),Z7754,(R u88 (R u68 Z385 68) 88)⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨Z2300,(R Z6186 u82 82),Z2300,Z2300⟩,⟨Z3203,(R Z7122 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z648 79),(R Z4592 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5531,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6410,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,(R Z7237 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z792 79),Z4820,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1830 40),(R Z5679 u38 38),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6660,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3639,Z7342,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7388,(R u1 Z12 1)⟩,⟨(R Z965 u84 84),(R (R Z4869 u38 38) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1912,(R Z5732 u106 106),Z1912,Z1912⟩,⟨(R u63 Z2821 63),Z6888,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3978,Z7665,(R u65 Z227 65)⟩,⟨Z1264,(R (R Z5021 u38 38) u76 76),Z1264,Z1264⟩,⟨Z2144,Z6052,Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z7040 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4386 u38 38),Z7835,Z471⟩,⟨Z1397,(R Z5165 u106 106),Z1397,Z1397⟩,⟨Z2343,(R Z6230 u82 82),Z2343,Z2343⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7167 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z706,(R Z4670 u106 106),Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5563,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6472,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7261 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7434 u94 94),(R u65 Z34 65)⟩,⟨(R u86 Z1051 86),(R Z4910 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1971 u104 104),Z5763,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2873 40),(R Z6911 u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4062 u76 76),(R Z7689 u94 94),(R u86 Z283 86)⟩,⟨Z1292,(R Z5044 u76 76),Z1292,Z1292⟩,⟨Z2203,(R Z6104 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3125 63),Z7063,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,(R Z4478 u38 38),Z512,Z512⟩,⟨Z1464,Z5440,Z1464,Z1464⟩,⟨Z2383,Z6270,Z2383,Z2383⟩,⟨Z3264,(R Z7186 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z738 15),(R Z4745 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1763 u106 106),(R Z5601 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2634 113),(R Z6532 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R (R Z7290 u82 82) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R Z7594 u116 116),(R u1 Z103 1)⟩,⟨(R Z1151 u24 24),(R (R Z4972 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5796 u38 38) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),Z6930,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4118 u76 76),(R Z7726 u94 94),(R u15 Z320 15)⟩,⟨Z1308,Z5114,Z1308,Z1308⟩,⟨(R u48 Z2243 48),(R Z6158 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3177,(R Z7107 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z590 u4 4),Z4534,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1506,Z5509,Z1506,Z1506⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6316,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3322,(R (R Z7224 u82 82) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z758,(R Z4806 u106 106),Z758,Z758⟩,⟨Z1813,Z5653,Z1813,Z1813⟩,⟨(R u113 Z2731 113),Z6584,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,Z7328,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z3874,Z7644,(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4996 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2096,Z5831,Z2096,Z2096⟩,⟨Z2998,Z6995,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),Z4180,Z7759,(R u1 Z414 1)⟩,⟨Z1364,(R Z5141 u106 106),Z1364,Z1364⟩,⟨Z2313,(R Z6194 u82 82),Z2313,Z2313⟩,⟨Z3214,(R Z7127 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R Z4610 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5535 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6428,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R (R Z7243 u82 82) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4831 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u68 Z1848 68),Z5706,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u86 Z2783 86),Z6670,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3645,(R Z7349 u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7392 u116 116),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R Z4875 u38 38),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1922,Z5740,Z1922,Z1922⟩,⟨(R u127 Z2837 127),Z6892,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3998,(R Z7675 u116 116),(R u65 Z239 65)⟩,⟨Z1273,(R (R Z5026 u38 38) u76 76),Z1273,Z1273⟩,⟨Z2148,Z6062,Z2148,Z2148⟩,⟨(R u124 Z3107 124),(R Z7044 u82 82),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z478,Z4422,(R Z7841 u116 116),Z478⟩,⟨(R u20 Z1405 20),Z5171,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2348,Z6242,Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z7172,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,Z4706,Z715,Z715⟩,⟨Z1712,(R Z5569 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6490,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R Z7267 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R Z7450 u116 116),(R u1 Z42 1)⟩,⟨(R u86 Z1059 86),(R Z4915 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1975,(R Z5769 u106 106),Z1975,Z1975⟩,⟨(R u88 Z2900 88),(R Z6915 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4072 u76 76),(R (R Z7694 u94 94) u116 116),(R u86 Z289 86)⟩,⟨Z1296,(R Z5055 u76 76),Z1296,Z1296⟩,⟨(R Z2214 u47 47),Z6112,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3138 63),Z7067,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4502,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z5457 u106 106),Z1490,Z1490⟩,⟨(R (R Z2396 u106 106) u112 112),Z6278,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7192 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4753,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,Z5609,Z1785,Z1785⟩,⟨Z2653,Z6546,Z2653,Z2653⟩,⟨Z3561,Z7295,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,Z7626,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u88 Z1158 88),(R Z4979 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5802 u38 38),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u113 Z2956 113),Z6972,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4138,(R (R Z7731 u94 94) u116 116),(R u79 Z340 79)⟩,⟨Z1318,Z5119,Z1318,Z1318⟩,⟨Z2251,Z6166,Z2251,Z2251⟩,⟨Z3194,Z7113,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z620 15),Z4550,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1513,Z5518,Z1513,Z1513⟩,⟨(R u49 Z2514 49),(R Z6338 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z7228 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4812,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨(R u113 Z2739 113),Z6600,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,Z7333,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,(R Z7649 u116 116),(R u1 Z195 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5004 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5842 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3009,(R Z7006 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R Z7763 u116 116),(R u65 Z434 65)⟩,⟨Z1371,(R Z5148 u38 38),Z1371,Z1371⟩,⟨(R Z2321 u47 47),(R Z6202 u82 82),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3224,(R Z7134 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z688,(R Z4622 u106 106),Z688,Z688⟩,⟨(R Z1627 u24 24),(R Z5542 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),(R Z6440 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,(R (R Z7247 u82 82) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4850 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5711,Z1871,Z1871⟩,⟨Z2791,(R Z6680 u116 116),Z2791,Z2791⟩,⟨Z3661,Z7356,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R Z7396 u116 116),(R u65 Z25 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),(R Z4883 u106 106),(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨Z1957,(R Z5753 u38 38),Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R Z6898 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4008,(R Z7679 u116 116),(R Z269 u38 38)⟩,⟨Z1283,(R Z5031 u76 76),Z1283,Z1283⟩,⟨Z2152,Z6080,Z2152,Z2152⟩,⟨(R u124 Z3116 124),(R (R Z7050 u82 82) u116 116),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z491,(R Z4442 u106 106),(R Z7847 u116 116),Z491⟩,⟨Z1421,(R Z5177 u106 106),Z1421,Z1421⟩,⟨Z2354,(R Z6250 u94 94),Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4737 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1736,Z5585,Z1736,Z1736⟩,⟨(R u49 Z2595 49),(R Z6500 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3521,(R (R Z7280 u82 82) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3794,Z7568,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1112 86),(R Z4954 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u40 Z1980 40),Z5778,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2920 49),Z6920,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4080 u76 76),(R Z7707 u94 94),(R u86 Z293 86)⟩,⟨Z1300,Z5103,Z1300,Z1300⟩,⟨Z2230,(R Z6128 u94 94),Z2230,Z2230⟩,⟨(R u127 Z3153 127),Z7081,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4518 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),Z5472,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6286,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7198 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4759 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,(R (R Z5618 u38 38) u106 106),Z1796,Z1796⟩,⟨(R u20 Z2666 20),(R Z6558 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3578,Z7301,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R Z7634 u94 94),(R u65 Z128 65)⟩,⟨(R u88 Z1165 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2049 40),(R Z5810 u38 38),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2983,Z6978,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z346 79),Z4148,Z7740,(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5129 u38 38),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2266 u60 60),(R Z6174 u82 82),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3198,Z7117,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4568,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1525 u22 22),(R Z5523 u38 38),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2524 49),Z6348,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,(R Z7233 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4816,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1823 40),Z5669,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2753,(R Z6620 u116 116),Z2753,Z2753⟩,⟨Z3632,Z7338,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3885,Z7656,(R u1 Z206 1)⟩,⟨Z1242,(R Z5009 u76 76),Z1242,Z1242⟩,⟨Z2135,Z5867,Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z7027,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4342 u106 106),Z7787,(R u65 Z446 65)⟩,⟨Z1388,Z5154,Z1388,Z1388⟩,⟨Z2329,(R Z6214 u82 82),Z2329,Z2329⟩,⟨(R Z3228 u94 94),Z7158,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z692,(R Z4649 u106 106),Z692,Z692⟩,⟨(R Z1631 u24 24),(R Z5551 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R Z6450 u94 94),Z2541,Z2541⟩,⟨Z3452,(R Z7252 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z889 u22 22),Z4854,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1894 u38 38),(R (R Z5718 u38 38) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2795 86),Z6696,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3668,Z7360,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33745 ok33745)
