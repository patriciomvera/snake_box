import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s30414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 1044949470007853136) (lf 57349)) (node (lf 88858040197222780681601030) (lf 7822284257551779889168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 8855446067257749012544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860044900) (lf 9002947931467330224136) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3277145) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 7822284264148849655836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 1135043453861691468) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 107756703318036) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 123156577386536) (lf 66524279136297) (lf 66524279136297)) (node (lf 189124053745748) (lf 103360468844564) (lf 189124053745748) (lf 189124053745748)) (node (lf 136905641238713) (lf 12617351228) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572230797) (lf 14362632278) (lf 121506572230797) (lf 121506572230797)) (node (lf 516143) (lf 102266795671606) (lf 516143) (lf 516143)) (node (lf 778319) (lf 936856481008582724) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1044942872669356080) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3506487) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 954842291477512208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 119860592590926) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 828739301008605196) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3195235) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 963856087936237596) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 8855446078252865290324) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389332) (lf 1098986069003108372) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 92364077334563) (lf 5838921751) (lf 5838921751)) (node (lf 12953526441) (lf 9298167911833444024360) (lf 12953526441) (lf 12953526441)) (node (lf 8191345281055680184474) (lf 12819185706) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 127557308317776) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 981897979403911246) (lf 188431) (lf 188431)) (node (lf 565315) (lf 1008906378532192310) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1004417079669555274) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 1098999263142838320) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (node (lf 101166412513416) (lf 9298122862643030704144) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532717255) (lf 123159932829786) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 7674728317161321299980) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3482023) (lf 13892706443) (lf 13892706443)) (node (lf 16443220153) (lf 7084333443002902364200) (lf 16443220153) (lf 16443220153)) (node (lf 7852433429) (lf 74773166194696) (lf 7852433429) (lf 7852433429)) (node (lf 16980549845) (lf 120957419880486) (lf 16980549845) (lf 16980549845))) (node (node (lf 12349259912) (lf 1008913530592428078) (lf 12349259912) (lf 12349259912)) (node (lf 102816351084699) (lf 7822284274044454305838) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 13959422032) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 7231952430489609371686) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826959) (lf 9297861653864642740240) (lf 1826959) (lf 1826959)) (node (lf 116561454579844) (lf 138550948364346) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990851) (lf 1044950569250971730) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 7453367414664683094076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188959098322862084) (lf 3293515) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913991695749628042) (lf 9297915703657241051164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750395921) (lf 963886874261880908) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 8560280119092047478796) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79724190736521) (lf 3416479) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 8264979106917989695528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151127) (lf 882782499154460684) (lf 5839151127) (lf 5839151127)) (node (lf 16577781943) (lf 15570108464) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 12885450816) (lf 14698111115) (lf 14698111115)) (node (lf 1548475) (lf 954858784151928878) (lf 1548475) (lf 1548475)) (node (lf 121510733455517) (lf 1004411579695415334) (lf 121510733455517) (lf 121510733455517)) (node (lf 974959) (lf 846777889042399280) (lf 974959) (lf 974959))) (node (node (lf 12953329809) (lf 8264925050528321617936) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 954868679756578880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274535) (lf 9127198728) (lf 7047274535) (lf 7047274535)) (node (lf 3293463) (lf 945863681135755332) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 9150449830861283524624) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921869) (lf 9298239982621621616704) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404841) (lf 909804095509004300) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622121) (lf 9150449837458353291292) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438002440724053245970) (lf 8043744299713359953998) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 127550328537108) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 954855485617045544) (lf 1515703) (lf 1515703)) (node (lf 67626206978123) (lf 111057050353684) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315284664) (lf 120959433146436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719763613) (lf 15033983072) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 864791189114060854) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 1044942872669577284) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 1044943972181000240) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 7822347307946563190800) (lf 57727649128487) (lf 57727649128487)) (node (lf 59929625468941) (lf 138552290541646) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943819) (lf 990868890009862156) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 3178857) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 1134992876326453276) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5704933445) (lf 9298140915524447191126) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250566740) (lf 115455969345556) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1499287) (lf 1008898686447255592) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 100067235512366) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 14966734898) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 134154512400466) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1117009268907638868) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 9150539923744552026166) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 111063493083210) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 7305757431078695960632) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 9150666003643397701648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8191291231262545068174) (lf 131956428636256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 882782500026875916) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3195253) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16376103090) (lf 8264925063722461151272) (lf 16376103090) (lf 16376103090)) (node (lf 64327135043605) (lf 882780300131205128) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 11408900138) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378259) (lf 1116988373152940067) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 9150449847353957941294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 14765514844) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 7305757421183091310630) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 4362346525) (lf 756683907336044560) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 9150539925943575281722) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1044956066809110620) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 936852083834486844) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9731907719) (lf 3457359) (lf 9731907719) (lf 9731907719)) (node (lf 1392780) (lf 783712102170083356) (lf 1392780) (lf 1392780)) (node (lf 12396716473473078771728) (lf 1135023662652096588) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991998988336) (lf 11140382740) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 105564391079976) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1044957718492545036) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147509) (lf 108863597101106) (lf 8121147509) (lf 8121147509))) (node (node (lf 15944730714125) (lf 1080969471201902627) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 1135002771931103278) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 107758515421232) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 1044936275599491120) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 6863008529720864587792) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 1116998268757835840) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 108860778528776) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 9003002007648207601732) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 116557896908816) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625469003) (lf 14362001484) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835899561) (lf 97865930522636) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 116558702215196) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605092925651) (lf 9298122896727891165262) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 945857082320945172) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (node (lf 136901614297257) (lf 1134999473396219944) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003542139091) (lf 122609640030228) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 127556637229126) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224602) (lf 16644333688) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788228421268288241696) (lf 12214435894) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345474257) (lf 1099000917779185732) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034785) (lf 990902974870536240) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3244349) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 7896161305839299887120) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523139655) (lf 131955623329876) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 7453313345080875483148) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3309929) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 9150539909450900865052) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 9150666042126304673878) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549875) (lf 11140464678) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 1080971124227833896) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 837765193303277614) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555816989) (lf 13154115652) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 15570141288) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 6420169578360718196752) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 8855301948771138011194) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 945870277333106768) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7748515317645549535288) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 6862945485923151052828) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 138554572243056) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 7674755338759085572108) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 3309943) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796951) (lf 100066832859176) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 945830694914506760) (lf 134705007206597) (lf 134705007206597)) (node (lf 113038991888536552793096246) (lf 12348489776) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 6107389979) (lf 927841589735833654) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 116559910174766) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718491165) (lf 15570108511) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548161054572732) (lf 7453313361573549899818) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6510092321) (lf 9150341744470226436112) (lf 6510092321) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 116561118134336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693637) (lf 127558314983528) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 7674755369545411149892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342585993) (lf 3162451) (lf 11342585993) (lf 11342585993)) (node (lf 26941189349415) (lf 9297942725255005323292) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353681) (lf 1117010363385823308) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 13153894420) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 936828446616682632) (lf 3539327) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 8855301938875533361192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 778260) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 111063023042616) (lf 8121131065) (lf 8121131065))) (node (node (lf 33537050976269) (lf 1116998268757737507) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 8855401021365870575662) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811344028) (lf 1004417078058942514) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056439) (lf 1044938474622779440) (lf 2056439) (lf 2056439))) (node (node (lf 1466531) (lf 102264245534736) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 9150512907644345892928) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911015) (lf 9127690248) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 909835983628353606) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 131951059927056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162629) (lf 16643981388) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461608) (lf 120955675049996) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887797112474035109892) (lf 3490145) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62125695639569) (lf 131951865233436) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410953375891) (lf 8855401042256591503444) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 945863679390810132) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243039678052057092) (lf 864783498371137576) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711688377) (lf 9150539916047970631720) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855819) (lf 127558314950676) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 127556905664586) (lf 16980599027) (lf 16980599027))) (node (node (lf 778273) (lf 116553870311491) (lf 778273) (lf 778273)) (node (lf 1153027620231151800) (lf 131953610063926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1013431976714698912) (lf 1044943972181205062) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8657838145) (lf 1044950569250865200) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 8043744265628499492880) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967755) (lf 123159664394326) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144652) (lf 7453331359479384997900) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956871) (lf 3342701) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 8855401011470265925660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852499029) (lf 9150666047623862812768) (lf 7852499029) (lf 7852499029)) (node (lf 16712114405) (lf 107763280150566) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458889) (lf 11678277678) (lf 12416458889) (lf 12416458889)) (node (lf 103916399648939) (lf 9150422825756193669166) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 14966898758) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 882796790993518630) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 702640711807500304) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 116560715481146) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 114356457824336) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 909828287046959160) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 7822176177757792567324) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 981897974504865868) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 9002920912068589207564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429028706310520840) (lf 3187075) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 65424633159703) (lf 9297978760649094119464) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154714497220) (lf 1098983321566609416) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712130743) (lf 13556596784) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 1008908582051905594) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656064114716) (lf 131953073193006) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709890978005) (lf 16376127604) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 909824986230177840) (lf 1056863) (lf 1056863))) (node (node (lf 15100813469) (lf 95667175669776) (lf 15100813469) (lf 15100813469)) (node (lf 118211393151111) (lf 131954281152576) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 76974940848136) (lf 16443547845) (lf 16443547845)) (node (lf 3227925) (lf 9002920942854914785348) (lf 3227925) (lf 3227925)))) (node (node (node (lf 5033271307) (lf 3293523) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 9150404801462079504412) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069898670224) (lf 1135026961187029068) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140753663541456) (lf 15570108436) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1204243) (lf 819744752043212816) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 113260972589096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967255) (lf 97862910623764) (lf 8120967255) (lf 8120967255)) (node (lf 136905775554745) (lf 127555697705016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 1597516) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 9298167915131978907694) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 882808887433527356) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 909834881834975280) (lf 2023663) (lf 2023663))) (node (node (lf 30239321546759) (lf 9150422809263519252496) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053962173398212802) (lf 9150539929242110165056) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 882780298319101960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 990902975944425546) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 1044956067077619804) (lf 90117)) (node (lf 88859811084653856798556166) (lf 7896071233846752313360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 9150593972437638709312) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960349040680) (lf 9395404812) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476770955) (lf 3342681) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 8043645193033766928412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618214931) (lf 7896161339924160348238) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 111055640854548) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 131952670539816) (lf 66524816023593) (lf 66524816023593)) (node (lf 189124053827670) (lf 107758515421204) (lf 189124053827670) (lf 189124053827670)) (node (lf 141303956185273) (lf 108864805060676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730843) (lf 14362894422) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581247) (lf 837769591349788726) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 945863680263340100) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 107759387836464) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3326265) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 1008885487811264528) (lf 1384489) (lf 1384489)) (node (lf 59929625468997) (lf 123159127523406) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 882782497342357516) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940485) (lf 3260771) (lf 9731940485) (lf 9731940485)) (node (lf 63225878470707) (lf 981870486714155036) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 9298167936022699835476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681428) (lf 945866977925742612) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10256777044238822162438) (lf 92369916100648) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184553) (lf 9150666016837537234984) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029675162) (lf 11409285162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 13959528528) (lf 16846315707) (lf 16846315707))) (node (node (lf 778255) (lf 1008919577168183374) (lf 778255) (lf 778255)) (node (lf 581699) (lf 1116992771199696950) (lf 581699) (lf 581699)) (node (lf 942181) (lf 945866978798223434) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 1099005860212703280) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 127555698237606) (lf 8855446040869469945872) (lf 127555698237606) (lf 127555698237606)) (node (lf 113813078204559) (lf 131956025983066) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 7748515293456293724172) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 3506545) (lf 11745222791) (lf 11745222791)) (node (lf 12617973938) (lf 95668786282536) (lf 12617973938) (lf 12617973938)) (node (lf 64327672045637) (lf 12818907144) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547861) (lf 127554489745446) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165808402568) (lf 1080959575597105187) (lf 101165808402568) (lf 101165808402568)) (node (lf 138001260109995) (lf 7896071250339426730030) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 14094426194) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 7674674288259443916838) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627507527822) (lf 6420223621556246741008) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 954865381221695546) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990819) (lf 1044957723190165586) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 882808888305942588) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972292462395396) (lf 3391821) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12684976269) (lf 6862972507520915324956) (lf 12684976269) (lf 12684976269)) (node (lf 62127843418129) (lf 981901273039798348) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 990868891083964428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114908697059469) (lf 3506557) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957927) (lf 8855274917277769089064) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667543) (lf 1004410478438940684) (lf 7986667543) (lf 7986667543)) (node (lf 16577650871) (lf 884784) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 13087801408) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 1008901980485681198) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766813) (lf 990883183862710310) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 882806686598234160) (lf 909407) (lf 909407))) (node (node (lf 15100813457) (lf 8855220860888101011472) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 963875879145537600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 101164197019656) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 9002956971651933814852) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 155659) (lf 155659)) (node (lf 96218610196615) (lf 9298023783451228373008) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458688581) (lf 9298276011418640646208) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915945) (lf 76973061865484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3178845) (lf 11476885643) (lf 11476885643)) (node (lf 26941189333009) (lf 9298023790048298139676) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020455122562727954) (lf 8265105228598277226574) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 7248150548) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 1116999919636250640) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1008898681950797864) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 114355585286164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 127556503011396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730829) (lf 16107462768) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1044957722250641476) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 108858899480624) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3473723) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 8265069165716397735952) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947084) (lf 117661971955796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1044912086343614476) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 7896134290838605381660) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852433491) (lf 8855446079352376918102) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028083) (lf 1044956066809085972) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1761431) (lf 1080956277062172707) (lf 1761431) (lf 1761431)) (node (lf 33539064487979) (lf 8264961095818015064110) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 12819300408) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 127558113624156) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 1008923975214694486) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 8265105215404137693238) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 111057922941002) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 7674692312553558081592) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 127555698237576) (lf 9298239956233342550032) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092566125297806) (lf 136354475212896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 9002893890470824935436) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 16376103096) (lf 8855220874082240544808) (lf 16376103096) (lf 16376103096)) (node (lf 121510330785989) (lf 891787499385962504) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 111062083518506) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 1116988373153112110) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 9298023799943902789678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 14764728412) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606975676) (lf 7674692302657953431590) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509830173) (lf 7822176171160722800656) (lf 6509830173) (lf 6509830173)) (node (lf 56630687948871) (lf 8265105217603160948794) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852597349) (lf 1044957723861254236) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 1044938474891575356) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11342520455) (lf 3490127) (lf 11342520455) (lf 11342520455)) (node (lf 12617859212) (lf 8264925057125391384604) (lf 12617859212) (lf 12617859212)) (node (lf 132506252353743) (lf 981902372551442508) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991730552880) (lf 393236) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114909770817677) (lf 3408255) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802102669479) (lf 864783492532666408) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 76973062479884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440393785) (lf 127555295051826) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129237069845) (lf 1080969474624847936) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581245) (lf 8265069182209072152622) (lf 1581245) (lf 1581245)) (node (lf 139103053717661) (lf 111057050353712) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 101162317971504) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 100065222246416) (lf 417827) (lf 417827)) (node (lf 99740291233317385855918146) (lf 1135012667535753280) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257863) (lf 111059801817096) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 1044942872938086468) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 117657408552976) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 14630469708) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803241) (lf 101164465455116) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 117658213859356) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211795902611) (lf 9150593980134220103758) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 990893079265738772) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243008891726479364) (lf 927831143905607708) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622839) (lf 8043708250025619996712) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 120959097602068) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 134153707094086) (lf 8389615707) (lf 8389615707))) (node (node (lf 990895282651873420) (lf 16644595832) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 96718788228421268288176160) (lf 113261912113206) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 123709890896033) (lf 1004417079401119814) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034753) (lf 1044946171204288560) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 8265096187314162008080) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 136353669906516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 7674674273965792755724) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301739535) (lf 3178861) (lf 5301739535) (lf 5301739535)) (node (lf 12550824083) (lf 9298113862040845713436) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 9298239994716249522262) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 97867675353126) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429642887) (lf 1134999476013858856) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 7822257252446690033710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294605) (lf 14966882372) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329235005) (lf 134155988795496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 6862891436130552741904) (lf 1269903) (lf 1269903)) (node (lf 11953940565911115702338) (lf 9150449853951027707962) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925351) (lf 1004418179583852624) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 8117450199120411656248) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 7084306414808068325404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412365) (lf 138555109113976) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 7748542315054057996300) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398541) (lf 3424633) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772698647) (lf 819747496258879528) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 990866691188293640) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130803) (lf 12616958000) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 1008906383028650038) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 117659421818926) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726983244) (lf 1564780) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609204125884) (lf 7674674290458467172394) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319069) (lf 9297915697060171284496) (lf 1319069) (lf 1319069)) (node (lf 12027736550504384708614) (lf 117660629778496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 1099005867393450088) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 7748542345840383574084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 756683911430455428) (lf 3195219) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943850287122169870) (lf 7084369465202851627036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430990) (lf 1135024762163740748) (lf 131956429430990) (lf 131956429430990)) (node (lf 1153054011731804368) (lf 13288128532) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233932) (lf 734172510832263184) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 9150449844055423057960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1826836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 114361557975096) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129237020685) (lf 1116998268757762112) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548445) (lf 8265123225404600696878) (lf 1548445) (lf 1548445)) (node (lf 1135030266232520860) (lf 1004418177570586674) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 103361341259824) (lf 2056431) (lf 2056431))) (node (node (lf 1368103) (lf 7600896307069098344464) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 8043735284817523802176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 134149546344456) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 936859780415881290) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 136349106503696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388872717) (lf 16912449612) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425576) (lf 127552744914956) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446929) (lf 136349911810076) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056162730178) (lf 9150548947436481200212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 990899676335603732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 878307491728326696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515689) (lf 9298113868637915480104) (lf 1515689) (lf 1515689)) (node (lf 120410684874907) (lf 7248535572) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 13556875338) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 123156241842252) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 136351656640566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564941984) (lf 1044957722384859206) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050873) (lf 115455969345584) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 8265105194513416765456) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 131955757547606) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788191944845590604) (lf 846753703007846412) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745239183) (lf 3285391) (lf 11745239183) (lf 11745239183)) (node (lf 12685090995) (lf 8265123215508996046876) (lf 12685090995) (lf 12685090995)) (node (lf 6241820693) (lf 107764958093380) (lf 6241820693) (lf 6241820693)) (node (lf 16712114389) (lf 108862791794726) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165808402568) (lf 11677491246) (lf 101165808402568) (lf 101165808402568)) (node (lf 103916399648923) (lf 9297996778346138517550) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 13557555274) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 909818389160394790) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564823) (lf 7895909104260166680592) (lf 1564823) (lf 1564823)) (node (lf 97926681115943859833552900) (lf 123157785346106) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 122609506025552) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 936849884811231288) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 8264898035527627112476) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 1080977167783411788) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 8117504218126684389388) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93694038668630720082395158) (lf 7084387486198430908456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134155184283844) (lf 122604941901836) (lf 134155184283844) (lf 134155184283844)) (node (lf 16577880279) (lf 13959299120) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 136351119769646) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218715) (lf 16375513183) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 936846584397054000) (lf 1007735) (lf 1007735))) (node (node (lf 1319057) (lf 783705505100316688) (lf 1319057) (lf 1319057)) (node (lf 127007486173319) (lf 136352327729216) (lf 127007486173319) (lf 127007486173319)) (node (lf 134155989721284) (lf 630578717843881992) (lf 134155989721284) (lf 134155989721284)) (node (lf 3277077) (lf 8117504248913009967172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885902347) (lf 3342675) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971431) (lf 102265050841116) (lf 131403384971431) (lf 131403384971431)) (node (lf 1080987069898670224) (lf 1117015860944044108) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011731804368) (lf 884756) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1543675923) (lf 837759150552727568) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 116559507521576) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 122607492284436) (lf 8120967253) (lf 8120967253)) (node (lf 136905775456441) (lf 12348915768) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280084) (lf 13826023502) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 9150666020136072118318) (lf 532543) (lf 532543)) (node (lf 794719) (lf 990895278490615868) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 936856480001851440) (lf 2023647) (lf 2023647))) (node (node (lf 56628540153895) (lf 9297996761853464100880) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 9298113881832055013440) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1908841) (lf 945830694041813000) (lf 1908841) (lf 1908841)) (node (lf 3506473) (lf 1044946171472969802) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 9003056064037875679324) (lf 155653)) (node (lf 88859811120682653817520134) (lf 8265006115321614434320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140427) (lf 9298167925027583557696) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282196222757368004648) (lf 76969035333644) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 8265006121918684200988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222141603906) (lf 8265096221399022469198) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 114354578391060) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058732695592) (lf 136350717116456) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 189124053827668) (lf 122608700391444) (lf 189124053827668) (lf 189124053827668)) (node (lf 1153058410315284712) (lf 111063828348996) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914654638221) (lf 14631329882) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 7822257256844736544822) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 1004418178778546244) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 1098986069003108400) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 1080943082922934288) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132458639373) (lf 131955220676686) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742763) (lf 909804095509233676) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 3309923) (lf 10537279629) (lf 10537279629)) (node (lf 63225610002451) (lf 1008892084881031196) (lf 63225610002451) (lf 63225610002451)) (node (lf 1744981) (lf 8265123247394833252438) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272316500) (lf 111057922768916) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237139) (lf 92364077555752) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 9298239969427482083368) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 1564720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 134154378182736) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 1080977171206242382) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1135007169977614390) (lf 614467) (lf 614467)) (node (lf 942183) (lf 990902975072010314) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 134148204101680) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580040) (lf 9150593946049359642640) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532684431) (lf 136354072559706) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 8117450174931155845132) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 3539313) (lf 13892706439) (lf 13892706439)) (node (lf 134153036562610) (lf 783718699239850024) (lf 134153036562610) (lf 134153036562610)) (node (lf 51132995510293) (lf 9127583752) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 11140956198) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12349341832) (lf 1080959575597277230) (lf 12349341832) (lf 12349341832)) (node (lf 7010609527555859234970) (lf 8265006131814288850990) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057741) (lf 14093639762) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224522429) (lf 8560118003799113007142) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 7084306408210998558736) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 1008908577555447866) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 115455969452114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 909830486070214716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292932182022) (lf 3359055) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12617859212) (lf 7084333436405832597532) (lf 12617859212) (lf 12617859212)) (node (lf 62128917192721) (lf 1008922871206674508) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184944) (lf 1044912086612508684) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 114908697059465) (lf 3539325) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 9150422822457658785832) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1004413776973873164) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 16375513136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 1008911880586788928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 1080959575597350958) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218709) (lf 882798991828877354) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138689183988937637950) (lf 891813885987192880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15101075617) (lf 9150368766067990708240) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1008911876090331200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 103363220307976) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 8560280149878373056580) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 9664299024) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710789) (lf 13825065036) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803301) (lf 91268860657676) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3244381) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688745) (lf 10469605404) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020456222074355730) (lf 8855401038958056620110) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 134148203610132) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 1134996725959720976) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 1080956277062467624) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357895706) (lf 122609505796116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 13154222148) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 846764701413228684) (lf 16107724912) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96716463925156082222497824) (lf 8265006136212335362102) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6510321745) (lf 107759388057668) (lf 6510321745) (lf 6510321745)) (node (lf 8658067521) (lf 936859778536783920) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 9150512881256066826256) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 119860995244116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250187) (lf 76973062094860) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3228009) (lf 1140973579) (lf 1140973579)) (node (lf 12550856883) (lf 8043735265026314502172) (lf 12550856883) (lf 12550856883)) (node (lf 5704933397) (lf 9150593984532266614870) (lf 5704933397) (lf 5704933397)) (node (lf 16712114419) (lf 1098999263142838292) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159251) (lf 1080956280485314600) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 7084387489496965791790) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817037) (lf 12819333180) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 14764834908) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 105565599039546) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 122609103372362) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 7453367412465659838520) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 9298275985030361579536) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 138553498501216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 7453376395475658784780) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361898509) (lf 3309941) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 9297942731852075089960) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 909801897895477256) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986798647) (lf 127554758180906) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 11677564974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 14967079004) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872513900345000124) (lf 936842186350526506) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346513) (lf 8264898028930557345808) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 12885524544) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258181) (lf 120953527591004) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 7453376426261984362564) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9731907717) (lf 3211601) (lf 9731907717) (lf 9731907717)) (node (lf 1540236) (lf 8855220867485170778140) (lf 1540236) (lf 1540236)) (node (lf 123709085573265) (lf 1008923970718318668) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279994892218925104) (lf 12348489748) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114909770817673) (lf 3473791) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617327796375) (lf 7600923341861002149928) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 122604942622732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 107764488110136) (lf 8121131113) (lf 8121131113))) (node (node (lf 18143888187405) (lf 1080969471201927232) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 9150512897748741242926) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520916) (lf 114355585286192) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105567) (lf 1098979471933243440) (lf 2105567) (lf 2105567))) (node (node (lf 1368227) (lf 9297978747454954586128) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 7896134310629814681664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257831) (lf 120955406614536) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 9003056050843736145988) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 119856431841296) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 15033172044) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664621465828) (lf 107761535320076) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416572945) (lf 119857237147676) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410819158163) (lf 9150666037728258162766) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 1098979471933243412) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 878297596123529256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526441) (lf 9298086847040151207976) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139083) (lf 120952655151124) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 114362765934666) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282853224588) (lf 16913031292) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788228421268019740704) (lf 116560447045686) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345474209) (lf 945864779774967878) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657969249) (lf 111057922768944) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 8855391997673941401616) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 138552693194836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930667) (lf 828739304498331660) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301985295) (lf 3244397) (lf 5301985295) (lf 5301985295)) (node (lf 16308986035) (lf 8043744272225569259548) (lf 16308986035) (lf 16308986035)) (node (lf 64327135158293) (lf 9298276023513268551766) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 101166210285606) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 878307492130979886) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 8264979110216524578862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 13289119814) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 16375513196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 11953868503918561476612) (lf 9298023806540972556346) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990887) (lf 990906273606893648) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 882806689282687032) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 12550791339) (lf 92369446043676) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434573) (lf 954876376337989708) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 8117477196528920117260) (lf 16040911023) (lf 16040911023))) (node (node (lf 82208726765350394861289480) (lf 3449251) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 7822239234749645635624) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960574963908) (lf 1044940126038065160) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130791) (lf 13153894448) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 13087752250) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 119858445107246) (lf 68723570860061) (lf 68723570860061)) (node (lf 105180088500219139439820828) (lf 884831) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1056891) (lf 7674692304856976687146) (lf 1056891) (lf 1056891))) (node (node (lf 10805813393) (lf 6862972500923845558288) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 119859653066816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 134153237332076) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 8117477227315245695044) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1138699) (lf 3227987) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 100066027552796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123159329751184) (lf 1008926169741606988) (lf 123159329751184) (lf 123159329751184)) (node (lf 140753663541480) (lf 13556596756) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 936836693155233928) (lf 756694357259911184) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 9298023796645367906344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 122606686879764) (lf 6510272597) (lf 6510272597)) (node (lf 113643749955258445950943288) (lf 115461069619256) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 1116999922857476160) (lf 51131384569877) (lf 51131384569877)) (node (lf 2072765) (lf 8855446057362144362542) (lf 2072765) (lf 2072765)) (node (lf 1135028616763703452) (lf 1044957721042681906) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056415) (lf 1098981670956531760) (lf 2056415) (lf 2056415))) (node (node (lf 30239724216359) (lf 7822257235954015617040) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 8265096213702441074752) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 828737101985349640) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 945866979670638666) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 138548129792016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625501773) (lf 116562057658446) (lf 59929625501773) (lf 59929625501773)) (node (lf 1117024664621465768) (lf 9396125708) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9731940491) (lf 3539297) (lf 9731940491) (lf 9731940491)) (node (lf 11215908654132681310224) (lf 138548935098396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8043744303020015894674) (lf 9298122900026426048596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 1044942872669356052) (lf 2007157) (lf 2007157))) (node (node (lf 1243039678521843716) (lf 11275624488) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16711622825) (lf 8265105207707556298792) (lf 16711622825) (lf 16711622825)) (node (lf 138003407790235) (lf 134155384815636) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 134153975529546) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 136347495530531) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 138550679928886) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005126304) (lf 1099000917913403462) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050865) (lf 1098993765584617520) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 107761535877253) (lf 3506497) (lf 107761535877253) (lf 107761535877253)) (node (lf 128104447402121) (lf 8855401004873196158992) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967751) (lf 136353804124246) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3408241) (lf 13892722831) (lf 13892722831)) (node (lf 16443187379) (lf 9298140883638609985564) (lf 16443187379) (lf 16443187379)) (node (lf 7852433477) (lf 120959097626716) (lf 7852433477) (lf 7852433477)) (node (lf 139104664461525) (lf 111061815083046) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10738647176) (lf 1008901980485435427) (lf 10738647176) (lf 10738647176)) (node (lf 103916399583387) (lf 105564793733166) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 13556768842) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 936839987327270950) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826967) (lf 8264843985735028801552) (lf 1826967) (lf 1826967)) (node (lf 125908377182341) (lf 131953878499386) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 1099000918584492112) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 8117513249515194957880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 8855193845887406506012) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 1117005965339246668) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 936825695555420172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429036952849072136) (lf 3375485) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855654) (lf 102265856147496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 12818939916) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 14093533232) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 12885426211) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 138550143057966) (lf 12953559227) (lf 12953559227)) (node (lf 123709890977949) (lf 16376389748) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 945853783786012720) (lf 1007727) (lf 1007727))) (node (node (lf 1581217) (lf 7822203192758487072784) (lf 1581217) (lf 1581217)) (node (lf 1035945575865442498) (lf 138551351017536) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 9126969352) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 936856481880997956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033517067) (lf 3178841) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 105563585773596) (lf 131403384971407) (lf 131403384971407)) (node (lf 131956429430928) (lf 1135030259721961548) (lf 131956429430928) (lf 131956429430928)) (node (lf 140753663492304) (lf 16375513108) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1812111379) (lf 864780748316999696) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558569) (lf 117659019165736) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272724) (lf 101161445556244) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141303956283625) (lf 134152767569976) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 14228414548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 9298239972726016966702) (lf 516155) (lf 516155)) (node (lf 778331) (lf 909834883244310596) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 945863679390810160) (lf 2023615) (lf 2023615))) (node (node (lf 56628540203047) (lf 105562780467216) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 8265105220901695832128) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500738601) (lf 9002902895471056437256) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162411) (lf 1098989367538319434) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 8855301925681393827856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162635) (lf 9150666030031676768320) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803303) (lf 882782497342128140) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 8855301932278463594524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102157552558725185994768402) (lf 8855392031758801862734) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 120952453464084) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 14161207443) (lf 14161207443)) (node (lf 12416639145) (lf 138549740404776) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 108858027065364) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 114362363281476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682637) (lf 15033720928) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 105565330604086) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 990899676537126980) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 909835981346619440) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1116971880478769168) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 136353267253326) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 936825693676109836) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3342691) (lf 10537246853) (lf 10537246853)) (node (lf 63225878437907) (lf 1116978477548535836) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241820755) (lf 8855419057754612645974) (lf 6241820755) (lf 6241820755)) (node (lf 13724936101522781798484) (lf 990907372917112852) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237127) (lf 981877088682983464) (lf 1237127) (lf 1237127)) (node (lf 16711622825) (lf 9298275998224501112872) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 12819251250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 127557442535506) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 1135020366734786638) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 7896134305132256542774) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1044957722653294666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 7674692309255023198258) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962468488) (lf 9298167898639304491024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297862) (lf 138553095848026) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 8560172032700990390284) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3178869) (lf 13892968591) (lf 13892968591)) (node (lf 16376070322) (lf 7822203205952626606120) (lf 16376070322) (lf 16376070322)) (node (lf 64327672045589) (lf 74773166424072) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 134151559610406) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1080971124630487086) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 8855301942174068244526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555702301) (lf 14966997074) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104664395965) (lf 828753598149492774) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830097) (lf 92368640737296) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 1116994970222952506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 8560226102284798001212) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972292932182020) (lf 3408207) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1540266) (lf 95667980976156) (lf 1540266) (lf 1540266)) (node (lf 12396716473473078771788) (lf 1080980466318344268) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 111225344864161882050265136) (lf 1098955282677858316) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669491) (lf 9297996775047603634216) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 990868890211549196) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 107764085456946) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 1116988373153185838) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 1098983323848310826) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105595) (lf 909828284765110320) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 9297942718657935556624) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1080969471202000960) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 990899677409542212) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 113259361976336) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336231399437) (lf 14227767372) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388457) (lf 9395634188) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3277149) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622097) (lf 113260167282716) (lf 35737416622097) (lf 35737416622097)) (node (lf 120410953392339) (lf 9150548944137946316878) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 882806686598234132) (lf 16443662515) (lf 16443662515))) (node (node (lf 945853788618670227) (lf 756694358065217564) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416639145) (lf 1116985074618302504) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 115455096930324) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 134153572876356) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 990879889489084556) (lf 16643981347) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788228421268288241712) (lf 9150449851752004452406) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106390194929471084095471648) (lf 122608700719172) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 945866977925742640) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 9298086833846011674640) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 123159530176596) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 7231952416195958210572) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3260777) (lf 1140973575) (lf 1140973575)) (node (lf 12282388627) (lf 8265096193911231774748) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 9298167937122211463254) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 1099005860212703252) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 1080956277062393896) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 102266258800686) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 13154902084) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 134155183489116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 1080987066810892384) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 864793388137316410) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1099000918181838922) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 7674728341350577111096) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 6715371533333206204444) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092016033906830) (lf 136355548954736) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 891789699281633292) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 3252619) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796967) (lf 6863008542915004121128) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 936823495659749384) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 11945787440) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644179) (lf 12215148598) (lf 3959644179) (lf 3959644179)) (node (lf 1548349) (lf 113261375242286) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 15570821224) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606779068) (lf 7231952432688632627242) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6509830161) (lf 8855193839290336739344) (lf 6509830161) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 113262583201856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852630117) (lf 127550597431391) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 891820485607211076) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11342520453) (lf 3260753) (lf 11342520453) (lf 11342520453)) (node (lf 1433647) (lf 9150368772665060474908) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 1080981565829988428) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 12616957972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 720655664502898824) (lf 3506559) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 7822284270745919422504) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 1564692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 108863999754296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129505521685) (lf 1080971125838446656) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980123837) (lf 8855392014166615818286) (lf 16980123837) (lf 16980123837)) (node (lf 1008927827197329564) (lf 115455096930352) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105535) (lf 990895278289027120) (lf 2105535) (lf 2105535))) (node (node (lf 1400995) (lf 7084387473004291375120) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 8265069192104676802624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 1098986069003436100) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 123154966773776) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132727140421) (lf 16107044940) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150666052579048063144) (lf 111060070252556) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797105876965343236) (lf 3473761) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446953) (lf 123155772080156) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361377491) (lf 8265105231896812109908) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 909834881834975252) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243039678521843730) (lf 819747502097350696) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1581241) (lf 8855392010868080934952) (lf 1581241) (lf 1581241)) (node (lf 121510733373595) (lf 127550328922132) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 120959835799626) (lf 8255135803) (lf 8255135803))) (node (node (lf 270351) (lf 116553870311459) (lf 270351) (lf 270351)) (node (lf 869299194305118368) (lf 123157516910646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153045214564942032) (lf 990900776048754758) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8657969217) (lf 114356457701424) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786848227366) (lf 9298113855443775946768) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912858300615) (lf 119861129461846) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 7231970430594467725324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 3260781) (lf 9731956875) (lf 9731956875)) (node (lf 16308920467) (lf 8265105201110486532124) (lf 16308920467) (lf 16308920467)) (node (lf 6241820741) (lf 9298167939321234718810) (lf 6241820741) (lf 6241820741)) (node (lf 16980582645) (lf 103365233573926) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416376969) (lf 11677319203) (lf 12416376969) (lf 12416376969)) (node (lf 94905178124558541550600218) (lf 8855274920576303972398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 13288333382) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 828753594659766310) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 85771570872336) (lf 1826971) (lf 1826971)) (node (lf 11953940561512599404548) (lf 12482871354) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892547) (lf 1044957723055947856) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 9002893914660080746552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 7600815248872875294748) (lf 11745452171) (lf 11745452171)) (node (lf 44535523155985) (lf 963883575726948428) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 909804097791148044) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907356971112272592904) (lf 3539321) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 8855256902879259574312) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155184283858) (lf 74774039224328) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712130775) (lf 13288128560) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 927843788759089210) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 123156980039726) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726983196) (lf 1826924) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056879) (lf 882803388063301680) (lf 1056879) (lf 1056879))) (node (node (lf 12953329821) (lf 7084333429808762830864) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 123158187999296) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 134155384815724) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 909834884116725828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885787659) (lf 3277139) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 819740899189112860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131955422773392) (lf 1117012562409111628) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507124957392) (lf 13959299092) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 936836693155217544) (lf 878297594512916496) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651826838) (lf 11274911784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885333) (lf 6375735316) (lf 8120885333) (lf 8120885333)) (node (lf 136905775554793) (lf 120958627840056) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569869) (lf 1335372) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091037) (lf 9150593962542034059310) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232471708) (lf 1098983324385181746) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056383) (lf 891820483057057840) (lf 2056383) (lf 2056383))) (node (node (lf 56628003282983) (lf 8264979093723850162192) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416439435) (lf 8855392024062220468288) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 846751500763267080) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 9002956974950468698186) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 927820693310636048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140365) (lf 117661569302606) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117024664621449384) (lf 134149814779916) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10537246859) (lf 3162467) (lf 10537246859) (lf 10537246859)) (node (lf 11216124826914795094032) (lf 954848888547278876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8929188018558074372242) (lf 8265123246295321624660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 107759387836436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 8855446054063609479208) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675210) (lf 12819152934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 120960238452816) (lf 16980598971) (lf 16980598971))) (node (node (lf 778267) (lf 136347495530563) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 954863182198439990) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564843680) (lf 936859779543466058) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050849) (lf 120953527566384) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 9150548910053085855760) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 138552827412566) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 7453367388276404027404) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3457393) (lf 11745222795) (lf 11745222795)) (node (lf 16443220147) (lf 9298167905236374257692) (lf 16443220147) (lf 16443220147)) (node (lf 5704818709) (lf 12818677855) (lf 5704818709) (lf 5704818709)) (node (lf 16980549861) (lf 114360350015526) (lf 16980549861) (lf 16980549861))) (node (node (lf 12349341846) (lf 1008901980485607470) (lf 12349341846) (lf 12349341846)) (node (lf 138001394393259) (lf 864786791067549742) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767885) (lf 13960208464) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067245757) (lf 1044926379994775590) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564815) (lf 9150287701274697891856) (lf 1564815) (lf 1564815)) (node (lf 125358554259650) (lf 136351925076026) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925283) (lf 990907373118521426) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9002956965054864048184) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 9150341751067296202780) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192781) (lf 1135020364117164108) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 945832894810177548) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855638) (lf 7822257249148155150376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151175) (lf 9396019212) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 14764703792) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 12886237248) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 927837185985052718) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766869) (lf 882796792805621798) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007711) (lf 1044932977064558640) (lf 1007711) (lf 1007711))) (node (node (lf 1843361) (lf 7895990169053459496976) (lf 1843361) (lf 1843361)) (node (lf 963883583311200390) (lf 927847081589702720) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274567) (lf 91268592222216) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 8117513256112264724548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597722763) (lf 3211609) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 864776895462899740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 1117024657037197388) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 101158828245012) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 878307490117713936) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 119858042454056) (lf 66524816023607) (lf 66524816023607)) (node (lf 189122443133012) (lf 122607894986772) (lf 189122443133012) (lf 189122443133012)) (node (lf 141303956283577) (lf 127555966140476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914386186381) (lf 14228676692) (lf 103914386186381) (lf 103914386186381)) (node (lf 516151) (lf 9298276001523035996206) (lf 516151) (lf 516151)) (node (lf 778327) (lf 1004413780731969604) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 990899676335603760) (lf 1958111) (lf 1958111))) (node (node (lf 56628540137479) (lf 864770298393133072) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173196812426) (lf 8855401031261475225664) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642281) (lf 9002920909869565952008) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 990906274479308880) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p30414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffa250c3af094113ae2c384ea89db161c276439987060e621cbc383072d166e2c1859a8a4f161429345238b0a148a290c5850a4114962c285249f730eb47dc45998b0616622cbc5830b2d16762c1859ca2230eac888510d86264432871c3af21c50dc60eb8370a0a3161c8285059870e4162891c03b20550ba60f682e88507086410f85f10505448601a83b8a167046c46ad0b30771207e46a881ea23f014c0e1503da07a0aa288ec64d0ce9446e0ed80f4a2331a941dc884b1199445e07f90f8a22b07741ce51138fba2332888c05b0bee0f92887c0c3017e00a21dcc3a1077144361c386d902520bd2885c5650b3524260af8908a21312ac26084bd1d31127e1d7849ea20f0e2405d9046a20b058405b81c28fd721043f551038e3e0d1a1e2c039078944062f6861aa1ff192432385c4a1fb0e1c09482f091a723544694e59881a109c72c4fe39d4212b47f150fb8ed21dc43a450f9874200d408c90b30771127e34c849ea1ef055404f818ca1eb1e743a550f38b0e397487286df09e13e767c28e8d09663e72878c1df027d127e086849ea1df0eb431885c4a1db160c0ef879f0b350d261c28348a1d7077c2cd48039066200a874d0df21cf074c0d88190a1cb013c10f50e38b0a161c24d50e18bea17c43c142a983d60aa286fc1d302752f261498b4895632ac45e4835117f1437638f8348a0f71e7483d50db875e127a86cc8b10f8722443e150d783da17b410d439b870607741b7839aa1ab02c413a434b870a0d2a869c1d5014a03ca142c389050943461c181d7072d433e14090cd8caa19442e250c989be14021dac3a107690e7e3d6839e9cab39548648e45081a398a864ce552192102c72450cb8b9a0ee2864c4111cab395c72a84231c7d431e5ad8bdb051e286a862c7710ece1c32861c7890e71430609584eea05b0e94313902d217142fe209840f1fcd42f601990b6a177069c0d8813ca17307a403e8252a16f17441dd484b9122212a85ac1a70362050a3eec8910fb942ce42687df90661f7a858c5b30b6a1caa857c5ab0b5a1caa72ec5f71cb9112e2c1846d017a112a856c3830f5a07941cd48bd91be238445e50ab817603ca1b8c37121531e841ce50a78f1a0e42852c57b0f2a11942c750a383c20e727eec1e31fb9167e3d6859e8e071bec3818782a143130408c481380fa094207bc8d9102503c607b81ab01e1427e146829713ad167e2c181e50b3d427678685cf1e1d05161138eb8828305040d48144a137043425142df86fe0b7a84cc7c1108941fe1bd907ea12f00bc1db50958756015406383e4a12702141fd480591d22012848c57b0b1e05e4847c8950fcb23843f2501d8256050a7f9c71b0e3217127eec0bb01e908760f6821c9fa302141fe4e5d83da4072728cf97081a3e32720ce511fba39047e84e519ca2103c2068e5c9ca33fcc2138e50a11b0e0c1cf508b833a036a844c71d0ac61d3a843c14d0a19390620a840d1c8140ee2c480c72075421604283fe9fff0de43a84fdb9fb63f742128e5c9fb7108c2148e409cb7396c7ff84271fb5420e2bd81d120fe163c840c83d1133226c44c507f83a20e5283ec3850e4e41ee3238782a0f3160c2b3859aa0ef16141c287290f0506560f2839e8327064c0d38194a0eb179402483d2a0e7076c0a15071811616e42db85b304c2056c01447c191b61f02837c0e900e541b63268678a0d703a4054470f8e3e1e0a385c70f0ed21c2a834c72f085218ea833c7b3108541962d785a907c1418e39784c70d4d41863118638a0bf074c09f505d876e18ec82dc847116b233c45a50578e621a9a3fed0570ff94166371813505e9216642c905791b2210a1e1c02500260f0a82ac5d3006a13241dd5053896a040408d50518dc604d427747db91761f6a3f7c1a5110e23843f747c790b223643e3504f8dee1bf43c1504d80760f0a825c64b0cf141260d581a9050a1de417b50478c9a0a12822c1af035213bc3c184910c5e1712821c5830b3d19f61d6904285d317b411d82e900ae087a33bc6770ed619f2821c631011e0ff2820c727068d40fe2e286590d161e0a81ec81311b2231a81dc657089540c61c482828ea7162432b844e8ea31d443b38752800f001c0019030a07304a4184813aa06f162422548579122215a427c8d910b11ece3d9884e819f033c0168e6a9d9718943118ecaa06b23643fe503390a2216a43bc625205d208e09581c28f7f1efc41147b98f7221da455c5df07a11ede3db88aa90a31edc42850318c460fba817c8b30c7540b61f787bd10011fde46d87f6a0570ea42eb83c284ff0e2413f486187520f0a3dec7bd10c11fd646c87f48fff233c3ff502981be409e44b87d191821f42812c12f026600a2811c131025a00a2810c127024a00a21cec3830739407e058828f01b9407602d821ea037209447488dc87270dec1c950198ede1dac12b82829f7305540ac83fe9f5b40647dc84271f59406620a840f1f693f062138fc092131dbc3b3825b069523fe3b7876702ae0d2247bc8f712de23fc149893491ef23dc4a3828f12113f2e7e586610cba3dc27e5cf730cc63f2a80ad0152022405e60a84651419405660b90139892118450c501188be115461148f785220a6c47b500f80a6015c0e1500d85220a6c4f2500b80760f1a753c4a9096e3a9a804c3a1097e0ed2803c1d10721) (ReplayFast.packedGroup 6 0x1c9c1a551b3891e148c3b884eea3631c742ad874ea14f02c432090a6a35f052c1a8817ca35b0d5c3c68392a357071c8d3807786aa01da8d4c0b1051e036a8d3c5490f16163a8d2c2550ece1dac1a581b322ed468e38a8336a34317641e348238b0e208a8cfc78d233b0e4c39d919b919620da8ccc06f0281465e3d69184a32b123c860519380760f028bac79722e946460ce9178a31f20143e6518d8ab6166a286c71707d214328c5c0b5086946263ea80daa30f1ca4293518583ba41a6190908c8d9b028c04e80288c87149c292848f0aed01de38a814b06fa15243c581cb0af6224c44a88250fca232c19b833502f605f439d873920d201dc312868501fe025431c88b3206a03dc3f9825105521b3432188a0a30701c48c0c1db01dd45fe232829b229945f609482f4a2f70a3c05891798726455406d517784aa40c28bad159118a19a23abc6370f1215440a6871307d21cec3ab850c910b22143f151738e761fae3f588e4a2e3054438b83368fcf05f43f380daa2df0544286516d84c209a28b5c1ab037204f28b4c12905ed459e027821ca1ab43542c7508ba11605f28b2c5ed0439458e0ec9042a2c30564292515f8bee0f8a8aec14d0a7a456e389850c8eaf20cc471466d83a6063a333c66d0eae199a8acc1c922af1e5c1c951558fa620f22b4c569227d454e3cc8392a2a305cc744514f817644d28a6c79907264206840858ea29704a409f5149917e19aa8a3c4191c4545160be908f0b1d231641f88c4a287078c2cd514183c6410a89fc1d90b3544f685f8072a277163c89cc899118544de43287cca26b193481851338cae40c2898c64504e944be2f690e4a25b17ac30d4f9da2123e72895c5d7077d446606e87d50cd51f9e3e887e6a2171ee442451058e26142a879c1b90285435639d88cb1129433e1168ee0873f0e0c1cf50cb90961fb20ebc1d7211942fe025804d038542f600787eca16f0774846502988ca40a485248a3834a228a853c0db0cd21f563ea88c4a143192c226509f8ba6446284bc64b0ce5424638988c0a10f02cc06e50839daa174c772507b8c9a0a02417c82f113941a639c85cf0e7541160f79044a0bb0e8482e428383da0a0a831c389219d41260e59090a05b07b48794fe3a2123f8a0a2c1451da9407e01690a0a013173c83150078b9e41a27edc37b2105396e7ed8e5a91e3160c88548ef8b0a4412476c415217d23ae21390bc91d300bc86548e78e3641ea470c07d2059237e1c090d491b70a6484f48d986f6429a468c3a1216d233e1d090969027189c40948c18afa421a455c1ad209106563d4819491370e8c4554891806e41ba1cac37b072909ce1c08272849f07a4127425383d2094a128c1e904a10fce1d283f29113073480f458f8af6163a1e6c3a307990f4e1d183d285c30dfc170420583ce0812101c1e7040508060f38200840f079c1034275870209d21f7c3a507dd0b761bf82dc85b70dfc16d433386fa0cca13bc38104ed0aae0f582aa90830dec803439186f60e421c7c37b071d0e361bd838c876f0e841db4489806a40221d9c3a107650eee1d083ba874f0e9c24443cf87460f3a1e8c3a307a10f561d183d4890b0e9c242448d874e1232243c3a7090d14362be850c88671604219483f908220fa417c841105d2036420880c8fab21043ea41a5913606923f4c89b0fd121ae44d886a9067226c44447d391361f4a3e5c8330f951f1641987c4903720cc40d41239122048a007c891001d21e64488878917f230445f4869918221a2404c8c11011232e47088de910f2384443486391c2218a413c8e1104d228647488a08f7723a43dd488591d22212432c8e910c920964748824917722ec465488f9176223a440c8bb11012236467888c90bb233c42e4831919e20c243fc8db10fd21b646d886c8fe723643f947b191b21ec2438c8d910e11d964768764914f23c43b248a591d61d92451c8ef0ec9228647387648da3234436845a79146169a44fc8a10b4d1fce44f85a68fe3229c2d347ed914a169a0d2c7f303491f863f881a48f771fb40d241238fc2048a007c7bb001d1ed63da800e8f631ec4007433186fa0cc219ac37d06690cde1be83368a1715f428544358b0210d21f6c3a507d90fc61d283f087d70e941f5448b874e122a753c4bf1d4d440e1c29102878b0ea41e2439f83ca0e7a875c58321d543960f690e4a0170ea480550c18b0e4302877c1ef21dd43761c290dca2530c5c1cd51278bae3c32852c1cf214941fe3cc907ea173189c85c5093875a424a84dc699213542161d69084a0ab0e8482a507983b241e2832c05120c93f461d68fd0a0eb0e8c83a504d87524132823c389208d41061c2904085030e24140428787120a1a227c589089d44961d6900a8a3f161428f43c187520f021e3c3a9078d0efe1d483be88030eb420043fb875a0fea1fcc3ad07f111262c48448888f1624223444d8b121132179c38705e50bde1c382f685f30e1c17c449b875e126a1a6c38506990d1e1c28346868b0e141a2421f83da087a10dc1ed043508860f6822089470ebc251449d875e127210cc1ed04310f8e1d583e289e7161c27944f18b0e13c2277c58709dd0bc61c382f085eb0e1c17a5019817e406215cc1f1057109860f7826087cb0eac1f243e187560f821eec3ab07b90f7e1d583de87fb0eb41fe43ff875a)) (q (ReplayFast.packedGroup 6 0x181411085b30b6a0ae4010826119de348401a81e90c4a432c1dc460587420e141c38389007e006c00e804f0572330c2dd88e904c2210c69081e90c090a9e1c28387054e353c69392a3003a0ae43478d58a547349c6978d53070e0e2411085dd0432088c9428d4319de12cc01a83b9108a1edc301865f1a4941861308266854f0a9c6a74dd5810609826bbc18b04cd233e21783d0854f233c94f8387071234bc6618d351ab2354c934804f0bbe088c69282210cbe16d430188a9115a22d41538d3b19b3103483042a7874207ac66a8d210c4a1fcc1538638919f07ac94f8385070e0e246bb82230432086c6978d351ab2354c01f801b0b6616d42ee83a1005e09846908625054a34ec1fe842f11361ecc4288843113e233c153c68719b2350a152c625074207ac1c28387081a01f41db88430fe61ec415382a5170535de94f8d591a6a34bc6a98d671aee34ea6b3c02f008a10346b34d77805e177c02283a303d6335469086250f861fb433f86871a8633646b3c3b71a2721343e2c7c500c533661c383890846109c6a48cdd099a143c04284a107fe00742d982208f8700bc02287c299ab0e141c4898f8c62023c13046058bbe0e8c30242a39a3e4a8c2e385d70bb20e241c385a90436088402783850b56006c2d6801d057200fc00882a3078118163d987f31136189c312842f07fa36a2151d29f19aa1df40dd84f1044634d41518d4f0dda3562151c76f0efa1c141c28387187a263c5df8b9b09be353c1d18385071209842ef860511521ecc44d842f07fa33646bb8dd51ace0a8c31287f299b3177c30288af1176350c69d8d531a4e132c20892a51a253356956876f0efa1c1466c8cd50dda306295ec7dd02354aee31383eea57300541e352ad835a017c95652b78b660ff2951d2a310c14a962e592a4a56b03fc08c52b387a616941d352b18f722152957c7990a5a3f6a956c1bb02794aae2c080b503494aa63ed8118a54f21443da47c38f86018a951c03925454a96342928ca54706ec0d6813ca427484c6118457142d4a8615c82c6a53f0e1c1c4929d8bee016c110529b803602a294cc4370cf94a5e2ef83cca52b143c842529380a20f8a1f8c07d0c4e0fc2948c5d9077d4a3e2ec9272a51b1bb426086a4a50f1764943528b89a20efa944c68d0d894a1e268900aa50b0e141c39283821a1a6415c52818bae49ca93fc5d7201549f617f927ca227444c08c527d8232444c352527b86560aaa93cc5df008a0f4a93bc5eb07c549d63438103074d49ce01c8860a4e317641e2526f8d0a1a92936c5d7078949ae18f813ea4d30e1c1c49267809e08628e6c46b2399428623790a091430df438a88a0a4cb1e5c0e6829b22f1498e0f781ed050149863d591848d2f1e8c30986748d271a5c349473b8e2a1cea92fc2b7021e1a3416351e98052443c8f4525d812a071c0be525b8bb2413292cd031050a096410685c4a4af077c095859b0ed213c292ac1e308e24732929c1b10a4d10ce05a8432a4a304ac09e524fa18249363b487790ce90e5e0ee8396a4971e943845249816e02e401452478ace1e9489f524582aa054c921c06d00d200a28aad155072949060a5923f8e2a0cd291ec6e105f148ee23b904285c31b3c09082e0a47315240be4829903e20a28b9c55122e548560f09214a46f0c643d3908ca2e70d548b952359bc63be41198ed0a1470dac851520586aa4812919d02300520abc17a523185660d22917d02509e148b62d58614a42b0dac1cb4ff982960d5438a92149fab39544768fd5084e3fe2915c10b020e070a914c5450a8e14b455e5227891e13aa912c48f09b1488e2a285470a7e2aca1cec36b073942a618a876b21190dbe1b790a8a443055c1b1818ca43f07642b38598a43b0e140ab81c298ff31fc65c521b8cae031c2265219866e485e4138836a2a707448a95215904a0cda8b7c71722dd484e2298461141d32569098c7f98fe114c64a521388be3062853d0a7148a292422f8a26a14f429c230846518fd429e65c846318f5187e0e38789012a429a30ec61d0b52187a845c1c70fa61fa48455211812a071c23091a7241f409c06d482182421b3c0d2882105bd084e061821305091f863f080daa41b123c27751fb8cae47ea905c27f03720be2904c7ad0b35481e389873aa40b18dc8b95203825a0bc2900c13509e143563c590d4a3ff443c14251fd875e0eb429051fb818e0a128fcc157032147de0a0806f204204fa8fac1210d9e228a8f9c15d038547c602f80dca26f44dc06e51ef836640da8f6c7eb02f947ae3f4882c900f209c403517382961c548b9817ca3d3095c81851e784120a0413f877903720bda8f2c48f20a1478e12a9133818e44ca124c1f30bf609228ddc385237547860d980f4a3bf00e41e051dd8be60f8a270c833029a1c4c0d284e10a1545360e8914ca3b702dc07951d982c60d22728ce511ef5475e0f1879f208547564438894a3a70e4c8e8c17d0fd220f28e7c0b301b5429e31b90a6a39b1ea482151cb8f3a41b2851c7ab214515a63cf8568a39309348d1c14b2345471e0a981550051471609584f0a3470d548d150a983c242a23f0c7d10fc1219e4438866a3871da43b8874e9173026431d87cb117147062078f82a37f1b6c3c151bd87d210ce3228432a3771c8c1a486938d261e0a8dccfb9089d46de3178260a36b) (ReplayFast.packedGroup 6 0x426273ac1dd064a4232739c1ed0485380602d915e9be70d9486e4de98f461c32387c79d0e1d377618782f68f7b37cc1de8e75007237740808683094a004c0088df11bd221e43de848b074e141c26e83ff1bd62e1426f842f1c0137a601c8ddd02021a0c252802b119a3c746f7829f074e39cc26f85eb1bd13c762e5928c840701241014f138c32186c32587029cef17b46964e75807239d40808ddc9ceb00e46ee8df3077a16cc34184a500560a7c739c4a5007200441d384dd09be0f8c6f44df3807237ca3edc5eb07c11f263ed87c89c030f7c6f44dff8ef219ca6fec00907a50ef61de83be9bb31bb427e4d598e3a147a6a1c6a10c6e180246bc5b30439226e31883fe877b00ec01c85d9077a175c44d84ad11ad34fe1bc826c9a6b09a4136836104c1025e03c8415012d349e2b6857719bb056429348d7895639f244dc01311ae226c6ee8e031cf616ac66e8e7d1cee34d4739867f1a4e39d269ac683181e105473a83ff07fa141c2178d4310aa1ee426f8484970b01e43118b84913716ac2e380130202226c3418d351be237646ac8871118e34fa6acc48b0a0e0ffc6938dea9a6b171c69a4d438bbe01141e84d358d0634d4466928c9a6b040469a4d3f8d064a3269ac7dd203d34b6171821e9a571f7c80f4d218e3e1d2a44dce1f1e6a004c44d81010b56303c20a84211bfe38041ff83fd0cfe141c2178dfd0bbe137c69083cc9137004c44d4d27882a303a44dccdd020216ac6078f25082a3c741ff83fd0cfe141c2178f1309be011444d8d21a562121a66ec421181d2e1620a83ee91c318dc61848d78b5200ac0088e7911ae0f8c26e8f3302021a0c14f83a691af3c4426f847f1856233e09584ec9063109c1db480f8ee21da43ecc6bf0e9519fe2d585a9086e0f8400d83fc868b096c0af83448b4f04f411f813e83f70b0409f41f983ce07e40fd90bc86b346b43dd8834855707248e9420182061a1c24541fd897e0ee2089c83f11ad003e1008d2f19ba415c6ac8cef1a5a34ac69381ad036a03fc01a82c903fa059c0c8831f02261f5c3ec80f70556003c25284cd0b4e350c690868724f50aae45a88310e5a354c4078d2106560d62007c8cf1aa6174401a80ff07420a8c0f3832b0c4a19fc36285a90b5617546a785e105561a1c6a192951a76103403e90b911c22004217800f007e01241f08d3485570aac40d87f08cff00d407f867f0d1a0aac6a1881909664af20fec4bf03f92cce3c9839483fb03fc69682a3070a0e242d38d21065607f43438d431a4a09c45998a63099a05d46a441fd9a5a03fc2d38d21065600d41d082a303ce0e141c383890556206440b881b0fba1ffc69f811b2172350c0ba8d3b1a92143c2669085170a2ccc6a9862103fa17443f845a799aa347c69d8d530c4210342e885a69a7f213443d83a70916141c6a988d10832103469f8d3b212610dc26f8d349ab3080469790571a560e8466e8d270546079c819927d1a861a1c08182c119de356401a85d304c6354c6908625253e213443d87f111a20e9c2ee85e50832103426e8d351a7e34ec21b83dca4fb40cc1608cef1ab21a142e980350742337415181e704c6354c690862524fa40246a4929f109a1fc41dd85e50832103469a8d3f1a7610dc042850f07f54a7e07f829ca4fb00d4889c0ff222540ce1608cef09923562467cd211a3e20462d585bb0d89203e2e88cd51a3e34ec310840d0c7508061008d59057a40ca2d3c035070a0e0c1dd884d108e1f7c45a811b0c760d5c1aa8bac84034a7c66e92851a8634bc67782011a4233541318d3b1a5a354c803840d119a212c82a42018402354a14fc87b053b1f7c08c4201a50a350c341929f19ba34bc258820119de0e141c382b9002a03e4010801d053a1a9c01a82a3200e40246968d490576062c69580a91a4a089406582712552203c424829f0c6e415214ec4b10d060e8415181e7118e22ec81a8871074e122c26e8507053a421469d92a310250a7615181e70c4216cc2d383e30bca34d2100cd530402233c677420199de16ec9428d4309621a0c14e88cd04021a9a14ec683255908062dd8d1f1a420adc2e092851a8607c415181bb035a1cc43978d2d1a920aec0c58d2b1a4a09c414e8201006e04ea14ecd1f1a421894341807504a24ab440042018546347c6908271044a00d42588683005200fc05492ad01961fe4408820124fa0a72956c4b310f2212c24590550a0e10348428d3aa54709c4692529f9a5e17446a95117895a046286cc3730595432e00a8021015142661dd905b0c71415e17d9033837606b409f5007896a1a0c82b4d67857e099a68fc38507123752661c625200d180e86c86029753177c30148e9a0660fba3e1c68d21b50a8e68f87c30545233e07f81011a4e4a146a147fda1320ee23e1c3870712435c11d823d037606b40a142a58ffa0eda151c2a3054a353c2e68d2e854b0a8c1528d1e8ddf0a6c1498b408c0b0bf45d442a78992445a152cd2f054e4a7c3028d351aa6353c2ef868503d60e841c2838707121bbc6618045005e1f0c11182190436006c2d982611a42189415287ed1a76215c46783fc8f87177c0f583a11ace34ec66a8d210c4a1f0c3f646ef8d3a1e043b7877d24d208e433a8d251a561c1c32f86ef189d18161538d4f253e34d46938d53250a177c1d08385070e0e246a186830962))) (q (q (ReplayFast.packedGroup 6 0x2bc417f8ad6a64708c41128ec2a643015c10f531f8ab2079278dcf0d1c3a103c78d531d899a13ba78bcf171e363c342058f2ca637016c10e4ddf9bbe08a46f7530b817e4c2a983c7730ed64c1a757c48f09a53a7674e8eab1d5d4c6615f85daa61f1dac3bc870c90af11b42cf47f98ff2215c83a46638cc6198498746639e62198c7915317826e13c298ac43d00b60f82989c839103e0b82988c1df20854c3e32f8f20a61b1bc4799530b810609fa984c1b901dd4c1e2b28748a60b078484653038ed61de438253018412377278bcf171e1210447824f17881a108c78b52ff82c6149a97ec0510fb53ff60ab83489c7302ec13f4e379c72103471b4e179c2e3c1420a8e149c2f109c2068e169c77103c71d4fef834e06cc0774e679fde3ff42078e66a5f707540c652f980a20f8297bc62320b94bd607f91169a5b16b42d482e31a5a007415c52f382a6043a8f4d26323d149668669258904315fc4105179839a45e282ec5d120b935d60198d74a5e300cc4184f25881a3c9291cc1cb2471187e231861ea2f707348bd52ef897a4b9a45cc5d111714ab601992aca5971734890470f870a1c3a955c381255546f605a91bc8a1b054428651a9839a46a28bfc1cf22fd04c609892ca895f15342574ddd82523772920c355248146b60e491aca34f072c8d352ed83be4072475c3a111d5204e0f48812832b0e0c0ca48418f322102850c0bd214144a63d09128a5d7069c0d980f2a5d348d41188deea5cf174c1dc52e58a1e0ffa900c6e324014b8e2f385e90f054b8612a9056a5bf020c03f90308dd31ba439c52dd80420054075818701514b6e0ac8522a5b307642cc52d783a604f296ac7790ee61a6c87f52d380b20f7a968c1b10352063a967c5ef07c14b3602a81c2a597083c17b52c988c2119460b52c7a46a08d611782351dc13aae26184c91d554b162c480bd03854b0e0f683ab0bee3fca960c57b0afe32b295fc64f0b8948263b990369fb71e647ed44358166117431f843483cb079490452b9811a145c1ff51f383b623bc921858523e539d63d38e74a56b1aec385529f839605ea946c1cb02f946be0e491ae98b7101c2188c5aa22f1a141544d739ae636462ec92731a3135ce6798d331ae64a8c6c881011a8d36466c885cd21f135ce6998d910b9a43e407c9117020203fc6b9515f861a04fa88bc5870b0a438e34684a295672acc5574c87990e328422d8a34a13700041dc503d81fe1a1481e92a49b23426c6c2cd85097e13046c84d85895a426c252915f097e361284dd117094a16b4871909aa22f12942c3858521364ae424e509b895a351a814c18d0e9615c2805c5d92015402601b808320d537f608091169ac340c411045dd8bbe17846fe85dd037a06bc09e831b06124af48728d609bfb06f40d7813e9ba708e48724dd18f6637f2688c3af21360b2267dcd11217a33ea64dc4ab1935372e0e790289b8713348af46358c6a18021e8c43107a1369e5d882931659362e0b3872d0ae135d620783b69a3306f40d7813c99d306f40d792be99172a6c2988c4a895f160c2c285370a8631d2241c7b310e20e9c24385a507d20f321e8c0490bca0f421e5c0e908e9001e68c80071b160f2c6e58c8b1b8612bc94f8da71ba2103401a81010905322e1e58dcb1ba24a7c6d380071b1610342c38585075e426c6ba8d19006a131407f8483853a23421e5c1bd035e34642418dc3079604f2241c0071b1600d4674884d0fbe120c25285870b0a0ebc84d92b51ae90f2e1e58c8a99d3120c2528dd1000e362c2e8929f1b4e22e620683b28907374494f8da7000e362c2068c8b0eea1db42c185850ada15bc0b388b919d2062c68c874b006a4a348af88d118c6370c42684830fbe045245cc5850b0615bc2b68dd1000e362c2e8929f1b4e188c03c80331171366e3ba876d0b0616142b6856f03161d2a003c0072582370a1e5c4df257a366a003cdd12586374c2e783a9253e369c31183a5191606f42c381af0b0a426c6ba8d1903d61a1407f92c5094a132c6e5813d0822402495e88c7119a366c42787f30fba0f2c0038118a58b16142c3849d21c616b495c52c3a582370c267915ea583322c0de81af09be366c95fc13d257b161c2c490b8a55b103c1dd529fa53e370c954c5870b0a16241fd83f9004232362dd84a2853b0a7442648b98e5a37440b38c8d11714a7e64584df253e366a646c5830b0a15b42b78dd10eea1db46468d8b2552369c20a8ce903164a1c3a552a98b0a16241fd83f9002616ac1e34c8d991a10346d35139853644e2951c5870b0a42f294fc5870b0a16241ee83df0b66006c200527d8e9e0b043a4527b85ea0bdc15882110b8946768ce927b24f9474e27f884590fe2112645cc8b1b6f1dfc3b68674991b16142c4909319d2109c6e84c8b991a160c2c3858923a6322c63684551b6d474e64685870b12474c2c185891b6d4a3626484b31ba6457c6e14c8d8b06161c2c48cab191a31bc2298db788e636da93ec587187544e63cb863f039a11748a48394a14b1e5423290a5227219aa93dc5870b12474e22c8c1ea33b160c2c38c38a293452441d5191802216a4430515f8d1a438a85ec3af213542e602883dea13315442318095038e1e241ab829b2322474a559cab30a5e2ab282bc72902c60d2a819c5a10771407e3c6871323393c963118f1d8ba2) (ReplayFast.packedGroup 6 0x5fc88f4905a7964f7c4a681df11ee242c3b59185120925369ef93cb270e00947394905920a25324a0c55d22c124164828941051e259a601c0b301622daa5c6cb8d051e2caa522cc0314894e7601b80a896e714945b953758f021dfc9ce9354a60f1594983937521fd4e1e94d9387015123de9ef93cb0ed6461447b890b16e2077c739538780de4e7a739c77906364eb47399397006e04a49ce92328ddf1bbc5fb828f16dd4c562a88a2297bf280451a829113b90d2e1b0834a92171dac8c293f912164f2c98a864b0b164efc9c34b5f88c2116c5af828f17bd447e187864b0c921e043bf911f048a01ac09b935494d315145345315a7be4fe448593cb0b1613e432586490ef24f6450993d5262a47129fcc76b230a4f2c80653978496090c0279396a6bb232c39b4fad9f5a00a2485d3cb27be162c3b591851792242c4a6c77906364eb41218e7300d64e5c9ae93f89217253448553f98c9643fc9dfc47527a9447e3c0877f277e447c11053f78a4e15ba9fac46108b63172813ca89051e29ba605d0270b1d2dfe5bf828f18154fce3b993b5207e43fa9f8d02102854fbe08684a0a7db156c3a453eba73213ca9f4d21314194f7e3b5918527bd4f8e09493bea7bb4f7413353dfa7c619bc3b5931127bd4f8e18d877927c637749f3c23d02814f8e18d93b90bce18549e590d90b5a4a6c8658221048200dc054808304ce4a861b092a0a7c32a1c1498a64a7270ab49c98348a66b30241498b4aa07f0dd43ec497580924cd24a6c975051e25325a1d29b07c1280e3c087730efe1dac3bc837504ce1d2c0f786b1257e18ac81f49df9686280c4ef4b7196e24f8a5a1cb4305260a3c5ff4b71a7c20a6c9f34b4396860a6c5b853e3a7c6290a501ca03052228f29efd3cb201a183c86393d9270e2f5c1478b56a70f13ec9ef828f274a4e1c5e853df89f64e9c9c38b50a7b3285c27c84fb14264e1c5084c0396ee0a3c601500da01a4f7c9ec53e198020a3c5ba500d943227f414889d897934f845e48c07051e2dea5e4d00d17914f869f08a48a7cf0a4c5a253e583a24d4a9f1c9e1052228129f0d00d14114f7e14d829316794f7604180a88047005c01180a8a7b72d5c1478a16a537004494d53d996b20a3c5ec53758ee61dac9ba53d7948a29342a489be8fd71dcc3bc87eaa3db0d5c8f653d58c1e19da9e9c37504d93eb63c0877f020a3eb29e8c37304d94f3e0f180bd08da03ca7fccff910694f3604593bca79701c49bc53c98b7216fc32c53c78f260e427e4c3ab278d1d36360874c94f70d4c53d4fc79f92197c7e34e9f881e3a7a86ac63721a94f1e1d685b7017a11229e2c7910f2630029e1c0b900b94f063b9826306924ef29dfc057272d48c63b9826724624ef2919c13124654ef63158260a77714c42a18c2ca77317549b441d583aa02940775143a28611ca9dbc5ef07b94c260d49308a76b0dd435890f4a45f4d8c917537d83524df29c7c68f271d4ece0f78268a763151c5e653a1a7422f5a9d7c993131213e44c153ad8636092a9d0d3a118914eae3c98797189d4ea65e98bdb09ee2f429d3c4f916a54e9627c8bd28b7b154429e8c748b6f16dc2de539f8f021dcc3bf876b273d4e5e3c087730efe1dac9cb53a38c520ff29d0c29116ad4e7e1258245061e4e5a9cec7810efe4e6e040807f03854e6602a83e0a62f4be498b5397a1c20882874c6c926d905560e9831b21d20644037806b02a6055401481f105854e5688d81b920e547860d391e0a72706c417a53918c523f429c7d36109b14d365eb934d17994e360d9834ca6f706a49bd501ba0361cea403c1f3054209dc40383309ffb0d8c15a8ffca41707bc0f681f124154e2e18c839ea713179c30c53878c92192c3bc849102564d8c27890ff270b007c1f0538380e204a41879072a7030c5c1cf537f86124d729b5c5810a1a1c5c9b551d9856a47629bec1b901e94dee0dc80f282f7153c0bd5379863605029bbc6b70e1116f62de8658a6eb1abc3a453738ab2166a9b8c2ad06914dbe0f681f105e54db6450871506aa237439c536b910e22929b4c5e70c294afe32992bea6cf1a3c3844fc5856a0d227e1d3630b8938ee7e28e3b1f853aa675484a91d3d4bb68e292f925d94d960ab8df2826713bc275813307c14d8e1d783ab09d54d860f883af0d3217121cdc31507354d7e184917c85630ac417a535d856245f2974c1ef03da38e2248c491218108be974822f24694d6e1938de8a6b305640c753578d3e1ce29aac0c903854d4e0e589b4a6a3313460d845318514d3e286886790ce46f23f5c527036213ca0bdc7390fd605ea9a6c453179d4c5698a92f904894d2e79082291d7d3b0e11982271d854c1e35e9306a693158c8b05347a68e2d8c22b8b6aa68f116c2308b5ea68b11d433b5343803a03229a0c2ad20b142de18b90b68ff31fe4101533f855a0b2299ec1a70a451f0618382428f6b1f043da533b8a4a147c0ae90daa1031e648408840a67311b48a053378d86176a7d6c109038538c67d68e351c5e103471853358bca0f52999c40d11a14cc609a82f6a65f1afc2ed5027a04e035a101c5e504053fee7fd8e65081e3faa996c1c906ae2362995c887106d47b60a691ed240d444622890428fb31dcc3b587d8a12b444484a827ea6530f84061827ea64f4c6c02d8657259d4c9600083b695af)) (q (ReplayFast.packedGroup 6 0x2dfe2e98f3296fb3a3c74a84b11d212d7e0ed813c9517040425990f894db0b2c17182c8900f4ba44034a478ba217347984a038be208724fbcf23081a3c524f3c9e7099212cc7df49e79f6e12d47d8491f801243e248acf8509823a02353cde1219e3ac22dbc6830d4d08b66f28eff045a3ada1b7c9f306de16dc415c5e70ee60dd481f90f510131adc30d45b786de179c4f9903f0c310dbe4f987730ed616dc323864d0cee11c41b78375014a43d43a786c10ade29b4133822f1baa0af40b18df286df16dc33b847108a20dbc3b9876b06ea43d43a78a8b0d821adc5be45b7901240fc1b789f30ee61dac1ba874b0d6216dc328865525d2291c2e2891f052e258a2dbc82b01d627cc1b78809207e24542db896f8ca6280a404c82b0ee61dac1ba80a50e961d3c360880908e615bc32b864f0872099c0f78dd513ee2792404c7730ed60dd43a586b70d621d3c04e903f105627cc236855b274625bc9748809148e26144bd8979123e264c1f485ff1f2525be41580eb08da16da49ac93117ad20ae8f08947013a02949d1893525d23f744154935926a251c9e48fc9013a40fc1ba937d23c21e043b9877f0ed6280c91890e127861b324a3c6570ca63f244f349358f0217bc0ed8b5e92634e945ed491b95ae262c14b895e922b245448d896f051a24d248dc2970512251a48ac931122a0a4448d4b7d8ef2471429493a902820bec7ed8c2f18962dce27b8c3896d704341644b5fa6fa478407a92c527312b5e5618ae905222c0a2dbc09d014616dc9e4902102792a2e32583ab259e007c3ec4a8386062f32536c91d123e1f663b9876b0e961f6435890fe93670d444d9497392e63052534cad7164529365828b0109f22bf2523c98b131a4332229c4531849291627d897c945f2c1457d84fb160128b60f88fac945700d4264909e93f71a649f749f98ba242724f9c7730ed627cc323864b0c9a49541ba93d3013a0294133874b0e9e3f440f782610d824fcc2b789f7875e4bfa4f9c31b00e21dac3bc9377275a40fc9b449ed880e10647bc49e58ee61dac3a587d913c927a63b9876b24f9279e81f8a0293cb1ac495f49c18f2e45248ac49bf8a62318a4dccc4f05fe2e624d9c14b055525ce8088c4892e31e5c1ca494588b230324a1c7970cd1242e3b587790d6e1c1a450c8c522ad2266183936f24f521ae12b809d04d1210612a836904cd20be12a836104cd20ae1ba87730ed61d2c3a788090d820ebc9fb480986ea201e3b9876b0e9640fc35890cc8dd7469c41791a28dd348342b946d1a5420b2a340c06f0495178e228867689c70de484442d989223f0a102c5450b1d066e0cd83348263157c3a4404782621e043bf876b063609b413483610c5609849e68021010e011c0ef81c302524e5c821866f27724da416385ad0571011e098826904da0d849e6898f049a0d3c9e9831b27a21dac8c293cb0c7a1de4023820505b2138c32d864b0bc61e1c340837d0e2a1b445428c03168a2fbc8d185811056209c40488a504ee1b2c0f98ddd17191b463c3864b0ed646143b9857b0da2224c37485290a9214bc2928a828dd3073c5af858e8da31c543c3863d0ef2209445091a306661b2c150917d14e51a063b591851759138e5b893e10a92369c8d1814b105a22643f491a701a64a3216cc76b230a4f2c3b9863d06f60a3c0e6829b0f1a138c32585e305b229ac59a8b6b23461c542c08825104e20d446e88a5278e1bac39c85290a7a2dca16cc64b0c7a2cbc0e6934705b2152453442d98e2a15ec3c682d88bc72914485902689c70a6c1478b71128a250c5368b3700ee468c0a58549234e10ce41680d30fd24a32102c76b230a4f2c4b989710f2210cc99a8a8b176a192c0a5820502462faa219c791051e0a6c5be8a711676192c0a5820516d2048e0e78a4c808f04c4134824d04da0d841a793d306364f443b59185279618f49fc864b100e011c4da8a0513ae28244f791a30a9215ec3c583810e2a209441388dd0dd22292023c13127a20c6c9e9826d069e0d84134824d27f2192c403876b230a4f2c31e80470c961dac8c2863d27d2048c21984e3262a26f2271c5490a8a26e2219c78d09c626f44f08a2b234620b441287e910d623748d784330e76105451144e38e2a1e342bd93e505b3163c4498895113a2284465883f0e721bac42041238c7a1de44d989f713e627548d380b511262274402883f04ee21040f982ff1bba27a2023c78d06f629144df8a2d13ca4f5c4fc857b27ca468c0a580b50e2a20b44158825104e1fa4955880911ba229494f80fb04ee1ce42f182d909c6011c34081230da1201e3b59185279618f43bc89c112e6291c50589e7145e27ec0e5814b0af60dec05a8b7f106a210417f89ed1bba201c8be4b7f8c7a1de440288250f7609dc19881f305aa37744f648ed9caa3f544768429084a3f5a5b6c55d227d293604a8547228928b65168b6d051e2fc24b9cb7f14990816230845b18bd0126024820492e330141478b7892cf263c134490b92164fd48d3490b92160a3c4a5894900ee2ce2485c97112e601dc5d94905904a472247bd01b234504c69e5877f0ef223dc323864b120a027c0e9890b061e04a409880c926ea48740bf894d9baa099a485c90511ee4f7c9e5894d12164e5a4a6c8f727be241404f93cb03a64e5c133911f02ae4ef2485c1d3013e) (ReplayFast.packedGroup 6 0x4f862e593e0800716042be8002a57712e46c3486f898234522e3c41f19d50fce2c0857d00fa189c1f944678b0215ec20383eb08ce21b442d45038f4a4aea234cd5b0b56171c9fa93f71aaa175c22886770cba00ec2c0857b0dda140c2338469083a101c0658d4b1a7a02148429295015215846a2855d09563282281c57f0af621bc44085029bb315fc2bd8dd8a7ef175c2288d5519be1974210927d8b0215ec93e53f58b8e175c6a853ef8aba4b629f4c661182d171e2e38d30a7c310649f053e5882e37321f6c5810af6106432e84668007214c3d9885d10860fb400183b6a7c315fc2bd84bd0dda0ecc42284fca78b16042be93c48b8f356c6aa84190b8e12f41d98849110215fc2bd84fe8aa715f42bd8552a217442c1dc53df8afa15fc3418484a7b3021401448d1810600a2258c57d0afe12c434193d911a1154e3978552a7b3442c24253d78afe15ec25693cd89fe4ef4438887ca797220442a43eb8b0215f431183eaa52f16042bf9296a793220427f53c580f20fb29e1c4a507814efe0b98554a77b15f42bf8101090d222e1f6884f11154ed636b90c0a4fb305c606927d1829053e02283ce80f740d403d8253029e1ec2154c6870551127628984a1093a1b6c8e2507380d241ca9d4c7a521d54e7e3ca858ea10307448405213a7d2484c60a845b18194e661c386d90f05226e047889aa72f04ac8f9911aa70f11bc05d904726eb016c9ba538583be16629bfc60d0c0e17122cec7a90c9616740d5844ca01f403c11053758bee0f829b7c6df09e149762d985ab0c35230638983e9029a2304442925ca3d7052c8d191eb24b93e467cf8f91082a38a29b4c6950d221e0a9a4c6db0f061a5427953478fb617ac9cc805b208d4cd62f6821ea6631a2c3448782a26308ec8804bcb995e0d4c5e540b5816a44c2993c7a908e241b298dc1df0f3e4164828859b0ab627ea18cc6d50da617120ebc7a70632075a98ac63f08ba19a2950c1cd25414bfe09481df062604fa97dc31f06361872978c31322d14bbe2b28596a5771b5c38247c7812e1f1c5c252a1a2aa037294fc327048525c614d8970a51b11ac93ec64b0f5219ea93dc7a726092f7e1fb844e95e3139c565c05907c5019e36b84f080cb019c000806485270a4c56589cf051e2bc2377c6ef17bd2b067688ee104563ac24e2c5f30f05270e8b0861c85270a4c14d829113850a4e560829313892c8e70082850cae4eda579d2630052443c027828493a32bcc4e8829b164549960f68286a4bf005c00f8072a1c7136c87184d4a46307341c9521d86e6064a8ecd15501b54726094813aa31717042e1925f005144268848446a30b1a3424d5161848217b430a51518b6a18528a4c5b9270945162da93988987130c7bf8fa109923a1a89dc07300960144226511f88ba4992884c3e300aa40da867c05100e542260d99045814a4bea81fc62d07f1066e41c8835103e20940cd82dea04f15ac3a8501b8ee61d9c33a501186ea1d42803c7730ece19e27fec60d0c0e3fca7e4c6090c1e3fca6b9cd73000d29460ef811d8f4a410a08bc11d000a045a4f9c35314a125be8a88e2a9217294c57a835515b5201e6268bd706ae2a5a1b7d3d30ed61dcc1ba874b0d821d3c4f9880906de01b481f878101c227a4052809d01d245042b788071f9225bc9e4882ba04247ca403c9f310560dd4404890b0ed60dbc0748ffd22821de48e293af100d3ff64f9837510120dbc4f4903f075639cc403896e9fc71b0416541fd805a07f26bac5cd1ae93f762e892f09faf173c803461f8526187a6eec25b1bb93f563c793c48e331c649da439b8f420e6a158c6dd05613f0e39491d891e3077c4784fbf8c8a462a7ddc02f25dd366e9438d9a9f6b1b749bf4fad8e463ff2789c71d2691124636d84909caf1b8c9984c3d8bee4c6a5d1c1ad208913862be84e09713162478948098ee61dac2f388090e952dce7d68b73189613d461e4ad395a62e8c5c48be897470bf41818ba297130c045c448098d7e2022602cc051cae0c041818b869f5f17c49934e5797360bf45ed4e41887a4b3a71fc29705222b12719ce411cae106421084071c7d38be7da8e33083210847174e339c66109c7d74fb59f763ed420d8e34928f1bc43798fa290570dbc4f9894706ea20ac794867693d303a433b494786de1dcc3b589e906ea1d2c79486c10d6e04dc4a3876b1e5245043bc8e73238a1e04133826d03de0384052856f275e47ca5b9cfad09f62dca7dbc5e70bae18627d6cc2f186613e46154f858a26059248ac915097a12fc7464f2981d209b272bce570812106c7eb4e579c92100c72b4f1596062c0422f8af69d874d2c76d4e9582120592739c051259d395609b81c295af2b5c72a8b5905122f6272ac28d052e2cf25b2c28916c9377e0278a02911b06c42914847911a211a64fc53b0a8e327a6eec15f0695130e6ee8e8d09863a026eec4c7098a3e125b7c289052e2dba1b7c36f27a5369e1ba90f495ab0bfc56a4c93817603ba403c375100d317e2f8821a97671e5489d86688d4f2ecc3534c0595d22c1417f8ad0961f2ba47ed8b0095a72c3c57582ff15a5300e5758fdb1615115622a8c9297e34c248394bef83b62516984813c918b23148ab4943928a305a462c8c512852ed603e92ba97673b0c6ef4ac7958e2bbc1488b16971b3f8c88484a91e51)))) (q (q (q (ReplayFast.packedGroup 6 0x11444cd8c6125c617cc339844d195602f42318a3a8b8f15f42bd857f194a1c743a745218afa15ec2bf8ca50e3a078c22887470a4231b447085d9224a339c2e38dcc8a434cec3468520997f058c3948348963b0c941cc41d7937615fc1f6857b03ae2adc96081e30d6e0c7c657854f163a32fc1ab839917f932fe1f689bb258215ec2bf81d7156e078c35b8caf0a9e2c7425285771af52c762bf857b03c61adc657869d0ebe067c0cc8759069e0afc39c910d11c623945d587e9107e05f458e836b17f92c7604981990eb215fc2bd91ad0722034c17e8a3b163a02f48c141d7937615ec1f6857f258226ac4d681e30d6e1ae435681d7257e2ff465f837303a615f42bd857f194a05640c8818d1a024a1c25f8d789b1337142598d8c99d71ce42a58c6c997f15fc2bd89ab135a15f4652834f1796415c12e831920ed11162f5929287db11142be857b07da310264dc5d50ce50fb61f681ab222111161f681ab08a2410c22247eb883633aa222c3ed037e15e40f18445266215ec2288c9b196a111c1d689870fd65052089c1130de932ee60a8a1708c6312265ac77109ca504264dc1bf037215e4228878319360eac1eb84430af6261c3908cb18896305264dc4f30a32111a222c3ed03721de422284f0983b16c42e186c491c3238460e4c618af223844cd87830a2a30766c384191b99266e65d8419197d238620b841d1b1921b62bc87830a2a352a24bc5d50d890fb61f6857d08a250148a0904b28110fb6252845107da40dc3f583bf092e119a42dd3310d1a238224bc3ed08a240dc3f584970832216a24bc451089a0f5c81b83f5075a078c2bc857b10da25dc2e2849711c31a240dd84ee9193077c8e6486d875a1a3428785c50b2e266a42dc4a5077e34c23f5c1e30af611442ec85d50ce6119c3f58d890cba4c4462447eb83c6176423385d50af6114420c927d182a19742cb850f09523702233cd8d095212dc6e2850f1b990fb60f1857b08a2192c3f584670bb217541f6850f0b2e312460a86db27ca363236dc4190cba3622233c1e308a21fac346877926c6193c32986db0b890fb60f185d90baa112c6aa83ed1afa362432e846687db0fb41f58d3c87db216c43683ed1aa1112e0f185d9089636ac2018d8c8fd71de4a0784ef0882482236dc779094a114400b8977078e1b6c8a091632086008c0d484f1088238ca36dc57b130d125e3908783206e1b6c1fa85c483c7125c22881e32621112e20384191af9078e22893f7092e078c3b4846908961e7c3d28d5b0b021fac60e44698ab248340d485988897078c24b93f708d2112c1df8559091e135a225c1e3092e4fdc22585591d5d112e228846927ee078c3b493630d4a125c3d487a50c2a112a352c5b50b720f5ca0a444b88d2125c3d493f70f3e11446ad86a503c61dac3d2844b1b9e21be61a88e1181d112e252886f088e0f5c1df861523dd078e24b93f71ab616042bf8451119231843b587a50f521e7c6478cb5196231c42318637147e078c22585990a1e156464d8dc498c3125c4ddc4512621232624b93f71ab616042bf845118c226ec34f88c90b2e410c2ad81ab192221bc81b48c99ab626ec34f8c61092e4fdc2c0857f0f521e7c6488c73119221bc22549bb892e4fdc2bf845119321564977859725b216643d481e3182215fc4dd8463187526ee2bf8a41147a26ec31b85511b9932662bf8c2a98c31b9c24b93f71ab615fc228876b0b2e45042ad855918c24ffc3258c9911931b9c34f93f908c632ca437c4b910de143c464541782ba00a2929c31f0281125e2c0857b24a6308a099c4970db604ca929d3f708d2356c2bc857b08a2494c1d793fb091e125c4c38c2f257e505427283d70e4217141fa9037037e02f43c18a17282e31242318c14a82f15e42bd88e70f46313434f8c4aa82b4afc223844d07ea06e49b785c4a8271e8c309878324be1c82929c57f0af6494c61c5209836206e49048526a4a74fdc228940f28261de43b9844124a613baa09c12b08a2503c1eb83ab27ee11a42bd84ef0ee21b6ca08903707ea261c2e254118366110c293540f89da13ac0dc8779089950362be857b0afe32943bc90c0a81715f42bf8c36a80f1e7c98852ef8f3e4bba9fbd405280e1a9423485810afa15fc22893f70ed61e943d4879f186e30846218c471826113431b83d70c2a373a9fbd3f7280a501c228859f0afa165c8a0916325de14a4a0485810afa067c3ac8c2117aa311c6098a95142a192c1ab8095206e0aac44d828f22662d529fbc57d08a2356ca0293f726215026621940918254fde3d2879f27ed501e22881ab20861ea42c0857d280e308460980bd2813118c50a54078afa310aa02c57d0af631028f7c4bd1b11148628f85210ee647ba8c3c163230d4ffe2c0857f27fd32665188463193131866388c730d3e31823f5cc270d3e30a2392c7eb088d1c8639087250b89500e31b8dcca80302f422653ff9906323c34f8c90a7fb4ac41e753fb8afe15ec61c53f994821a7c51f53f7985a311c34f8c44a7c317a436d85c499cf107421083c70076339a352d3e10d494fd601d808501511a966ad86a5119313042558d0e8d4b356c3768d550cba172c6ec888110fe22bc46486010b4a1a929f0cd550cba4f842fd845124f94f866aa8d5b27c234c46aa8421083a11a49fa8ce709960efa9fac4692099) (ReplayFast.packedGroup 6 0x44323f9c321072d1f8e2a8817d0fc62414133417d82960d540be450b839614c49cf91d50a1507fe009803722d9079e0f389d305362bd20f3c2970532282a07bc0f703ce1a1407f87f30f6207fc88b4c838b0e46fa630c5b50b5a186a5ffc46f0cf910ce2a491a7029610cc9204bfd8d260ae25f6c29b08ba23125f1c09304d9065e0a5833081bf136c97284d881b303640cb80de979712ec25c8e8c869306c41a442ab8f1a053429e82aa975702cc88f4435839a0a6c059913708692e9e1a891590296486258ec75b06691d863d38b1c85b71c8c7e2412388c2048a0f0c1e1246d09de3d59304834307d416d82dd03421d8413b4b7f8d6e1c2a5bec6d90e19279e4f38b7c883f107c20e8e488553040c1544b658ef2377c17b472585121c92565c60b0c22171255cc77106912aae5558aeb167e0a345f34aab9c7e2d9458644178832105a520c5cd16fd28f620d84271e45185e2dc85b10c2d28c62d483e293cb16cc91649df83de49924ddd201187a395a4d6c3890f5219343c1499b855e0bc2472c5d7225923868e3818c90b743fc33a47eb886e4bf204cc03102e2026220bc3b11cb6106c20b8e628fc33aa425f84ad1fc11f2618491688e4b0bf40fa8f368db72a7c634854918c91a963e481188b8f10c426f8c1e8797160c2c483ca8b3f117c9cf44b5820212d4245c6830915165e01d80a882bb057408745958f5619d2291cc3d018e4dd2234c15903b215740c8446781621f82225c6d709d511061c486550f05078e18a90ac83af0afc82c419f88d217642cc8597034e1e94233868d099e1b12099c13303c6067c0bdc4d1252104ce0bd85810afa04cc610419f88a24e140eb4133826605ec2c08c0d0b5605ec2258fd1033d04ce22881d703c604cc2da8440826711440eb93ef08d2167c0bd81e30ebe16040cc87590afe148c345868d02662fb455585c70ab216522e3cc9119061a742a7835714a2323c7da857905fe2e9a099c17b0265148e22881d70882078a234c79f0ab6165a220c1df0881119e29187670b2d11068218599023a1d0c2ac86c4833f067c3f58d8c82c30584a0b43ed806e4f620ebc57b0b0205ec611419f88421064670417b83c611440cf85d50cee067c0f185d50bb205ec392857b1892075c60a86db08ce266a0ebc19f02f615ec658419f83ae1da40cf936308a205ec39284410ed615ec35283ed130e17141fa9037017a32ea1f6c1d70ed2067c392844103c646543d1879d0d89067e9fd817b8afe11a4608872503ae1d9c0f1845102f615642cc81a70a46133c470417b88d21c940eb87ad0f3e1ea43d2844103c615fc36285d90baa112c470855d02f632741f68cb282f7078c470850f0d3a1d7c0cf81990eb215fc64c84670c6e106455c8bff1b060d5c256817a88d31c940eb879f0f521e94220876903c6114423486c52522216c6198c4f1832171c629485b90b6078c22081d70f3e1e9422887250ed211a436287ad0d3a1d7c0cc8759270a4304294855d0a1e112c5468bcd18360d5c2bc485b85f61482392c57d0af631040eb87a90afa310c0eb879f0afa311c60986371aa9148609590f088831484220940a8af31ce48cd93c68a43078c34681d70ece1da42bf857b0a42148c96d81b10af21c9442d84ef192e2adc2a68dbf095a345242dc72503ae1d9c0f1868d0a42148c0d887690afe15ec2778c6c8e4b075c228876703c61a3429085958a46069c2cc45798d66078a290c1e30d66075c0f187430ebe06643ac857f0af611042bc85770a4232bc64b869d0f461eac6568bfd1f5a2f2c67588e5107e4f1c17f8fb5175514862bf857b195632bc64b868d18da18dc29045798882075c0f187430a521a343b5819f0eb215fc22887a90f5a15742bc921b089a02f44ef85950e4a2ffc6378ab9147a0d5c04a82aa8e4b078c34e875f03321d642bf872515422f8c1ab83932336430a392c57f08c618dc2908a308b2b2904659846318e515e60eb81e30b2a110434685b50ede1dac3b3857908a2504481b85171596070a290cdc5095a346a220c1d703c61a343b490c083af078c22889bb0a42075c346868908821c9490484ee8e4b078c3468579281a216a220c1e303ae1a34290857908a2216c220940e83af078c39289bb03ae15ec4cdc6c3185d1c96228852113361c944dd85790af6261c4d64725875e0eb41d58724935b4afc35294150e4217141fa9037037e32d43c1499b93765012436c7210b8a0fd4292452193764fea1f6c6db08cd075e228931103ae1b9c1f684a503c615f42bf857b08a23294290886d13362adc4d586c50bb2238463649ab8d161a3496d499b8afe15ec65784a50af2153c65e899b0c964cc464d86c4933715fc2bd8caf1956500c636486d87da15fc2bd8521195e15f465281e308a221b42ec85d5212e32ac63685c78b8e112a436c3ed0afe15ec63681e3094a14840eb86e70d8a14a42bb83bf0afa15ec2bf83ed194a078c346868b19ba1a242908caf133621b43258cab0b8f18dc23345218afa15ec2bf83ed194a12940f1857908a21c7429085c70ac631b4630844b135640dc22381bf017a504499890db002a432c1e38e32935715fc2bd84a50a4226ac4d689e498c3078c63085d90baa4cba630c57d0af615fc1f68ca507ea078c252852118da1c744d589ad0d6227942e292910afa15ec2bf8ca50af2)) (q (ReplayFast.packedGroup 6 0x45f403980370072034e12c82b1263209b205fc1e101a64af402883c921720f849ba92cf0be6274414081b3035602fc05d8b41071244f401c8037002a017c12a8b3f0b6604ac2778435241a100422093d32161100620093d30f5e09b40fd84db0b222e2221ac5b5094223dc9e987af174611445818ae9138e10d457c4ba3a70a143c5c4ce33144923de2da84a10712110447b851111da289259fc12b24d52c3600a801303060592512cc011619236e09a88db20a127468fd92cf050923de3c185191e891ba6374857687df0d5447b40d381a6380472e813510ca07849ba91331f5e148c95e83ab09de236c1f781dd22bd236e1c481db00da070c915808b15e50fbe1f788db01a6380472e813510ca13bc0f09375226617dc0f6805100e628d400980370072096490682d90bb613341ff88ed144a2f9a1f7c8db01a6380472e813510ca13bc0f09375226617dc1f781df03b604e48be825926c2263c4e88aeb89f631224c7c6b90e15236e14c829711b6076c4fe450b8296142a46dc0d31c02397409a83ef861204fa069c1e107124af402891fb259e0a140d981ab017644f401b80391c7e3aa423b80d283ff3bfc1148eb683c3078457581ff168237fa0ffc8db03fe39cc2ca41ff987a07840288073006e2bac46d80391d522cfc32d836103fd034e0698ec283ff00e475480371c7e221c35a826903fe109c4c786210b663a3431c92f900f20fbc459428b85160a5459e4b3f9c7e0994069934b25323a342078e49167e0a2c4ff40d381a6106c50648db80a20784039803711b649747e348db83c2236c5c485eb252604ac739805100e600dc00a92bd07563b1430693b50f46504c9b484a1027e2e8c1344b8983c2236c02880730bd64bf401b801304da09a419f8b890b563f2a46dcaeb00a207840398039006e00ac1c18d2f11b633bc25f82691aa633547928d3a95d701440f08073006e004c95e8aeb1d8a39d414987a31ce609b4134833f0f0606b40dd926a9f8b1eac85b4f45a6d21282575c05103c201cc01b8fc515d52b0e574828f15852bae5a081e100a201cc01c80371e8a09a44c788ed15d627227a2c1e1168201440398f45215a0a4c73981ff222216cc3b4879d252615cc8ca8576a22307fc92e86749e8b2d040f0829324be0eac0ef87a91e8a16a42da85eb10b542b60f0805100e600dc9e84fbf8f5244fa7a2d1cd25f121962f986e3252511c60fa8f4483c32d0456b81e100a20eac888846f20ca45241f084710b6a1eac42d447180a2444423783e10b6a42e48a4906508e2039422890ad00da076c0f083c907562f5c5e78b3d1f7e2194449885b0ede1e744118bdd238e469c53e511183c219da856d111215a447a39dc3530e75447e73981e10ce944461c58ad6a15b0e2c8568ad6955b14b42a3853f1559430e05e846f01e542b60f089e90ede01b40ed80510cee039423790b907c2208c8388268905701b441541e183c20eac30e85eb25fa497473992930c3602f465e846f0b6219e43b790ad272e4212856c0bd207f076c0794fcb86c207fa6d4c00f1a5e109c2078da883c3078473a8ad69d8b17cc36b9292867f18bc19f82609a874c8c6a143ef909e10bc1f74e3f9c7e38320f0c05103c211bc97e8ec5063e37a20f0cfcb03c22b5a7e5c7a30cf239ce3258e729f8f07fc7e2c36104d92bae575828f158930269cd93549803196c5f3829b1391292e52582951811280614b8a009487290c14a8c00944328845134fad8f361c3279bc78b0a9223da603d1fb2746301a791c297144b0a545124be793fe2f9c5754c078cfa0a025fbc7a522c504be0978cba948f1a3425046b5948e3c342e48f0a8d571aac35a85c494930dac1364a098ed213ba4e8c9d114920a6414b8a089493292414a8c06962f06ac09f4a35946a2c5c14a8bf69d430a6414d8aee9a433f2c7e347a18f42348225ccea109723a6a762c5f30dae0f92468c1ef00a20eac01b88d0910f3cc41148ec4903b221c40e4dcf8db20be25b7c50f0ae52d0618b8dce851b2dbc5a0828d17ed27764ee828b051228024eecb41052a277275ec5770ae63abe28784d89d533ae41148f0a9d1b3c641148ebc854f174c1534cad8b7632b271fc2291c3537fe46d8e3f1bfd398e4b5829911f92f9e14c8be69c930a5414489da9c7f0a2c1448a069bff278c14a8b469b9f0dac1cb4dc5855e41626bdc36d21a1288651184fb14410ac61d581ed0bee0ac472e4d439d6a08a477c4d019df21bb477e4ceb8c9a011a673c26d0106099a670c7691bfd0ac615885c499bb02ec14243bd877a0f0265ec0bd0c9611bc81b4cbb8dae13ba65ac1cb0a62163a285c7170a1532ce3ce911c8ccb1cdc45e8664996304a499048d591aa045a656c25920c5325e2668c9691af070c09c82f4913f0ffc44f88d68a2b18b428a83fe993b10dc9ba48a98c1a0c6244fc89b22660fea3dbd3c910a90226044843b07f51a8633e82688c6b16d42d686148957145481f43d38c6209a2006c4df0bbe0e8c37684ab0d061edc006800907a621543d98851117622a444f86350d4119fe33f843710c2004400992b707c11ede34185df0b9e137c37683a710e621c43db88c71a85326e2ec8860993310dc1f0448b808a137c64c429f853e122a64cd3fd090d325e3468c918a1e1282647c2090509282e36c92f093a7150c7ed4905855a) (ReplayFast.packedGroup 6 0x64078911b01721b3258fc799052a4a8251ecc7b18ba116463f4a358bda08f48724315862a35ea2decc4d0b7a2a5a432ce0110ca45a2259c4c509663ef2512c64d16c928162e68ee0940300d485949b597963a1a4d4c923125a18dc49949958daa17e24c9c03900e52636054803724a1262600c87230e4e4dfa4c2c5370a9e150c65b498388d629424bfc1cb0392071c502497b83e207bc394834c92f3072c2a38461012a302a149cdff0525258e7128f79084e3e524aaca351d4228044e5492b97ce3c8c51249118f460c94982453f8a7e3f6a42bc64110ad23c6444918f11bd236e14780b490af07cc13a435986f605341ac47b58e3e0da487a436f86de19e23d3ce671cb23f6420a8e4a86fb0df43c787a680c71ed403147c186ea0b2a3d3c63f26d517061b786748b5f192c33a45658f3e23c2283cceb0ce9129e1b082ad05850ebe10487c087570c6c86c436386c647e21d4d35d1129006649583a900320eac9d489888757260c48880190f4d0ea64c1801907520ebc27a84f9075613544d443ab8756260a240cea71d3612b47ef43ad8c7e2fb2012c4a71d3100664958019275e260c01283ab89ea2e244bf4025931200661d5848124aa28f44958983004a0064054816711b626144bc8bb1075a25ea240c9791256260c24089110aca129401283ab003216bc0548955012614a44c68995176218dc5d1850707d2258c42b897a8b5f12042e085af07520ebc2b385690d8a2e344bf4955890224ac4c189850ab224466008992890325e449589830756009400c87a5090215942ac856719de02a2283c1c90f2e47b2240c97f090224441d58025003225e40548e7512c607243d29339012614a44bd898d0f2e141c4c28955136a48144ca45079256260c28383e90aea1adc6ac44819256260c4bc816711b626144bf8bf5075b0eb41d7848107d22c7c25f8ea29c2f0dd42b94dcb83a606346a9c1b1027d2116239847d017a113a282c505076b21141da4b3f8f1a4a821d5cb3f075625e269dc31f149532763cb82910cd50eae1d483ab075e34ec64e8b1f082a354c7214d3b87560ebc69d8ba3081e397c26f8e4e9ab32c7c1d683af090212f47fb4cefa67226144ca898d19de25ea6a9c4df1c792c7e1d483ab075a0ebc58f4c9d884e103464e4d3b87520eac1d78fe109be3f3a5facbb1122225ec2b48a3d17ea2652677c3e90c6e2e8a64ec3ab075a0ebc72684df1ca52ec65d8897e980313dc4bf4bf587520ebc4c686370fc12e8e1d583ad075e2e8a5d8c56712212e8e7fa84df1fe12e261d483af0d76136259fc92b13052c969848142963f3f4c26f8fcc89c30dec270883d235920561f490908fef1c4c3c6873885e7485c92042cf836e1e0a154c6d905e5012616782a9102a1fdc0244b0d90b22e12571c18b20d512362bf857d09191e9e1d783a909a90e663d3839886930ab417982f10ee20d22560d06707712a1e3b887670e1129763cd9376809317940244a4b9a862b02521c6c10ea128f61d583ad0c9611ac22349b58ab626d24f7c78f13dd281e3e888970b1d27be059845d0c7e0a642ff911886db0db418b90d093a3024c0be4955875a0ebc4aa9187130926d61d683af1ab125b604a817c91b7157446d4969812a372a497c6d91bd124ae1d583af119d23de325844691b705648fe4753818e1d4a3d7c1d30321148e2d485b50c0e216a219c1530321100622f863717650ac672e91fa83cf385c78d41e197ea0a5451940d388c22f3205fc1e1017e1ebc29191351cba100473992bd0756236c06981e703c21ebc72e8401017e4dd4158805100e60c3401b80390f5623b421b86771cb6440447b841d08651eae506829517990c360ee87ab061a423247bce5b082e3c2246bc1d326b1034e0f080bf0f5e148c72e8865080204d40699387264e434c8e586e88867449c51e8e1c81a7078405f87af0a46397443293751ce645dc200838900a201cc01b826d01a619e481b91cb0f5210cc4118517161910ce09a81d30dd1034e0288073006e09b401c8523226a09642008e5d026a2194739917726ea0ac41c492bd08d610cc88e879d11ee070c46b813901a523de0c186e88867318433884330f05079e0f080bf0f5e148c89a82591cba21942008e73026a45dc1588389257a01440f386790f0632749c38073006e00e488e826d18c22bdc47684338e8210cc39541e780a20eac95e81e1017e39cc93187af0a46100472e8865226a236c03985f711ee096416c803903ce4dd499b80390ce2175406f903691ef078405f84010f520ac451747af817e07848fd910725fa44743d493448cc329f45ee86eb175910d690b932c8867144427744019c0247ec85c42b19ce60e2495e87a3276a4da415881ab167d0ac693183ab208e44d42fb8e5d04b20c4c9bf898f0b89079e95e83ab0026236c86740bf83c202fc97e913323f644bc2f592930c3a0c2c82c82af11a20a849a0826d27a24f4c1a7836b08024bfc0f382b1138e0a6c57442b1925e24ac4e78ae3163e29741588b2483cf44cc12681e71496290c2198295143110ce503896912da2ec454382b180ee10ca0f3c2970532079c4f789b505622812200c0bf03c24bf489991fb225e17ac9498657018e4af41d588da85633cdc33086ea817f078495e8051075602fc8fd80c72266195c70085f71cba32c4432830911b6))) (q (q (ReplayFast.packedGroup 6 0x16fc1fc8533224624046d6440b8b1216142df83f90822102c6db85332246363a671c0451ea916fe3b683c30a6616fc4808dad0816363a480c423082235fa202c405083a10446d044059b5a10146dd45bf8b5616fc2dd912310b514ce2998ced082636b2299c429082233921e1c5ab0b0a162484983fb078614cc6c7842919c514ce211842519d912be2c18585095e2abc5528533157512be2c18585095e24046324fcf8ef21a5a7e5c30905ed3f262a28fda9f8f02cc322828f04e53ef69ea8cb70cf13ec63ce86789f5f1de43b586530c9e205635687088fdf05342be80b30fde205253dca7b14f9075e16081d69f4f342c7274e55811604e472a4ca188b611746504f798a8a4202356c6b90d5a17127adc79d1b9e19e27aac4df020213fc43e87b310e24aca7a6c4291f050b560f881ed05a93d2e23e844c8cdb074c6a9866c9ce7017c0a0496d8a7a39ca47ac1c70aa225b243bc48f09d90fc61f8884f10ed008e47a802290cf219c40a4f3d981604f279bc05925993c8e04a908a9e37058c394836126e1167e2a2859e9e13392c0c74eb787fe18b43a74ea383a642d40c64ea1818a00a274dc30922953a661bb81590ac61eba407c36504ba203c2e24e9183a606c40c6809b0142302a747c0a7013e1a52739c14d220a4cac99640018002002408c4e678b7216c430d405d8b7217b42f5805d0051398e30689890e42059272fc71d0e9539663c48637240d394e2ac859b03524832200c545080127161bc8192905717b411e86188bdf17bc4e24019803220aa355c0190d55148e00c85229c9f00648ff48a9803222a2656c01919592b2e00c8aca87db00641f6486d803221b2390c0190e41393600c93e090b7006442d416180320582470c01911c12bce00c8af29c9700648e34e4980323f22721c0191ff90c6600c83189c7b00649bf4e1d80324fc2516c01914591f6600c87d89133006444c4dff80324c1a6e7c01927e536e600c923282ab00640aa4db580324afa6d8c01923e5367e00c92d49b0300649214d7b803249126b6c01923d1356600c92489a83006492c4d0b80324332366c0190d99333e00c91f6996f006487f4c9f8032418a64ec0191fe5323e00c902298170064810469580324092014c0190051171600c85c485bf20e441a881f104a0b7a288c6950a22128a5f6ce6b17560b445f681f503e23b84767903d1dc92fb60f68eb0975707b447c8a4a930326444c384f913012b8e18490fc93bf06e409f42cf836a0b3a4d7c1f103da373a481c5ad1205224e0e68892902b14e440a473b8f1a1cea4d6c6411939269e01b8ae2934b00e483742ab86ae0aaa20bc451082d04c638e81309347159498d49a180be4b1a4cdc083278125ee3268c8e92ef049c8394971839a25c24b5c58313592596096899a8b3b11ac2ce495f8266342a4adc1331ad925660998d8092af04cc6674953826636d24a8c1331a8124e60998db8922f04cc6cf4913826636c2486c01904de0b448874907839e302a481c5b5271d20861bf88209203153464f48fd8c264d6a47dd1332129009e2e1802721b62e344be48f985822c7247ac373163923ce05e903691270a3c1ca47bb8b6216e430c43ad8a764d3a1cec79f23610e6641e838c869b1ea4988432f8f5241e2196c1590ac219b2195c4610647483c2c742d786460e62168c93903da07bc71c82d085ab43f448b40678256019a168c2d11272277c5f68d5908f10b4649c832d05a24ba4480891308b6356448342d1865a25ac49c82d703e207b40f792e924c641ec13f88f50ef218f43b58773120e02ac0d981ab24160d34834879511fa074447d88f90af60cbc16a8375121a0b441b988f285a31c540e8837f0af6052c8d385491126420441287bb05a20cd216ac37f03e207b40f78fa71eaa0b547a542d785ae25ac49c81ed03de498c13f876b03560cac1ce8918865724e416b895f24c607bc0f6827f035642a216bc32d039e032c2bd893913be07b40f7890312a60a6c1958cb7075a498c13f87790c7a02ac90582d712a10cae49c890312a60a6c0f881ef1eb60cac7a649539ab2262a481c939065a240c0f881ed03de498c83d827f0ee64e344ad491393be07b40f7907b1349240e0e789df03e20a6c197914d075a255c4bd89a10a6214bc4899365134d0eb65d583ad085225da197c1ef069e099a196cbed1272277c4d1896b125235644d7863f0b0207c40f681ef25d2498c13f890312021de43b58773015606cc0d5920b069a254c4ac82d720d2259216bc37f03e207b40f7829b0f2e07347ad8f4d1e7a0b56196832f05aa0b5c4514d5983da07bc83d496b927207b40f7907b12d533be1bb87ae92d724e44ef92e919de25ac480890708b626924b5c93903de07b413f81ab04463b0c30b923712724ba46ac890712d60a5476d4d5992724ba476d82971cc533be49c92e917da26bc48182991db624065f6893913be33bc480890299df2fb449c89df08ca11744d14cb7a2fe4534480c459120130062a4914c97eb02cc5b249df818e195c4ef4bed92724ba493181ed23f607bc83d827f03561dac91d437d8d920df2011c02327652f9e22f8bb18a8e453258ec1ef04cd0b7e58e82de92f7058c4bd4ba383e207bc1b2910297132e2425484ad1d1d2e2674884bf1f612d963c992a0817300640ed80b900d2490c36691da8173) (ReplayFast.packedGroup 6 0x40963ce8674a0471b5411045c18e1e436a0d6c79d0b8103be0d681bf01dd04c609883fe8e8b001c1f147418e821d12810c0eb01c60702807c1ab20713ff6029821e9cc7006c7314ff78d5a4c0a18cc64d04de0b441c487a30632070a7fac3cb043d3fce27d8bd09d4b0c6c7d64e9f8e461712731c0111cc528ce64186df0b8928a6605918a88b328a422c8a329c171c3c2c290da8e8b1d140e14e099d3e3a92703ce071c1610347044fe9897e130425d8fe887c317bc1f046dd8dc21b742e24ff1981607027f0c1610a490f1635d83c48c5b18b40e14fdf8d5a0b1a37fc5bb0dc91be637c86ff03853f661c48c0b19dd3f4e724874e9f1f1de43b58f8e9f5b06ac8794f8f8ca22052274c05909d13e1e04380c89ebb074c0c64f538ede1e0433a4f51985e4eec5484f4fa61e1a5a201cf511e9e100c7a94f598cfa38ca7aacf3b0ee23eb27a4cb1d0f3a1f6433a4f4583e60a8c0e08c8f0d253cee35b8f378f361d2a75fc15b038139de10f8e4b191e0702731c01d15e539560d981ab032139460c38181038137f638185870591375e0698bd68bc317847a44dd183a6208a11cc23922cd371e09c81370ed9370e09c8dbd826e07026ddc307253936e61e582209b6f392c0e04db38e5e1cd47ba4daf9f1e3e1c79d8c791eb136b60d981b9021d36861c282b30eda00a26cecc0b20bd366e4f58a1b05fe27f26c9c06b03a6392c0c84d91835a06fc0794d8fa4f609dc30e451f8e42147a6c5c7690ef219e26c2c125021d35fe94182c69ae703fc7ae4d7184d20cf41364d618eee14926aeca13051e2f4a5cbcbd705fe2e5a6abc69509d935369e584fc9a8f187473a8292844b089475f4d3993b227f414489c6931345a450585e90c35007e00e801f0036181c73146a5870a26240e1409780621a9404b4d33857609b2694c5490a5e2a5268ec15f02b600a2274c4e923b9346626792909a1b19dc891928101e127b672889ed1f2a100c7c14cff88de412a096c12d021d33ee1c38129038133d63d18613223933ce1c4812b03a6208c09d806f1c9533be0ed80bb038133b6a00913a99d339349174ce58f3e463266dd1df02793256095813e98ff015c02981c098e3174c8904c5b87120e1c67782a29813022c0b24bfd8116070251ec31d0e1528ae19381408d170c1c6dc46898d8a28ac344868b0cde19c40e14a2ba2a21b12480c4d12255001e0038f368bdf001c2f748e7800e39523c1c00718111dfe0038f448ef7001c5fe4441800e11023bac00726911db6003939a8e1f001c9b44703800e4cc2349c007201d19ce003913c8cbb001c9cc45dd800e4b8a2dbc0070e1d161e00386928b0b001c9154583800e46ea257c007217d115600388e68797001c87043c3800e1c0a11ac007209d08be003907c8387001c3c141c1800e070a0dec2fb046a08bc6f041b78f0e4d5a0d7c0071e6e0f820b4d229095d046e19c82ad1ac103f607e81690235001e67981af036e122400381b70832355a0d7c1af109a1f7c0db8035078635346ae8dc31bfa351a0d7c1b70ba61a7442488bb109a1f7c0d78d47254633b20d7c1b7099200d41d883c31a9a160c2c2847f20a616dc26c8d8a800f001c32e85dd09be19cc6a381c108aa06dc1d883c31a9a370c3ba8d19037a161c0d78585027e08fc63084a301f243e42e885d31bad07060db83b1078635346a38dc30eea0f2c68c877f0382160c2c38cdb1a3a33940198685213e1b9c27c86f119fe0c2411f8a35172e293467a81f5050a2d5a339c65d0bba137c6d981b7078635346e192a31b7a35c41538d0c800f33cc0db8d73000e357437689008cbb33a469c43cb879634622eec5830b0e30e42ee8d19035e06f409f823f05f60f0c3bf81c10b0e0c2457e8317146a2f4c7ed828919f517760038cf3036e17342ee83b11b0a4b2c87c8dd110851626027823d22c915b61ab908088ab06f40d7926a836f34cc6948d19257a28ac3b685870ef64a04003870508aa36f46c98dbb036e36cc37685cb09be003463841b79a6628ac1e18d4d0b0616142658d9b0ada15bc1bb81b688ab34cc68c92810eda28ac3bd87050efe34a433980070b06162462d865d1bae1bb451e8c9508a9316e6998d1925021db4515877b0e0a1dfc6948673000e4af42c1858918fe1bb46ce8dd718b636bc954919d09be371a694cd190b0616249408db708e534162da85ad0c3133ee1428b5299df2e5c0fa8b56945736446994901920228aa676c2a71a5133962c3858519f51dd66c28d1d1b0a12f468241b7878635343ba876d0b0606bc0db8585205132862689270991708ec73b4a7b94f64f2c8644c7989be29ec9589274953f17b430c48d599163112410c03511a9081e410820694f7137c83a49bf89f230fa480c6830d0a351c9518d288e9b0084251460594f62a7214ed055006a0a72299c3030c09102e6508c8487870f0c1ba83730a650f0e1e18529035e06dc20581910a65102e3ba876d0e990f0e29481b7081633bc1e145bf803601ca1e1c3c30b0616142df8c7518fa14d463245bf8b7e15042958c788b7f31a42978c628a670f0c2c18585095e31f463a853d154912be2578aa90a5e2a8a257c5310a9231e2205c3c30b0a12bc202c4050a8626fa202caa30a562a7a1e1c4050b0a16241e183f8880b102c2c1858908e61012205c77f0eda19d420585890b0a)) (q (ReplayFast.packedGroup 6 0x10d256dc01917e12b3e56d8acf05fe2b924f9c01913e64ba48a78257155b076c530c06d21c127ce301801924ce292c4f980ed192a29324f9c019128b4dec494c1db027d180e00c8602922307b4485ca4b123923e6485835706a22b9a21aca6113e6294a1b7c54d0aa2328a144c2b5068d06b674184151c09006618d801881e3313454b8bd7086a2a5c8d18bba803300640788b1d03b60dbc0d6809d014603a479e41d58ea2397c2b741ad84da03c61ba801983b600640788b1d035a09b2078c92901e20c7c73340f18032076c07881ad813a028c79e40f18032075407880ef1289006649481ad003209b4074900701c20274036806903b641c47ae87010c1a367c1e141ada4aa399c47c87a3155900664948a35220e01b403481db24aa06b44888093013a03a407086cd2246003c83180191b16264422290a12126428c14449119222343492a81ad18b62512488c1db218624a451a9107035a40fc05b8dd3122232f26e9d28104d2495433e82889a1b0294554cd7b15512ab637d8d0c92532ab4051809d03b649540d689e912523cf2556c1ad1ba62ab41364dd3a4aa261a556c3730cee3d4c4a2c1db128a076c86182690cfa0b0492a81ad026e03940e08db11ba6022c55685731b0223b42c28ff298b7316c5805095803e4082144cc1517ae2d5c1448b009bfb003c6fe4ff3971a3192494c1ed0d4e24a20d6c31b03593f667f98bda9ebb024c7a99123001d367e3c08d9e96bf16ec31790b70385264634a84ee929b4204302835712470d445e04365996e42520d6c58b12461e745af80a5013a028c4c88b1d035a390c1b2894d220e3f6488093350baa007472f8164929b390c92e858b06ca2532721cb1d1c861c0487a4b9b81d20dba5afc26d13230dd4491c923063e399c5cd809d0146302c4c88b5e97372e6c4c8c31f1322248c7ae90719cce01a404e80e10126076c51a9107250249740078ebf12993d764c88f2912460c7c7338a35017200848838cbda4ba34d24c8c923197a0c7c733809d0146302c4c88b5e997b26445cdc1db12460c7c92e9181192602dc69a41f596b607d45cd499192460c7c73381db0b1601a409b92811322024c07480e1014a1b3400790631b62362c860857309aa44b24c8d0a313212e3e04582609323248c0ed831f00d232f497e8a35220e4a0409b834f24ba162c17d82c11322114407282691a6a022c0e0877d054647148968a4d09b614a484093a5169207d45c74991a20e399c92e80b9004234d2491c2fb13223d740f68b1d0d4e0d3c33b8933124611447bc90a312313d767ae809d0146302c4c88b5e9ebb26445f74aa986e63d72522c58b24462aa24c8c31f03b6162c09b867708de039483885b1163a45249398991130247143be81c105822ab24c8d071063e29144c850718cee0394074846f026e01b4034831f03b6162c9268f531b6207046bd8573225e374c89b902d262e09a488390709ba703a493982691ae216a42d5808b1ba6441c130513789aa1614871512f826e44b427793170b0a16d4250512d8b162dca144c28913d9343668680e92765343609b8b1d0b72076c686867919fe4ecc3c0931701c2070455680268a23144426d50898b0a1dfa7fbc7a31fed2aa636d85410a862aa20eac1d506e642227fbcff70ce90ea63c583a90b1d449e72481c2a19b433472b512581da03940e04a339466070a6f9ce430785148e3d1852286cb1e741b2871f21ea1d3c15e86c11be6058c2b751219962076c63f8cef0439378e7688de3044e3ad288fc68d021d40a60ed9038997b399c05e8cbd214211bc861844520961da43b79028a23702341fd42259de6089476d511998fe0872848d0911bd9057e0af8822a2231dcc3a7504f8ee2413a887c58509413fde32386491fed0f2e15183ca9d7f00dc75f8028a20b2c1c580854914a935860da8d60a207127c5c64aad89b613640c185130ae514de156935e880b101463a8c650a6e2a92202caad080943fe0de9234a03b407452650fd8e061b12879caf721e62d3255ecc11157a30622fcc6df0bf108ae1158eb89bbf19346ef4d9f945a00a42c28d9e957b13e460a4a5f969a2bdc3928b90825b0abc09646ab963a1aac3a54a4f94be293c17f8a528a5714ac55e43e580b204ac1f248e98b0a1362313c695191e42da218caf90606309a1e8c62700fa10c447483d0a1e707d45c850e1981604fa869caf7179a0bf45058b90950730645418af69f830c2c4974e379f8238da383c7a30a46493433a87070c8e1ab227acafd15f613d458050d18d764a427e0c4151f8143369ba9200964f086c8c8821895b32b6457a82ff164d432660a8c1b151a152485fcc15229a2f32288c51109b142de2f486e49f3b4b947ce4603a49a37a22dec1690b790dbe3ce836e80cb180c03250b3806a39aa58bc1b9162d42c62c38703215b0c6c16342e983720ba414250a9817e480451a509f806e050214ec4c90539425631985c4a0fb41f41205091844e3b02846d37d02793cd6880923c93f3174c4fc8f349d5b3fa4756508b810a113a83ec5ed0d2541ce17f8b28a0df1c0c38784d8a0d709ec12050698ef21dac3845063801e161282ac7230e4e2b2a74fc5eb26dd08be1c281c3045e3a7a829c2c109b5413e3198e4c9d7f302c75f4ff181c2039c01b8d7b01363fc2814c037010a0fb434a858509dd) (q (ReplayFast.packedGroup 6 0x261682b90848b7f3f5465c45418a36135a295c9850a8214aa240c7a70982367a012cea7090212ec01244b98b7e12e2703cc1b179a0d5c5464e0597b617fc5ec4de597ba2f5c2978bd49bc71acc3618d0a882f396c0d4c4170351107e1b0933e8353107c7f384211c8906260d881a8830706240c181c09ba71124a00864f2571350626d8d4109b128de7618887080e3a324facdaf080e3b8a0c2ca3706a627d20bfc18502fe0702112c3872406041608282249b533a3444384151c7d2df63d28b7c9b3f381c7048415084e3a5a6c5c62d07f1324697285bb192135ee05d8e38991b136426d80df0a1e32326a0c513094534e62b990e2931f1f5498a496392c6388c7a68f7e92c7258c21184251c59258e7cf84271c5113164c7896285073a7426282829a1b3d8c25f8e7e99ff3abc26d462d8c5218b237cc62f0c561be2204ccff1a1a10247164d0d8842101c7124cff9c4e3e3420a8f9699df38842108f6a881310247ca4cbd8a8e2a72262ce9d1d5613148024cb78eba467a656c437256e4be2651c7a50e09327e2bb92250ae5324e0d5844e991f486c7ac4c5b910e3aa42138e3e931f263c8e08e2c931f10344c74bff8562486a5fcd0db17192f862ba90bd09b1263e20a8e22878b263c1e2870a979716cc2d58618958f1ab4834428d851a2b1a5cdcc3115f60a5c5e84943928630525c5caf7179a0a5c60b4b1986ae2eb248dc8f1123526d65e589b509823e824a3c9471ed21bb47b64ae39a160a12263caf7183217fc60b42839fda131c7f240bba4d2013c93380bb05052b6e26d84d90ab2128a47dcc3d0bee23ea56ac4a522052abe00c80231fed2ab6160826c8907120c3eb41a983520632352c7a30d490d660e4835891c32c744704a89847a42a207ec03101f929ce29c8e5894c32c747484a5fa4c6393a4f9c5ab19591f662a887d8920716ec481499b91e23502391c8f1193d0a263918288929f0e2467748f1a5d2008a473c50f099616ac1ff80210b5a12821e5c1f3079522a62bf91f489c314f427046658f1219921acc57d06b100362e5800c80f707a403d4815851e23c224ec10b09391f661aa91ea8e4b2c743ec436f948a0dbc55745bf896e16fa25ccfe909711c3e0e9868fa1ee3672299d28304ba4d821e8ced71db23ac476d83d11d910d9600c802306c90c062998b8b06022fe2301c08711cd16fe25e8eac8af328d4237cb17208d101626c84db0ac2128a19dc01900463d6a145c28b1a710be601b80a9055f004c2df40b78d1e447a00cd2550031007e3928be08033006400f910d016d04266f282331dfd02de05b8019070e04a42bc8019003e362c9af40ed8a4e14942658576816f006405b801f249a4d7a073c5b31a6902de00f80e700320e1c05b8fef261203b42d4912115c503b679a861a816f039c00c80b701ca03b492e8cfb021209a46b88b8e8213039c05b8e67003203b40728cfb1af611bc09483871b62446c036830d0cde1144940914f220e095c579910102161754136834f027e2e3426c82fb0ade23b46328be1080a420205bc01f26f600646c580e7070e0be42f692eb2241007e157833b016e00641c386d9014a038c04e81f10146323c07581c102121b347e087a30cde007c0e1433b803202dc7e082af003202dc36c87a303e20e1c33781c30b0e38f43178268816f0abc00c8129070e0cec05b801902520e1c1578579a04203a418490b4816f180c92682af003204a4073838704d202dc2bc85b31fde44847e54603855e039c00c925d02520e1c301833b886a408419d834104cd180e09481f1070e02dc81081090d9a0c244bb40b783b609a42bc9181192602da2bcc1f101ca44946d8808b1af63a52157c01903e20abc05c441b883638b48a38e268837106c7bd84271f2d106e210841b1f0510d6134833904d9106610a904688071e1c2bc40e7a7060066073801900e2050213bc70f09dd09c658c8ad515dd039e07388a900322e6c0a040e78032039c0ed88a901460274301827101d2399c70e42719152180c073809d0032399c5569394844b04240e040e79152029430187a30c0e183407383890c9a441c5448679266a4c8484a831881cf297c3d188a901d219e43238d8b01ce09c467f86030c0e027400c827721ae089448e8814844b08949a682fd129e2982138c2710c06435c454860d014a006413b8de30806099c4cd845115b6097421a841893371e8c58e8d8b0cf2478465b93671335100e45480a5003209dc1a7840308a210668828b0121022ba2201c27100324e52138c8a90f4603a433c86470c06006456d88a9013a1e8c67f80e90cf24e8c30190d72246006413b826314e60b444f9840313da09c47a18f4708323d02539c8a90f46006407486790c8e29cc3014adb963a29ca454c8a915b52a2612c914e94e7181c3d18a729153006413b8a89180a006413b8603146a441c4f9860325021e8c67f82690cfa38cc076866f27660064454870917fe18bc6d481c297ff1e8c71e870315cf06ec09f48a9803222a412f8a609513180c9408a8895cb1e8c3844a89803209a45448603146a441c13b89f2951338bc5ff8e3094e722a440a4a5f803205020adc15b204127a652a8b0706ae2ba247cca89060229ca301c8f90cee03ac4f48603003243fc80e49e993d223e205bc0b704c127ce52f8bcc91f327cc56d443591f2) (ReplayFast.packedGroup 6 0x3e4a32cc9f5098d17c651b8aaa812f01a493985a907c60c242d6831f0dca01c410f813702ba42bc2d5831700324a040ed90432672070c4d28d8b0cb221ac6c080f9012e383c77084c71dc610546d7437d95f22c0c52a875715ed025e00c80cb06fa17c471f88871d1a025c73c45f195f22e2c581875714a90df62638da915fa2be456e8b03160a0df457f4493a58a02f46e98f43089d07c62d8927282bf01b409b8f8703b6135c18485f1163a07c42498d591b020b24942815f250507c67c384d705924a140f845f180324bec18b8f8709ae11fc09b82fb0be2123c249892706ea01c400c88ef0edd249e9c2846d24ae4194939476f8b7a35243b748ef92362fb44878919124e25b4499476f9b0201b46ac81db10461db404582688be33e1c26b81370ede0dd42f8476f83b64e142cd927301ca1dbc2d685b10b0a36c425145f1863e3e1c26b80690be226046a485bd1ac2125466a83ed04d117c600c92fb06120c7c7c384d7026e17c44c088ef0b7917c626b807100da01a40ed8a4d0be23b0676f8f2b04523b022f8d0e50be23e8c05d41f183e242f4477c1db092a23bc6c0415d83b623bc0ae8d808a63235427c8a930a6230da7c3c5d9209a49cc5f7425d84ba099a6f3c139026e00dc7554145828a379a4a1c9431e1528165028ed4932300842498990943f08248fd474d8e9a0ffa05ac0b511be287a140d1351ffa0a027a2c3a107463f326ddcfd11b753afe0e6915501a9338e13c8f8692d312b467141ff83fe3b4a16cc96905b13a5e94d8fe895c723c457147a180a640722fcc6530bf11c9e3938e9686bf0d7c3d045238b72148a4f9c8f113e53ade29488ec9cef14a420b498b804600644c5492d80460064496494d871625326d0c3851d7d28a62e18a28990f07b473b47e7838e1f9a5d1c779209d2d7e3158b5e956707c46d048a983da3d12344c5d50d111fbe0e387ee901f021475b46ab9746203a29ac37f115113860e484e08a571e6c3554459956614ac29a440b990e1164232840aa11706440a98159094541c61048e569a17342c818505ba1ee3dce0538d9c92d31da47b948998a8e25a23c0c1cf26a51b7609486dd113106fe0df8781206d40fe0ef810498bf39743a98c5e889340ec61e8448a043077c928501d84f2086280bc20b1ad92eae5d5891c9483290478785cb1e15404e5068bcd0536305a802c0a51fef0dcc4704fa3a4d2086413c85851ad93e0612b827e9ebf01447204e899f023a247d182a71ebd3fce411876d1c9626327f7cc310bfe30ca7f6c31b05313fa601190cb07d9056e1c2815a9fcf08ec54f4355a2660d52591cb230186031c1ef435586aa4dd42d493289fab13349444fd39c9a47127e0c1ab0b353cfe19283210c392dc68b582848ddf2dc45e484fb0ddd2ece3ae8bb284ff243413f4ded846637b222fcfc12026118c22f8a169b7719f41324b1991d21012501c1df027925ce87984c71e7d250e1198de68d2747ec66e847685331a4c14c8a19052e27f2229c9731286117c2294923813e029c0144605813e029c30247239b7630f2349c9c715d20a6c581460583a63cf2296c52d0a8e2a52224c449088e0314501429985320a545ec4355a2664dd4391914504fd0c4612283110d250ca6302892316320ca41aa86049f972f6462883571531317e61e821918be014c2274ea181823a827e0d017182d3e568a184768bf30f5c2fc4f43a5723d0a7c1ca1d08c63142491c92317b92afe09584ef15771da47c146db8bfe199a29acabf0a6a2aea1b7c36f0db53e0e3b887791465119e1c084669eeb025406c4f738ee21de43be8a329edf388c72e8752984f381c8644347855a14dc3b883468307060c2bb4639830e06043c143b7876e18e25cbc0190b5f16bc33b4a4f96022b7458386eb14a9149e390852691f32e5c625430191f2293a138c30104e116be2d784749727309c17f8b9294f32a5c22d8a8e91f323e418182fd14f13db653a82ff15353a560ef87a90b352a062c18e951501387694d927697f72fec70e4f5b83be47227a9cc9d0e952e465c88bcd05fe3062392c79d0e4a19e270ec3731d452ff636e91688b830e142e0918697f7029c04f8c0b21bd2fce0438bfc9503160c70e462d95022fcc29e8bfa812318b40484f4d8032008c7e94f47941a2f341478b4c9e8710ec0e045e18bbe1782727c3431c9d3d067ba8f730e5e3dba79dc62d21093cd621b88ec9d5f01fc8454ead8a8a0ea2704c6251e390ede82d83b68d5f1abc35e85c489cf13642738e089d571db40544ac38032008c64e8da685170a2c5614ea795fe29545748b0715860aaa13bce9f0b8a393413b4e9d8e06125a74bc25d06953a5612e85c495872b0c4e34e9186e6099a73fc08504be18ca733c64d14bd396e5eb8e598606312a6fdca6b166a0d445a24ddb85de0b0a3decddb0f7a37ea727c62f0e551d5e583875715fd39161e5911885ef4dd417b43499c020d22274c4e9089d38e63a38576997307bc65c86ac9c5b00649094e27803211d23a2c5eb0e890f762ee85c485ef395c1ee92d30be60bda711c6571c45389657b89c708c22c02711c0c7050d38768da85c49c13136426d84e50dd114060e185ef0dc90ed61da850080c300bc0304cb98c5618bc11a4a5d9e761dc452e46a9820a0ae2351c6a90b461a8a2fad0511cba13ac27685f52641)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e28680e503b60274036801900e202ec3dd90e11b1e2f2c682861d012e49b407484f50baa1bdc37e882b27122ff457181c30d6e0994395858917be0b549d484ab098a0c045cf8b09003e2d82132c36104b609922c4c50d00e2006405d84f50baa20ac0728d0515c602746c78ad689eb14340388019017618740ed809d12ee01b43dd90e1004234148348d6d0b12282c3684301a1a6343205dc09d03b63254286809d0176025c85c846d1c0201c452584f4817702740ed8c950a1a01b404e809703b604fc74d812501760f1c2d685d90da102ee04e81db027e049474d850d01d201c4036897701760c049878d6d24ce292c4ca891d21c21ab412f8268860302740ed813f024a025c28680bb0f863a6c90a80e900e201b400c8301163a099487082570b8d0c0604e850d0176076c74d921501d201c40368977012e0d841ba8c1d060102ee0ed813f024a06c474d921500e201b44bb809700321c2c36882c714522b542e180ba8b8f02ec6028b888b87095c6bd451d8e3e1e7c3a5450d813a0502167cafd09ee2c1204ec097013a477c04b809d2326076c167445985820aec744891508090a5e2f783e2813b006497d809d01ca04dc00c80e9276636c40ed81c10636025c18f8309062e09a40458d810b0a3ca49e982c1171a101422c846d223615d479588ed0c5a2c2463382971dc111662b88b73145e40b44678ec1017e25bc22c409d812e076c5f7809d0146143458e8f3c8a1b0b0492880271e7911262628af6859f4c2466d428d93ee3c1a087d185021d09c63d384c50892367a05dc61d080a09c41468f68811b113c04680bb059d12ce5ca82fd17a11126264828c880b3fbc57d43ef812e076c6d8910e85ab006423942c5a0fa092a112cbd1172a0bfc61941f198a62f7417f8b9c82bb27e484e410b83da016c01440bd9f6612cc74940bb8a3a0ffa04bc1db0176025c034806d2009025e0ed80bb17de028404d8f3d25ae049404b925114c205042e182c1080902ee0ed8019017a02ec1c381290eda042c036807103e218740ae41f182520c4c4d790e082bb02f408580e1017604a40ed83870eda0c2403681db21c207b403882cd03b6089452582d51b01042e81480bb817a076c00c80bb163a042c036807102ba187404e8c0b24d5057605e810b00da02ec58e81db02ba0274870415d817a042c07480e100e201a405d8b1d0126025c25281db00320bec09b815d049a020c6d08d8101f2003c8318db109aa226c29481f103e640b422482c507de27b43318b991876310c6128bbd05c2207428643ef976e2a341a88b4117990b167698d21173230ec6218bbd05c220a48b841f183e20b147618a3727d2221a162c663160507c635a8ed521f239aa0aec0bb04cd042e05e809d01762c7405181db1e7903d682080f481e7085c2e240bb81e602f40ed8019013a028c131814100e202ec87085b903e10186030802f0ff903ce05e809d0126025c0ed800f01e604dc07081c105820d8426d88e91f0a1362079c31b063e076c05e80a3013a006479e81ed0c2e1a9c48e40bd83b602f44ef80bd03b6452c8c080bd01e6025c0ed813f024a04ac58e806d1816042c359826b0586096c15c410b8a220b146ee8903057103ce0ae80f301ca17c2079c0bd01e60574038809703b60064290810b24d61aec09292b51a0a2b6a085c1db276603cc0858cfb017a05741cf856500e201b4034809706c20c0609f8c0b00321874134886b049a023c10c8a4b060238c42e3430186022b645348ad3159e1e2431b8eb707dd07c62d88619121503ce08580bd03b607c467d80bd01e607c60ed89de81e702f40ed8ae702ba00640ed80f308e64ecc038806d021602f404b912510464384092837503e2317c32c92b50d7634143684659803218745258a4c8be302f44a2415d817a2fc2085c1b1125202f613683170582006404b8bef00e204dc26d84d9017a09a408593cf129e0c7c18492fb24ce05747ac85c7955625ca0aecbef026e253c038801902b902f604b8bef09b613641a7801900e204dc134810b129e02f40aec15d224902f604b84db0a5201c40ed801901e602f47ac8453155642fa085c2691ae2144c0858c088a2f106c4b944938a2e446a143ce01050e388c9db43f99c6e38ea1bec37d1c8e39942118e6086fb0df47f5842520050df621484271fc907c623983f71a71025e0f880971f0e49cc2d681db1d3604fc09286d0851342e497c86df218107c614481db012e050c093812503e21b32144c1db164a025e04b80a5051201b40ed809700d23fda144c09717de026c05081db1e7a07c62d8904c82bf37b479540f58512171204bc09703b604f409280f5163a049c366930881eb076c04b813d024e049400c831f06360c5c07a815f0d9a185c48d8bec81eb0dd418b831b069e076c04b813d024e04948b5801902be1b3407a82d1123624b4487891913521144320917482bf2fbc04bc0971f0e0b2493985ab163a076c13682671e5202e40708d1f0209025e0af84cb00da01a409b81db012e430446787690ee21df41f092c5267249cc2d881611c2d025e1ba831703e201c404b83890032057656b8d24812f057c26584a506c20aec09b815d06120c5c18f834f003201c4940852900d2076c93985730b5216ac10f83e3012e1dac2c88cdd09260fe41be8ec30be219647cc8f890b8e) (ReplayFast.packedGroup 6 0x5c4005811489434a5428785bb0112128496e8584925b30ec6088637187d24a6074802300720144070843f0256077c7f9492780d23a5a48ec4cb249d246e0428023006e3a5c6058e509233013c03949119cc601ca487c28b1cce0a62485c4df185523be02292a724f1141e3d4850685470a8c2a88545152d0a8e65e8c4c80af07cc151929b00a6015c728451786a6145a17aca7d051e299a04ec1b905ea3ff204dcf41013a026a40dce1509963862302c069004618123f8c4bf096e3a1a342c37321ed0d9e0e9806900460d9c91090f7014e302a115ca011da907e61158eec80bb0414354805d05da1db20f5c68503d607e43f8881b222d0bae3b8876907960baa474ca8d176e0d445e648a1863e2972107c20f1ea921ae049824d04d5211e034847c905728446078461185d13ae55d84ea9053286c50984f9142d20761a68b72901f3b5c7588edd18f23b3a3fec4c918e11eee03490ce8f3701a450d477d847a1dde027874f806e01ca3a2cb1705091c96287889a89372c747478188814b029469f85d90d82126a052c379014a09b2372c027204911d63a98cb308f102961bc90272325003e052800f0755083e58e879b0c1618447a9405d8052083c15c400f8d6e4f4c23a93b913ca17541bc8b1d0126448c02e800f07b9017623a809f014e175430a80a506f21b9411f81d321ce01740c846e588ea175430a85ed014a09041bc8b1d014a029c6c940a5814a1adc23a861c89c73dec4f68f971d0a3e3401a92f6814b0de423a8d3f014a029c3a88181030e2c7404f8c0b0c3a3cdc3bb867302790f763a1873d0e060f7224dc0a7078d03560e680d488eb00642b4849b08ea0de4392449b86f209b4271856b2256192c3ce8379163a024c053809f030e003c3a290f50bba070c11a85d50e06189c2d3861a825b1b9424d812c8e8b138c2b5912b0126003c0c38181013e192c1bc8b1d0e3e1c6c28a874f0382113c74787448e9f031c83044e38c961e742718379163a1d443a789c50baa327440785eb1caa113a02ec1b302a60172143c2870ea51dbe2bf857d18d51d5e42383ba89d306e427447339a021bcc98646618baa070c72490fc81e30ca407890810cc11b368fd93468b3316642cd87a908ed0a2614488ce865f11cc197847688e7389c2394695861e1a46104897b12ca403c331c06f1219094e312825285e70bcc8d64291852222844d6465984c60b2a316c6a10989185e3b591108be70dd47a445f18032271a2e3c01b002601ce03480728a4f17ac64c41bb8b0a325a0d8c559091e394c2cd87712679024618d861316e61ea40ef85270b8e183c00c80230c121714309813f028206c40dc81bb024a0134094806f00521b945af80908b8f184c5b9834d0f52077c33785c72161149e3098b73069a44ac2f887a903be166c33780190046183c30480930a4e171400790b08a4f062c00c90cb0b76436c0498023001e04fc0a081b102523a5c29386e508aa15d22f8c61316e644ac0ef87a90032008c30786090be217142f9826d04ce024c007813f02522d7a2f9c60f0032008c30485f10b8a184c5b987a9061e09b41338f5d16bd17c618d82cb0c262dcc1a687a903be19bc38185c78376169a2e1cc17141a11746064589806e0c6c09c813700e6433c3398eab009646e229ac015003a01ca064c04b0191145e1478b5c8a1b41bc56d44f5852a2842278c3d709e111c66ae8b5288b32bdc56e8a55138e1f6458343ef953a03bc546430186fe0dec5c342eb85d6086a16ac9fd06ae28720bcc1c7012a05e2138c7150a69076e2ff8ee0836b123c2de416183860bac6dc40ef8aa214e454a40e19462218205dca9b17b631141558c528173003476e40a189b6394434a8b18813b1ccc6d98fa481373e7c3988fa0812f161c72781c280e333fc44d406d89ca17cc34886e480d301a40da801f013a4112034c06d003e025c04d80a100d200640a08d9d00e21eea04bc09700d2007c00c87bb15522fba04ec373003d025e038930903b6169c034c01f012e01c4036806912223fc2036c097003e04dc03480e11fe205fc58e4069812e01b4034801f03b63fda04bcbef014a007a013c76b0ee61d2a00fc09d004e007c04b8d910126477c0074027804e007c0ed8019013a01c43dd80bb01720396092813e8177009c00c92fa804f009c0ed801f013a01a403680bb04de0b44870802104de0b4436690aa804f02ec04e807100da076c013870b1756438400f80710e162eac01080b8804f027404b91df013a01b403880bb0032485404b81db004e2eac8708021027e3a6c0959267180a1f0c5c48afb16a210142388b94804f02ec00f809703b604fc092812b004e02e205dc09d012e477c04e813700e201b4034801f012e076c00c80bb01c236f418f8309062e03bc58e86cd02c216141388bff01ca233c5b991d70aea4e12138cad724ce25cc4f682659136099a077c31706120c7c03880970032098c22c8d7b15ad039697c85a921724be48a485b30b6a0fbc55f40bb813a01c40ed801f2156006418b8ad70612499c18f8516813b007c0ed908c803f007c0dd81db027e02740368097078202740748071003e09b4160801904d2335469783890706025c1388d2500322aaa04ec01f01de024c04b9193001d007e00c850d00e2039405d861d1a0a1eec04e8445003d027609583ef1975)) (q (ReplayFast.packedGroup 6 0x3b52030c4bf0ba2247c03043e982c61ca41a543ad88c6115c612407780d201da162d16104950a2e38e93ec836f0c741ba820e83371b5438640d38f4a1c345be902280ef403414582f7201a01dc3ce876901a6066c9ed90c7051606dc1478a1d058a0eb44db83e9060e15243c9853722fa27c415087152482209441a88dd265a1bc439c43e981a606dc14783ad136e403403b879d143a1da40cd93db218e366c27d88291422430423f848f12da28521d6c07701a606dc147876903364f6c863802306e64f446738267014e13ec4148a111d1e48bc4c888d125ad0b1680680770f3a034c0db828f143a0a2c011834f06ae0d4c673826d136e0b144f841b7a01a01dc3ce828b01a6008c4ec8b5d036e0d3c28b835719ce09b45978a67058b029c47f82b300520c6c0358bfa836f403403b879d16ba27643b4828b01a6066c9ed90c7004606dc533837327a2339c0538f470d1611848398f78836f01dc3b38769051606dc5978361058a2ca41839392858b034c0cd93db036e2cbc1b0828b04ba403403b879d16ba1524863802305fe13ec8408b51274e1144248894e836f034c0cd93db13b2431c3c9814b02462d3203bc28b01a6066c9ed90c70f2640346758023036e0a3c1628a670cea01dc5ae8385165e052c1a881231e8d01de145900d19d619d430780d3036e0a3c1628a67126e24ec33c845103364f6c863865b00460d5c2a491a7210201dc17f8b2f16520d8412e86dc86ff067409142c581a60dcc0db828f201a0a2c67580230cea0b14597815707590b16069819b27b606dc147900d128a2d741458f4719d619e49e880a706e6339c22880230a2e3de417d8d9c836f06dc1b9828b00460c6c5fd81d300de1a3a0dbc1b713e240341458ceb0cf21144069819b27b607444db82c5143a0b562a491a70dd6225412687e513a209a2162c31b27a60dd41339009028106de806828b19d619e4228802306c206dc4db82c5070a3d22162c0d303364f6c50e82d50a92420417d84a71b3506de1b0900d051633ac0118157075a19d20cdc0d3218e1e4c806828b19d60dec3d48f470cf2114423582c50336276450789b70b0219142b48a1d036e28548de87130a7221a49a7837f0eca27c423889ea83370b14806828b19d61ea40698023051e299c2b48b5d03360dcc59781570a0e0eb6307860915010b16806828b19d61ea433c846b08a23d1c06980230b060eb414782c5012a2d3c5aa8b5d0a760fa42838385165e46bc442916e875b40341458ceb0f5219e4228846b0b063d1c01189d9143a283c283838513e21b241d68a148d9340341458ceb0f5219e4228846b0b061d6c50e43858c1e0e141b487b51e9a09741ee45839e8e034c0db858313b2283c4338a148b0715441ab828f169e23045aa438780be2fea1c0c307094d034e806828b0dea33ac4fe83811f6219e43d48bd7070e034c2c1438797ae0e1c5ee458393fa403414586f519d60e0433c87a917ae073c8638fb117ba1e1c2c788950fca160c5e68a7d13fa2f5c0e78bdd167a02c4011809502fa25e45d6805f06c209744a790bb05b5160e806828b0dea33ac1c086790f522f5c8638fb117ba1e1c59e89fd0162008c9e88093120e017c18d8bfa87030a2c37a90c7201a33ac59e802308a20e045ee879d06ea1c6433a8f4d0c1e18242948ac30b8a3d1c360825d17a22eb427d8bd708d61d6c5e7934f17a90e0622886f5218e2cf41c0828b201a1e1c2c18bd7036e11ac7a38bd5179e15f438985390c8a46f49a78869175a0dfc3b28b8708e31b24183934108e1160e37a90c70f0e11441458b3d13fa02c4011858306e60c6c0aa8bfb1b9614a402f8093120d160e53e8961201a196c4ae89fd08a2469c03b8bad06c2152437a90c70f0e0a2c59e80b104da024c48382f580be4de20dbd00d1e8e1ea42c1834f06e60d8417a89fd14fa2eb42a888f50e2a1fa447186f5218e06dc2018bd085eb160c162837305e9160e2c1900d05160bdc7a389fd0fc6071c2348a7c8fc71ea4011826d0126234c5d687e316da29f2469cceb0f5241dc0b18f1b1f861c9c283860f1c9a42da2c1c2c508d20bd2162d00d0f520a2c011828f0dea33ac3ad8b5d03362cbc394816306c21c9c2c18fbd08d6077c6dd894105891d6e1ba839c8deb0a2c17b900c85eb40343d48403136e072417a440383be4dca162c31b070a1ca40b18f1b06c237741628cbf273a10d217ad00d05160bd417bcfcf11f90bd680687a903be166c2948ce516da0a2c86382f7051e0bd45a88b5d0d3e066c2018b2f05fe3c6c59442f7a18e1e4c80687a903be166c2948ce511922db414589d9142226dc5078a1d0d3e1604322831b0806366c17b8f1b240227c4874847088070d5c3c9932d080620e43ad88d30a0e17ec37a43878a8a2f320cdc28b201a3d1c1a98715218e0734147802306360e1c59486cb05fe4f1c41e819b0fd20a8447a8a6706e60b0a1c3c31b03be1cb41c3812912de299c3ec824d04d21db4667496f870e33ac83c83ab1d3a141a4a7c67727aa18242e24945801e1e745cb49338c9611ca1bfc37f0f0e1b2c3b248f388e619da329c069141916e618d8afa8b1316243c8879317ad1626625879917b506fe5eb846517b104562528bf881cf00dc18d80728133194c81b80c111e606fc81d85b90b66039c01b939d0b123672005c0310132) (ReplayFast.packedGroup 6 0x8d20e1c383038507061c181c0910f0e0c705481ba41a123c44647dd80a21d3a3e5cc61092d07be04181ef1ee505f62a481cb234e423c0be47c983724faa3dfc38317e6098238cc7c915a51c3e5878b0715ee151458046eb9c0a2ba2229ce2d08a51a9e1c18de68d473f1479f468f8026008431145cb98161eaa283c0130d1d127612a826682d3127418d816888e3071c0e4806913fd102e35881c58d7e17120b4c141093a01bc03585cb24c2196c034840b11e233d43538209047a447433b86a30a0e1e742289133018e09343878c0b04aa1eac0e284710dd60bfc0b446eb975e29fc5f286eb17d511c65c18a7717421bac5d241c5944e11c463d4169881623c424e806f0b961a9c11e911d0e1e05a40d390e082d30e0c20588f1093a01ac03785cb19ea1a9c11e86a3018e498488e85070f3a19dc22891330e1e302c3d582550e3209343c2924d038207141c88835104a1efc8408169148a465455e47bf978a2a948d18c7c8f570e0c0e98db68e330e0c24e834f11d209b472881548e1f406420546a7881611bc2e546a38a0e23ca347c0211f01198e0ef8cce8c47405c52f45fda60208243bc8241050a259433142b597f60dcc15a45cb80d22d04809449d893a01a45a0892a893b3f1400c849c876f188c1db456d8252417a2a0c5490ad912763d58af683d705743478e711e063b9c40d8eb91e1e3c1478680ff0bca188c03c81ea8923077c74d4471954e2f1c640899f133a46aa205cb4100ed0e163d48402856b01bc300425d86c209742e286b3056a0b2213ed24d03fd08c600c879d03fe1c641ba8f4927a6339c1c2800f21964e74161824105de0ae20ffc3830f3a449c33a4117870600e493991df055e19cc2d585d907fe4ae42a04031822e00c413441178e1e045c26084bf097609f423892871d81045e08b803104cd045e1c186a700d2292c01b813702723aac1c182230d4e292c08b813702fe012c36a411787061a9c0348a4b1b8e00dc38781370462008c2388a05022e059c0bf8a0100961efa08bc3830d4e292c0348de6806308c4018811704c63b4a08bc38302ea09f43538a4b08161bb401880370e1e130409b8139046201a477187310d4623343ee81ff022d102e1188ee0806308c4770870f092200c40ba827d098208c437685cb08163b3c889926e881734cc525427d84623b920ffc1671d5507d601c87ba82eb08c4525827d1a76102c77081f5110e09b40ff83830d4e00dc1118a4b027208c403490cf0ce605d492d8ed482eb1c3c11884bf10422a2c0ba8edd1d82133424e41f58bfa0c240fa440b84623ac213ec88704461a9c13e840b1cc61b54457440b8d4e292c3878ec1097647ec09c806900461dac326859b1bc611ec205427d8706292c15e91fb0d4e01a401188bb0c9a09f46e188dd1bc61a9c3878471097e08c4502876b08163d7c24e87ca881701a476193110815237665086a6915f0a1445781fe91771a9c73182850446221c0ff86d5115f1a9c3878471097e08c450290f9104203e40b8890d006e1242443c2c114951f2e5458d7321f11c3e1188e6a8c0301a4011870e8bbf258c1c184c51e86106a118c00b08e2088c3538d43062e00e42ef400b8462002c114c4bd097e39f2005c2291cf2002c35380371a86088c300400b9a8608c41d88a41006a08a41dc884d0f961f7c2488c5b001607fc79982bb054e3baa118cd43062e350c35382230bbe00dc55642299a861a9c11182290462383401b8601862e177e0348535121d08c65f182290462088c35380bf1d6a221c75d865f0b92177c73488dd1d8e1bb430088af11764a9415d8eb291bb08a411882c11d69234e891826c854b174420682a510252346034845e827701ac09d48c786d21472460c383207d2216035806f1a3909fe105827e90f7339c9ce826c90d32614135410b9b8a042a1c4c93308f90e0e6928389070601da433c06b00de00a2401c73d0e860f2a2fac5f511f517c62f889ce853f10dc7e8429d81fe109c14e40a1830e02142879295094202242dd80a081e316f407841e182020a7a0c2c1e1052a061484044f597a213d457d47e583922cca3dfc0f90051130e7ce84c284eb190413a47818b6a3ed410f4733807224621e3c8e709960f1c00980151921120e03480a8860b3c642088f2b1e3210341828f0a874f15ac2b189fa860b3c642038f211e3210543118e1b09061e0426584a5250e39e46f78f331a9e3c9c074927302021a0c2d4828925263c4426f83a710f621c440187bf118e3f5c77f89a704c601d4040807f055e3b347708dc3044628f41288ef90e6628fc1478304851303a426588cf051224a448e847c8f03477c6f744839e3239e420a8e1b09063c449438f332326132c7938683020213046a787e509ba1e020adc15b21951f9601d80e100b20154728876580d24a6a241c4151c364a1c24187651e4d120e79984c1020200b426f848302311f8e8ef8140803f04ac3b6801e8f030e9c695887a8ecb132c8c9475b80d2351a0dbc6b7036d1ce62e88cd88deb17345d44287818e0a1a36ec38b00ed0a2e3cf828a8dab01a44c946c9824a4bca274c77909d113c636f84f0818303045ef405380a6338a347c3a51e89160e10f85b503da16a468582188a730744034878086230c4412543b78ba20eda28bcb1d1501007e00f898c892338fc70744719d52))) (q (q (ReplayFast.packedGroup 6 0x2840f084cb0512356c6ec887d109e02844a883b30cfe34f46aa83eb1a950ece6ad87b71a6d0a2605091231aa1078605091231ab615f414483b31a2e370401681e08767356c6ec887d10e24f7c6a2428989ae254405091231ab60ecc6e08cd10f6e49cc6ca85a905124a4a1d9c0a12246356c9ef887310fe37646a840a19ab602841d983f325750fae20883ea87e725dc1d9c0a11a620ecc0178d5b1a960fcc6aa43b39a62356c25e84b101420ecc6698d15014237344a88d5b006a0eec6d28085195a365c4188dc90efa358c4ba87b310861ff21d9cd551ab6174c2118553111e21241d943f38ba60fca2a9c4230aa50fce21187570aa502860508d3087cb021404183f2877b330468d8d09029e1034001429f805e00d466040a19ab602841de8cd7053e10340b48cc6853f356c2e984bd10be02841de8ccb096225442c0857b199a10dc14f90930b6633fc1f28a0319090ef625e83bc90bf16042bf857b09fe21f444087b3109225ba42cc0e91d2e246c00d843b08e5028642f8d5b097a346c0508d090efe216445c40a19ab612f44a884b101d2008c01b80851d2e32b40508d0709b2343c6ab890a90bf356c25e857f0af6474c3fe44b18516337a1dec57f0af6474c7dd43bb8efe2164999428b92a2356c6aa828b0066109c25889851ab635544c6828b0066173c21383bb1092223c4c08d4b1ab635544c6828b0b9e109c47983bd02d235aa1dec57d0a1e304a145c85f1a620ef469e847f12f626346aa8d5b0afe15ec39784291302223c45b8cc31a46226c4ca828b12e50ef642f8d3d1a62217c4c68d551ab615fc2bd867f133e26a41de888b119e31b426b857f0af615842af899c911719fc4d7892c877b15fc89591df077a37044458cd0935f489c3b481b0925b0a2c6aa80930d4215fc235892c935316042be857f0af626a43b78ca5191211ac2368ca7147218dc04a8ca9014a2ad24d4c67f119d267e42a87b9111e4f7c4c0897a933b32bc55b8637012a32ac00c8a3a932b31a42478c7292e72644632485f931a356c6aa841510be25ca4c8c57d0afe15ec636848f18e9217e2c08b8510be1ee49ef8415132235142658c0e932310542c08b8510be223c2a98d4a931b356c2608cf0930b05a46b749758b0215fc4ba496d882a109c6be488ba4f2365203cc0790b0215f4209888b12d91ede2bf857b0dda353494b40458b0215fc2bd80450f6e0f3a4c0c4290aa525ee69e8d4b078e35123c1c8090f0525e62c0857d0afe315c62c848f18a925de25e8d5a87e735941f98d7c92e705a46b4495b82d2256a4b7d09b079d25b62be857b08264efa479c40f278a21649564831a5ce202683392968f071744418414f8b0215fc0a7477f881a0faa3b6d25d18c22c7424b85d510120f72289c76d0a261dfc9a188f28a271574289929b0f05259604f8d9c929f3bb42138efa920f45ac22646ffa10a16cc84286ff120d1b162c382c68cdb074c034802321ee3cf2302c1cd23b10df60348023121a095c302401b86e606340e980690036045c1be4405878649721bec26d050700dc0c08672822f0c6c4a041159aee09a2070c7a90ce9006e034802301c20454008801b1b3904560c681d300d20384011813f0cda049401b809f005103860e9818d01c206cc02580e7031d03860c68137270a074c034859927523efc07085691252054c0ac8117086e3ee444d92570b5616ec4f288e90d8a0454607859b080a0a0c1be459b80d2008c037806b0f550a0e0bf8266822f063409b938503a6166c3b580690b324ea47df80e1089e253c0378037022e136c476861d098e0a0c6074117831a04dc9c281d300d216642cd876b089e253c01b81fb032503860c681d300d2477c01c8567243e41e407085990ed604dc4a7896500d6031408b844e92cb074c0c691df0ace00e403480e10046039c784494f80d2008c21f80510f55181660581c0831b42ec0e983730c0a06324a0c14106e6372c01b860081c301a401181d30ace41e464a866d0ece1dac0a0813f006e049c09290e107da2504871859901c23aba281c69d0a05251668286d315c924ee1ba8a5c926f04ac82f46ab99d619e21a3c3751f6a0d1c3558536926701a423b492b8d7e1ac44cd48dd884e05a245dc78922e51f9645d88dc82271e4c08987e48e47052c19a4383848a1c8c12541f983f23c2a00fc383003d12861c184a085130e0c14440a187060282494c3831b851aa61c186a892370e0c48d405d8706017248fc38317e50f761c183dc89d70e0c27546618706198214bc383052d06ee1c181ba8a1b0e0c28641618706058204bc383012d24761c18eaa83070e0c0c1491987062afa487c3831e850c461c1831084ef0e0c13b490787063cea31cc3830c7123fe1c18e5091fb0e0c72245018706140247dc383197104161c181048df30e0c37c417f870605fa479c383211123c61c18df291d30e0c89b48e7870628ca3a0c3830e81238e1c1906e87c30e0c1f048dd87063fd2466c3831ba122ee1c18c7e915f0e0c643468987061a220d7c383035d001e1c180068bdf0e0c2f746038706180a3c1c3830f051dfe1c1877e8ef70e0c3bd488d8706320a3bac3830ee91db61c1876c8e070e0c3814673870619ca411c383104517761c185dc8b0f0e0c2c3458587061612257c383095d11561c1845487870e0c1e142358706) (ReplayFast.packedGroup 6 0x246d1842310b236fa044c04500d201e400380a10d1a02244ac8003122e3a5c081921f099a264421189528207001c0348e97001e021401180370792028424b86f717ee48bc9fd408981421a340228069004617541e480070112040c8658e972012436c5d191c4820701a405081030f86041c29a813383a6169a081c007020601fc04088cc820701a40118007006e02842ea83c9245e33a400786d71021022602280070efa01a400280a1094a133404485d10206108c0998d63006a2b044ba41038bf60022044c0a1099a12940118007006e01e42be857b1abe361c4ba885510a6223c42e83e5273a059c19785550aae104439a8d7d1af210ec605817e808b17ec03c8103011212940a780451991053e08185d1029e108c004414f894a0014050829f0772210c3d9814f19a2133466941338142343c2668d14820701e44ac89570ba2053c3d9884303fa257a044c5fb000a002400b840d08461744099814f0f66210c0818005011204ce0038cd119a61284666410383fa343a044c14f0f66210c0fe8d15000e12841de401780f234c2004c007012604cc3b185810332068c3ac857b182a30340b4846b08da305c50691890cd5000e2c0857f0ba210343bf8003109e0f3c4219324800b001400484a5095a005a004c57f0af60024439887f09fd01e605085d9209a001a004c0050b0215f42bf93bd07d6121c24280090b4a0f5442a8881000e02842bf857b09fa340c67c91231a2e1bcc0814017800e02848058d02800b16042be857f0952005c2438485000a05c200bc5810afe21cc3dc885110920f341e785a12135001e03c80070376337c00b80330b0215f42bf84a90112121c24281718012168c56083ce8113005c00381bb00f212a466f80330b0215fc43987b910a2212481983cc80f3001c0dd80a1089601e40b883e10b26022400b8d0f097e0a240bb8dc0800f112c03c817107c2164c2c88437092612ac00341bb8142112c03c817107c2164c0448cdf002e00cc68381e11b2a12fc1458d988113143c04481ba83c3005c68384bf014205de2ea83e1089605c42c88cdf0afa05dc616907907e505de1f0817100f202842bf85590ab6143c4be81e1185505c60b883bf002e346c2e8817710be341a0bbc17119be005c68a842500f2112c21b817682e3337c00b8489084e0f84225817708d611b40b84177877e005c1d8858118aa25e426a417187c201e42258477086e495c66f80170912109c1f081e5179a05a42bf876f18de05dc0b88aa089130efc00b857d0af6122c6e6848d0aaa223c4248488877f12dc00b4079802e0efc03c84b7897e12dc68a407999be0efc03c8cf0877f0f841df855b0ab214a400b8cdf097a103c9e28169109e210c6ba84e9097e33da274ccdf002e103c0b483e1089600cc050869d0ec61d7c2c083bb18aa31a4332846b18cd12f61f083bf0ab61564225801719be160425e8dab084e3154235886e882713a409f43bf802e337c20983bf07c2112c66f857d18c6159c1f9441387c2337c00b857d082612f4207801b154512f600b84bf1a11104e2758413097913ae25f8016897b337c00b80330b0234243e38d1a8827337c2be809518250f862bd8c1507c2337c2bd80950826006450b44b180d226f21f0c3e10af62a5a209c06908fa112a0b8ccdf02661d8c0b981711b2e104c4e0448d99be346c0b98dcc87c34874a0285610af6305400b83b119be15ec20784271b56346c2878d89185d0efe20784271b5506c60d88769077d001e00383e08917005c66f8427084a3732225ccdf002e24e4213895a8827337c00b80330f0501e66a580791a790f5e2098168877f1d9c40d42018baa19c411a85dd0c35067e8778268802f067c66f85810afa15fc2bd8017186e30e460f846d1822284c04a8a9302ef15740ac81d9031d005e00b8d0319be05dc1df8d8702e6080454643bf82ee005c681819f19be0f5c1f98069077e340c0508a8d02e235e41608520877f15f42258095152a0efc548444b8afa28541df8a1087e716042be8559152a3084609846d012a28521ebc177002e340c2be857f0af631041eb84a5091e4f346c143d78af6028400b8d0319be2a5c0b88e391af105de00b8d0319be15f42bd81770036310460a8561185e0efe2568d830a1e25b46c64177802e361c66f857d02ee07640c78159182608062148d8c82ef15f42bd88d71881005e0cf80a10b0215f42bf857b0bb2005c0bb852904020efc6208c231872261c4d5815910da36d40c783d719250efe00b92d103b2063c0ac80a10bb215f42bf8c37077e346450490788403005c29492d1014215f42bf867f040207640c78159186e346427642018cfe005c29492d1014217642be857f0af60efc6208877187105de050817b02ed0786275844b102105de68a80a11a320fca00bc01719bd040e15e8cfc802f02842ec927302f60efc4308d19094a005c0f0848d1982345468781771cde040c15f8cf8820716042be81030402122c43a8d0710ba19fc6848413278912360b983f3a7ae36fa0f0c0a102f617642c0857d0afe15ec5478a9715262a544d783d70cfe147a0cfccdf014215f42bd895912be0fcc0f0895302e62a5c0cf8a9487e702840bd921c87d71a1c081848c876717341dc428b8b9a442c9de428990124b2a0f0c17b01430a2c66f80a100764f0c050803b0782)) (q (ReplayFast.packedGroup 6 0x29c04f81af11fe09dc6ab805313e6144a0b8c057119218b44648e950b16015c940902b225613442658011002615643ed83fb0f7a05c47c58e8b12d23e6a0b8c1ad1dae25a476e41539ae2059202bc31b00ad025e00c802303fe070c390857280af05c43098ceb0c1e015c7d881531faa054c30980570d561ea46758fb1200e025c307904d02e218240ba819105960b1c131863326c106465b780710229054e30980570d561ea46758fb1012e183c826817102a613640bad0d90aed054e3098057012e05c43078609003205d4042815282eb1aac3d48ceb1f62401c00c80231a4e1acc2e28e7f02a7008c0a082b52739015e3098ceb0032008c33881530e0608c402b41538c2633ac00c8023046219c43098ceb0d8a015e0b8809702a619c4307861319d6182400c80230b8a05d402b86330e4215cc0ca93e713e601da0bac023014e259202bc0192536098c31782592012070c12080570441054e42c8140812f025c13481710c2633ac307860927a64f442bb81bb02a6238c87781e682a7006401186090c1e05c42b987210aee1da43388e3316de43bc35989030d35025e13481710c2633ac3d493d302ea15640e292812056240400a82c70322054c04b41c5919209a433e81e682eb09b41b093d127a605c430987a90d56164c464826919d6183c304801900461a242ba81750e4202440a088e7111a395c12c825f01921aa4163417182e206ee940937882e30c6c30786090032008c0b884db037617140a0823d012204ac72b813f03a6071486586d0838b0f4c47641bb8b76136c00c80230c1e024448c8699215905c69f381710032008c0a080370376020c00341bba0f6498403b41718c2605c413441778c261dac337864b02ed0696279843f0f91068e025817e83331fac3ba90ee832310d43bd418f847e061e0b48ed082ef1aac33c939113d905d611e86130c1e44c40a041718c1217544b1841711da33ac338870321dd01267ab8f7d1e7201247bb4161844e39a20a9c2e705de09020a7ca79136d04b61e5821c821f166c86f40f381621812001c00308cd031600188a2816f000c9b640a580060692044c003114d01e600188a480af376c12040458d621afc6da403fa1663b52007c37904da029c3008045018a1cf43a1856b0ac60294007837900d2008c1b8826d19ce029c0c08057007e01e42d485b510b60a4c2208fa718160af436f810e80f303141bc826d0302029c1338ce7008a01a40118c0b11fe01e412c80b7121901e61bc8371007e01a4052800f1e920a4a01fc37904ce0114062873d0ad60294007806906e215a403c803f0112011c81286ee81131be4295403f80f20de46738069004609b405380c50302061c0078057048a12bc01482670b6600fc1304079801e015c12280c506f209b40538267008a1cf43a1856b0ac601a4011825900f216a42da865511ce0af48c2808880f303140348057008a0de4133825919ce008c13680a70302061c257802900f206e405bc0b7038901e601184af00520a1451685851b09015e062837904da061c0c080a704ce339c022873d0e86029400780691006015c0798279125601e2079c21d047205841888046818b003c1bc8617204a0294022806906e215a435886b70d7e1b0472a80c515c61bba062c37904da029c02290e71caa099c35f86b1001e185c81280a500d2008c1b881550f560a4c12c80f2814b0de4136837904ce01a4011837903a643dc0538c0b029e003c05280450ad21cb40b885b30b5616ec317862b04b218c48128f1302a614a42b58743030223fc0e180c5005218e409686e302ee08840ba41778dc603e400780a5140a053c1bc83710ad2059c0bb853300da0b0c22382fb063611446018191031e08aa0c8ce811d061034745418f897e3b520bbc37903a643dc022806900461b2415e8d9c818b031423c901509c5054e78983790b66003c05280690046074c87b8c0b008a39540c887ab02a605dc5238155004a063c0188f171611063e0279039043505de1bc8a4282e301a4011837903a643dc0538c0b008a1ac435f85c502e2185c72a819108660d8c3d58b8f042e297a0b8c0690046011435886bf0b8a05c474c889b001e0de47a481d321ee029c60580a50ad21cb43a1873d100617bc0188f1502ee0af49b284e308ea1efa0bbc06900460de40e9905a82e3003c1bc804502aa0c6c4018242829f1adc022c3ab0089040e1bb81548143074c0c792d10366166c85a4089933636b4311407984f222ba022cd3f014e01141bb800f0dc901161bb82c91ffe0e9c0c3856b0302011403483710ad20294007809f04ce01e40508f370e3e1aa48db87a1011102861bb80451ffe01a42b4856b04ce003c04f8023181623fc3d08031145d02260188f1523f611e476d8b8d12a901e62dd82db056e0df46ea404586ee0c24165403f85664d9201aca45189a2a5c2a78c2e802f23fc2b940098baa1c0c2e2400380f2354405080890e02000c2f585d5008a33c400b84bf006a15fc2bd8cc50c36002427f8223007e1f14441408982820116022807999e2005c25f80350afe15ec8e983b2808b354400180510013000c6788017097e00d44a88d550a4e0eec69e4003800634da003cd9d2739001629287670ee603047ca400399e2005c00184bf05123542001cd550bf601e40028007008a02246c189130006) (q (ReplayFast.packedGroup 6 0x181c47d89450da1089e18f92b4843b1e9423e41138d8e33842fd81128437070c86288fb0e11042e72b810b245d085e228845f11ee484a109c4a5234226d2103c67d0c62243a036c5d50231015e3bc806d089d014602880568407050458e8dcb006e3672100c05b191507fe2f5811883fb199c3ea8f7483f7286c627829b17b507ae29c897f1509079668884d883c300c422c41c5809e2a7c00091648377294480a41b1946a05020d7c5ed023106b6059809c834f15640d841a38b6616ac08c419f825646ca0ccc5dd0231061e0c3818b8bae49cc0a041878bae21840099123030e046489885b30bce062c3498d348317234c2eb8187023219c42ee85e7226221840099273224609a45b8833e830f175c4308013224609b41348187078619bc18e8fb6830f1dcc19f80591fce1a4a0b6cbcf08ae27f2096c12d006105761829002820b0b2c164810505ca0ae2077c0ef07de14f429d8c1a81df304c0778c468233186c024861481fb00ec9ee40018c9a03a417482fb009209bc9408e6302723f140c3818b1ada004c015803705760c240fd9335050a1b340558199000239c400c80fd01ff130478740fd89ea136426d85291e063b9c75c80ff02321f5c3d987f520ea080c26e8c8d03d500060ae82290002384470182a71c3d00061dc884d0fbe210c3fa87b30002237473d4001a1f2208400080fd01fe05b47748eb30bca081c83a41999daa383c7718ee51cd60a74767418b8092006429a41878092193448880ed806e09b2074c0e90f3a1ea4338876900920164326818708de17b465880ed22fa15b40a09281162e44d48bb818b005600dc13682bf033212940cf8445191e2af20cfc4dd1512106c77286f1076a3b520ccd2810032196c40e84dd151213bc20d891513f626545e1899713322884546882b235631920c3c0e90ce20504940818b006e38bc0c3418b8c9a012448840e981d20b1c02480590c9a1754880874481d303a4076c579028103a6326858720da012402c80190046084c0a09281112204a492e8535027e06ac0ef88ab226a1064177800903860d0c9e9872b01d2465428840e9a5022dcc8e28a890fd624542628c0e813b052c052882d066d016618f80590c0e012407486d915ca23ec89a907b1ace0272074c0590c1a181c024864d050223ec5438259063101663d1911c801b0d5c6004005800a4a3c77e400580b2001433f800d030d016634e845100b1001634e8005030e3bec77884151c2500368ef84cb25023bd47778ef9001a3bea02cc00523be135c034805880bb247c1344059a4e616c401c805d181643c409f81dd00b24a041c4847d204a49cc2d885ab23be00e41ff849500522bcc027806b00ee292c387405d80b2023c13440599dee384c77883d71da1001601c9123209a464c07485ad0b620b2c02c89a50486017416384d701e604341f6802900fe0014700848f119a148480885bd1ded0016163810d005203cc00290bd24021b42002c00520363f8202ed12301d20b2c02c89a5048641342d885ad007221644d3818b01e601fc163837506c201740ef847d0ae6406c076419584461ccc01841918a0e301a0c7c0490401060604a816882ff1cc4771408d836602320bbc37327a2339c053868a82eb1cf43a181c282e3012433b4157a0aa4312099c93314a104be0639176822b025430240f3834e354a04fc06900460b642f58fd2812f012412240918b0600c202cd29b009a068a003c00700923d3c18e8006802b11cc157801b2739001e18f80150032008c383866f000e0c7c239801b00324a6c4488140800f3abc0a08037000d01563f884bb1d01005e3bd82c8802b148c00a8019002e491c2358b42802f148c00a87a30032008c1c484730b5e1a5c21f860d224603cc0a0870111e20f0c26d84d90e422bc400b401580320154865801d002a0dcc5579277013e2dac097405580aa1e8c04b805901221c141608de881230154024889124a5016602a87a3012e390400c802300b201243528891028202443bd8701059101663d180551c8219d202ac05900324a6c02a88ff0f4605fc0289193028244fc185802301260e242398dfd07b60454164877b02ae1c9c28b8e3d0bb504560a087a300321c042d740f3806e433a04fc0490e021eec0a040978ee21b5c14b40918616050202bc04b089d014e5ab80f3142d012602981df009204ac2d340498092014c00d88c924c2006404883850aca05a45e68c1b141a30445468c13181a02cc27040538092184c55e804924c2184c9bc818f047e08f472b8b9080930c6c029804900ae183c30481412502106c26286710cde238c0cf40538092015c30786092256024420d84c5028204ac338866f033209a2024c0570c1e184c3048019004641340bb80490122014c865831b028208f443d8e971cae098c4f68ba30ce208bc330877b2159014e0248091025604ca024d3790032008c11f803712ca0064307904d02ee012402b860910f63a5c13189ed0ce2238c1b28771012e3c5a024c0570c1e1824111801900461ea474a8171209a05dc33c88c90b26014c83c85592536432c84987db013e0c6c9bc825d1d3608f4471877b09463b8c7688049081a3b6204fc60f02e241343d4805320f23a540bb86790b26007a029c01902e21ea4307904d02ee19e44648e950b261824048801f004606040c581150936) (ReplayFast.packedGroup 6 0x1ed430e807700b6083c0f7405b83da11f407580e3014622a495c8d1d00b6211211cc71f06d21d2a107c23b253a083c1368267034608e46ea421f86760c8c00c8049001e4f4c17c82e5226217b42ea929b043e0eb61ba8a6c85cb0be419181a30cde006401183ad05ca063c39f8199a1da06621d6d3d305f20cac19181a30cde1ed41ba826716e23752195c00f065d0be69e9800f0032012417c8140864719bc00c80230092001c4788293843a050200fc1df003d025e4c78096851b0c7c49d428b8a8e08fa12dd313265908fe0e78322845f1e2c2a2832a845702541a4421b86e6080e17d820284031d543ae866a83ff08348fd41ef85163b6a0f0c3ad0b850756018870e82bf057c76f41b39c4a006478a417b8bae07fa0a9c1d3024e3a8c03788e0823b09341f440a98d1e188c433909f0079025e22e90868013002437e806c8027025c0098676812f19dc18d80a8802711cc07087a9223a077c875817b027a4f8c01880970f520384323911d2036006c7e280191b4e004c0499193070a3a9a009c2691a6a004c126901b0cee11cc07081df0f52006c00c8023078237fc85d8f3d11fa096c0f040a988e6077c00d8019055e14d400a803923be19cc1c28152810f021c047844e811709548d2913308e619ea041c1b3237101563f880551efd011e054804701161df4034839f0106006c149939c810702a4023808b0efa01a401192810036077c2908b1701ca4e7474b8e9b088a020c08e8477089e179c3278ac70c6a4ee4368411d93da0f42045c01b065d011e0548069250208ac11e811d03aa10bc8fd808b008e1dac9dc93110872245411741d584d211dc0f781d502d1022e08e81a3015208ac134823d03be47ec69a808f010e022c100411d815208ac134823f03be01a401187a50c22182c146821b11f61b4c877811c851b182c134862b158d08ae115861c8403113c411844483df11dc1008eda823b492c762811d08ee2c5c22740a996820f3401b88d1108e01a40f785d51db60a3411e823f0cb23a440548293a6164032146c84711a23b6c0f785ab079a00dc1e5928100d21eec149921b1fa20a320f7c3cd0efa211c4688edb079a00dc03481ef1d2202a4985807683df211c4688edb079a00dc03481ef00e60a4c9c48e6283df0f34041823f00d207bc9ce43cd8796211c94083cd047a38cc1348f59011e18c48fd8d34879b211c94083cb1c66105c1e68069088a2f2c30e82af25ca4ed21e6c3cb108e01a49408e3317960abc1fe921b0eb6106a1e5c06908be05a44238eda87931e8c5cb436586ca46b21e1c529069e453213ec0491b9e09f21dfc0492759092612491a8856b01a401182b4848f20f412387d323e10ef6402886b04e50eee5ed8357153508067ac85c283ab3d6413440e781ce11cc061805904ce095402491fb226234b416440e78002039c8b5904681cf0164898906d234a012469682c90187175432680592262411c061826d01ce2dc20ccc33b08e6003c136801901fa099c72181a30f3a06642ea87b503aa01c46ea875323f60804164419983460664898871f23f637521dac01900461bec35243b386360c5c14c43b18aa23c8a1d5ca071ee90e9e02f80d8857f1dcc3ce8617057e1d221d1c1c706ff0254144437786e2003c1bb437d83a63a6a1bbcb070a8a2c0400d837194aa0dc42a88b0686e30ddc1b88b0086ef14a487643718a8e29521b2d32b22b90d8e3c5837f2421024611180908407074c101435980362f5a1a4c551265a0d5c8e843479dc608cc6f8433980b201da0cfc159033d06260e9813d0cda029c0c4429d9d4211ca09dc29d0a6d043e18d810e824f049c09d427f802209fa197c0690d4d0c6602485f28017002c754431180d2008a185c169184d0bbe1d188ee85cf162c29842e58baa0f7207acb1d01e905860b08e6a85b718dc2a58cb711890a7e62f91fa853b1b841a342978a8a4352101c685040508163c58204852311dc76d428588fa3b6a08dc2910235013636a804d21e104c693986d508e60abc2d585d90262014208dc28502d23b6c0c3811a816b05a405a428588a20d3406685d708a20a5c00c921310c2192c226801105090a5e0c5829111ca0332148c04901990a1600c89931f5903360b4811b1db619dc034845f0fc6046ca03938500362a341cf806902d23b6c0c584d10ab243c44a38c77023e289c5f48c8106b20334155411b831605a40a0927323be16a42ec8947058e0b2c0348a27069e0a8402f845102d22c5c14b8be9039a0a4441e88350fa6209484380dd111231740ce8b670cae398c1429133023609341988bc6852f0e7c7e2847c852305a491891530f1a31ec2b28c808517114414884528317062c1454291a802117a145d0d10e150a2631b88ba84eb12fc736418f8cde063a123c0b1039a1e5c9188291106a17ec4028857048d092632087cd0fa620144618275049219aa140c09513e109de1c991570b7d097e23d825e840f081c4b1425fa02a3b6a103c41b040e131212ec1a31a690916104824084734d041b083488463012412542218526092c12085ed044108ae528821d838a01a410e822a845f3b8c7078ed91daa2c34475422b80d20c7c0e28bcb055e08ac35c9389153e2c5c1428d34845701a418f9069150e197429a82c705961dec19c8268838b0c7c134860d009207144c480690a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc1269201149e01ae14a882880cf03a433b84510c9a409402c865b13fa25744b08bdb17ba2f5c0338b870ada2c5c53e917723562eb2033c0e9059a39749d28029a49a471200ec023003a00a45a08077053227f40358b8700ce07ec3c783b3105e2eb458b82b50472071c0a5807917ae06fc16a8bdd013b0dd449582ca80f301dc4178bad03be039403c820d013a1a3c4338140813b1de431e8657179e07bc97680b317ba09c45e940798a0e219c120406796820a6418e8b41003a02745d689fd0052019c007801b06b22f740df81cf0e2a05a431b82971d5a0d3c34e82ca80cf2d0400e809d175a01ac5c389fd00ee00a411c81c70296029403c83552266019c5e78bd3016618fc5bf8bdd0f1209c203ccb41053201dc03c820d014a0964011827e814b2d040d88298813b2d04417807680f32d0414c929f16820a6418e834680d72d0403b829904120ebc1838346805300745a08bd8803b008c1c586dd053200740e6829b0476082c035819718a21e3438a802901260344052882d104a209c3e9883511b2054403c824d184a02cc03581cd06f6008c2fe8b99137202740dd8a99070e035a03ccc25016607341bd91e7035a26e403c81bb0c7a035c818805f1d490296068801d05360e2c14c86dd004602940c086510caa06648f38ac713710666835827b033106b61aa91e7173226e436782dc83031b741c5801d053600a4068823b041601ac0cb8c5103022c5c81841818e2a0934131833305420b0a0a8c1ff143e44cc4dc825904c61ab416540a58716007411d820b0536065c628871500d61b740a88337049a44cc61280b30dba0e2c068801d0476082c14d806b032e314438a8151066e0934899923f054207343c68391107a0dec05281b718760b0c2908373189240542a0823882a3034400e829b071608ec105806b0296054454c8c4906e64b2423e8faa82a3007414d838b0476082c0a581511532310c090c37308d103461c58fec8053007414d819718a21e341c5823b041601ac0e682450472034417d826900520e42068c38b048a08e40c0801d0536065c628823b041608f438a806b039a0a6436e837b035a2e64068809d049a09a204ec14b0e2a468c04e882d02421fa461d92390a423122068c38b048a08e40c0801d0536065c628823b04160a6436e802301a202cc0be8c251892195c3478662835b082450f91e705e23094126811f035909161c582b7053106060c0801c836f007414d838b05321b7409082451731065e1c58299036e0e2c0078239003a0a640cb828e80d70d4c1a88c51001e2a62014c24d1ff100761c5829906360ad40b486dd07160a6441789f1063617f416f8a190472007404990cb051228741ba828f05721ac4165401d84d21b741c5825700460a6441789f106360c3c00e802900d64f4c50e430f8636466215bc31b06e6054a035c31b0bfa0e2c011824d04b2468c4128835265a366c035929f041a09fe3568a3c80d7182c56582b71fbd007600e806b0c4641ac13f42df83a2072450b801b136d0b760338c3a851f0dd418d82c2832f0e2c0fd829b0dba0a641228b990d9626e40e6828f052a0a8442083750636082c0a58351278e20e441a82df103e209409082dd032e1fe412683551f51091618785fc847b0a841a8814b247e20b43f488f502d108ee1b0849d0db9082e5d6829b177906660238242817b0c6c0248b4100ee19348128b4100ee193402480e1168201dc05e808b8c9a01241b0808a817b02f45a080770c9a0124011817108e6031c8fd820b0d1e0dcc12580ed0b9502f60b88049168201dc1d7864d08a208f4347924d017a23e429c80f903e20b540cc40f9975a2efc17f8b80817b2d0403b83af0496008c73680050d6a1a044338c0b01f2129401a8245017a2dcc24c823b1ded02f62528577017909166bf89e681f303e487c8eec847b2d0419c41b186de0d7c11e8077048a06c21b7c04925f50d7e0248347808e09020ddc45103750aa672b849f05510d165d983a885f311cc2b98f34805f00bc1dc41b5836a00d2176c3471e610b961828ffa835f175c0d7422b84962c12114c457239d03fe11480ff1ce106160b4818504da09a41608b8d09721c942404185830a0b940b482fb04da29249e893d306c209a4160807100d20c6c52c8aef16362b7c4e581c90353052c115418585ca05a417d822304da29249e893d306c209a4160867d00e22e6c03488c90aee0dbc0d4818517a10b960f3816884c30b1c17686d0804b00946074249913609a211dd31d0ae108e654c89b7053629f2107c2b30e3e377443341ef80d211dca0341ed9b3602540cccf6d14f9056e07e826c82b31e5c05882488233253c70940eb8162224c30283bd1069038e1bb8b0e81872c5c226409fa5f603ac16080490e0217540ad809f03a648743d790e71caa448c0ac81190f963a7c474409f8e020b0415e80eb02b6175402487cb0346027c08c85eb01c6099c67380c304c1038e0d18069197e0d141ff80e3069a16f410b8f1e81c7061c071826c82b7012438082c10eda12942ea81190bce17ac898815b01d63f5415e8fc500d221ec5b88077101d056e024806903a6063414193d0820f3c8c1cc40eb8d820b0402487010eda0662071c4d5197e438c083815a814703a403b405b90820da413685ed047224243a8871f0b5614ac013835f118e) (ReplayFast.packedGroup 6 0x2545e64081a51a4bb2037c0a300de0bec02d801d20e201241c1920080df002c17d805b0cb6262c00e80a500de02dc049801d0092406c0058edb00b604d4371865b13160bec9009051219a042c21e84370102409432186e9036a0c2c05d86f302b902de0058edb0cb6262c05281350dc601249009051219a10f421b90250dd206d47c8830a814b395c10881350dc6416400d90df00de166c76d81a5021a0a7200ec05b06fa02dc02d82fb003a4d0405f90590542002c05e82f3014a1e4c2c489a318a5029605b805b05f600749a080bf017a052c1a8905905420064044800b246220d44128331049a02944dd8fad2269029605b805b05f600749a080bf20b20a841a8814b003202240059231106a2094198824d1cae1ddc134401d816e027400e830314990076068805b02520bec0628a25013a02dc0528451189604fc0e9808b18a61e741ba86c11486157c00e81e481a302745b940c5950602dc02d812905f6437c05e809d0b1200640448095216a03141b885471cb1031602d800b136602fc29b82ad06c22ae205fcadd06062efa05eca5506062a6a05bc05b02520bec8788bd717b64e94052805b17ae2a0c17d8fd9240232548f281d3028207d43ee93d305f1029600c8067014627f41a68dd68147027403480a30112029462584611831029604e80a3060606ca051c09d00d201e422f409d813a016a050c3810651027609482fb21e102264e38303143501e6228817080b730140348d9b00b601e40448451013a23e43cf8b9108c6115c4dc8b930092425a04ec45108ca116c4dc8b9300921e7484b408980f2016c044800f1ed902260508167011201e402d80691b36008c60282fb00162e440f6827d13724eac4d980f9108202940ac809c81430dd403c408980f2016c60285290112040c7b64089972201e42a3854d11f21594112407980d2366c02d81f101120274058800b00f23db48d6883d0fa60bec5c881ed1ce6035204ed07316b501e602d80691b36006c47c809d00f211845c8409d980a0bec0e9812700d2008c04e80a1021d027600d88f90156028a044c2fb013a417c04e805b00d2366c04489b9003623e42328079180a0bec0e98127004602860928922813b016c04489b900d2366c05e805b011226e40348d9b013a2a6c84c8b90813b016c03480a103da2e42044c05b180a002c024864d0cee038422888f90112022c17f800d14e9022e00583bb18022a6a044cc05009219dc228805b05f601e432692df03a6021e0348023199d016e0348d9b0046301417d805b167a02740f880b717b2012432680e111f2022c53e81d30112049c05580b3021e33cc89a8bcf024a2c8c04388670461022e5ec80490cee114432680e112ba25848d5808b175902f62318b90816f016c59e882f00d2366c04e81f1016e01dc53e80f906fe2e4205bc09d00b62cf45ed80690046301417d835903a6022409380ab19e64e9204ecc0500b62cf405b809d17b102de0248cb2813b196c02d8b3d00d2366c60282fb00162e442318291018e0272044c0691b3607c46028b91039e002c044405b80d2366c602800b0162016c1ac800f039e07c45c88089845e024c15b405b980a016c5ec8069004609f453e80691b3601dc602805b17b201240588bdb170e1b2c180800b03e21e1c05e8bd7251a2f3c322808917aa0e141128b910d3e153c0b681ed016e036c5d687cd0e52058c4028273049a0d2a05eca7d03e2002c0348d9b016248445c840a380d2366c0e7800b012608bc5c8405b8c82016c1ac801b0146003c0348d9b17b6002c6f286f32149028e0348d9b039e19040058e9903e210045c8405b80d2366c53e80a3175a0d8402d81f10c3e2e42044c713029a0222051c00b060201a46cd8b8717b61b2c3c7864100ee29f40a580890e2a2f7417d837501463f8c11240a380d2366c3208bdb0f1e2e1c3658301001601dc53e814b01121c5c5ea839d09f623e2044c0b10112031440682d311bd016e60282fb014a01a4011827d275a090416285d500b502860348d9b180a008c17d800b05fe02841a780a314ea0d5c1a881f1170209f44dc80a502b2210459440a580d2008c442820f21b9028e050834f040502863c980691b360734602800b072620f43e982f501b101e660282fb0016006c0a980a1078623e203bc1c7039a29f2035c0b101662d3a033c00b1db500a618f818a803b01a48ef85650261002e034801d1f8a002c033801d00ee193405e806b04da06241848b7100f240940144079a5364cd2014c01d00ee1934005805900d602f40c48b7103e6019c184802880d70dcc03b801d00b2002c033864d017a0c241ba8b7103e645ac89a8263014606bc014c0e1005201e4035893081470614033400b80ce007403b864d017a02fc29a8e631222000401c874f01da0164070924d04d24714526800b04f224a4160878101fe350427a4067803a01dc05e8067208e41ec0dc824d04aa0294051803120be1162051c0a30039029603b801d0c9a03a48124079803a02f450b8b01052a2f5a033c067003a01dc32680e901c101ae00e80bd180a02940358a1d136e096c509406b852a073458289e915fa4c4c9e3406780ee007402c80bd01d2019c03c802900d62932014ce5d0051029600e80bd15a20a544f54079803a02f4074867708a2193481280590ada2c5c0a0913522ee)) (q (ReplayFast.packedGroup 6 0x6450e81cd166620f43e9817108a203e2024c049249a406c035878d01da014c070896b0c7a03c41a7801b02e2114417b806b0716017400c800b136e03ac53340f18092493480d805312d64a34076806b0f1a0bdc1c5805d0032002c1c78835100a03c49e88269136e299c547824d1f8d03c60248053249a406c4b5817101da01ac3c684510032024c0858373136e45ec533405381da01ac3c6817108a20bdc1c5805d0032002c078809301f6040c4178053021a0c6c7b040538016014a086c45100163f6c39a8ee2820701ac3c680ed01e2024c07d817108a20bdc1c5805d0016042c1a98103176d042e0058ed282073f245dd40fb82e2114417b806b0716017400c800b069e0dcc1c789b7107a1f4c07cc3a7077d03c60b884510092493418c82f700d60e2c02e800b04da4f44134834f06c22a6c54b824d229a13e40788035232a2a4a076c06b02e2114417b838b00ba00640058357235a150441e80ed142e0ec460a40ed801601ac8d68835104a05c42288049249a406c17b838b00ba0064070896b0c7a03b4049826d04d20d8412691a305022eda076c3570f1a03b4506917b169903b600582ab235a20d4402883d03920d5c3c6855106920ec44d9819d13b228544f8811d04e501ae18c9261022e29f400c89fd179a02545ee85510092002c0b8901b249a1144076834f06c20d8c5d68bd702964a344b5806b0fcd03b60248117003221ec9d640db839e0d6403b40b780163daa04ec09d1cea02cc04e8a5108a2006c54c80691432002c5ec80b718a203e48d680ed107902de146809c816701a422f80b6813b036c54c80b3013a2f62059c0fb073e313c0598aeb1861036e06d8c4e81f70c5c18f8bd9189e040c06dc0b31862006c57540cb80d2117c14240b38166211c07d80b31892002c9648eda816702cc2b28c5081674e045ec801b153202cc621800b0a7a305c0e482ab06ca0d5c20a901e8167305c059855927524c7c00d80db17b102ce07d8c492592032c05941039532027604e8c1681f701a450c40f9869e1d847e540ed8762305a06dc09d1531035e67780cc81ab002c7b840d196022ba488289e92299022e5ed808b1895020601b864b003205c489d4033802a013432580330102012400380370fba33b2040c1c50065009626a8024809b114c239806680670f2400ac34d0f5200540268081030e19d412181df27c604fa00ac39f0066005402480d0802b11ac00c8015055e0354074821d04b90356019839f01a349346f4805c806711ac00c865b01a2012400a82af043a068c1fe8e3102d23d8c7b58e211ece00cc1db40d188d611441cf87a90cb6493433a8de91ebe191c0058f651ec63dac7b480c704461bd445888ad109622d47ee8e211fa21ce47b340c78016006402f8ddf00622c1457c8ae917ea271a062ca0d181a2f345a690f30c8a2052020c04101f61ec205fc4cb24fd02ee0348534816f01a4059c00b05090276034838b02ce002c04e8c4908be2ec42a383511f963f6c5de813b00b502769d58069143202541c581670016027405b83511f962ef409d805b0c0a02c405940b7813a4eac0348a19012a002c8bd917901672d6405980bb184902766278069143202540e4838b001602740f08b33016e02ec41e8b0316b21f4c05882f501a902ee1c5807900d2286404a93ab0392002c05d819d069231442b28c310a9a26cc8f18bbc817701a450c8095001602ec75f805f23f6408470040b780d228640ef93ab189e0e2c1118303016e031c05f819d028e02ec67d82b0817f01a450c80950392002c1a48c510aca30c42a689b310822ef205ec095045102ee005921b182e114408a40b7989e2f640e4800b06062ccc41c881f044618749d5803103e630f405b82eb238a30ec1708309173102de5ec830300d2286405b806914322d640588bd90016268475f40b7812a305a044c1cd0162091c1c9407980b60bec03c8f5b00de016c03c805d0c3a022432b900f02520bec86f826f05a244cc8fd9177037a093412c82151e2a293c20583ac811301a402e800b04bd01e6037806900ba002c02f80790112006c12f408980d201740448bdb15d227f45ec8bcf00ee27ba044c06900ba016c17d800b014602249d581cd017a129c05f8351072620f43e99087086101e602d849100de016c17d8079268202dc05d91e51fb2016c8f280b705f6002c05180bf126e02f41a88a2f229a0c0c2a18c32817701bc17d8079126e02dc02d82fb268201a402e905108fe02ec4fe8bd914fa2f545d681bf0a1502ee05b800b014602fc05e835117622a0a05bce5b160101e632b80c700d2017402d82fb10ca3d2a037c2fb00b6082402e8241008e0eba02ec05b05f60074037807900ba1a449d38b5a80bb01e402e801d00b61a545ab40a595362a4c27c8a9680f3007403c805d00de24d4052805d00b601bc00e81cd0162162400580b7246220f43e980dd00be0efa05bc1cd0b120d3c1df805f11121f4444b80b70b1e14a45b981551486028205bc0490cb6262c13e924d02ee201a052c05d00de006441440818092447202ec01b03be016c094801d0092196c4c5801905f61a04926868b123a0172037c01d00b60bec72b82110dc60124040858900de178c00c89fd20e22cf405880490dc6395c108808117ae196c4c5800b014a29f405b93b1047d02de53e801913fa) (ReplayFast.packedGroup 6 0xa020c32f1bc21d9401a82631d9239ac02a8eb100861a740168ee30c4a07a404981bb1daa00fc1d0802f016a3b64206807d00073c949998a8d1086213c0208bb500c2071c03d82a508ba000a05ad2950a2a18a4202402f9daa0e8434e8de1007e3ac477185cf0c4a07a476e8683005e20043f681f710263b640c884d916a100be76a8de1109600ba02ac5fb1dc6189429482fb03e645946459335046e09bc76782cd0ff64bd44198819102e21e43ff881304a2093c76c916f00ea227c25a850f1db900fe0b0814509923b9201ac32f04c60d3c01a80ef007e05640dd803b00ea084c7718edf1bc23b247358ed91d9607a401683a508222a34607816f02d6015477285cf0e5e0fc431d8509116640d4427804104a609445da842f25561914405882d016a03dc19a4055805a3b240f4809f099e00c477085f51dba3b5c08084df05dd00fe02a803f1dbe3b8c7648ed5084618945468c0f20ba382426d8549013e076c28240ef806a03bc76f805506e2414c58440ef806a0cbc13181590376040c1b88a8d05823b8c6f08ee51cd63b2c2e7872f005a40bc09881c71242249403f8075012605ac020815d1db6000c562913325be44d4077876b21d50576228858d270a2c2a081cedf006b0cbc0b480350582040c0ac815f224605740b18b03155e2c143768f2e82c7197c796415fa246057a081c2c1006a05a419787650206057c84883092669040e26d84b914b2040c0e382fb06c20dac8088adf15de06a458d403582d20cbc1b88035013e0bb42118411128605640b18304806b0dac0b48371065e098c808803502b2448c17683050822058e1198dea806b05a41b880ff09b62e6c01a8163226a1ea47e0406986223e3a00cc0690031053e034814e818b01a406241bd80d2429a0adc06902b506ee034859683730c44433400986220022054c311015106de0348216816b01a405a41b180d208820abc31102ad06be03481ea81fb01a407e4045862201120d6c0690505069e034887a834b01a41c441a180d217c20cfc0690b310666034882a819301a4064419786223a820c5c0691f05060618886ae82ef0c443134171862236720b6c3111f5d059e034897e82c701a44ee415980d24fd20a9c3111c95054618882d8829b01a45e4414780d2432a0a1c311181504d603489d4826301a44e4412f86221712096c069136104a603489da824b01a44eb411d80d2278208dc06913f904560348a1c821f01a44e3410d80d22762085c069142d040e03489ca81f701a451140f980d22732078c06913c503be034847881db192c2ca40eb9626295c58a82ab15d903a65218c0e819b046c02380cc817b002c6fb408b843e17ca035d01b0259007600e830901d900761be801c8047002c6fa401d861a00745eb8a7d00461f4444b808b0b1201aa045c04900ce1b6418980ee80d72f6c65a8fd9274a47945ea4023803a29f4011805f06120502011c06913fa002c7ba8bcc803b0c244a08049071601ac373801d0f2602f4011800b00ce01a48b4917d01d607cc15081cd166620f441a87d3100a20940458b01152e03c407c8c2311b62d5c07489a081f30734005864b182a0254302819d069231343ce85b703862eec38883510e45022e235808a81e3002c54b8f75182901ae05e802300ce012403580ef800e1e8c149870c81db00547ad406b825201aa05ec02300d21b6409480eb017a01ae0358c4a81d704a40358a16817b2504024838b0db20074011800b00ce07340458b3308d620f460a8a970fa602967398f74811704a4026806b83be00540a1402386122504005808b1fb614a4011858b00ce01ac05e91c30dc60d3c0528bb1157902f603585290f3a162c8b4917d057e070c38e88d50a5a0b9c90084fb25863d4435e811b09b5022e011838b0092019c17d801d00d70c8c49740238046086c03487990032162c0058fc900d62af4011812900164b5c034879900323f6c29785291f92012490087dd11ae304a011c023001601a43cc8019001a162c1c58049003a022c7ed84f9006a34a48f28a9280470e2c00580690f3200640118d29229a2414194402380d60bec033800b00d21e6400c800d0092162c011821b01d61b6405e40eb8716002c06882fd14e902f63d1870d15ca1834303866f0e4208d2035c067000e01a43cc80190b160e2c0058fdb1f9214a403588d7061501ae0058fdb0a5e3f246094019943a006407580bd00ce294403540bd81d602f417d803324a502f660d80eb000e11440e6801900160e5441e87d3017a3134077853f1fb6311c61a832d054502f60058983003630a405e8a9c81d701241c5801d003203ac0768c47003603be60d800b189a01ac95740ed81d6314c024838b003a0064005801b189a01ac27d8fdb137e30d4294819e81d7306c0e6800b00920e2c00e8395107a1f4c00c8a9d017a30a407580ed0a520a8c2a6859d251a11ac61a88e5034e387473b40ed8016306c54e809513662f041b080eb039a002c024838b003a0e5441a88051072207c5838cbf25c2415c1508b5d049a068478d8b9c81d7002c0e68c1b00920e2c00e8395107a1f4c54e80bd1852192c04a80ef13662f04075812f16b903ae00c91a908a20d34035ca1d1836118462640538b923c02024c0190632012450e805301264f4454e80951835014e18c82f718a601ac1c5805d0016))) (q (q (ReplayFast.packedGroup 6 0xe46078abd09b6136427384e50e820b2a002c01f006e000458b80f3151a05a400a804d0c9600cc015805f000e196c004867708a2004431085b32526208c0ee8bcd004a00147368c1513a63f6c78e81731c6900960248001162e03cc00885b32526208c0ee8033000e0092008c00100660054026864b001200442fb85f9157900767e28ad2802301240008b1701e64a4c41181dd0066017c0038011003a009656981d704d9007613a80048023303c3618150801317ac0d180088003007c01b80390092171c05d8001009a004400e803f088624a4020804307fe4ae428d8024808716cc2d583f50c620b0415e80f502c9010607f8c0f191a139c26c80df09ca115201fc0490b8e007c01b80390022007418f803f0346027c06f80ff181d00fe01f84510002004418f8ce1238a2af201fc01f006e00e40008011063e3f145e68a8d02d20bec60a8fdb13a614a455e8025181e136c36081b4803b0c7c00e801100020134325803f08a202648848041008630647e28011179a0bec0b4907f106e232c00f8a8d000200dc01c84fb181e0cec27380191c0e1a743fb8113232a304a021c00100223052020c0010022163460a403f9f8a00445e6816900020bec60a8fdb0a523f140088bcd003e2a340b48001009a04dc17d80370072274c55e8025181e13c427281b50166136a00ec0491f8a00445e681690002013432582fb00be06dc227875301560c7c020801d163e194a00ec16918f62d9407d4011803e00dc01c800703ce000402681370272007c01b8039000e002c00881c50346177a008c00b00020134024813702723f1417d801f006e00e400880070cee114421d801d01c6081c0484001800200fa020cbcd02622b140588b65167e2c141468b10807f012446487a9003e00dc01c80110b8e001c070911d2746002c03584488003232400381c5034609b4000803e806f0124039804f1f8a002c01b86770062114402180410cee114492680491f8a005423580e119460bec0634043806e19dc228804900e6013c05d8e6700163f14025805f000e326c02187a9002a11ac87589290926007426280c4808719dc22880311f8a0124020cb970f3a034201bc04900e6013c0058fc50f76171c00381c5250200dc036809f0c9217a400a804d00a2030c042818f0e3214544b14037800e07140d192810092002c3dd85c7122a00dc033841b069a06dc06f8c0e806f01240208007038a068c1368073009e02ec733803708d600fe01f8268806f19c43378049008201cc0258929000e07140d1928100161eec2e3804d00a2023495c90fb006d010600381c503464a0402480730016171c00a804d0c96014410f8037800e3af406f84c3017d001e0248007006e171c241801f80d22502003c01f00a60194338866f2246001c0a0809f0116012463081a3008211ac7e88003059201a40a390bb22d601f487581df008617045f04041828201a40a0800300a6019400381a30092318400f86710cde448c0a0809f0116099c073800b0592375448a841f0686070c85b8c9f013630d200fc14100a6027c03291230ce219bc00f800301ce11ac83c882f268e051c00b92010a19007e0a0800300a601940a0809f224619c4337804120f2051c00f850c8083014c03280070282027c89181a304ce3754673804918c219c4337808b08e601c426d84d90592107c1a083430386015c85b81ab0082327a032cfc50282000c032401997ba31343cc801880cb002c029814100ea0d340458065013e19e43c28ed300ee00645ee407782fe3b92032c0670c96002c9a8934d029e0d5c7694053828201a43b2805300060c247e2808b00ca00c40a0806900a63f14045804913d101960248219223a469419440538282000c03b814100a63f1417d808b0092002c03d40538282000c06a8053017a0c2418f8fc50116024c02487a900364a3403e81df0eca0f7c88e82190bc2002c11680b7070a04f4075811f0092196c1808af700ca2c1c52a87ef15fd02de16785b8810b002c768402380163882002c00500163d8a002c0051de602dc01180852502002c06b4085807203340428926819b03347784085810a05c2066c407019900160028022819314a42a180e8817f258c60740b58c16066a059c4550301028e2a68f2281030e2c051407f839a036a03ec01b003d01ee0d9870e80ef0424769407580d2006c059406980d2074c18d93d1035a0632034c31f00d20dcc3d7819301163f1417d801b001601d40338189009a06943ee87770106068c0ea407586e611443d781930036013404090ba80d30dcc0aa402f82ce14e401781ae80c341240ce823e80ab19540344043820a0702020d3d1014e050c0e081a31baa0acc0cb801b009900fe09b81390c061efc064833d125100d631b8a73117a1b6a017c1cd096100b6017879f00060e7435b86b1005a022ca0390ed06120cac37f873d22d600d4280844f126500d60228932805f1b0435b8b73005b003c045801f0165000e1b9831b0016000c17d836106d60dd457b810f14aa2c1c56e8ae900ee06a2001c00305823b92001ce6b04c61d94001802d03763b5415382bb1d9d00b6770803100fe024416682e3207a3b3a001cee30d3a0cbc73582631d9200d43b28055008201d40428ed90006448c0174003874a378475880431cd600b431281e9012602fc76a803f081a) (ReplayFast.packedGroup 6 0x4200ac0751281001e00a801b000e017c00080170236000c53e8bd1006a1e945288029179a007430f8b3c803b077c5e6801d0c6e40848b5865700a900d600a8bd1000e017c5ed902109ee2f4a00ac01b002e00d4001801514f900d6003805f0002005c00192530026010c01a8bcd008a18dc8008591200500d6000800700be494c5ed801b14fa002c00b80030236077c574840326222f542288bcd003a00d430f90bb1d360d3c1948b3d0e4e09544348f6e800f01940058001002e2f3402280070bf6046c001807f0f1218dc04b8bcf00d2491c53e80951eea187c1d1855100c501a60008007179a005c001863702361e24032800b00fe025c5e785fb008a2f442a5801b14fa02547ba861f0746018e3e787d3167a2eb443188cb11860954215866907ce1d7414385030e6d001e0008bcd008a0194003800b002e046c001807f0c6e018c3338a7d1186491c3e9883317a2036406e854b081e06748ad812117a901960218001002e006c08d8003001629f45e68063808a18dc0fe40158aa22f32003c007001600545e64007800e002c6fc4007800e001497f87a503be2ba418f8029218a07e407987e4800f2ba4003804300263c2a022c463023500b60a581231799009e1ae87f28043018405680af019e04440314019812a0a2a00bc019005a15a400b837502b5005e876855b0aca01141ba856521da303c00c8309063644a418f855b0f3e15a428e874b004e005c38d8021028e0ffc00983f905ca1e9c3768ab0808b2e344fd8375059100663e090ed280e00642c9801d008a104c0ba402d805a4f4a02ac8870fc1010601480548007002c000811500ba313400d81df00062f743cb8065008201a403592ff00522e7417e8b0701ca01b40dc8071065202245ae805580aa02a2038c1571bb901b6032814080d70174626800317ba0104034806500021e5c00d81150016314c02d8303160e01e45ae80a1011101a62288a5101010106020800317ba04540008971107a1f4c032805d189a006c54e800b014a306a032c001063e314c03285ff06362c1a033c0951eea181405680af019e018a032c00b0082000c5ee811500020bec4b8883b117e0174626801b153a44e44d6820118522d74899824d04aa2e9c5e04003800201945838067064a314c2ff86a300ba31343d6801b153a04540058c1b012a000c88a406780ba0e7c62640418082306a032c05d232e313202ec58b00b3002c0044003800638aa02bc6371dc5014e9298005044d0006000809c80a300040de404f80022c0a026c00104ed012e00081b0809300044e14047800204ca021c0010dd50106000818a807f0004263403d8002341201dc001179500e600092fa806f00049d0403380020532018c0010c3100be0008b46805700045bd4025800203c2011c001166d007e0008b74803b000449940198002211c3a3855b04c900567718019003a005470784211db610540118019003e009477280b91db219fc76b4025878e3b62011c5d92516006200ad2870029007e770801d830e3b6c21091231c1d006600c81871db6108420e91231c51006600c803b1936005200cce0f08523b7a00ac015000200ec06583c110c2000c2d585ad01fa159c72a90e703b241e426b819f0382422c3b5815307b2020a00ac001128e1c2c00a8039058e2c5c0038b050486032c430801921e100563858947002900662d688c104c1005687f822a8027000430e40098002032a003d2810329001602380018032007400f8049000e09b400080690026192c81280150016232433b84511f8a0d3c134824d0cb60c241b08b2700620ddc0d0800500110056000801500920c2414f401f800e007400a81e680330004003801d002a00640c284c4803300540038187003100767e2800704da0d3c134824d179a05a400082fb27a24f4c1b08a8d08e20e3441a88251836468c5db40198016102200ac015000300040a04015803a178c00a801d01da007c94682fb000e01a4011802500560064136800b005e0d3c1b08033006e2f5c083810a806f002c4a68363023500ce53e894d152d00ae00a801d0c964092012c5290546404436092908047002c1858c15179a2a341ba80c91fb5007e00a801d251a192c003801f08a203b4034902504da09a40118577058201c2011c0070016258c185401f8cee007600e81870002001c136802306ea007a011c0070079007e00382490046012400a801f18c20fdc0bb8015013e00742358187003e068c003826d004a037c25c8c0f030a258a012c43b01be060a011c007003a09b400f81870ce2005421b846b013e192c0e18269011e226c19f85150a320ba427984d316e5007e00a864b000e0ed402c8966803b005400e87a32095007600a80010c9600740bd8906803b001c00a8067003a012463080690002192c0d1809f22d603fc226819900e233fc26d84d904d615cc3a684e50e8100764648015800e1a82002d14d14a60d8c57a4001800e007c01b80390002001408c8fc5000200cc02e40118a8e0eaa004ca5b01f22c843ec8ae0800b00040198015157a001400f8a8d02d2000400a804d0c96001c09580091cda030c09f84510046077460a81731fb62f32004c005000200cc9008049003900160028001002a007c01b80390012129425c856f0aee1e741ba8e5e8013001400f803700020054026864b0066)) (q (ReplayFast.packedGroup 5 0x3e0ef80e50082034a006c01500720034007801f06b6078a007c01b1679003600d801d001a0d3c0078125005e1e54022837906d229940168010801f007c1ad800d801e003400e400f803a006c00780191695003e00a803905ae0074021800e803b005401c801b168a009c00f401b802a00e400d831b004600941ba8fe30042006c0118025001e012400e8a6b071600dc49e893f023a00043cb801516a200ac6fd813b16560bfc4b8883d0fd21f4c5b184630a9a019c0a4811102f100ae010801b001e0124000811d071600dc00e8a6b16a20734026883d16c6118c0514023803600840078049023a000400e80228037005c00d8a670006043400090991699003e5bb800f008900960228b78804301745a68025002a00e418e8021023a006c3d2828d094a43ac023816d016a15d429081df024e021c1f180c08043000414d8009004200960298b508043009400084630536073400a803905b60d4c00881df004100961468002804729ac84c8b6280330dd4024801880430c9c07280710372050200fc025008a005401c8011232e0db40128b79023a007c53583a316c500460088045166a00cc09a802300222cec0158021165900ae0088045166a00548cb80388023004459c801700922cd2008c011051a2cea008cb31004600ac59a8135002a00e40058011022e298a015c01716764e2c01580338036298a015cb2d004604d4010d09916610066450800f821a0054015894912960094019804b16a2003c5378b670a8611943ca80951132008400c404b802a00e40258a6f06f215ac0aa404b802a00e4025834f06363f8a025c02500662d240158be716cd01260248045002a00e418d87c08093011436084fb16a10116006800280870034012836d14e2005401c80271676052c086879106420e5c1a7812316d1009600a839b007100360068043004a04a2021c1cb03a204b41b68124804b0034012859f113a20fc021812d16820034092800b2359010e00a8039001a00942cf8895119618dc2a28373062a049439d81350086074c15b8367024e0b0c0538ab28087005418d8038801b003400ec015022e00e2006ca67003a05a4230809502fa0034021829b002a00e45a08b2d06360d840d381408087008c00a803906c2069c136876507022d0418d804a801b118400a800d00222d04017401188c21e2c0089211019e02bc04a854900c2073c102889510c618dc1a2842d1a261ff200ac2231682016400b810d000e000400a8b4d16ba4264533403980ba2b2400b8acd009e002c02b8ac4805300a49409252806b18dc00140298bae4a0401c8048803b162c004400780ba001c5eb4011839e) (q (ReplayFast.packedGroup 3 0x2c18d8ee100063b44121824b03e6017c5a08001001a016c3208e9b0de6077c3cd8bdb00a22052001c003001200f400785d5007604bc2f5809f002a00a400586e71cd63b547688eb11dae12fc53d8edd0012003c04f80151cea1aec57d82a90965000e0048e75000e002c735800f0d6e000c35d9253063e02ec1e28ed11daa281454584bf1dba2bec41084b30f860d5c0eb8ed2801f0c7c029828d0006002473a8007001639ac77282cb058e1c2c1b082a100523b5484184c910420bcc5dc400980120014515400980160c74121800903be049c007400d80de003200ac5ed0baa00c2008c00b0002002477180170069) (ReplayFast.packedGroup 0 0x180010026002c7708011007d000618d8141000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30414 : (runProg 6 (evenMask 217) (s30414,get4 s30414 0) p30414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h74 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R Z7830 u118 118),(R u1 Z3 1)⟩,⟨Z938,Z4852,Z938,Z938⟩,⟨Z1923,Z5747,Z1923,Z1923⟩,⟨(R Z2668 u36 36),Z6868,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3729,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),Z5141,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2084,(R Z5816 u102 102),Z2084,Z2084⟩,⟨(R u49 Z2914 49),(R (R Z7085 u74 74) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R (R Z5273 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z6127 u74 74),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3112,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3112,Z3112⟩⟩,⟨⟨Z706,(R (R Z4566 u36 36) u100 100),Z706,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5588 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6543,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7528 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z4869 u102 102),Z969,Z969⟩,⟨Z1940,(R (R Z5763 u36 36) u100 100),Z1940,Z1940⟩,⟨Z2700,(R Z6947 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z284,Z3767,Z284,Z284⟩,⟨Z1235,(R Z5159 u102 102),Z1235,Z1235⟩,⟨Z2134,Z5847,Z2134,Z2134⟩,⟨Z2986,(R Z7136 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R Z4217 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1437 76),Z5309,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2343,(R (R Z6174 u18 18) u82 82),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R (R Z7275 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4630,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),Z6604,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R Z7563 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4893,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2015,(R (R Z5779 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u63 Z2815 63),Z6994,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1327 90),Z5211,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2152 44),(R Z5959 u74 74),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3010 90),(R (R Z7184 u18 18) u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4356,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1490,Z5457,Z1490,Z1490⟩,⟨Z2360,(R (R Z6207 u18 18) u82 82),Z2360,Z2360⟩,⟨Z3213,Z7333,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z755 79),Z4767,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5671 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z6663,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7689,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3668,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1075,Z5072,Z1075,Z1075⟩,⟨Z2045,(R Z5796 u102 102),Z2045,Z2045⟩,⟨Z2875,Z7031,Z2875,Z2875⟩⟩,⟨⟨Z380,Z3875,Z380,Z380⟩,⟨Z1366,Z5254,Z1366,Z1366⟩,⟨(R u44 Z2193 44),Z6063,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3062 127),(R (R (R Z7212 u18 18) u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4515 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5474 u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2381,Z6260,Z2381,Z2381⟩,⟨(R u63 Z3241 63),(R Z7501 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4809,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R Z5718 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2598 49),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3428,(R Z7757 u118 118),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,Z4857,Z948,Z948⟩,⟨Z1928,Z5751,Z1928,Z1928⟩,⟨Z2680,(R Z6893 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,Z5146,Z1187,Z1187⟩,⟨Z2107,Z5823,Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R (R Z7092 u74 74) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5278 u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2303,(R Z6139 u74 74),Z2303,Z2303⟩,⟨(R Z3120 u108 108),(R (R Z7253 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z713,(R (R Z4576 u36 36) u100 100),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5599 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6559,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7536 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z977,Z4876,Z977,Z977⟩,⟨Z1944,(R (R Z5767 u36 36) u100 100),Z1944,Z1944⟩,⟨(R u113 Z2738 113),(R Z6955 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3793,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1259 u26 26),(R Z5164 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2138 44),Z5856,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2991 u26 26),(R (R Z7161 u74 74) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4238,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R (R Z5433 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2348,(R (R Z6184 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4668,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5636,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6622 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z7634,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),Z4901,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2025,(R (R Z5783 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u127 Z2837 127),(R Z6999 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3843,Z349,Z349⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),Z5218,(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨Z2156,Z5991,Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R (R (R Z7188 u18 18) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4361,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1496,Z5462,Z1496,Z1496⟩,⟨Z2364,(R (R Z6218 u18 18) u82 82),Z2364,Z2364⟩,⟨(R Z3224 u118 118),Z7344,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4775 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z6691,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R Z7716 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3684,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5093 u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2055 u36 36),(R Z5801 u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2883,(R (R (R Z7037 u18 18) u74 74) u82 82),Z2883,Z2883⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨Z1375,(R (R Z5258 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨(R u44 Z3074 44),(R (R Z7218 u18 18) u82 82),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z676,Z4541,Z676,Z676⟩,⟨(R u86 Z1535 86),(R Z5480 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2390,(R Z6363 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R Z7509 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4826,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R Z5723 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2622 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7765,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z952,(R (R Z4861 u36 36) u100 100),Z952,Z952⟩,⟨Z1932,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1932,Z1932⟩,⟨Z2688,(R (R Z6904 u18 18) u82 82),Z2688,Z2688⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨Z1191,(R (R Z5150 u36 36) u100 100),Z1191,Z1191⟩,⟨Z2112,Z5827,Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R Z7112 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z466,(R (R Z4152 u36 36) u100 100),Z466,Z466⟩,⟨Z1429,(R Z5284 u102 102),Z1429,Z1429⟩,⟨Z2327,(R Z6148 u74 74),Z2327,Z2327⟩,⟨Z3124,(R (R Z7262 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4582 u36 36) u100 100),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1629,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1629,Z1629⟩,⟨Z2494,Z6568,Z2494,Z2494⟩,⟨(R u63 Z3270 63),(R Z7542 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3601,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,Z4883,Z988,Z988⟩,⟨Z1978,(R (R Z5771 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z6974,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3799,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),Z5176,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2144,Z5860,Z2144,Z2144⟩,⟨(R u90 Z2998 90),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4244,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1468,(R Z5445 u102 102),Z1468,Z1468⟩,⟨Z2352,(R (R Z6195 u18 18) u82 82),Z2352,Z2352⟩,⟨Z3195,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4753,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5660,Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6631,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z7646,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),Z5061,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2030,(R (R Z5787 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z7009,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z363,Z3856,Z363,Z363⟩,⟨Z1344,(R (R Z5237 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2179,Z6007,Z2179,Z2179⟩,⟨Z3042,(R (R (R Z7203 u18 18) u82 82) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z634 15),Z4438,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5466 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2368,(R (R Z6223 u18 18) u82 82),Z2368,Z2368⟩,⟨(R Z3228 u118 118),Z7426,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z768 15),Z4782,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1788 u36 36),(R (R Z5710 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2547 49),(R Z6704 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,Z7741,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3697,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1130,Z5101,Z1130,Z1130⟩,⟨Z2076,(R Z5805 u102 102),Z2076,Z2076⟩,⟨Z2902,(R (R (R Z7043 u18 18) u74 74) u82 82),Z2902,Z2902⟩⟩,⟨⟨(R Z402 u88 88),Z3886,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨(R Z2240 u108 108),(R (R (R Z6103 u18 18) u74 74) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),(R (R Z7230 u18 18) u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z688,Z4545,Z688,Z688⟩,⟨Z1542,Z5496,Z1542,Z1542⟩,⟨Z2397,Z6424,Z2397,Z2397⟩,⟨(R u127 Z3253 127),(R Z7519 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4839 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,Z5730,Z1896,Z1896⟩,⟨(R u113 Z2633 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,(R Z7774 u118 118),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R (R Z4865 u36 36) u100 100),Z964,Z964⟩,⟨Z1936,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1936,Z1936⟩,⟨(R Z2696 u100 100),(R (R Z6913 u18 18) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z272 u22 22),Z3762,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1201,(R (R Z5154 u36 36) u100 100),Z1201,Z1201⟩,⟨Z2122,Z5840,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7131 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4210,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1433 90),Z5296,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2338,(R Z6160 u74 74),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4595 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1654 u88 88),(R (R Z5614 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2502 u108 108),Z6591,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3274 63),(R Z7554 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z4889,Z1004,Z1004⟩,⟨Z2006,(R (R Z5775 u36 36) u100 100),Z2006,Z2006⟩,⟨(R Z2776 u22 22),Z6984,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3817,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,Z5180,Z1287,Z1287⟩,⟨(R u44 Z2148 44),Z5869,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3006 90),(R (R Z7178 u18 18) u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4330 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1478,Z5452,Z1478,Z1478⟩,⟨Z2356,(R (R Z6200 u18 18) u82 82),Z2356,Z2356⟩,⟨Z3200,(R Z7310 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R Z4759 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),(R (R Z5665 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2533 113),(R Z6647 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R Z7665 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),Z5066,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2038,(R Z5791 u102 102),Z2038,Z2038⟩,⟨Z2855,Z7015,Z2855,Z2855⟩⟩,⟨⟨Z376,Z3866,Z376,Z376⟩,⟨Z1361,Z5246,Z1361,Z1361⟩,⟨(R (R Z2186 u74 74) u108 108),Z6026,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4498,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5470 u36 36) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2375,(R (R Z6230 u18 18) u82 82),Z2375,Z2375⟩,⟨(R u63 Z3235 63),(R Z7493 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4803 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1809,(R (R Z5714 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2575 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3415,Z7747,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3704,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,Z5125,Z1167,Z1167⟩,⟨(R Z2080 u102 102),(R Z5810 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R (R Z7050 u18 18) u74 74) u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,⟨Z1393,(R (R Z5269 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u44 Z2248 44),(R Z6119 u74 74),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3101,(R (R Z7235 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨Z693,(R (R (R Z4556 u36 36) u100 100) u102 102),Z693,Z693⟩,⟨(R u86 Z1546 86),Z5505,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2401,Z6495,Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z7523 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z925,Z4847,Z925,Z925⟩,⟨(R Z1918 u102 102),Z5736,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2645,(R Z6796 u88 88),Z2645,Z2645⟩,⟨Z3505,(R Z7813 u118 118),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z7849 u118 118),(R u1 Z4 1)⟩,⟨Z940,Z4853,Z940,Z940⟩,⟨Z1925,Z5748,Z1925,Z1925⟩,⟨(R Z2670 u36 36),(R (R (R Z6884 u18 18) u74 74) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3732,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),Z5143,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2096,Z5817,Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R (R Z7087 u74 74) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,(R (R Z5274 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z6131 u74 74),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3115,(R (R Z7248 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨Z707,(R (R Z4568 u36 36) u100 100),Z707,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5589 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6547,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z4872 u102 102),Z970,Z970⟩,⟨Z1941,(R (R Z5764 u36 36) u100 100),Z1941,Z1941⟩,⟨(R u49 Z2706 49),(R Z6949 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3771,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1248,(R Z5160 u102 102),Z1248,Z1248⟩,⟨Z2135,Z5849,Z2135,Z2135⟩,⟨(R Z2988 u26 26),(R Z7146 u74 74),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4218 u102 102),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1438,Z5310,Z1438,Z1438⟩,⟨Z2344,(R (R Z6175 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R (R (R Z7276 u18 18) u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4634,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5623 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6607,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),(R Z7565 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4898,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2016,(R (R Z5780 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u63 Z2824 63),Z6995,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R (R Z1335 u74 74) u82 82) 90),(R (R Z5212 u36 36) u100 100),(R u90 (R (R Z1335 u74 74) u82 82) 90),(R u90 (R (R Z1335 u74 74) u82 82) 90)⟩,⟨Z2153,(R (R Z5962 u18 18) u82 82),Z2153,Z2153⟩,⟨(R u90 Z3011 90),(R (R Z7185 u18 18) u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4357,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1491,Z5458,Z1491,Z1491⟩,⟨Z2361,(R (R Z6210 u18 18) u82 82),Z2361,Z2361⟩,⟨Z3215,Z7336,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z757 79),Z4769,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5673 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z6664,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z7695 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3672,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u86 Z1110 86),Z5090,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2046,(R Z5797 u102 102),Z2046,Z2046⟩,⟨Z2878,(R Z7032 u118 118),Z2878,Z2878⟩⟩,⟨⟨Z383,Z3878,Z383,Z383⟩,⟨Z1369,Z5255,Z1369,Z1369⟩,⟨(R u44 Z2199 44),Z6064,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7213 u18 18) u82 82) u88 88) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4516 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),(R Z5477 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2384,Z6279,Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R Z7502 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4810,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),(R Z5719 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2609 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3451,Z7758,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z949,Z4858,Z949,Z949⟩,⟨Z1929,Z5752,Z1929,Z1929⟩,⟨Z2682,(R (R Z6899 u74 74) u118 118),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3742,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1188,Z5147,Z1188,Z1188⟩,⟨Z2108,Z5824,Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R (R (R Z7093 u74 74) u88 88) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1424 90),(R Z5281 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2318,(R Z6143 u74 74),Z2318,Z2318⟩,⟨(R Z3121 u108 108),(R (R Z7254 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z717,(R (R Z4578 u36 36) u100 100),Z717,Z717⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨Z2454,Z6560,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z35,Z35⟩,⟨Z979,Z4879,Z979,Z979⟩,⟨Z1948,(R (R Z5768 u36 36) u100 100),Z1948,Z1948⟩,⟨(R u113 Z2739 113),(R Z6956 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3794,Z300,Z300⟩,⟨(R Z1260 u26 26),Z5166,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2139 44),Z5857,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2992,(R Z7167 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4241,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,Z5439,Z1452,Z1452⟩,⟨Z2349,(R (R Z6186 u18 18) u82 82),Z2349,Z2349⟩,⟨Z3175,(R (R Z7287 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5639,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6623 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z7636,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4902,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2027,(R (R Z5784 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u127 Z2840 127),Z7000,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨(R u90 (R (R Z1340 u74 74) u82 82) 90),Z5219,(R u90 (R (R Z1340 u74 74) u82 82) 90),(R u90 (R (R Z1340 u74 74) u82 82) 90)⟩,⟨Z2167,Z5995,Z2167,Z2167⟩,⟨(R u63 Z3025 63),(R (R Z7194 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4363,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,Z5463,Z1497,Z1497⟩,⟨Z2365,(R (R Z6219 u18 18) u82 82),Z2365,Z2365⟩,⟨(R Z3225 u118 118),Z7346,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),Z4777,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1782,Z5694,Z1782,Z1782⟩,⟨(R u49 Z2543 49),Z6692,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z7730 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3686,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5098,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2064,(R Z5802 u102 102),Z2064,Z2064⟩,⟨Z2884,(R (R (R (R Z7039 u18 18) u74 74) u82 82) u88 88),Z2884,Z2884⟩⟩,⟨⟨Z394,Z3882,Z394,Z394⟩,⟨Z1376,(R Z5259 u102 102),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R Z6095 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3075,(R (R Z7224 u18 18) u82 82),Z3075,Z3075⟩⟩,⟨⟨Z678,Z4542,Z678,Z678⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5484,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2393,(R Z6371 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3250 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4828 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1892,(R Z5724 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2623 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R Z7766 u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R (R Z4862 u36 36) u100 100),Z960,Z960⟩,⟨Z1933,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1933,Z1933⟩,⟨Z2691,(R (R Z6905 u18 18) u82 82),Z2691,Z2691⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1192,(R (R Z5151 u36 36) u100 100),Z1192,Z1192⟩,⟨Z2113,Z5833,Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R Z7114 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4158,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u76 Z1430 76),Z5287,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2328,(R Z6154 u74 74),Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4584 u36 36) u100 100),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1630,(R (R Z5609 u36 36) u100 100),Z1630,Z1630⟩,⟨Z2495,Z6576,Z2495,Z2495⟩,⟨(R u63 Z3271 63),(R Z7543 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z4885,Z989,Z989⟩,⟨Z2001,(R (R Z5772 u36 36) u100 100),Z2001,Z2001⟩,⟨(R Z2750 u118 118),Z6975,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),Z5177,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2145,Z5861,Z2145,Z2145⟩,⟨(R u90 Z3001 90),(R (R Z7175 u18 18) u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4250,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,Z5447,Z1469,Z1469⟩,⟨Z2353,(R (R Z6196 u18 18) u82 82),Z2353,Z2353⟩,⟨Z3196,(R (R Z7291 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4756,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1733 u36 36),Z5661,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2530 113),Z6632,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7648,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z5062,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2032,(R (R Z5788 u36 36) u100 100),Z2032,Z2032⟩,⟨(R u127 Z2849 127),Z7010,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z369,Z3860,Z369,Z369⟩,⟨Z1349,(R Z5238 u102 102),Z1349,Z1349⟩,⟨(R Z2183 u108 108),Z6015,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3045 127),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4454,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R (R Z5467 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2369,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2369,Z2369⟩,⟨(R Z3229 u118 118),Z7427,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4783,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1789 u36 36),(R (R Z5711 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2549 49),Z6708,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,Z7742,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3699,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1153,Z5116,Z1153,Z1153⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5806 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2906 u118 118),(R (R (R Z7044 u18 18) u74 74) u82 82),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3978,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨Z2241,(R (R (R Z6104 u18 18) u74 74) u82 82),Z2241,Z2241⟩,⟨(R u44 Z3091 44),(R (R Z7231 u18 18) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z689,Z4547,Z689,Z689⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5499,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2398 u102 102),Z6428,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z917,Z4841,Z917,Z917⟩,⟨Z1897,Z5733,Z1897,Z1897⟩,⟨(R u113 Z2634 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z7801 u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z965,(R (R Z4866 u36 36) u100 100),Z965,Z965⟩,⟨Z1937,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1937,Z1937⟩,⟨(R Z2697 u100 100),(R (R Z6914 u18 18) u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨Z1202,(R (R Z5155 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2130,Z5841,Z2130,Z2130⟩,⟨Z2961,(R Z7133 u74 74),Z2961,Z2961⟩⟩,⟨⟨(R Z484 u26 26),Z4212,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5297,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2339,(R (R Z6163 u74 74) u118 118),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4606 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,(R (R Z5615 u36 36) u100 100),Z1655,Z1655⟩,⟨(R Z2503 u108 108),Z6592,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3291 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z4890,Z1005,Z1005⟩,⟨Z2007,(R (R Z5776 u36 36) u100 100),Z2007,Z2007⟩,⟨(R Z2778 u22 22),(R Z6990 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1315 90),Z5183,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2149 44),Z5915,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z3007 90),(R (R Z7179 u18 18) u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z4331 u36 36) u100 100),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1479,Z5453,Z1479,Z1479⟩,⟨Z2357,(R (R Z6202 u18 18) u82 82),Z2357,Z2357⟩,⟨Z3201,(R Z7312 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z752 79),Z4762,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1737,(R (R Z5668 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2534 113),(R Z6648 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z7671 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z5069,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2039,(R Z5793 u102 102),Z2039,Z2039⟩,⟨Z2859,Z7018,Z2859,Z2859⟩⟩,⟨⟨Z377,Z3868,Z377,Z377⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6032 u74 74),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z7208 u18 18) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),(R (R Z5471 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2377,(R (R Z6231 u18 18) u82 82),Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R Z7494 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4804 u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1810,(R (R Z5715 u36 36) u100 100),Z1810,Z1810⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6717 u88 88),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3417,Z7750,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3706,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1168,(R (R Z5128 u36 36) u100 100),Z1168,Z1168⟩,⟨(R Z2081 u100 100),(R Z5812 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2910 u88 88),(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4002,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R (R Z5270 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u44 Z2254 44),(R Z6120 u74 74),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3106,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3106,Z3106⟩⟩,⟨⟨Z694,(R (R Z4560 u36 36) u100 100),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5506,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6519,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7524 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z926,Z4848,Z926,Z926⟩,⟨(R Z1919 u102 102),Z5737,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2647,(R Z6800 u88 88),Z2647,Z2647⟩,⟨Z3514,(R Z7815 u118 118),Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7850,(R u1 Z5 1)⟩,⟨Z941,Z4855,Z941,Z941⟩,⟨Z1926,Z5749,Z1926,Z1926⟩,⟨(R Z2671 u36 36),(R (R Z6887 u74 74) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),Z5144,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2104,Z5819,Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z7088 u74 74) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5275 u36 36) u100 100),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R Z6132 u74 74),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R Z3118 u108 108),(R (R Z7249 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z711,(R (R Z4572 u36 36) u100 100),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5591,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6548,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z7530 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z975,(R Z4873 u102 102),Z975,Z975⟩,⟨Z1942,(R (R Z5765 u36 36) u100 100),Z1942,Z1942⟩,⟨(R u49 Z2707 49),(R Z6951 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3773,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1251,(R Z5161 u102 102),Z1251,Z1251⟩,⟨Z2136,Z5853,Z2136,Z2136⟩,⟨(R Z2989 u26 26),(R (R Z7150 u74 74) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4219 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z5311,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,(R (R (R Z6178 u18 18) u82 82) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R (R Z7277 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4638,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5624 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),Z6615,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4899,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2022,(R (R Z5781 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z6997,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1337 u74 74) 90),(R Z5213 u102 102),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨Z2154,(R (R Z5963 u18 18) u82 82),Z2154,Z2154⟩,⟨Z3012,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4359,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1494,Z5460,Z1494,Z1494⟩,⟨Z2362,(R (R Z6211 u18 18) u82 82),Z2362,Z2362⟩,⟨Z3219,Z7340,Z3219,Z3219⟩⟩,⟨⟨Z758,Z4773,Z758,Z758⟩,⟨(R Z1762 u100 100),(R Z5676 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6667 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7710 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3680,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5091,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2050,(R Z5798 u102 102),Z2050,Z2050⟩,⟨Z2881,(R Z7034 u118 118),Z2881,Z2881⟩⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,⟨Z1370,Z5256,Z1370,Z1370⟩,⟨Z2229,Z6072,Z2229,Z2229⟩,⟨Z3068,(R (R (R Z7214 u18 18) u82 82) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z669,Z4538,Z669,Z669⟩,⟨(R u90 Z1533 90),(R Z5478 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2386,Z6311,Z2386,Z2386⟩,⟨(R u63 Z3247 63),(R Z7503 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4811,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,(R Z5721 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,Z7763,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,(R (R (R Z4859 u36 36) u100 100) u102 102),Z950,Z950⟩,⟨Z1930,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1930,Z1930⟩,⟨Z2684,(R (R Z6901 u18 18) u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3745,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1189,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1189,Z1189⟩,⟨Z2109,Z5825,Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R (R Z7094 u74 74) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4046,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),(R Z5282 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2319,(R Z6144 u74 74),Z2319,Z2319⟩,⟨(R Z3122 u108 108),(R (R (R Z7255 u18 18) u82 82) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4580 u36 36) u100 100),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1627,Z5604,Z1627,Z1627⟩,⟨(R u44 Z2465 44),(R Z6563 u118 118),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3268 63),(R Z7539 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z4881,Z980,Z980⟩,⟨Z1950,(R (R Z5769 u36 36) u100 100),Z1950,Z1950⟩,⟨(R u113 Z2743 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3795,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1262 90),Z5173,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2140 44),Z5858,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z2995 90),(R Z7169 u74 74),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4242,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,Z5443,Z1464,Z1464⟩,⟨Z2350,(R (R Z6190 u18 18) u82 82),Z2350,Z2350⟩,⟨Z3177,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5653 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6624 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),Z7644,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z4903,Z1023,Z1023⟩,⟨Z2028,(R (R Z5785 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u127 Z2841 127),Z7001,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z357,Z3848,Z357,Z357⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨Z2168,Z5999,Z2168,Z2168⟩,⟨(R u63 Z3036 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4364,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1499,Z1499⟩,⟨Z2366,(R (R Z6220 u18 18) u82 82),Z2366,Z2366⟩,⟨Z3226,(R Z7404 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z766 15),Z4780,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5708 u36 36) u100 100) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2544 49),(R Z6695 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,Z7733,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3690,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5099,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2065,(R Z5803 u102 102),Z2065,Z2065⟩,⟨Z2885,(R (R (R Z7041 u18 18) u74 74) u82 82),Z2885,Z2885⟩⟩,⟨⟨Z397,Z3884,Z397,Z397⟩,⟨Z1381,Z5260,Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R Z6096 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3085 44),(R (R Z7228 u18 18) u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z682,Z4543,Z682,Z682⟩,⟨(R u90 Z1538 90),Z5486,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2395 u102 102),(R Z6375 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3251 127),(R Z7511 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4837,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,Z5726,Z1893,Z1893⟩,⟨(R u113 Z2624 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z7767,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z4863 u36 36) u100 100),Z961,Z961⟩,⟨Z1934,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1934,Z1934⟩,⟨(R Z2694 u100 100),(R (R Z6907 u18 18) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z262,Z3759,Z262,Z262⟩,⟨Z1199,(R (R Z5152 u36 36) u100 100),Z1199,Z1199⟩,⟨Z2116,Z5835,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R Z7117 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4196,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u90 Z1431 90),Z5291,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2329,(R Z6155 u74 74),Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R (R Z7265 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4588 u36 36) u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1631,(R (R Z5610 u36 36) u100 100),Z1631,Z1631⟩,⟨Z2496,Z6579,Z2496,Z2496⟩,⟨(R u63 Z3272 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z4886,Z990,Z990⟩,⟨Z2002,(R (R Z5773 u36 36) u100 100),Z2002,Z2002⟩,⟨Z2755,(R Z6980 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),Z5178,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2146,Z5862,Z2146,Z2146⟩,⟨Z3002,(R (R Z7176 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),Z4328,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5450,Z1470,Z1470⟩,⟨Z2354,(R (R Z6198 u18 18) u82 82),Z2354,Z2354⟩,⟨Z3197,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1734 u36 36),Z5662,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2531 113),Z6639,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z7650 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),(R (R Z5063 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2033,(R Z5789 u102 102),Z2033,Z2033⟩,⟨(R u127 Z2850 127),Z7012,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z374,Z3861,Z374,Z374⟩,⟨Z1355,Z5240,Z1355,Z1355⟩,⟨(R (R Z2184 u74 74) u108 108),Z6018,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u127 Z3049 127),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4476 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R (R Z5468 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2370,(R (R (R Z6227 u18 18) u82 82) u118 118),Z2370,Z2370⟩,⟨(R u63 Z3232 63),Z7437,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4801,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1791,(R (R Z5712 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2569 113),(R Z6710 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,Z7744,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z194,Z3701,Z194,Z194⟩,⟨Z1154,(R (R Z5117 u36 36) u100 100),Z1154,Z1154⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5807 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z7045 u18 18) u74 74) u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z404 u88 88),Z3982,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1390,Z5267,Z1390,Z1390⟩,⟨(R u44 Z2243 44),(R Z6108 u74 74),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3093,(R (R Z7232 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z690,Z4548,Z690,Z690⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5503,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2399 u102 102),Z6440,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3255 127),(R Z7521 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z922,Z4842,Z922,Z922⟩,⟨Z1911,Z5734,Z1911,Z1911⟩,⟨(R u113 Z2635 113),(R Z6794 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7806 u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R Z4867 u36 36) u100 100),Z966,Z966⟩,⟨Z1938,(R (R Z5761 u36 36) u100 100),Z1938,Z1938⟩,⟨(R Z2698 u100 100),(R (R (R Z6915 u18 18) u82 82) u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u86 Z276 86),Z3764,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1203 u22 22),(R (R Z5156 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2131,Z5842,Z2131,Z2131⟩,⟨Z2965,(R Z7134 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4214 u36 36) u100 100),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1435 90),Z5299,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2341,(R Z6168 u74 74),Z2341,Z2341⟩,⟨(R u127 Z3153 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4613 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),(R (R Z5616 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2504,Z6600,Z2504,Z2504⟩,⟨(R u127 Z3292 127),(R Z7556 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3618,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1006,Z4891,Z1006,Z1006⟩,⟨Z2009,(R (R Z5777 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2806,Z6992,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3827,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1318 90),Z5186,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2150 44),Z5939,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3008,(R (R Z7180 u18 18) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4353,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1481,(R (R Z5454 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2358,(R (R Z6203 u18 18) u82 82),Z2358,Z2358⟩,⟨Z3209,(R Z7313 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),Z4764,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1758,(R (R Z5669 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2535 113),Z6652,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z7674,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3665,Z139,Z139⟩,⟨(R u86 Z1058 86),Z5070,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2040,(R Z5794 u102 102),Z2040,Z2040⟩,⟨Z2871,(R Z7020 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z378,Z3873,Z378,Z378⟩,⟨Z1363,(R (R Z5248 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2189,(R (R Z6034 u18 18) u82 82),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4513 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1528 86),(R (R Z5472 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2378,(R (R Z6232 u18 18) u82 82),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z7495 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4806,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1812 u100 100),(R (R Z5716 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,(R (R (R Z6731 u18 18) u74 74) u82 82),Z2594,Z2594⟩,⟨Z3418,(R Z7752 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3725,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R (R Z5138 u36 36) u100 100),Z1171,Z1171⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5813 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R (R Z7052 u18 18) u74 74) u82 82),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z4006,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1399,(R (R Z5271 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6123 u74 74),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3108,(R (R Z7237 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z695,(R (R Z4562 u36 36) u100 100),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5507,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6539,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7525 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z935,(R (R Z4849 u36 36) u100 100),Z935,Z935⟩,⟨(R Z1920 u102 102),Z5739,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2662,Z6855,Z2662,Z2662⟩,⟨Z3517,(R Z7817 u118 118),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,Z4856,Z943,Z943⟩,⟨Z1927,Z5750,Z1927,Z1927⟩,⟨Z2678,(R Z6891 u74 74),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5145,Z1181,Z1181⟩,⟨Z2105,Z5820,Z2105,Z2105⟩,⟨(R u49 Z2932 49),(R (R Z7091 u74 74) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4038,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1422 90),(R (R Z5276 u36 36) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2295,(R Z6135 u74 74),Z2295,Z2295⟩,⟨Z3119,(R (R Z7250 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z712,(R (R Z4574 u36 36) u100 100),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5598 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6555,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7531 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z4874 u102 102),Z976,Z976⟩,⟨Z1943,(R (R Z5766 u36 36) u100 100),Z1943,Z1943⟩,⟨(R u49 Z2719 49),(R Z6952 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3774,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1254,(R Z5163 u102 102),Z1254,Z1254⟩,⟨(R u44 Z2137 44),Z5854,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2990 u26 26),(R Z7159 u74 74),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4234,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1440 76),Z5312,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2347,(R (R Z6182 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4646,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5626,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z7581,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1020 u82 82),Z4900,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2024,(R (R Z5782 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2834 127),Z6998,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R (R Z1338 u74 74) u82 82) 90),Z5215,(R u90 (R (R Z1338 u74 74) u82 82) 90),(R u90 (R (R Z1338 u74 74) u82 82) 90)⟩,⟨Z2155,(R Z5975 u88 88),Z2155,Z2155⟩,⟨Z3018,(R (R Z7187 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z618,Z4360,Z618,Z618⟩,⟨Z1495,Z5461,Z1495,Z1495⟩,⟨Z2363,(R (R Z6212 u18 18) u82 82),Z2363,Z2363⟩,⟨Z3222,(R Z7341 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4774 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1763 u102 102),(R Z5678 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨Z3372,Z7715,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3682,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5092 u36 36) u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2051 u36 36),(R Z5799 u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2882,(R Z7036 u118 118),Z2882,Z2882⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨Z1371,Z5257,Z1371,Z1371⟩,⟨Z2230,Z6087,Z2230,Z2230⟩,⟨Z3071,(R (R Z7217 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z671,Z4540,Z671,Z671⟩,⟨(R u86 Z1534 86),(R Z5479 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2387,Z6346,Z2387,Z2387⟩,⟨(R u127 Z3248 127),(R Z7504 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4812,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5722 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2621 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,(R Z7764 u118 118),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z951,(R (R Z4860 u36 36) u100 100),Z951,Z951⟩,⟨Z1931,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1931,Z1931⟩,⟨Z2686,(R (R (R Z6903 u18 18) u82 82) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,(R (R Z5149 u36 36) u100 100),Z1190,Z1190⟩,⟨Z2110,Z5826,Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z7108 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z455 u74 74),Z4122,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u76 Z1428 76),(R Z5283 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2326,(R Z6147 u74 74),Z2326,Z2326⟩,⟨(R Z3123 u108 108),(R (R Z7256 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4581 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1628,Z5606,Z1628,Z1628⟩,⟨Z2478,(R Z6564 u118 118),Z2478,Z2478⟩,⟨(R u63 Z3269 63),(R Z7540 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z987,Z4882,Z987,Z987⟩,⟨Z1977,(R (R Z5770 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6972,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3797,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),Z5174,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2141,Z5859,Z2141,Z2141⟩,⟨Z2997,(R Z7171 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),Z4243,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R (R Z5444 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2351,(R (R Z6194 u18 18) u82 82),Z2351,Z2351⟩,⟨Z3194,(R (R Z7289 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),Z4710,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5654 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6628,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,Z7645,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),Z5060,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2029,(R (R Z5786 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z7007 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z359,Z3854,Z359,Z359⟩,⟨Z1343,Z5235,Z1343,Z1343⟩,⟨Z2170,Z6003,Z2170,Z2170⟩,⟨(R u63 Z3037 63),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4430 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1500,(R (R Z5465 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2367,(R (R Z6222 u18 18) u82 82),Z2367,Z2367⟩,⟨(R Z3227 u118 118),Z7424,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),Z4781,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),(R (R Z5709 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2546 49),(R Z6703 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R Z7739 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3692,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1129,Z5100,Z1129,Z1129⟩,⟨Z2066,(R Z5804 u102 102),Z2066,Z2066⟩,⟨Z2891,(R (R (R Z7042 u18 18) u74 74) u82 82),Z2891,Z2891⟩⟩,⟨⟨(R Z400 u88 88),Z3885,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,Z5261,Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R (R (R Z6102 u18 18) u74 74) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,(R (R Z7229 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z684,Z4544,Z684,Z684⟩,⟨(R u90 Z1539 90),Z5491,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2396 u102 102),(R Z6379 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3252 127),(R Z7518 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4838,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,Z5728,Z1894,Z1894⟩,⟨(R u113 Z2632 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,(R Z7768 u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,(R (R Z4864 u36 36) u100 100),Z962,Z962⟩,⟨Z1935,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1935,Z1935⟩,⟨Z2695,(R (R Z6909 u18 18) u82 82),Z2695,Z2695⟩⟩,⟨⟨(R Z270 u22 22),Z3761,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1200,(R (R Z5153 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2121,Z5839,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7129 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4202,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5295,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2330,(R Z6159 u74 74),Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z7268 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4593 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1653 u88 88),(R (R Z5613 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2501 u108 108),Z6587,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3273 63),(R (R Z7550 u88 88) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z992 u18 18),Z4888,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z2004,(R (R Z5774 u36 36) u100 100),Z2004,Z2004⟩,⟨Z2767,Z6982,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z328 79),Z3814,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1271 90),Z5179,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2147 44),Z5865,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z3004 90),(R (R Z7177 u18 18) u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4329 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1471,Z5451,Z1471,Z1471⟩,⟨Z2355,(R (R Z6199 u18 18) u82 82),Z2355,Z2355⟩,⟨Z3198,(R Z7308 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4758 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5663 u36 36) u100 100) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2532 113),Z6644,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z7651,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z5065,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2034,(R Z5790 u102 102),Z2034,Z2034⟩,⟨(R u127 Z2852 127),(R Z7014 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z375,Z3864,Z375,Z375⟩,⟨Z1356,Z5244,Z1356,Z1356⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6023 u118 118),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u127 Z3050 127),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4482,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R (R Z5469 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2371,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2371,Z2371⟩,⟨(R u63 Z3234 63),(R Z7491 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4802,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R (R Z5713 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2570 113),(R Z6712 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R Z7746 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3703,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1155,(R Z5118 u102 102),Z1155,Z1155⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5809 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z7046 u18 18) u74 74) u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z405 u88 88),Z3992,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1392,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1392,Z1392⟩,⟨(R u44 Z2245 44),(R (R Z6115 u74 74) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3099,(R (R Z7234 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z691,(R (R (R Z4554 u36 36) u100 100) u102 102),Z691,Z691⟩,⟨(R u90 Z1545 90),Z5504,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2400 u102 102),Z6446,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3256 127),(R Z7522 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z924,Z4845,Z924,Z924⟩,⟨Z1912,Z5735,Z1912,Z1912⟩,⟨(R u113 Z2636 113),(R Z6795 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,Z7807,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R Z4868 u102 102),Z967,Z967⟩,⟨Z1939,(R (R Z5762 u36 36) u100 100),Z1939,Z1939⟩,⟨(R Z2699 u100 100),(R (R Z6916 u18 18) u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3765,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1205 u22 22),(R Z5158 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨Z2977,(R (R Z7135 u74 74) u118 118),Z2977,Z2977⟩⟩,⟨⟨Z512,(R (R Z4216 u36 36) u100 100),Z512,Z512⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5307,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2342,(R (R Z6170 u18 18) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R (R Z7274 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4615 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1657 u88 88),(R Z5618 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2505 u108 108),Z6603,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨Z1016,Z4892,Z1016,Z1016⟩,⟨Z2010,(R (R Z5778 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z6993,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1321 90),Z5189,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2151 44),(R Z5947 u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3009 90),(R (R Z7181 u18 18) u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4355,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1482,(R Z5455 u102 102),Z1482,Z1482⟩,⟨Z2359,(R (R Z6206 u18 18) u82 82),Z2359,Z2359⟩,⟨Z3210,(R Z7317 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z754 79),Z4766,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5670 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2536 113),Z6659,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z7677,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,⟨(R u86 Z1059 86),Z5071,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2044,(R Z5795 u102 102),Z2044,Z2044⟩,⟨Z2872,(R Z7025 u118 118),Z2872,Z2872⟩⟩,⟨⟨Z379,Z3874,Z379,Z379⟩,⟨Z1364,Z5251,Z1364,Z1364⟩,⟨(R u44 Z2191 44),(R (R Z6035 u18 18) u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4514 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,(R Z5473 u102 102),Z1530,Z1530⟩,⟨Z2380,Z6255,Z2380,Z2380⟩,⟨(R u63 Z3239 63),(R Z7498 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4807,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1813 u100 100),(R Z5717 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7755,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3726,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R Z5139 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2083,(R Z5814 u102 102),Z2083,Z2083⟩,⟨Z2912,(R (R Z7083 u74 74) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z4008,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5272 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z6124 u74 74),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3110,(R (R Z7245 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z705,(R (R Z4564 u36 36) u100 100),Z705,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5508,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6540,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7527 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z937,(R Z4850 u102 102),Z937,Z937⟩,⟨(R Z1922 u102 102),Z5740,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2665,Z6862,Z2665,Z2665⟩,⟨Z3521,(R Z7828 u118 118),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30414 ok30414)
