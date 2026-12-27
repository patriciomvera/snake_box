import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 891813885987192840) (lf 57349)) (node (lf 88859811120685952419553314) (lf 119859854393396) (lf 9003001997752602951730) (lf 88859811120685952419553314)) (node (lf 5973286983) (lf 1134999473395957800) (lf 5973286983) (lf 5973286983)) (node (lf 1990887) (lf 963880277192048712) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3506491) (lf 7748461250260765179916) (lf 13624254603)) (node (lf 59927477723173) (lf 954876383787122766) (lf 990900775847395398) (lf 59927477723173)) (node (lf 44535523155985) (lf 100060658843692) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255266891) (lf 12818513928) (lf 8255266891) (lf 8255266891))) (node (node (lf 10182981059645553156100) (lf 3457393) (lf 846758099712180244) (lf 10182981059645553156100)) (node (lf 64325524332597) (lf 95661001654288) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206549) (lf 819750793988456494) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 1004423674189283364) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572181645) (lf 954852741669879836) (lf 8117477209723059650596) (lf 121506572181645)) (node (lf 35738222026805) (lf 756690502795198492) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605901) (lf 1080963973643763766) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 990902981514461258) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204363) (lf 3375377) (lf 114355115524104) (lf 1204363)) (node (lf 2751782949) (lf 1135014320695902262) (lf 7748542339243313807416) (lf 2751782949)) (node (lf 12175328519691929477130) (lf 927833887450071080) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1941733) (lf 9150548940839411433544) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017453136398098436) (lf 3162439) (lf 891789697939456012) (lf 81000834017453136398098436)) (node (lf 3154485289) (lf 1008923977362178134) (lf 945870276863344720) (lf 3154485289)) (node (lf 62128917192721) (lf 119852807749676) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727060930605) (lf 860290892316508172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282159239) (lf 3416479) (lf 1098959680724205588) (lf 12282159239)) (node (lf 101717107957911) (lf 131948911951888) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1008901980485681198) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320661) (lf 990896932522786854) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1319063) (lf 963877533915988008) (lf 8707709970787567370278) (lf 1319063)) (node (lf 33538661785629) (lf 1134992876326191132) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053766869) (lf 954865381221597242) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419804) (lf 1099000918718709842) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 303109) (lf 3490079) (lf 6272631652368769122316) (lf 303109)) (node (lf 32438747504683) (lf 116561319460928) (lf 7453376421863937851452) (lf 32438747504683)) (node (lf 6241787981) (lf 1008898681950797864) (lf 6241787981) (lf 6241787981)) (node (lf 16040911047) (lf 1008923970718318668) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706439) (lf 3162451) (lf 9002956940865608237068) (lf 13892706439)) (node (lf 4362412049) (lf 1135043458626453624) (lf 4362412049) (lf 4362412049)) (node (lf 12470512451469814947858) (lf 117653516156972) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1957999) (lf 1098983321835044876) (lf 1957999) (lf 1957999))) (node (node (lf 10537361555) (lf 13086654480) (lf 8707628904894762926116) (lf 10537361555)) (node (lf 66524816023607) (lf 136347495432208) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 1135009369000722484) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 1004411580500721714) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362346525) (lf 10939367468) (lf 9002857878166480322602) (lf 4362346525)) (node (lf 516143) (lf 85767007764508) (lf 516143) (lf 516143)) (node (lf 778327) (lf 954873077803057216) (lf 778327) (lf 778327)) (node (lf 1139548161054703804) (lf 846753699786227720) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 891803995751956615) (lf 3408175) (lf 6936741460621285212172) (lf 891803995751956615)) (node (lf 4094009387) (lf 1117002671837872200) (lf 990895278289256508) (lf 4094009387)) (node (lf 100949364644900102929432590) (lf 963865983540641836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15369576617) (lf 9150593984532266614870) (lf 15369576617) (lf 15369576617))) (node (node (lf 10134659219) (lf 3375457) (lf 7305676346494193844244) (lf 10134659219)) (node (lf 1089973376620322978) (lf 1134999473395925008) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241820755) (lf 1080981565829988396) (lf 6241820755) (lf 6241820755)) (node (lf 7584194641) (lf 860280998322323492) (lf 7584194641) (lf 7584194641))) (node (node (lf 85837127663781805736280084) (lf 131954482479120) (lf 9002839860469435924516) (lf 85837127663781805736280084)) (node (lf 94902964506261946789871642) (lf 1117005965339246608) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139091) (lf 138546787221556) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 1004413780195098684) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1351717) (lf 107214061174830) (lf 7674692309255023198258) (lf 1351717)) (node (lf 56630687948871) (lf 8265105201110486532124) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976714698912) (lf 1080977167783411776) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023615) (lf 936838887815544840) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 1098979471933243400) (lf 155655)) (node (lf 96218610196615) (lf 107214598045750) (lf 7674692312553558081592) (lf 96218610196615)) (node (lf 48933166964745) (lf 8855220874082240544808) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 1117002666804346952) (lf 1925315) (lf 1925315))) (node (node (lf 13624369291) (lf 3375425) (lf 9002839847275296391180) (lf 13624369291)) (node (lf 3154468903) (lf 1008919579315667022) (lf 936859779073704010) (lf 3154468903)) (node (lf 62128917192783) (lf 102258876825644) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 129757338238984) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537312389) (lf 3277173) (lf 891794095985967124) (lf 10537312389)) (node (lf 33538661720085) (lf 927837185984806928) (lf 33538661720085) (lf 33538661720085)) (node (lf 134154714497172) (lf 900815587818078254) (lf 134154714497172) (lf 134154714497172)) (node (lf 9224480056519836713138) (lf 1099000915631702052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117288054694580748428) (lf 981891931620196380) (lf 9002947946860493013028) (lf 8117288054694580748428)) (node (lf 33539064504365) (lf 819740897712635932) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 7600959378354602573878) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 1098989372571549770) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597587) (lf 3277077) (lf 120952453791752) (lf 1597587)) (node (lf 2751782921) (lf 107214866579514) (lf 7748569360841078079544) (lf 2751782921)) (node (lf 1053962173398212802) (lf 1080956277062369320) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906676901) (lf 9150593976835685220424) (lf 15906676901) (lf 15906676901))) (node (node (lf 10470137994) (lf 3244363) (lf 7748542315054057996300) (lf 10470137994)) (node (lf 4362461225) (lf 1135024766928781398) (lf 8707854109065387671632) (lf 4362461225)) (node (lf 132505178595529) (lf 138546787123244) (lf 132505178595529) (lf 132505178595529)) (node (lf 110016382146554406048989228) (lf 909804095509356556) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12416458901) (lf 3359103) (lf 6936723459416915230756) (lf 12416458901)) (node (lf 135801968418983) (lf 1080963973643681808) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 9150666020136072118318) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205973) (lf 1099000915765919782) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269911) (lf 1116999921246863400) (lf 936839987864404006) (lf 1269911)) (node (lf 95509714816837451367415836) (lf 837755296490618908) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709890928797) (lf 1080966172667019322) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 129757338239064) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 90169886736517) (lf 3227941) (lf 7305649320498383061004) (lf 90169886736517)) (node (lf 90068884478223274941366282) (lf 123158389325888) (lf 9002902924058358759484) (lf 90068884478223274941366282)) (node (lf 7315628109) (lf 9150539916047970631720) (lf 7315628109) (lf 7315628109)) (node (lf 15503777959) (lf 1135026961187029068) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3408215) (lf 8707854071681992327180) (lf 44531361882121)) (node (lf 11216124835161132335144) (lf 92361929850896) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 133605092925651) (lf 136347495530540) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194347) (lf 1004400583371014164) (lf 16175194347) (lf 16175194347))) (node (node (lf 14698111123) (lf 109964249595920) (lf 7674647265562168016932) (lf 14698111123)) (node (lf 66524279119913) (lf 954873077803057168) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495457864) (lf 117653516058676) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16712130775) (lf 122607492595762) (lf 16712130775) (lf 16712130775))) (node (node (lf 6510092321) (lf 119857706909740) (lf 7748542331546732412970) (lf 6510092321)) (node (lf 4362575929) (lf 7896107269240841109532) (lf 4362575929) (lf 4362575929)) (node (lf 1827031) (lf 1080973869248479296) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 1062926485121237000) (lf 1056887) (lf 1056887)))) (node (node (node (lf 79791760605864921497911300) (lf 3195187) (lf 765688908372852748) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 116559171977292) (lf 9003002003250161090620) (lf 24741897609229)) (node (lf 131405666967751) (lf 1135002771930857516) (lf 131405666967751) (lf 131405666967751)) (node (lf 16711753897) (lf 105012755791880) (lf 16711753897) (lf 16711753897))) (node (node (lf 12013723795) (lf 3490145) (lf 6936777493816350752788) (lf 12013723795)) (node (lf 33538930286643) (lf 102258474057744) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 1080987063388209196) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194321) (lf 1004403882979688484) (lf 16175194321) (lf 16175194321))) (node (node (lf 86322065875085) (lf 89620667007004) (lf 7748479277853414228004) (lf 86322065875085)) (node (lf 103916399648923) (lf 1117009263874179088) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 1008922871206674484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710125068344) (lf 1004423675799896124) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 88255274378863047984037892) (lf 963877534318641198) (lf 9002857882564526833714) (lf 88255274378863047984037892)) (node (lf 12027736550504451858438) (lf 819747494782402600) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 942181) (lf 1117009263874179136) (lf 942181) (lf 942181)) (node (lf 1126035162746568894) (lf 801731996492808200) (lf 1126035162746568894) (lf 1126035162746568894))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 990895278289027080) (lf 1138821)) (node (lf 100617059360903) (lf 927841589735833654) (lf 8707709980683172020280) (lf 100617059360903)) (node (lf 48933703852041) (lf 900812289283096616) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 7896161336625625464904) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3522881) (lf 7748479264659274694668) (lf 24740957921293)) (node (lf 131403384971431) (lf 1135020368882270286) (lf 945866978328461386) (lf 131403384971431)) (node (lf 62127843418185) (lf 1008908577555300396) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846250187) (lf 860277698176778252) (lf 16846250187) (lf 16846250187))) (node (node (lf 954848892909928580) (lf 3424633) (lf 936830092259754004) (lf 954848892909928580)) (node (lf 93089501971846011145191444) (lf 1008901980485435408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587207) (lf 981880382318706734) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305913909) (lf 860288695038050342) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8117414157133615890572) (lf 1135014318951071772) (lf 990882084149723172) (lf 8117414157133615890572)) (node (lf 68723570860077) (lf 85767007600668) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 9150485880549023481910) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 990906280049344592) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 6789068428839538032652) (lf 1409359877)) (node (lf 31338833158153) (lf 963877535123947578) (lf 945857082723811384) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 7600959370658021179432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927719) (lf 1008919572671742028) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154255887) (lf 3359055) (lf 9002920912068589207564) (lf 3154255887)) (node (lf 7583834159) (lf 1117012567442522202) (lf 1098993765584666706) (lf 7583834159)) (node (lf 123159329751240) (lf 963880277192015916) (lf 123159329751240) (lf 123159329751240)) (node (lf 139104396091627) (lf 945860934504169484) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12349259924) (lf 3473791) (lf 9002758795676143108132) (lf 12349259924)) (node (lf 9076653869361651925142) (lf 109955995140112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 900819985864507444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982863572) (lf 122606955724842) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237135) (lf 10939170860) (lf 6936804527508742930474) (lf 1237135)) (node (lf 138551150198940) (lf 954848888547082268) (lf 138551150198940) (lf 138551150198940)) (node (lf 1008927827197329564) (lf 9298059835337991585850) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067180253) (lf 1062972122370768988) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 738667310608580620) (lf 2617368583)) (node (lf 129204361715851) (lf 138551552344128) (lf 8707773033276978577468) (lf 129204361715851)) (node (lf 100344827939109294114947084) (lf 9298239969427482083368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16711999689) (lf 1135043453861691468) (lf 16711999689) (lf 16711999689))) (node (node (lf 82209907356971112272592904) (lf 3178841) (lf 6936714443421567451156) (lf 82209907356971112272592904)) (node (lf 32439150206995) (lf 900812289282998288) (lf 32439150206995) (lf 32439150206995)) (node (lf 8043744303020015894674) (lf 1135020364117164076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943823) (lf 105013293285396) (lf 16040943823) (lf 16040943823))) (node (node (lf 1286173) (lf 113262784528400) (lf 9002812838871671652388) (lf 1286173)) (node (lf 136901614297257) (lf 1117002666804314128) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398212635) (lf 109956263641140) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 1062972119552196658) (lf 16577781975) (lf 16577781975))) (node (node (lf 303139) (lf 131952334995500) (lf 1062942977796276266) (lf 303139)) (node (lf 1728707) (lf 981870486714155036) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537232) (lf 117653516156992) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 974959) (lf 81369766199304) (lf 974959) (lf 974959)))) (node (node (node (lf 1138699) (lf 3359031) (lf 7305712370893166362636) (lf 1138699)) (node (lf 59926403964941) (lf 119857706909772) (lf 909835982286176326) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 109955995041836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117019166727536808) (lf 105014500835336) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 14161436819) (lf 3309923) (lf 801722103438393364) (lf 14161436819)) (node (lf 33538661834789) (lf 113254932512784) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973385237) (lf 1135039055815114796) (lf 5973385237) (lf 5973385237)) (node (lf 7852679251) (lf 909832139095752740) (lf 7852679251) (lf 7852679251))) (node (node (lf 121506572230797) (lf 878301993364799516) (lf 9002857874867945439268) (lf 121506572230797)) (node (lf 138001260109995) (lf 1080983764853276688) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1008923970718318644) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 1004417079401119814) (lf 16712114361) (lf 16712114361))) (node (node (lf 1026913085091496068) (lf 1116999921649516590) (lf 9002902918560800620594) (lf 1026913085091496068)) (node (lf 118210990497927) (lf 92364077367336) (lf 118210990497927) (lf 118210990497927)) (node (lf 876579) (lf 1117010363385823296) (lf 876579) (lf 876579)) (node (lf 8658067521) (lf 846770192460890120) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 108857557303304) (lf 1138823)) (node (lf 8486285992611741450374) (lf 981891933365026870) (lf 891813887195267128) (lf 8486285992611741450374)) (node (lf 1663051) (lf 9150404808059149271080) (lf 1663051) (lf 1663051)) (node (lf 7315693605) (lf 9298113886230101524552) (lf 7315693605) (lf 7315693605))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 9002857861673805905932) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 1080980471888609364) (lf 1062960569982320714) (lf 1071961176664260774)) (node (lf 62127843418129) (lf 5100797996) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941613) (lf 1004396184787566604) (lf 1941613) (lf 1941613))) (node (node (lf 1237127) (lf 3187075) (lf 8707809040083765051412) (lf 1237127)) (node (lf 31339772796967) (lf 100059182432272) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 1135002771931004974) (lf 65426915254295) (lf 65426915254295)) (node (lf 112434676557187077582389300) (lf 909832139229970470) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 221207) (lf 107213658521640) (lf 9003074047650059616292) (lf 221207)) (node (lf 68723839311925) (lf 981870486713892892) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718491165) (lf 9150548930943806783542) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366109) (lf 115461539430482) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 7674512144379207122956) (lf 2483134469)) (node (lf 12416524455) (lf 1135014320964337722) (lf 1062950674377670712) (lf 12416524455)) (node (lf 6241755211) (lf 8265042157312772997160) (lf 6241755211) (lf 6241755211)) (node (lf 1958119) (lf 1080980466318344268) (lf 1958119) (lf 1958119))) (node (node (lf 5301985295) (lf 3490127) (lf 8707800028486463782924) (lf 5301985295)) (node (lf 7583670313) (lf 1117015865977405536) (lf 1098999263142838360) (lf 7583670313)) (node (lf 131956429430984) (lf 1117002666804314156) (lf 131956429430984) (lf 131956429430984)) (node (lf 131957302051044) (lf 990896930777956364) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3959660571) (lf 10939105296) (lf 7453250307880231714852) (lf 3959660571)) (node (lf 35737953558581) (lf 117653516058640) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 102258876825652) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 1062972119015325738) (lf 2023543) (lf 2023543))) (node (node (lf 1826959) (lf 10939269164) (lf 7453331375972059414570) (lf 1826959)) (node (lf 1564735) (lf 837755296893321244) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471708) (lf 9298140900131284402234) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527037) (lf 1099008066416705644) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 6936723446222775697420) (lf 13355835527)) (node (lf 1053937981793255562) (lf 963880284506996808) (lf 9002947960054632546364) (lf 1053937981793255562)) (node (lf 43435743043599) (lf 900815587817930796) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175112393) (lf 9150548947436481200212) (lf 16175112393) (lf 16175112393))) (node (node (lf 5570224147) (lf 3473755) (lf 738671708655091732) (lf 5570224147)) (node (lf 92487031319405306755432466) (lf 963862685005709328) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 1080980466318344236) (lf 1744981) (lf 1744981)) (node (lf 16040714415) (lf 1098983322371915796) (lf 16040714415) (lf 16040714415))) (node (node (lf 51131384569877) (lf 119859854393360) (lf 7674674287159932289060) (lf 51131384569877)) (node (lf 1531963) (lf 131948912148496) (lf 1531963) (lf 1531963)) (node (lf 104575551798932480008470554) (lf 1135017065582231604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 122607895248952) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 138549404860460) (lf 7748461271151486107698) (lf 1351843)) (node (lf 1459221260487163908) (lf 1134992876326453276) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 106390194929471083827036192) (lf 136347495530560) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056415) (lf 801730896981164040) (lf 2056415) (lf 2056415)))) (node (node (node (lf 5033517067) (lf 3277113) (lf 6936804511016068513804) (lf 5033517067)) (node (lf 4094009357) (lf 131954482479180) (lf 8707800060372300988486) (lf 4094009357)) (node (lf 1712209) (lf 136347495333932) (lf 1712209) (lf 1712209)) (node (lf 7315742795) (lf 122608163454984) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182981046450943836164) (lf 3309933) (lf 9002839851673342902292) (lf 10182981046450943836164)) (node (lf 64324987412517) (lf 123151745122320) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433429) (lf 95661807009838) (lf 7852433429) (lf 7852433429)) (node (lf 16846332147) (lf 1004418176631062564) (lf 16846332147) (lf 16846332147))) (node (node (lf 103914654638221) (lf 89620667269148) (lf 891802892078989348) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 1135030259721961488) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 900819985864589366) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 1099000917913403462) (lf 8389615675) (lf 8389615675))) (node (node (lf 30239724199943) (lf 13086851124) (lf 9002947954557074407474) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 981877083783659560) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 1117024657037197376) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 945853783786012680) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 936849882931986440) (lf 90117)) (node (lf 88859811084653856798556166) (lf 123158389325876) (lf 9003074055346641010738) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 783718698434543656) (lf 4899528713) (lf 4899528713)) (node (lf 1892547) (lf 981894675969966152) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3522875) (lf 828739303156154380) (lf 11476787339)) (node (lf 59926403915789) (lf 963883580894396494) (lf 1062958370959065158) (lf 59926403915789)) (node (lf 53331750412361) (lf 1080963973643681836) (lf 53331750412361) (lf 53331750412361)) (node (lf 7181262891) (lf 14965997576) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312403) (lf 3482023) (lf 8707709960891962720276) (lf 10537312403)) (node (lf 31339638464533) (lf 819750793317302288) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184283858) (lf 8855256906177794457646) (lf 134155184283858) (lf 134155184283858)) (node (lf 16846315731) (lf 1062954526426628132) (lf 16846315731) (lf 16846315731))) (node (node (lf 121508719730837) (lf 954870333855924252) (lf 8707773020082839044132) (lf 121508719730837)) (node (lf 35738222026797) (lf 6862945485923151052828) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398229021) (lf 1116992771199598646) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 1004423676739420234) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335435) (lf 3457297) (lf 1062963868517138440) (lf 1335435)) (node (lf 31338833174565) (lf 107214866481210) (lf 909828285704781880) (lf 31338833174565)) (node (lf 129207314800843) (lf 954855485616947240) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007269) (lf 9298122893429356281928) (lf 2007269) (lf 2007269))) (node (node (lf 85771370446980) (lf 3293511) (lf 8707754992490189996044) (lf 85771370446980)) (node (lf 4362461229) (lf 1080981569252753494) (lf 990906273405534288) (lf 4362461229)) (node (lf 101553310987325458780586000) (lf 123151745286188) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129722466349) (lf 1004406080392364044) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14429642887) (lf 3441021) (lf 9003001981259928535060) (lf 14429642887)) (node (lf 135802102669491) (lf 136347495333904) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 8043735274921919152174) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 1004423674323501094) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319055) (lf 1008913530189774888) (lf 9002857875967457067046) (lf 1319055)) (node (lf 68723570810925) (lf 783712100559470620) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733455517) (lf 963872580610555962) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 120959097602136) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 6567779557548658819084) (lf 10000375941)) (node (lf 58827831894059) (lf 117660831105088) (lf 7748524327043827548220) (lf 58827831894059)) (node (lf 7315529805) (lf 1080956277062467624) (lf 7315529805) (lf 7315529805)) (node (lf 16040911015) (lf 1008926169741606988) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892968591) (lf 3227987) (lf 990868890010189836) (lf 13892968591)) (node (lf 7583834153) (lf 85764859985936) (lf 7583834153) (lf 7583834153)) (node (lf 12470512453668838203410) (lf 119852807847980) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7584211023) (lf 860277698713649172) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537361547) (lf 107214597963792) (lf 6789203550022498926628) (lf 10537361547)) (node (lf 66524279136297) (lf 138546787123216) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865737) (lf 109955995140148) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986667575) (lf 1004413779524010034) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830173) (lf 13086851116) (lf 7674737340853250474026) (lf 6509830173)) (node (lf 1564859) (lf 1080949679992602652) (lf 1564859) (lf 1564859)) (node (lf 778319) (lf 963880277192015936) (lf 778319) (lf 778319)) (node (lf 1139548161054572732) (lf 909804095508938760) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 40134926016521) (lf 3211569) (lf 7305676342096147333132) (lf 40134926016521)) (node (lf 3020251149) (lf 1135017070347386952) (lf 1062952873400926268) (lf 3020251149)) (node (lf 114912858300615) (lf 1008901980485435436) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712081609) (lf 122606552866852) (lf 16712081609) (lf 16712081609))) (node (node (lf 10403094675) (lf 3408225) (lf 7748398204264028389396) (lf 10403094675)) (node (lf 1089971177395601554) (lf 95660598984720) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 1117010363385823276) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242064) (lf 1004396186398179364) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 85837127663781805736280076) (lf 136352529055760) (lf 7305757420083579682852) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 981901273039798288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 1135020364117164084) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950812216) (lf 1004418178241675324) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29140078370853) (lf 900827139535339566) (lf 846774592386596914) (lf 29140078370853)) (node (lf 47834057990151) (lf 8265123215508996046876) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709957996704) (lf 963886874261880896) (lf 123709957996704) (lf 123709957996704)) (node (lf 1958111) (lf 90165859352584) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 891816085010481160) (lf 155659)) (node (lf 127005338443943) (lf 900827140072210486) (lf 7748479288848530505784) (lf 127005338443943)) (node (lf 5973352521) (lf 819747494782468136) (lf 5973352521) (lf 5973352521)) (node (lf 1925283) (lf 1135017065582264392) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3408193) (lf 7305757406889440149516) (lf 13624500363)) (node (lf 61026049810471) (lf 1080977171206242382) (lf 8117504252211544850506) (lf 61026049810471)) (node (lf 53331750412305) (lf 102259682132012) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726059) (lf 134155384815624) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295474325) (lf 3309941) (lf 9002902902068126203924) (lf 14295474325)) (node (lf 64325524299813) (lf 954858784151683088) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269653364884) (lf 927837185984954414) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 860280998456541222) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615939732) (lf 1008913529384468508) (lf 8117513238520078680100) (lf 8117414157133615939732)) (node (lf 33539064504349) (lf 837755296490553372) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 7822320307239519846454) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 1099000918181838922) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 129749620555784) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 927843788759089210) (lf 936849883469054008) (lf 31338833174537)) (node (lf 981897982089117834) (lf 1116985074618204200) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443547813) (lf 9298239987019668127816) (lf 16443547813) (lf 16443547813))) (node (node (lf 85771370446980) (lf 3375437) (lf 909804096448970764) (lf 85771370446980)) (node (lf 3154452497) (lf 1008926176385433690) (lf 9003074071839315427408) (lf 3154452497)) (node (lf 132506252353743) (lf 109956263641132) (lf 132506252353743) (lf 132506252353743)) (node (lf 110016824881924623630434348) (lf 909832137485139980) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 101165808402580) (lf 3383707) (lf 7674593222366639472676) (lf 101165808402580)) (node (lf 135801968320663) (lf 1116992771199516688) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 9298239972726016966702) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461525) (lf 909832139498405930) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269903) (lf 1135014319756378152) (lf 8117513239619590307878) (lf 1269903)) (node (lf 139100906021021) (lf 85766202359836) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218653) (lf 1135009369000771642) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245805) (lf 134153237332056) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1105927) (lf 3260709) (lf 7453223273088327909388) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 131952334995520) (lf 7748542341442337062972) (lf 90068884532266470469812234)) (node (lf 6241755149) (lf 8265105207707556298792) (lf 6241755149) (lf 6241755149)) (node (lf 16712081639) (lf 1080987063388209228) (lf 16712081639) (lf 16712081639))) (node (node (lf 5435957261) (lf 3424599) (lf 9003074034455920082956) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 783718697226534928) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 133605361361107) (lf 138546787221548) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194343) (lf 1004406080929234964) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627467) (lf 10939367440) (lf 7748434241857140441124) (lf 12550627467)) (node (lf 66524816023593) (lf 963880277192015888) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 131948912050228) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 990896933328093234) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319069) (lf 119859854393388) (lf 936842186887659562) (lf 1319069)) (node (lf 96718788228421268288241696) (lf 927827290380402716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 1117002666804314176) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 738671705165299720) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9740205152082650513412) (lf 3227955) (lf 8707628891700623392780) (lf 9740205152082650513412)) (node (lf 59926403964965) (lf 116561319460940) (lf 9003074060844199149628) (lf 59926403964965)) (node (lf 114912858267791) (lf 100059182432300) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664420122824) (lf 122605478772744) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14161207443) (lf 3514795) (lf 7305712375291212873748) (lf 14161207443)) (node (lf 31339638579237) (lf 4295327760) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241853525) (lf 1117015860944044076) (lf 6241853525) (lf 6241853525)) (node (lf 16175177937) (lf 860290893927120932) (lf 16175177937) (lf 16175177937))) (node (node (lf 103914386186389) (lf 107212853051420) (lf 846766895805202468) (lf 103914386186389)) (node (lf 138001394393267) (lf 1135023662652096528) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 1080980466318344244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130805) (lf 1062954528037240892) (lf 16712130805) (lf 16712130805))) (node (node (lf 88255274414891845003001860) (lf 981891932828155950) (lf 7453376416366379712562) (lf 88255274414891845003001860)) (node (lf 118211393167559) (lf 837761893560320040) (lf 118211393167559) (lf 118211393167559)) (node (lf 876647) (lf 1135023662652096576) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 828753594659684360) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1062952873400696840) (lf 1204357)) (node (lf 127005875364007) (lf 954863187500105782) (lf 9002857885863061717048) (lf 127005875364007)) (node (lf 12101460473106039095304) (lf 963862685005807656) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876069) (lf 8043735289215570313288) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3547567) (lf 846753701665669132) (lf 42333143965709)) (node (lf 131403384971407) (lf 963886881576763476) (lf 8707809069770579001418) (lf 131403384971407)) (node (lf 44535388905489) (lf 1080966172666970156) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846250155) (lf 1004392886252634124) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 3449251) (lf 9002947938064399990804) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 1080959575597105168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254355) (lf 1008901980485582894) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329300533) (lf 860290894061338662) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 270363) (lf 878297596123529256) (lf 1062939679261392932) (lf 270363)) (node (lf 68723570860061) (lf 927827290380140572) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556749) (lf 1008906378532192310) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727732084845) (lf 1004423677142073424) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 6936642381429482881036) (lf 2483101701)) (node (lf 3825541129) (lf 1008913531397734458) (lf 8117513249515194957880) (lf 3825541129)) (node (lf 5436448843) (lf 7822320299542938452008) (lf 5436448843) (lf 5436448843)) (node (lf 7986798663) (lf 1080977167783411788) (lf 7986798663) (lf 7986798663))) (node (node (lf 5301739535) (lf 3408207) (lf 7748569336651822268428) (lf 5301739535)) (node (lf 7583686673) (lf 1135026965952036954) (lf 9003002015344788996178) (lf 7583686673)) (node (lf 131955422773448) (lf 981894675969933356) (lf 131955422773448) (lf 131955422773448)) (node (lf 139104396091621) (lf 1004418175020449804) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12349341846) (lf 3506559) (lf 6789167521225479897124) (lf 12349341846)) (node (lf 9076653869361651826838) (lf 5100797968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 954863182198259764) (lf 53332287348821) (lf 53332287348821)) (node (lf 1117027414004498644) (lf 990896932791222314) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1564823) (lf 13086654508) (lf 7305739408983605051434) (lf 1564823)) (node (lf 138551150198940) (lf 963856087936040988) (lf 138551150198940) (lf 138551150198940)) (node (lf 9298167940976811344028) (lf 1008908577555447866) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067180221) (lf 1098999268176199772) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 8117306059743079727116) (lf 2617434119)) (node (lf 129205167022219) (lf 109964249628744) (lf 9002920938456868274236) (lf 129205167022219)) (node (lf 1695823) (lf 95661001654316) (lf 1695823) (lf 1695823)) (node (lf 16711999657) (lf 8855446074954330406990) (lf 16711999657) (lf 16711999657))) (node (node (lf 1204243) (lf 3277145) (lf 7305649324896429572116) (lf 1204243)) (node (lf 63225878454323) (lf 92364077334544) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929188018558074372242) (lf 963886874261880876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943791) (lf 122605479329812) (lf 16040943791) (lf 16040943791))) (node (node (lf 33537051025421) (lf 116559171977232) (lf 6936804524210208047140) (lf 33537051025421)) (node (lf 16711622839) (lf 113254932774928) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 954873077803057204) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781943) (lf 1099000916571226162) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 131954482479148) (lf 6936804531906789441586) (lf 319523)) (node (lf 5704884297) (lf 1008892084881031196) (lf 5704884297) (lf 5704884297)) (node (lf 106389051217826615441096736) (lf 119852807848000) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 115457138689183988937637950) (lf 1098959680723648520) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2885787659) (lf 3424567) (lf 7674647252368028483596) (lf 2885787659)) (node (lf 4094009381) (lf 119859854393420) (lf 8707773038774536716358) (lf 4094009381)) (node (lf 8781650092566125297806) (lf 5100699692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117024664419893416) (lf 122606686879752) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 9002812830075578630164) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 116553870049296) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852499029) (lf 1135043453861691436) (lf 7852499029) (lf 7852499029)) (node (lf 7852679219) (lf 1004413778584485924) (lf 7852679219) (lf 7852679219))) (node (node (lf 88521223348365) (lf 878304192388087836) (lf 7453376408669798318116) (lf 88521223348365)) (node (lf 138001260109979) (lf 1135026961187029008) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1008926169741606964) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905708437688) (lf 108864469663814) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 125355399856260) (lf 107214597963828) (lf 7748542335944778924082) (lf 125355399856260)) (node (lf 8486466157489772093634) (lf 927833887449907240) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13060808272824844976162) (lf 1135024762163740736) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658034801) (lf 936842186350477320) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1062958370958917640) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1008913531129298998) (lf 8707755016679445807160) (lf 8486322021408760414342)) (node (lf 50033081294923) (lf 7379535391378320605224) (lf 50033081294923) (lf 50033081294923)) (node (lf 958565) (lf 8043744296414825070664) (lf 958565) (lf 958565))) (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 7453376395475658784780) (lf 81000834017446539126980612)) (node (lf 1071961176664260750) (lf 1117009268907638868) (lf 1098989367538155594) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 113254932676652) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722712141) (lf 860285394758287372) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1499287) (lf 3219847) (lf 9002956945263654748180) (lf 1499287)) (node (lf 93696104730989123407855638) (lf 4295393296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 900815588086579246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434528969722038816768052) (lf 945860936248999974) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 221199) (lf 900827139132686376) (lf 9002812839971183280166) (lf 221199)) (node (lf 35738221912093) (lf 1008892084880769052) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890978005) (lf 9298167919530025418806) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366077) (lf 1004423677276291154) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 106501) (lf 3359007) (lf 7748299120674179547148) (lf 106501)) (node (lf 12416524453) (lf 109964249595968) (lf 1098979471933505592) (lf 12416524453)) (node (lf 7315497035) (lf 9150485872852442087464) (lf 7315497035) (lf 7315497035)) (node (lf 2023655) (lf 1117009263874179148) (lf 2023655) (lf 2023655))) (node (node (lf 11745222795) (lf 3539279) (lf 9002947933666353479692) (lf 11745222795)) (node (lf 4362444817) (lf 1135030264486920288) (lf 1099008059235991640) (lf 4362444817)) (node (lf 1728595) (lf 1135017065582231596) (lf 1728595) (lf 1728595)) (node (lf 138554573168874) (lf 1004423672578670604) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 6107144219) (lf 13086588944) (lf 7674611236765148987428) (lf 6107144219)) (node (lf 31339772813353) (lf 119852807749648) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769431) (lf 900822184887795764) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147507) (lf 1098983323848310826) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627507527822) (lf 13086752812) (lf 7674692304856976687146) (lf 8191210140627507527822)) (node (lf 532543) (lf 8043618171436002656284) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 9298167921729048674362) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 738667307118723080) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 7674593209172499939340) (lf 11208417415)) (node (lf 1053944578863022218) (lf 981894683016511560) (lf 945859281747066940) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 95662612267052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175112361) (lf 8265123246295321624660) (lf 16175112361) (lf 16175112361))) (node (node (lf 5570256915) (lf 3490139) (lf 8707601874500905631764) (lf 5570256915)) (node (lf 102816619585683) (lf 1008898681950502928) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385299) (lf 1117009263874179116) (lf 5973385299) (lf 5973385299)) (node (lf 8855513644349823500462) (lf 1099000914557960212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51131384569869) (lf 123156241842192) (lf 7748461263454904713252) (lf 51131384569869)) (node (lf 33539064487979) (lf 136347495530512) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 116553870311476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122649) (lf 1099000916973879352) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1368227) (lf 138551552344108) (lf 828760193877082162) (lf 1368227)) (node (lf 1459221260487196676) (lf 8265096193911231774748) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 123709890896033) (lf 138546787221568) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056383) (lf 828752495148040200) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597722763) (lf 3359035) (lf 7305739392490930634764) (lf 9597722763)) (node (lf 7315365933) (lf 136352529055820) (lf 9002947965552190685254) (lf 7315365933)) (node (lf 44535523156041) (lf 138546787024940) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742763) (lf 122608834625544) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981059645553156114) (lf 3285391) (lf 7305757411287486660628) (lf 10182981059645553156114)) (node (lf 64324987412501) (lf 131948911886352) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 954858784151732270) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662547) (lf 105014367027236) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506840682637) (lf 107212853313564) (lf 8707755005684329529380) (lf 121506840682637)) (node (lf 9224227824150619963546) (lf 1117024657037197328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294605) (lf 100060658925622) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255135803) (lf 1004417079669555274) (lf 8255135803) (lf 8255135803))) (node (node (lf 56628540203047) (lf 113262784528436) (lf 9002956961756329164850) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1008898681950535720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 1135039055815114816) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 97862440861704) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 101160975794184) (lf 155653)) (node (lf 88859811120682653817520134) (lf 131954482479156) (lf 7305757431078695960632) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 7379481348182792060968) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892515) (lf 1008916274136842312) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3277117) (lf 8117396131735627300876) (lf 13624270987)) (node (lf 59927477723149) (lf 963883583041880142) (lf 1098987168514900038) (lf 59927477723149)) (node (lf 62127843434569) (lf 1116992771199516716) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040960235) (lf 122610311200776) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 3506545) (lf 9002857866071852417044) (lf 14295408787)) (node (lf 64325255864357) (lf 95661806960656) (lf 64325255864357) (lf 64325255864357)) (node (lf 120960574963860) (lf 837765192497971246) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315699) (lf 1062972118612672548) (lf 16846315699) (lf 16846315699))) (node (node (lf 121508719730829) (lf 963859940924637212) (lf 936838888352776228) (lf 121508719730829)) (node (lf 35738222026781) (lf 783712100156801052) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 1135007169977516086) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 1062960575552520266) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597579) (lf 3522833) (lf 115454627168264) (lf 1597579)) (node (lf 22542605918217) (lf 900827140340645946) (lf 8707773031077955321912) (lf 22542605918217)) (node (lf 129206509461643) (lf 963862685005905960) (lf 129206509461643) (lf 129206509461643)) (node (lf 1876133) (lf 9150566955237920948296) (lf 1876133) (lf 1876133))) (node (node (lf 85771370446980) (lf 3457353) (lf 9002902897670079692812) (lf 85771370446980)) (node (lf 3154485265) (lf 1080981571400237142) (lf 1062963868517204048) (lf 3154485265)) (node (lf 101553901283135817486237712) (lf 131948912050220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68726792233005) (lf 891789696731439116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429905047) (lf 3506557) (lf 9003074038853966594068) (lf 14429905047)) (node (lf 101717107859607) (lf 100059853537296) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 8855392014166615818286) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028069) (lf 1062954526560845862) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1564833) (lf 1080956280485314600) (lf 891803991590617126) (lf 1564833)) (node (lf 68723570810909) (lf 783712102170083356) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 981886979388473402) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 122610311200856) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 6789140486433576091660) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 119859854393408) (lf 891816086218522684) (lf 90067113590792198824411146)) (node (lf 5436448781) (lf 7896161319033439420456) (lf 5436448781) (lf 5436448781)) (node (lf 16577781959) (lf 1080983764853276748) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837190347636870) (lf 3277139) (lf 1062926485121859596) (lf 927837190347636870)) (node (lf 7583637521) (lf 85766202163216) (lf 7583637521) (lf 7583637521)) (node (lf 12470512453668972421138) (lf 123151745384492) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7584210991) (lf 1004392886789505044) (lf 7584210991) (lf 7584210991))) (node (node (lf 12550643867) (lf 10939269136) (lf 6936777502612443775012) (lf 12550643867)) (node (lf 35737953542185) (lf 109956263641104) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769417) (lf 5100798004) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130803) (lf 1004418177570586674) (lf 16712130803) (lf 16712130803))) (node (node (lf 4362346513) (lf 116561319460908) (lf 891806190613872682) (lf 4362346513)) (node (lf 1564855) (lf 1134992876326354972) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 981894675969933376) (lf 1843423) (lf 1843423)) (node (lf 1139548160517701820) (lf 936825693675814920) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9740061023700435124228) (lf 3244337) (lf 7674611223571009454092) (lf 9740061023700435124228)) (node (lf 7315234859) (lf 113260637044812) (lf 1098981670956761148) (lf 7315234859)) (node (lf 131405666967755) (lf 1080959575597105196) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712081577) (lf 122607492390962) (lf 16712081577) (lf 16712081577))) (node (node (lf 12013707411) (lf 3440993) (lf 9002776801278559600660) (lf 12013707411)) (node (lf 1089973376418857106) (lf 3490021392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852433491) (lf 1008926169741606956) (lf 7852433491) (lf 7852433491)) (node (lf 16175194349) (lf 860285396368900132) (lf 16175194349) (lf 16175194349))) (node (node (lf 85837127663780156267462668) (lf 138551552344080) (lf 7453331372673524531236) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 1008922871206674448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 963886874261880884) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466033208) (lf 105015977639996) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88253503491431971867082756) (lf 107214061273134) (lf 8117414167024857743410) (lf 88253503491431971867082756)) (node (lf 12027664488512367419398) (lf 783718697226567720) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 843877) (lf 981901273039798336) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 1062939679260966920) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 9518673074317735018500) (lf 3211529) (lf 936852081955274760) (lf 9518673074317735018500)) (node (lf 100616656707719) (lf 100066497495094) (lf 846777890921480248) (lf 100616656707719)) (node (lf 5436416009) (lf 837761893560385576) (lf 5436416009) (lf 5436416009)) (node (lf 1990851) (lf 7896134315027861192776) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 7453331359479384997900) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 1080977173353726030) (lf 8707800062571324244042) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 954865381221548076) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943819) (lf 860268902083624972) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408773) (lf 3252619) (lf 7748542319452104507412) (lf 14295408773)) (node (lf 64325524299797) (lf 963865983540641808) (lf 64325524299797) (lf 64325524299797)) (node (lf 134155184283796) (lf 954858784151830574) (lf 134155184283796) (lf 134155184283796)) (node (lf 68727597867093) (lf 860285396503117862) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117414157133615939724) (lf 1080971123422527516) (lf 8707809048879858073636) (lf 8117414157133615939724)) (node (lf 68723570860085) (lf 85766202294300) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057741) (lf 7896107283534492270646) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846119099) (lf 114362027802704) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1089541) (lf 3326229) (lf 134148203937800) (lf 1089541)) (node (lf 3825541157) (lf 954870335869190202) (lf 8707800052675719594040) (lf 3825541157)) (node (lf 1053955576127045770) (lf 1134999473396121640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892455) (lf 9298276015816687157320) (lf 1892455) (lf 1892455))) (node (node (lf 10470137988) (lf 3391821) (lf 8117477196528920117260) (lf 10470137988)) (node (lf 7583686697) (lf 1080983768276009050) (lf 990907372917162066) (lf 7583686697)) (node (lf 132506252353737) (lf 927851479636181036) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016824868412175078228012) (lf 1004413776973873164) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10738647188) (lf 3408255) (lf 747687704002871332) (lf 10738647188)) (node (lf 7010591510958326464662) (lf 102258876825616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 837769590141796404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618513108) (lf 1004418177033715754) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1564827) (lf 95668450738220) (lf 1062940778773020710) (lf 1564827)) (node (lf 12685099164) (lf 900805692213329948) (lf 12685099164) (lf 12685099164)) (node (lf 139103053717661) (lf 7822320309438543102010) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245789) (lf 134155384815704) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 7674584201973245181964) (lf 2617319431)) (node (lf 102816082649227) (lf 131954482479168) (lf 909830484728037436) (lf 102816082649227)) (node (lf 7315496973) (lf 9150548923247225389096) (lf 7315496973) (lf 7315496973)) (node (lf 16175128777) (lf 1117015860944044108) (lf 16175128777) (lf 16175128777))) (node (node (lf 2214731785) (lf 3490135) (lf 6567779561946705330196) (lf 2214731785)) (node (lf 1466419) (lf 92362466721808) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 1008919572671741996) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194319) (lf 1004413777510744084) (lf 16175194319) (lf 16175194319))) (node (node (lf 14698111115) (lf 13086851088) (lf 801730899531415588) (lf 14698111115)) (node (lf 94300641436780481776877608) (lf 1008916274136809488) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 51133398278219) (lf 136347495432244) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 1004423675128807474) (lf 16577880279) (lf 16577880279))) (node (node (lf 15100813469) (lf 123156241842220) (lf 8707800044979138199594) (lf 15100813469)) (node (lf 1630403) (lf 954848888547278876) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1135017065582231616) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 801722100888010760) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9740205152083120300038) (lf 3309875) (lf 6789203536828359393292) (lf 9740205152083120300038)) (node (lf 33538124898317) (lf 117658683621452) (lf 7674755370644922777670) (lf 33538124898317)) (node (lf 113813078204559) (lf 102258474123308) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664420122792) (lf 105014366601224) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 12013756563) (lf 3539297) (lf 7674647256766074994708) (lf 12013756563)) (node (lf 31339638579221) (lf 109955994976272) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672078421) (lf 1135030259721961516) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507124990160) (lf 1004406082002976804) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 121506572230805) (lf 878297595318222876) (lf 8117414159328276348964) (lf 121506572230805)) (node (lf 103916399583387) (lf 1080981565829988368) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 1135023662652096564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 1062972120223285308) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88255274414894044026257412) (lf 1008913530592428078) (lf 7748524321546269409330) (lf 88255274414894044026257412)) (node (lf 113812943986823) (lf 92363272060968) (lf 113812943986823) (lf 113812943986823)) (node (lf 942183) (lf 981902372551442496) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 936839987327189000) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1098981670956531720) (lf 1335429)) (node (lf 6715398561535624495238) (lf 954870335600754742) (lf 7453376419664914595896) (lf 6715398561535624495238)) (node (lf 14027399367) (lf 1008898681950601256) (lf 14027399367) (lf 14027399367)) (node (lf 7852630117) (lf 8265096218100487585864) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3178821) (lf 8117414146134136815628) (lf 42334217707533)) (node (lf 131403384938639) (lf 981901280086278228) (lf 9002956974950468698186) (lf 131403384938639)) (node (lf 62128917192781) (lf 1135009369000722476) (lf 62128917192781) (lf 62128917192781)) (node (lf 15772246187) (lf 860278797688422412) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838921751) (lf 3506553) (lf 945837291514511380) (lf 5838921751)) (node (lf 93091568025198314593222676) (lf 1116988373152940048) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587159) (lf 1080959575597252654) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329169461) (lf 1004406082137194534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270359) (lf 107213658423336) (lf 1098968476817227812) (lf 270359)) (node (lf 35738221977645) (lf 954848888547016732) (lf 35738221977645) (lf 35738221977645)) (node (lf 51132995575837) (lf 8265069186607118663734) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727732019261) (lf 1098992671106433104) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 73733) (lf 3473693) (lf 7305577262904345001996) (lf 73733)) (node (lf 101716168335525) (lf 1080966176089964602) (lf 9002956965054864048184) (lf 101716168335525)) (node (lf 59928820162635) (lf 7896107275837910876200) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986798631) (lf 981901273039798348) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301723147) (lf 3440975) (lf 936825694213242892) (lf 5301723147)) (node (lf 4362444841) (lf 1080987066810892384) (lf 9003074072938827055186) (lf 4362444841)) (node (lf 131956429430990) (lf 1008916274136809516) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135039063399416036) (lf 105012756414476) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12349341844) (lf 107212852920336) (lf 6936741473815424745508) (lf 12349341844)) (node (lf 9076653868811560468630) (lf 113254932676624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 963870381587218484) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980628) (lf 1004423674591936554) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1826967) (lf 107214866432044) (lf 7748461266753439596586) (lf 1826967)) (node (lf 138551150198940) (lf 1134992876326256668) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135030266232520860) (lf 1135009369000869946) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067049149) (lf 1099000919389798492) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 8707601870102859120652) (lf 4765048839)) (node (lf 837765199679471754) (lf 927851487487967304) (lf 936852082492309564) (lf 837765199679471754)) (node (lf 44535523139655) (lf 819750793317302316) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503794345) (lf 9150593980134220103758) (lf 15503794345) (lf 15503794345))) (node (node (lf 3422724115) (lf 3359067) (lf 7674584206371291693076) (lf 3422724115)) (node (lf 63225878470707) (lf 927833887449874448) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206032956583854226) (lf 981901273039798316) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911055) (lf 1004423673115541524) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537050976269) (lf 116561319460880) (lf 7305739405685070168100) (lf 33537050976269)) (node (lf 16711622825) (lf 116553870311440) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 963880277192015924) (lf 67626072629275) (lf 67626072629275)) (node (lf 16577650871) (lf 1004406083345154104) (lf 16577650871) (lf 16577650871))) (node (node (lf 352291) (lf 136350381572140) (lf 7305739413381651562546) (lf 352291)) (node (lf 1459212463857270788) (lf 1080949679992700956) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 106390194929471084095537184) (lf 123151745384512) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056439) (lf 747687700647411720) (lf 2056439) (lf 2056439)))) (node (node (node (lf 5033271307) (lf 3506487) (lf 7748434228663000907788) (lf 5033271307)) (node (lf 3020201997) (lf 123156241842252) (lf 9002920943954426413126) (lf 3020201997)) (node (lf 8781650092566125265038) (lf 116553870114860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117024664285675688) (lf 122607492284424) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1220629) (lf 3178861) (lf 6936804515414115024916) (lf 1220629)) (node (lf 64325524299827) (lf 117653515894800) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820693) (lf 819750793317351470) (lf 6241820693) (lf 6241820693)) (node (lf 7718199347) (lf 936853736860024868) (lf 7718199347) (lf 7718199347))) (node (node (lf 103914654638229) (lf 107212853215260) (lf 7674737337554715590692) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 1080987063388209168) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817037) (lf 1135030259721961524) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 122608834773062) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 107214866432052) (lf 9002920932959310135346) (lf 1368103)) (node (lf 7896134315035445444742) (lf 954855485616783400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892581) (lf 1080983764853276736) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 93464394285064) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 111056580591624) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 9002902921859335503928) (lf 8486322024707295297670)) (node (lf 12175256455500821782538) (lf 900812289283194920) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7852564517) (lf 8265105225299742343240) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136398098442) (lf 3293509) (lf 7674737324360576057356) (lf 81000834017453136398098442)) (node (lf 1071961176664227982) (lf 1135023667417153620) (lf 8707854105766852788298) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 116553870213164) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722662989) (lf 1004400582834143244) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1761431) (lf 3375485) (lf 990873288056700948) (lf 1761431)) (node (lf 93696104730989123407757334) (lf 109955995041808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 7896107279136445759534) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676543674628493180980) (lf 105014501244966) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86441664369572614215221262) (lf 107213658619944) (lf 7305757421183091310630) (lf 86441664369572614215221262)) (node (lf 68723839311917) (lf 1080949679992438812) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218715) (lf 900822184887844922) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 1062972121699680338) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 8707529812508821061644) (lf 2483200005)) (node (lf 101166412513444) (lf 13086851136) (lf 8707854095871248138296) (lf 101166412513444)) (node (lf 5167996941) (lf 954855485617045544) (lf 5167996941) (lf 5167996941)) (node (lf 1892551) (lf 1135023662652096588) (lf 1892551) (lf 1892551))) (node (node (lf 13892706443) (lf 3211601) (lf 945832893468000268) (lf 13892706443)) (node (lf 7583834157) (lf 1117024662070427760) (lf 7583834157) (lf 7583834157)) (node (lf 50033618231379) (lf 113254932774956) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554371817700) (lf 1062954524816015372) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 6107127827) (lf 95668450738192) (lf 7748398213060121411620) (lf 6107127827)) (node (lf 66524279136309) (lf 123151745286160) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 102259682132020) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 860290894866645042) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 109962102112300) (lf 846770194340085802) (lf 1318945)) (node (lf 516155) (lf 9297996768450533867548) (lf 516155) (lf 516155)) (node (lf 794719) (lf 109956263641152) (lf 794719) (lf 794719)) (node (lf 139104127525053) (lf 765688905285599240) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355901063) (lf 3244331) (lf 747674509863337996) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 1008916280780783688) (lf 8707809062073997606972) (lf 8633913991695749628042)) (node (lf 100948774286038799349235726) (lf 927837185984806956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16711983305) (lf 9150593983432754987092) (lf 16711983305) (lf 16711983305))) (node (node (lf 5570453523) (lf 3539291) (lf 9002749779680795328532) (lf 5570453523)) (node (lf 133603213631667) (lf 1080956277062172688) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610195) (lf 1135023662652096556) (lf 64327403610195) (lf 64327403610195)) (node (lf 1974385) (lf 860278799299035172) (lf 1974385) (lf 1974385))) (node (node (lf 85835946946058649289785356) (lf 123158389325840) (lf 828752497295687716) (lf 85835946946058649289785356)) (node (lf 32439015923739) (lf 1008919572671741968) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 119852807847988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528305946681) (lf 891816085010505788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1400995) (lf 107214061076526) (lf 9002839868166017318962) (lf 1400995)) (node (lf 1630279) (lf 9298113862040845713436) (lf 1630279) (lf 1630279)) (node (lf 123709958095056) (lf 954876376337989696) (lf 123709958095056) (lf 123709958095056)) (node (lf 2023663) (lf 846766893925957640) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10403029131) (lf 3391803) (lf 7453313345080875483148) (lf 10403029131)) (node (lf 7315234829) (lf 138551552344140) (lf 945864779305205830) (lf 7315234829)) (node (lf 53331750412365) (lf 100059853537324) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960523) (lf 122609505796104) (lf 7449960523) (lf 7449960523))) (node (node (lf 10182981059645083369476) (lf 3375473) (lf 7674692292762348781588) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 136347495268368) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785941) (lf 1080959575597154350) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662515) (lf 122606553071652) (lf 16443662515) (lf 16443662515))) (node (node (lf 121508719763613) (lf 927831143905607708) (lf 9002902910864219226148) (lf 121508719763613)) (node (lf 9224227823600260169882) (lf 1135039055815114768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 954863182198341686) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 111063492919370) (lf 16980599027) (lf 16980599027))) (node (node (lf 56628003266567) (lf 116561319460916) (lf 1062947375842787378) (lf 56628003266567)) (node (lf 1646665) (lf 1080956277062205480) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 927851479636213832) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1098976173398310920) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 1062950674377408520) (lf 90119)) (node (lf 100617059377319) (lf 138551552344116) (lf 7453331383668640809016) (lf 100617059377319)) (node (lf 44535120453641) (lf 7822203205952626606120) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 1080973869248512072) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3350935) (lf 8707691942095406694412) (lf 11476885643)) (node (lf 1433647) (lf 1008919577168183374) (lf 7748569370736682729546) (lf 1433647)) (node (lf 44535523123217) (lf 1135007169977434156) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846266603) (lf 129755190755336) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525670547) (lf 3178869) (lf 7453376399873705295892) (lf 117108525670547)) (node (lf 64325255864341) (lf 900815587817930768) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 7822257252446690033710) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16309182643) (lf 1098983323445657636) (lf 16309182643) (lf 16309182643))) (node (node (lf 6936696433977169445004) (lf 963877533110681628) (lf 8707800041680603316260) (lf 6936696433977169445004)) (node (lf 68723839311931) (lf 85765396987932) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 900819986133090358) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315707) (lf 1062972121162809418) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335443) (lf 3391763) (lf 990907372917112840) (lf 1335443)) (node (lf 3825541159) (lf 102265520750650) (lf 9002920936257845018680) (lf 3825541159)) (node (lf 129207314768011) (lf 1008898681950699560) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443613413) (lf 8855446071655795523656) (lf 16443613413) (lf 16443613413))) (node (node (lf 9463480452) (lf 3162443) (lf 7674755338759085572108) (lf 9463480452)) (node (lf 7583686701) (lf 1117010368419266646) (lf 1098992666073038928) (lf 7583686701)) (node (lf 123709085573321) (lf 136347495432236) (lf 123709085573321) (lf 123709085573321)) (node (lf 110016824881924623630630956) (lf 891817738975625228) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12416376981) (lf 3539325) (lf 6789149506826970382372) (lf 12416376981)) (node (lf 135802102669479) (lf 900819985864507408) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 8855446057362144362542) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028053) (lf 1098983323579875366) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1826977) (lf 1080971124227833896) (lf 7748542329347709157414) (lf 1826977)) (node (lf 68723570745373) (lf 819740897712701468) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218709) (lf 1008908577555349562) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 129755190755416) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 6936714439023520940044) (lf 11074183301)) (node (lf 90068884532267570048622626) (lf 123156241842240) (lf 8707755018878469062716) (lf 90068884532267570048622626)) (node (lf 59928820162573) (lf 8265096200508301541416) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 1117012562409111628) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 3359063) (lf 1098955282677694476) (lf 1140957193)) (node (lf 7583834129) (lf 1080949679992307728) (lf 7583834129) (lf 7583834129)) (node (lf 120410953392339) (lf 131948912148524) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449731119) (lf 860278798225293332) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698127515) (lf 13086752784) (lf 7305712384087305895972) (lf 14698127515)) (node (lf 66524816023605) (lf 927851479636181008) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691792317210438565960) (lf 116553870213172) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712130791) (lf 105015306551346) (lf 16712130791) (lf 16712130791))) (node (node (lf 6509830161) (lf 117660831105068) (lf 9002902914162754109482) (lf 6509830161)) (node (lf 1564847) (lf 900805692481929244) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 1008916274136809536) (lf 1827035) (lf 1827035)) (node (lf 1139544861982818492) (lf 76971719622664) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 9740205138888510980100) (lf 3162419) (lf 7748398199865981878284) (lf 9740205138888510980100)) (node (lf 33538124898341) (lf 113262784528460) (lf 8707854098070271393852) (lf 33538124898341)) (node (lf 114912858300559) (lf 1116988373152940076) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174882985) (lf 12818571352) (lf 16174882985) (lf 16174882985))) (node (node (lf 14161191059) (lf 3473761) (lf 6789203541226405904404) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 100059182366736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933397) (lf 1080983764853276716) (lf 5704933397) (lf 5704933397)) (node (lf 132507192107217) (lf 1004400584444756004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85837127663781805736230924) (lf 878294296783290396) (lf 7674692301558441803812) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 1080980466318344208) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 981901273039798324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259286072) (lf 122608163684412) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 88255274414894044227608610) (lf 954870335063883822) (lf 8707709977384637136946) (lf 88255274414894044227608610)) (node (lf 12027736546106405347334) (lf 92362466754600) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 876645) (lf 1080980466318344256) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 1098968476816801800) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 103359999082504) (lf 1106053)) (node (lf 127005875314855) (lf 107214598144054) (lf 8117414170323392626744) (lf 127005875314855)) (node (lf 5973286921) (lf 92363272126504) (lf 5973286921) (lf 5973286921)) (node (lf 1990819) (lf 8265069196502723313736) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3506497) (lf 7674692288364302270476) (lf 1155085)) (node (lf 96218744414351) (lf 1117005970372755534) (lf 9002947967751213940810) (lf 96218744414351)) (node (lf 53331750395977) (lf 981886979388424236) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943787) (lf 1004384090159480844) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 3375481) (lf 9002920916466635718676) (lf 117108525670533)) (node (lf 64324987297813) (lf 981880382318559248) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 963865983540789294) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1004400584578973734) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117414155484147122316) (lf 1116999920441557020) (lf 9002956954059747770404) (lf 8117414155484147122316)) (node (lf 33539064438813) (lf 900805692213264412) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555702301) (lf 8265042165009354391606) (lf 53332555702301) (lf 53332555702301)) (node (lf 9298289549712696230074) (lf 122609505861712) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 872488965) (lf 3375389) (lf 6272559594774731063308) (lf 872488965)) (node (lf 2751766537) (lf 963872585778118714) (lf 9002947957855609290808) (lf 2751766537)) (node (lf 1053962173196812426) (lf 900812289551695912) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927751) (lf 981897974504865868) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3457357) (lf 8707773006888699510796) (lf 1171471)) (node (lf 4362461201) (lf 1080983770423492698) (lf 1062964968028831826) (lf 4362461201)) (node (lf 1080987069898670280) (lf 954873077803057196) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 110016824881924623227781164) (lf 936853735249412108) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 101165808402580) (lf 3441023) (lf 8707610890496253411364) (lf 101165808402580)) (node (lf 9076653869361651925158) (lf 954865381221548048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 100059853537332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135043461982863588) (lf 105014769680426) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1826971) (lf 107214061027372) (lf 9002812842170206535722) (lf 1826971)) (node (lf 16912982202) (lf 85767007666204) (lf 16912982202) (lf 16912982202)) (node (lf 1135030266232520916) (lf 7896107285733515526202) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067245757) (lf 1062970471157170268) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 7748371178268217606156) (lf 4764803079)) (node (lf 129205167055019) (lf 136352529055808) (lf 8117477222917199183932) (lf 129205167055019)) (node (lf 59929625468941) (lf 9150593959243499175976) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175128745) (lf 1135030259721961548) (lf 16175128745) (lf 16175128745))) (node (node (lf 5435957257) (lf 3539287) (lf 6789140490831622602772) (lf 5435957257)) (node (lf 32439284441139) (lf 92363272028176) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056162730178) (lf 1080977167783411756) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194287) (lf 1004418175557320724) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698373275) (lf 113260637044752) (lf 8707664933691781955620) (lf 14698373275)) (node (lf 12416639145) (lf 1080973869248479248) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978123) (lf 138546787123252) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880247) (lf 1062954527366152242) (lf 16577880247) (lf 16577880247))) (node (node (lf 1843361) (lf 123158389325868) (lf 9002956957358282653738) (lf 1843361)) (node (lf 1663171) (lf 963856087936237596) (lf 1663171) (lf 1663171)) (node (lf 53332555800657) (lf 116553870311488) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007727) (lf 891794094777597960) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9740205152083120300036) (lf 3424565) (lf 6936777489418304241676) (lf 9740205152083120300036)) (node (lf 59927477723179) (lf 117660831105100) (lf 7748542346939895201862) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 4295393324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080990369708572840) (lf 122606552645640) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 14161240211) (lf 3162467) (lf 7748434233061047418900) (lf 14161240211)) (node (lf 64325255864371) (lf 5100634128) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852466261) (lf 1117024657037197356) (lf 7852466261) (lf 7852466261)) (node (lf 1990771) (lf 1004411579561197604) (lf 1990771) (lf 1990771))) (node (node (lf 103914386186381) (lf 107212853116956) (lf 8707709969688055742500) (lf 103914386186381)) (node (lf 138001394393259) (lf 1008926169741606928) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956382669815962) (lf 981902372551442484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130745) (lf 1099000917242314812) (lf 16712130745) (lf 16712130745))) (node (node (lf 125355601207458) (lf 1080971124630487086) (lf 891810588660383794) (lf 125355601207458)) (node (lf 127008023060679) (lf 900812289283031080) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 1080981565829988416) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 91265370996744) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 936857579513495560) (lf 1597573)) (node (lf 8486322024707362447522) (lf 963877534855512118) (lf 7674737348549831868472) (lf 8486322024707362447522)) (node (lf 13960290502) (lf 819747495453573160) (lf 13960290502) (lf 13960290502)) (node (lf 893029) (lf 9150539933640156676168) (lf 893029) (lf 893029))) (node (node (lf 42334217805837) (lf 3195205) (lf 8707709956493916209164) (lf 42334217805837)) (node (lf 855780147877691534) (lf 1008922877850550356) (lf 990902974870650954) (lf 855780147877691534)) (node (lf 53331750395921) (lf 109955995140140) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224444023324234301610) (lf 860280996711710732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237139) (lf 3539321) (lf 8117513229723985657876) (lf 1237139)) (node (lf 1499191) (lf 1135002771930857488) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1116988373153087534) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676557187077582389332) (lf 1004411579695415334) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 270351) (lf 878301994170105896) (lf 8707854084876131860516) (lf 270351)) (node (lf 35738221977629) (lf 963856087935975452) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 9150539923744552026166) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558125) (lf 1098992666073096272) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 7453151215494289850380) (lf 1409392645)) (node (lf 11342766245) (lf 1116999922454822970) (lf 990893079266000952) (lf 11342766245)) (node (lf 44535388921869) (lf 8043681228427855724584) (lf 44535388921869) (lf 44535388921869)) (node (lf 6912794663) (lf 1008922871206674508) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723143) (lf 3457359) (lf 8117504218126684389388) (lf 5301723143)) (node (lf 3020234769) (lf 1080987068958376032) (lf 1062970465587003480) (lf 3020234769)) (node (lf 1080987069898670280) (lf 1080973869248479276) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135039063399416036) (lf 122604942458892) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1269787) (lf 107213658325008) (lf 7305676355290286866468) (lf 1269787)) (node (lf 1515577) (lf 116553870213136) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1135007169977434164) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982748884) (lf 1062954526829281322) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1564815) (lf 4295327779) (lf 7305757423382114566186) (lf 1564815)) (node (lf 16912982172) (lf 819740899189112860) (lf 16912982172) (lf 16912982172)) (node (lf 1135028616763703452) (lf 8043735281518988918842) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 1099008064269221996) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 9002749775282748817420) (lf 11208351879)) (node (lf 1053944579064422562) (lf 954873085252239432) (lf 8707800054874742849596) (lf 1053944579064422562)) (node (lf 61028197556295) (lf 95661806960684) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712081637) (lf 8265105231896812109908) (lf 16712081637) (lf 16712081637))) (node (node (lf 5570207763) (lf 3391835) (lf 7748371182666264117268) (lf 5570207763)) (node (lf 92487031301390908245950482) (lf 954855485616750608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1008922871206674476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040911023) (lf 1062972117538930708) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129237020685) (lf 117660831105040) (lf 7453313358275015016484) (lf 51129237020685)) (node (lf 136351858475176) (lf 123151745384464) (lf 136351858475176) (lf 136351858475176)) (node (lf 104576584825608357357961290) (lf 1008916274136809524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9150697582724241866934) (lf 105015709204536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 136352529055788) (lf 7453313365971596410930) (lf 417827)) (node (lf 1459221259950292996) (lf 1116978477548535836) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 106390194929471084095471648) (lf 131948912148544) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 765702099425329160) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2885804043) (lf 3522871) (lf 9002812825677532119052) (lf 2885804043)) (node (lf 7315234853) (lf 123158389325900) (lf 936857580050448454) (lf 7315234853)) (node (lf 8781650092016033906830) (lf 131948911951916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925227) (lf 105015708942344) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3244397) (lf 7674674278363839266836) (lf 46732801187861)) (node (lf 29140480991253) (lf 119852807585808) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045589) (lf 837765192095268910) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 945860936114782244) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506840682645) (lf 900827138327379996) (lf 7748524313849688014884) (lf 121506840682645)) (node (lf 9224227824150620029098) (lf 1117015860944044048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 1135039055815114804) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1004423676470984774) (lf 8389615707) (lf 8389615707))) (node (node (lf 30239724216359) (lf 109964249595956) (lf 936846584934170674) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 963862685005742120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 1080987063388209216) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 891810587452260360) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1062960569982205960) (lf 1597575)) (node (lf 1384489) (lf 1116999922186387510) (lf 7674755362948341383224) (lf 1384489)) (node (lf 12175328513094859710474) (lf 92364077531176) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 827429) (lf 8855401035659521736776) (lf 827429) (lf 827429))) (node (node (lf 81000834017453136196747268) (lf 3342661) (lf 7748524300655548481548) (lf 81000834017453136196747268)) (node (lf 8781505959233624260750) (lf 981902379597906006) (lf 9003074068540780544074) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 117653516058668) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930637) (lf 860288693293219852) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14429642899) (lf 3391869) (lf 1062930883168370708) (lf 14429642899)) (node (lf 101717107957927) (lf 116553870114832) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 8855337970971087274030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028083) (lf 122606687289382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1319067) (lf 954870334661230632) (lf 7748479278952925855782) (lf 1319067)) (node (lf 68723839311901) (lf 1116978477548273692) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 102259682181178) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 1098993765584617535) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 172037) (lf 3440927) (lf 9002677717688710758412) (lf 172037)) (node (lf 1400875) (lf 113262784528448) (lf 9003074058645175894072) (lf 1400875)) (node (lf 59928551710733) (lf 981877083783921704) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892519) (lf 981902372551442508) (lf 1892519) (lf 1892519))) (node (node (lf 11745222791) (lf 3244369) (lf 8707809035685718540300) (lf 11745222791)) (node (lf 7583670289) (lf 1135039060579942512) (lf 7583670289) (lf 7583670289)) (node (lf 12470512453668972429395) (lf 116553870311468) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 138554573168868) (lf 1062972117002059788) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 6107389979) (lf 107214061027344) (lf 765702102512386084) (lf 6107389979)) (node (lf 35737953558569) (lf 131948912050192) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 954865381221548084) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147479) (lf 1004406082942500914) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830097) (lf 109964249595948) (lf 8707709972986590625834) (lf 2214830097)) (node (lf 516151) (lf 900805692213428252) (lf 516151) (lf 516151)) (node (lf 778331) (lf 927851479636181056) (lf 778331) (lf 778331)) (node (lf 1139548161054703836) (lf 828739301008310280) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 6789167508031340363788) (lf 13356032135)) (node (lf 3020251173) (lf 1080973874818842696) (lf 9002956967253887303740) (lf 3020251173)) (node (lf 100949364644900102929465358) (lf 954858784151683116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16711983273) (lf 9298167936022699835476) (lf 16711983273) (lf 16711983273))) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 9002758786880050085908) (lf 82814444134824463330082835)) (node (lf 837769598262853778) (lf 1116985074618007568) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972369429) (lf 1008923970718318636) (lf 48933972369429) (lf 48933972369429)) (node (lf 8657969261) (lf 1004393987374891044) (lf 8657969261) (lf 8657969261))) (node (node (lf 85837127537679366701088780) (lf 131952334995472) (lf 8707691955289546227748) (lf 85837127537679366701088780)) (node (lf 67623924949035) (lf 1080977167783411728) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 123151745384500) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515480) (lf 1004411581171810364) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1466531) (lf 95668450885678) (lf 7453331380370105925682) (lf 1466531)) (node (lf 47834058006599) (lf 8043744272225569259548) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095008) (lf 1008919572671742016) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023647) (lf 891802890870751240) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11476770955) (lf 3440955) (lf 7674674273965792755724) (lf 11476770955)) (node (lf 33538124849165) (lf 954876381639639118) (lf 9002956972751445442630) (lf 33538124849165)) (node (lf 62127843434573) (lf 900819985864507436) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960491) (lf 122609640030216) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980840616371454885892) (lf 3441009) (lf 7748479269057321205780) (lf 83418980840616371454885892)) (node (lf 33538930286613) (lf 138546786959376) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470319253) (lf 1135002771930906670) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880275) (lf 990896932388569124) (lf 16577880275) (lf 16577880275))) (node (node (lf 103914386137229) (lf 927848736091652124) (lf 7748542328248197529636) (lf 103914386137229)) (node (lf 1548349) (lf 756690502258327580) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 963870381587300406) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 122609103208522) (lf 16980599019) (lf 16980599019))) (node (node (lf 56628540137479) (lf 117660831105076) (lf 1098976173398622258) (lf 56628540137479)) (node (lf 5436416071) (lf 1116985074618040360) (lf 5436416071) (lf 5436416071)) (node (lf 1925351) (lf 954873077803089992) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 846777889042399240) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p34469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f42ad54078f060dda2ecc5bd0bb150162a085371895500e31f8670a8031b2c36486108ebf16f43fa939f0ebe4ffe4728911922624429fec5bd0386162c2ea53fb9bce37bc25e8df4a7f318fc33650b18876113485853f78faa1efa9d3c03f01fa4e9c1ec44d38e0e134a9fac3d10a110fbe2e4875107de14ba269c0f109a54fce9ae93e50c214fc61e786950c214fb62e293ec86f30f0c1bc53ef833e06a409553ed839e177a9f5c803039606a40c553e981ce13529f3c5c70b92133a9f2c6470c861fa216bc1d705ad4f8e1598d16a7c30f4407384d2a7bf1e0c1bc53dd87a2134a409c8df10254f6e08d8332a7b3076c31f821686f70f0c1bd53d787861e0c1bd53d5828a06329e9c6950116096a9e8c5ab09714f3e3f5870f0f450a761e3829c83e7076431581f2a79b4f348308265212d4f3613d826120d5323e13c8c8ea79707540398244a7930a649e3c6d70da618422a4c5110a914f160ea80730495178e25685e2a76309c49d853c3a7864f1421d90c8a78b10e49e1d0af089242b29e0c0cb019e3efa9dfc7ed0f454ef608e852ca77700ec9d953b9833e06a409653b783aa01e412553ab83b24eaa9dac7310df614129d9c61707b54ec622686170cf60754039803b049621641ed489d91be22729d7c19f035204ca990c0d7007a0c3c274931926414eb646f882aa75701140f953a98c4e1ee439753a7913e20b6443882ca74b17fc300878e9833192460c53a381ee05829d0c6210c7e4dca9cfc5410ba94e763f883caa73716f43fc84a10bad4e6697b8844a72f4dcc3f453958ede1fa2433c079049107c648c8866826b076402381f0826304c40d08134a72703c426b431b877e0c6a9c8c03507ae019c44bc80d112d4e3e31292f8a71b00d41eb538b879a016406183faa7130c7c60c538788924a8a9c2c44d21694e0e3129381808a4be29bfc08108554df6250848916a54dee2de85d702be4de64719377924220c29bac11d02654dce3bf877d0c2102b65c88579198502a60548011015908660ed8218a6e302042164c1983b63062946d28d087a10ec85c528da51a1134853536f8c461dc4336536d82761572239c5cb018611ca9b5c081085d4da6224844b21714aa685b844d25514d9e31086890d714d9644788e991d623a29b1c04301c200aa9b0c77b027e0d8a9afc3c30f164d7636487e8a6b717142d485dea6b3171c1e1878d0fd14d5e39387c283231c1c07882e2831f063c0cf8190a66f17cc99b86aca6ab0bec27c80d501fd4d4e31b805507d14d460f4934f80d24d36423880d923620329a5c6cf0dd94d2602180a4a68f00640525345808605fc05653438086060405653418f061fa299fc8f710914cf6021933b83020292227c799089e1ab2223c02f088e032404d53398f7a1aea99bc8f5123223ba27bc79909ee1c7299ac1d100720a0c0f65333887a488a414c67b04e21aa2401c1cb025d03e644d8803105203e2998c0a302d205cc0dd532b913223de48688f690b34cac42c532f8cf21082996c755024a0cc2995c91911294ca636e84b2a64f035c07e53258dca1fa2991c7050f1a0b92990c61d061e07b298fc755024a14b298ec6f101ae130a98dc8fb10514c664259317900620a407e5315833a235c490883ca6271dac3f453118d9a1bb2987c6cf05394c363b388711256243a985c7810ad54c2631281eea60f4c1c13b82751f914c1e7dd827d1fc94c1603f80a2a60717142f152ff879e4bfa357c63f04720c9402d821a8d571abc2f386aaa603049c0dd52ff8d2a022c21640e181c603840dd52fd90ce246448344738db211ca97dc3c705354bd62e586d908ed4b960ef92e490af172c23948099012215a451c8df1145229e97a88589143246445347ff8ffe228297cc1d903e122be48188aea5ef246442c48c5823a06ea434c8031189214e429891b10d14bd648c88f4852f0f1c14b486b90a6246c42d48519232214242ec86b121a2172979c1d903e54bc647388239206208a35fc11f024600aa35dc6bf0bee1aea977c119022e00aa976c781028e15aa975c6a5012a11426c1c6210dd9306602f821a8e6f039417147318e6e17e43984c17982e0d1c19c83451831305e60b8d83067630aa60bc33d0692305a974c27704ea097c8354da7a32609f48284c91a33209f482b4c8f84fa098c8df4c8d9b4e0e541c08c8f192215cc6464da7a5d2369c1c48ca10ae6328a6d3cda70ae63692974cc9d07123682973c4eb09c248c2972c0e50dfa0b8a971c1cb25c3046c09952df8286051c2175225887a113491252d9a5b2425c2259266a5b31134224909483d307440f452d383b6180416e821ca5a34b4c96c92d0a5bb41bc82382f921314b6696c917105d647a2969d2d306020ba417e9150a5b70f4492f909924d611345358a73097a29ba96cc2ef060a451296bd2cb149a251c15989e0a5974b2c4f782af12c14b4696892d3a5a60bd41859142a5a7458417891dca5a3454c8e982f924254b3696892cd25a64b5670284a116894b4e24d84851c614b469688e4b16b2127470352d1a59e389e7138497169d4b3e247849308f62d72966c491092a11fc70752cb85620b1c49f52c980ae016c0dd52c785620b1c58a52c5869e046c09852c38086044288bc4db09d6445a960c4f107a94afe95f90c508964ada95fc44d0892430a95ec1c90795) (ReplayFast.packedGroup 6 0x222aa49c8870ab5229645288e6a9230424081802aa91f4fbc0c4548d830604c2a45c8b911e15226465851c9a9b0cdc0984c79852e0a74369825a96472c8c63c82bb1a99521e427889ea90b16742ef54838ef6106c2ae548181721182a3fc78d0add51f60d181b1025551ee29c947987be1d0c08a851ca8ef046c198545d8d3e1fb42cc813b0eee106c3d2945d0ab951d69bb883ca8e720e44935471827e1dec1b2546f834606c40965415a82a175aa36c63f043151ae0e685ab0bc151a60e69302a8cf18a40f75465828e15b2a31c19b28c31b0c22f545f8c920fe2a2ec8871249516e141933528b34cfc356545786ca08fc97d54558b565112a29c0f5025951469b285d6a89f046c097544d810202aaa25c16326f2175aa24c6c307be1182a23c7fd112951160e685de904b209446e482191622082a21c6cf25f5510636c92faa87f21a444d54378eee156aa16c10b0259509648488f2a82b1e94a09c90911c55026023938ea7e7201c47053db8c7a4f26310866ca777067447853a18c3650b29cfc3eb0a5d4e763bb88eaa6f71b3c14c4883910623b29b6c87b06c54da6078870705c94d76007801b02214d5648487a8a6631e8c30a87a4a6430f1ca1b52c183b64fca14ac3c705294af602193308537076c14d475f8a821d7a954c3c527b524ce1e393c89263070c9bd492f83b65092496c7f5273d13de30a84f6889f1854227492ba6d24aa2494c5c52829248615a9412923f16fca04491b889a4eea48cc77f26b9244e0ed93a0921b0eec9ce490383a24c82433c68310cd23ae2df936c91bf00fc9aa41e583a20792123c1d5048d092e0ea824a8493075412445d78b7a175a18ec3bf063908160e982048403074c100420383a6080a146c3c1051907ae0e881ea83cf07440f3424583aa09120f6c1d103d90b660eb82d891b70eec95e43cb87760f2a449c03f258115662df85588abb16fc2ae445f8b86117a2abc5bf0aad20ee449883a9123224c44848839126220a43bc89310ed20964498824833b23ac0ce483791d620da45cc8eb1171221e47588da801b221c006484f910e213a40fc887103d20564438814900b237c402481d91be2072480c903120122de48188b6914b240c452486f922621ba465c9131195037e49080de9213248448f48d79242235a456c921115921f6490887c908724ac42148079256201a46ac92b11a9231e49588c6916324ac458487b925621ea438c92b10e123ee47d890891a723ec469488591f6221243cc8fb10f122fe48688be915324344544865921a219240dc90d103522f648d88bc90c7246c43145f3923217ca3fec9190ff9230648c88c08fa724c43e948f3925a1f4a478c9330fa523be49787d2908724a43e945f391de17ca420c8f30be520fe47885f2833b21040ce483b90860672413c83f0339201e41d819c81bf209c06f400d900e0032402c80500192006400800c8ffb1ff40064831838616f42eb88e3124220c409c8161123e1de43d188e1125621ec17d836286c30ef41b04363877a0d8a1b2c3bd06c9156e2df855a8a37170428d451f8b82147a28ec5c10a3911762e1845c88b7170c22d44618b8611822eac5bd0ba917462de85d08ba716f42e9511789e2445aa0bc1c9282d501e1e19406a617171c98545e38b8a178a9dec5c927794fc60ee93f0a7bf0f0c9ef53e987a24fa29c4c64927114e6e0e3939aa76f1a0c9db537f879e4dfa9c9c70727254dae1e7936aa66b186499a535b839a4d6a991c1df26454d861de9360a61307649845371879e4dc2987c3c7261d4bb62d292ec85330f1c14c429f878e0a7a0f7c1d903dd11de2e5847684ab077412a425983ba096212bc1dd04ad159e2e3856688630f3c218442b879e10aa214c3cf08511cde0ef873688e3172c238446f8b9611ba23ac5cb08e90cbe1e2832e86670f141994335878a0cd2267c3d1099d0df61e1837c86ef0f0c1bb437587860dd210dc1db0435085e0ed8216843b076c10e425b83ba096a16fc1df05bd0b8e0ef82e289af0f4426b44d187a2134210ac1db04290fe61e683f88a631724298452f8b9214ba296c5c90a590cb61e2832c86630f1419842e783be0b9a170c1df05c10b960ef82e484bb077412e43fb879a0fea1fbc3cd07ed0fce1e683f287eb0f341fa442d879e10b2217c3cf085d13561e884d48a531724294452b8b9214aa2efc5c50bbd15be2e3856e8ad7171c2b545698b8e15a22b6c5c70ad94b7e1e792de8bbb17142ee45e18b8a1782a0fc3cd283d50661a99418a87b18a49c053e787a24f9a9e9c1dd27a550ee3158134a63f172498f419183be0642996c3c526591abe0ed86ae8c87188c397429b842a086c321829aa873039c088483d907a0672a1bc0e701c24ef49c5482b91be20ac07e5435823a04b2a19c875119b23ac4664873922621caa15d42b0e3550c608d8357026150be0e5812ca85b1c6c1ec942b913a242aa14c0d5274d509e9d6890aa84b015ca0e8218a847073c09954218d621acc30842958fd20a540dd541f80be19241fd541d817e02ec015541b8c06007c10c5419878a1d2c08d8330a82f16f43fd85d4a82b169c2ef537d892a4df2a09c2b705722cfa88ac4ef09ca13e488a44d387a2134aa08c1c1070a04e40b0540f8c4219c2a06c7f50a82162c9fe940b838623b40b08839912620e2a04c13f0ef6)) (q (ReplayFast.packedGroup 6 0x565634a808b04b9564e44f881500d55626ac481e8ab1f06cc0d283c5078e563c9ec55918d06107aac7c239026556361e183c51e15562e1708f46ab134d34035551da69a07a2994c45326512016402884c9c1f54749678e0f09022d32ac3c64900be0872ac2c5ff00320872ac1c68926d55606422884d1092228440e88f7083e026c24686a8aaf7118c97f54cba97e07b2a13c55f26d53c9e1e183c501e21c1c1734f258d121ad2790c3c3078e5592789c3c3078e526207ec34101fa509c38d4f0d82fe0eb2276c4ed2ad533f66a582af19f93c2e37e82e09dbb18a49d544ed89da3b740238f0b29963c92785cf0b1e423c9c1e283c329fa3c343ed86992af63c4c3e082f50f36353c5da957f870a3502abdcf0b07860eb2785cf21078a0f0ca7e8f0d09da3b7402387db078e4bcc2fb862904ae3c94785957b030655f63df83aeaaf71a6479387db07863c4c3e082f50f360d6c6a04f2189da3b7478ec04703e53b1e039809e9d2b0604a264e7186b619ec9e2471990362122276c71909da087c73880331d2a2134415c61f03d11c6638c8f0d1e420be479382f11e260bdc76383c3075a0ebc0bf87b910553a5673880331e3a227430f8e949e4313b47388033043e187c0f5884d113a3c7474ac40f07b23a541eb4f1b8df63c6631187329d2b136427884db09d613bc7638f1b1e423c9c07386fb27d2157c78c843d1d2a55e60c092c2aaef1edc3985433a86654faab6cbab17520e1c5da55698f7a0ec2ab2c07f04a9558e31e83f8aac31bd406e84c08e3313b410f83c3078a0b8416f819129fa1bf40698f1b1d8e3c9c274830f007a187498c81ea89db1c64786956109d921b647d884a8e331c6476e83c52ac613b2415cf2505063a52276c3c509da34bc60583c72ad11c66ab295751e1a13b479394091d8e1c6401f84f92ada1bcc16b882b10d955d61e183c505c20b7c2fc801325f155b6ab082fb1e1955a61548cf49e231ee41d7471987860f1406980d505be3c32276d56d1dba39c411783c507860694ab981b3025a53f47868f111ce21dc479386f32ada3b7430e80331e3a1d64ab48c0d181e07ac42588fb0e361c642768791070e3c847898183076155ce0d981a5026555c637d93e8aadf06cc0d2812eaadb5024ab5c1b3034a04b2788d569078a2c8c1ab8f1106820d0c6075569aac23c34ab48edd2aca3c9c17d94091d8d55a6ab08f0d078a558aab3c77106ad558e1758f112ac60d5aab2c1b3034a50ec096556187860f14ab0556385f21dc4793556185c20b7ca7e85f90dfa004c76392f91e4e0c3c76e555f89564c0aaaec3991219556e1de8779108534eeaad8d43070e34eaaadc38d07323672aacc387022a1d0c1678339063624344388888aaaf521c0f4555583ba076c14c47018e0a1c0287bd0f7245e0c3c8ac5553807a0792aa8c093037e058aaa7c68b0d6952b605c94acaa0b071c05995050bb15536026803500d6225c1ea554b829e1e342b555498e4e1dcaa7bc7ef29ed551e09c877906c555163f785770bad550e2599302aa83071c24e85d8aa7f1d0c08a831caa7b21cc43f553ba2de08bc809553990fa23caa09c61f07b11ea6a0987a8a6c701fc0ee9362aa6f09f413b9044aa6b421c13a915e9c1304e41c987791c111d7e386875e9b4f369ca99c27704ea4312a98c1250a6154be3bb9414aa5b324413b827324d54a7639f876281df4f0c21e844d253903ae07780eb03754d1e94c843d218939560c693d50286096a5eec58d0b1e161c5ee4b77801e4d1a5b0ce5516ee11f45b04e55892e120472a552b878605140dd54c981821b34a645529828a0deaa93c7870f16360c30855258db2030c23a54f1822a53c2a38c383048251c2a91d4fd25a1548603f951f8d1609629ebc3ab27ad382643d836496b754745ad849d1c11547623e8497091e2d1aa8dc14527bd2cae19c8b2aaa334f7c9d1c6fd0e6519d609d857f274519ce33985f50ce9545e05f821105395456082810d0055544e263852caa23189c39754f38db253caa87c29703620cd2a86c013014d542e349825aaa132d046fc82bf194d541e4408160aa0b117ca81c8b711cd54061679360a9ff0b3c1b154fd81ca0b7aa7dc87b26c153e6092852ea9ef1754a0987a2a82b1fbca0a54f5a83a0a722b4c3d1079e15a2a79c0c3053953c63a1831aa9df11cc9e99440a9db04cc098810d25dd5226a4488b4a9d720ec45d54e9822a1d0c9dd54e7a8e6058a440c8371101539602193049063164441854e38276156aa70c20705320a5c3ee81b10665537e263931ea883030ca2054dd8136536e40f889ea9b31f6c3e254ab878652aaa6bc64507f15356443813b0eee067428a855aa9a7025c84b54d1828e167c0c654cfa5de04caa66c5f70c0e1ccaa65c62925e553261f68474a98f072c0c654c591ae238aa61c163298320dc44754bfa90e0f62806d08f018e4032a5ec1cb030d526e09c949a828305040a1802aa9770474297549b8726526aa5cc8d711654f5e0a293d6a96f1f543e254b5846e50eaa59c1cb27a952c63a687e8a95f106ca56c6c708bd52ae3c383790e031c043f454a9808e4bcaa53c88f11d21762a52c03b013d528e3c5837aa943072c099412b808e04aaa4fc5910fde175aa4ec7d706f5526e3bc8364a9331a2c12b506584ea4192462c5c91189525e3d294959212) (ReplayFast.packedGroup 6 0x1aa274fc075087e026a734c5af0b7236ee0a3856e9b4b01d433c8da49b7319ec13893c490830c7c10d4809901221026d2c43f083d366e18f82e29b0b04742954cfb8112022c1bd4cf58eaa54c2429c5f70bea118c1fb883f803210b23f3c04103d918b606e82f105b217a40f644af878a087cab342238c3e01043ed81a5035a3a6c11182f105d63a8474f8d231d723ad42ef84eb095e3ac437d84ff2ae215b420c95c3263218b4426889d07b6112475e8771275118b630f804110a607a41358ebc895f13ac1788ea10c3e010425788531d7a18b42248d07287e0f6a316c2f11d420bac74f88531d7a1bd430f804109da074c2a695c30fce0f6c44c889d11ee09ac33d86a903d220fc36e821f0c5a4dba46fc22103d11f9e1e183c5089216042ba8ebd0f7236ec1678d9a895f037437a84eb108a2134460889d1a0e13041ed83d90a9a1444224844107fa3aac7538ebd1d5e118c37584ae8447187c02084ed11be13fc75886f501ba33d474f831904461f9a67ac8df19ea3a8475a84d90c3e01046c2884d113a0f642078e6891bf33d47508d231d72237cae18cfb09d63ad246fceb90fb606b420c856d2ae23ac427088de9a470f0c0c18d2299eb187c0208cf503da211442692f703e222746d28db91d86570c7728eb509d6136c75c8eb10df60b5475e843b07ae150c3b88b229dcb33d4020861f03da211497b81f1109a22746d28db91d863a5cacb81dd2b86228442884ed0fb606b474f831904463b9416b85ef0bda1bbc37a82051d62001c1e893e90a9615b4210843b1d7a189c34587b72b4e184432586b49dcb0774276800b001203741028eb10bd618b41e886fb27d2152c31184210c2210ec3458ebc9d870d6c9db8eab1d6a13ac26d8eb91d621bec746c55f27d136e6020861f19ea07b442281f1109a22746d282430082187c1ed8e972b8610ec21c84331d7a3ae475786270f6e1a2c6dbc6eb0d69369626c84ff0a020f6c7588eb90dea037421c82d906b6570a6c2c3c3078a07ac10f83af0e4e0d5a429c3c31e211f9e0f582d70bd307c442242018fce21140f585e90bca0b5c42982008fcf21440f887e69a7f10ec75e4d37900e222267dc3c3078e34fc67d824118e9341e06e8d069a5b0f0c0c28d238f760ec2683c6f509850b563db86270e69090e27681d307860f141e38d331a7e33ec16a824299ef10ec33c86ac99eb099c1408e971e263af25ddc00b05b12e8eaed84ec922f0e1c637490b9122245a07fc4e91dca3a4407f890b1d863bac17984ed07860f1c7908ee1165f0d6c67a490b89d23a4407f8eeb1dca1f6c1e28cf705ea3c1c77d8ba312160e341ad82cf07023b846be8d852b8e14043e2490b9dd60bd47838efb17461f6c1e181a5035a2cbc27f85011dee15ac77f85df0216348c68387c5121636941cb8bba9a470f0c1cc83a51771341e6dc8dbb0af22ef2597c3c3078e341c6d082af165d2e8e02184d909b613ac77b8eff01ce2e8a67bc3c301fe3bac2748ee51d223c84770835b09da0f1c67ac28919ed335627681d30fb60f141e3870b0f361f0467f933703f634da485c54b0f6e560c77f854d1de103fe27480ff1dc9237e2a68d6681ff3a441e180ff1e1a3b0a07fce9119aa035446f890b19ea3c1c37982fb01fd33d647c83c31e420ebc77087910f761ee477f8f030892185c33d82650d59237e01f83c3275a227446f8f07075e1eec3dc8eff1e0611249d948df8786237c0a883ac81ff186c01f83c30e3a1e441d98151030a03fc77f931b09ee226c78183db08821aec3758ef499ab0f0cad68eff030a0eb25d3c3c3078a34b46978385174d2e8e0c081108fcf08042f682d689d313a467a8e911e4e0f0c1e283c705be53f417080210c0e1bf412e8ee117460ebc77b8ec309ce1f6c1e187e7078e0eb40c292ed1dfe142c3df95831de215346db8d23048233525d1c3c30c0e0f1c12e8ee11e0e3bdc76184e709da3bac186828907860f1c67d8cf719f2142c1c3838519fe16b45d14cf587860f14ac682e10bf233d49d58ec099eb0f0c1e282df05c217e430383c70042097437780d32b96573c27695751d1a4eac74b828909f200fc18383c5078e33d407e8cf89d1b4eac746557587860f1417085f92aea4eac11d8e9eabbf214410155cf8c3613a41e183c50c2e3c2c7838ec11dba3eda274c61f2bbe573cae595df1d1a3c9c7588041263213a2aefc3c3078a0b7caeec0130042029aaedc22103d5576633d86a8abaf006405355d58026008405255d387b64cac35455d18f7a1af2ae7d58d1d8113a618784e903d556ee31095baab9b1034ade5319844213b2274c4e901ae4c62ae5c3c3078a53f2121c1fb048617caae4c28905914c9e9938f98ab8f0f0c1e3868b2b39571614181e8889f19ec22741e783ce4cfe99f86a89a2b0a9415d8d14ab873a5cacb8eaaab8323e440e959aab1f07aca4383d689db563c27655bf912e0f62adec03507b2225c03455bb8dd619aaadcd2f7049556de5728c53055e31ba095c12b25e556d67db84f31f5d56ce10f806aab0b0f0c1e283c704ae561412a55b197ca0abc5f655af8bfe1ad2ad6c4eb1df556ae16382b31a1956a63449370ab4f189c3db872ca85313e4a1455a58c0e1cbaad1c6fb01ce13fc9ee55a1a97e07aaacfc04f00d5567603f825cab3701cc04d5599ab260f5aacbc3c3078e))) (q (q (ReplayFast.packedGroup 6 0x5b061cc8cf0ad7f2bec1578c64ad7b31dcb5dc70f068e484ab5cc2912ced5ade67c83a31a315ad61e4830118dd245e48b8c95ad6a0e641c08c94ad6b32241c68ca8ad6710ec84656b1889a10ec82556af889a10ec221904722ca5a848b356a598ee5a9464956ad95ca0b1c63756aba53e10f486556a981d20b8a48bcc7b122e31b2b53d097087a4942b52c3811949310e2fb8bfd18865a6413d8265226a10ec221964122ca459c3eb846519f610b28a7c35b229d5a8e5fe8c430d4a3142b50c46526e130b661682b91aed30b66bb82bd185a0e8c607569f85662b22a14c2fb28515a7638a8c769aef35dc1d1839d1a9535de6bb83951bf55a6e143829103aa4502b4bd69719e15a66b4c827b04f24152b4cd04704fa45bab48c5f70bea5a42b4bcc7707323292b4ad08f04fa495ab49c79b19e15a46148821900320962a8ec08704b12106148825685cf17e42fa831f1082006c1735329806654720f3c61903cd18b637a862c886b10d499455278fae549a111c4e90445056e039815aac5300fcb14492d8fd624b2a1fc43b287d54be2bb952eaa0b122ca824831871a20c2b41c4ef2d05599631c9664abe3187caf8563b8af258eaae2c0392b8957ce01d95f2a6830f0c9a04cf78c2e33da738c26f1ce152be05c94aea90704fca415449890a5122b47c61f2d1d5a2613896889bbf04846ef56018b2a58029b7c11b26dd551e1c99546a9a30734a68549f8386527a433c1cf26e907560ea886691b71fec46d557189fe55c2a64c4a929914bb62e392ecad1f01041eb51bb84e6097c8dd568d8196033c7dd568b8c3e13d4af8568980e65a1e33d8248ad0b103c27883d8ad07186c20783d8ad03157c217567f98f20952b3ec0472cf7060c08840e181c20442a7cc75529f159e631c863b0fd124b62a0892cace3168cb3856778c4a08f2b3ac07f00f64beab39c5d72a07540c2305671898e59b2b37c021002605ec052566d828e15aaa16c1cb285959ae3ee87d70e125002b34c6030bf619aab33c40d07fe4062b32c6850c421842b31c64107ed59863f287dd0b92048c297965f80b206ea967d2cf2cbe2d5c2438e30acbf12742418b52acbb597424e849b091e2d62b2ed65d16ea12445ab565d893e124c7254ddf841a0cca6cacddf090e371a6c7cd95090e363ab2dc0b309161172b2cd659019e032c7e35659a042031c85a5657857e0b1c64b50eda1da0bdc18791f8a1db444c17c90ecacab595417c82f722155956875830f23e15476112951d00c9594e38082e4aca3076c1e6864926e538fe29d8e3eac9f112421d924eac9b0b3c189564b8d2a022c2d2842eac931b443085647816612343618460ac8b1bf4396564381121594217534da69a0192af8c0412be1590603f825aac7f1f5c3df5457826e06aca2b563b827658eab1ec1c302c155160e3848b2a8958ee0e18162ac730af41638af89c7f1fd494e42d78de60b5a5f0c30f05f63b9a5efc5c90b8e163c2bc8e3e979f17142e485c7179e2f7c2ba8be0ac6f4dfc7bf55618a225582623c17f29c93116622853b188d58d62e485c70df6135ab19c9110ec5366e37e8d9aac6300c4acf56098b92172cb045399a7324edab17c3ab0f8558b60728110ac5705fc9a4562989ce57cab13c37d075d3c3e2e485cb1e1d21b643681eaac4b1c9c2da4f0f9e82507c78756238b92172c73d941f1ce5588603f80a6ac3f080c428880aac3b181c2fc86bcab430104ad0561b80fe0962772c4e108723b92b0cc7c10b693a6674c95ef1d59585e171837c9f3b3e1c2a68f9c82b709b40ad809e91f313ec9f3444f89e623e42274f39850609a479c56118b8a171cb0856158f7a16d2b09c4b51ef558460c185b0ac1f226c4698548abdb060c2e285c70a0257b2b06c68b04b5582e27e95c2ac133b7ca0f8eee85ab1bf428082d4a9b7536c1eb56078f761cd2a45d48b08c153aea75845e8aa315442a793baac0b17142e584b0ac0717242e58f1f283e3dd2794c5c90b963ca4a0f8f78ab8f17242e395c69e473c8ca0f8f769f4b4f9c7cd84db1f4958062e285c70afe162c72155ff8dfa57f607282e4abf71ee476147e78c3e1f9aafcc5c70b964dfaafbc91111dd4ece2f784209187015431b83e691534ffc3b34869887619e446188691152226c2108003276557d60c287c0975f357c5d785791ab957ce21e83daabe30f6ca4387e6889f09c422748f991f2227448d55ef8b8e172c0458695086157b63dd85b2abd703d4aed55e98b8a171c3c885b4816f1f2c2eb40b5816a02dc3fe55e78c564eaaaf2c5c90b8e4e4aaf1c0412aae0f6aaf0c1b5034e04caaedc1b5034e04b2a9cc77b2a725402ae9c1c90ff61ddc2bb83992aba52543d155cf8512080aae3c0e709ad3a7617b8e9cab8717242e395aca7cf1bec9f355ad81ce13429c9c3d12725569e18781eaab0318a4a5455758b8e172ca98c6890851517e3c6814f06f550fe33c86172ba54f1602f945e925b16f42c4870d125a4eb69ff8762a6df0d3c1994fd980aa080a7e6c63f10813f2e7e682f905f63f2a7e6cfcd061e3f6299bc6eb0d6a17fc3438685272a56ea994c0750cf25602783c63d07ed3bde185827f03d93bd63de8ec29de31e042b34ee58a9a38d2481c26912053b0e34586bc9d631a2c35c4eaf8d1210b2753c695085d17a62f482d8887f19e421f8da52652) (ReplayFast.packedGroup 6 0x3454b68c6d92dea5b42b6dd6b50c4a5b6a896cfe3045244b2982c6e105765b6c33082390bea34546e486d91fbe3c1cb68800f260a5c36983970b881e369ab46c0cf2d1a0a44b8156db98521b8615e82bf05725b6c3705709a326099489f56df985a511405456db8cc22b3a370c2a7057e1b8425986d908d23f7c58346e1857e0af459896df0dc25b6ab83c40f1fc15c168a0826320a95af605d96bcad1b5a34067961b2e073f941328fd6ae0309f413290409fcf3f2c7f356fba30e5bec13e82912c364132b7ed6fd2dff2d7c5ba847d16b15bf615d8de1091637dab7dd18704ca44eab7bd6f716be11ec5ac56f98796242c3b356f78576121c6f056f59e0e003c98256f3883642aa604c70f275a1762589c74112592b766048add05422c4a604c2a5056e3022b78cd4b2dcf0aec59056dd969e0aec6e44d159a2a2cfc1518b12985330a44908adcada31b64b7356bf857e0af456756b58c4a5b74b5f85f52d7208f432f866119de32dcb5a8fdb2da21034b709158addf1fac3878762addb1abc0dd56bfadba0b9c65296ed2d7e197c677837f066e329463b86230cc232dc1a78c830e821b646678afb2d471fdc0e2848707963a7c4468ce912225a8c3b056edadba5ae2b75d6cd190a0ce465356d1ada23f6ab0fc04f2b3e18dcb0f46df8dbe0ab41628ae2add310ec9c656e7acc60fcc00c80bf2cc231e41b6829690d721ac10148a390aa228c9a94325864a086ab6ec6252db945e6021812c9fbf45e420784011fbd5b960e494a6adc311a402f83f6a6e34dc48c156dd98861b64b6186612dba5b8425996e3839e4c0ab70c6e12db2310c36c84b72dbf3f842079184adbb5b0c33096d92db75a6c7f256d9acae2bb2b6bc3df2dab52ec64f51799fc6100c8bc56d39fc2100c8ba56d188064552452c8a50bb1573606795ccad9f0db412d56a38fae5a8ab66c33d068e31f21b4c7e50fc60b8c170836901d206eaac9c04d2b255b260e48e9ead8b070c74f56bd80fe0a5a982c1a302f24c1414b451d87be1472b51c7110e1e3364b518cf0ad732ff465282c115f55ad663b834719495abe57982c719394d96a0b936511b5529e3fd94a711b55a8e2d387bead3f325c1588c58ad2f329cb49c2c715f9321e3eb8c43040e0a4464387bf030a028c1d6802100fa585a643c2910fae1f8c3ee83af076e05140bc8c8705295a462d484b4a2af42e40639022990f5aa41be4c4398860acc1588aea9887315c1638ae2985b06140544ae181d6135a36fd69f17c90b9e2fb87d705ce1b7c616827b04ca1894b4c9153226a188c03f87c104b20a44570967704f6099489a85f72d3201fc12c82912252089c6214ae1acee2b82616c2e70dbe1f5c3128c2d194a321c1e486230f825a4c8b04c87994a1f5c31187c119e2321c5fe865f2d7a33ba643d153194a1f741a5877319dd30b636f85f70fae30b431187c1190e32a415883c918d21b64665844d087641149b891569d3f1514668c8a90bb1321e311869f0f3633448b04c2d8dbe1f5c3ee91530c461f0474f8c2d1952197c1588cf318d20d046439131840e4dba74fd6c50cc25b32668c3c919311b7e31186de98a3207474f4853ad922bba36fc7d70f821894429827b18a21b7c678879b0cc23f9cb4b8cb68dbf1f5c3e0862510a609ecb4886de81431d043b3409d887611248c040038142000c04e46df8dbe1b84628827b066e1b0432f86611fce44c46548cf319760ac4207840318d21da436c891519a222e422d843b199544c66288fe7047244c40268661043e09ec309869f2d460b1cb4b969cad47325cb4bc40f2329314613d969704f65b1461648538c4a1f5c3e085f70c2645c442982652d3244d403f8259052244a4628821f0cc23f7402696b52d465b2c71556a38d4a375c15d96cb2d3b00d4b5c4c5195c25a7462882b51bf55a7657086a51bae0ad4b514c2985760adc6144ae1857e1a8415c8ae090a75abc3308fdd006a5b3c6788cb72d3a1034201943f22ce458c4299164ad9f3f74b6696cb19755b367ee869f19565b2e207916aad930b1c64c56afad5e30b467856afad8a5abab63c48b199d5abe2fb96af198d5b1634f96c4ad875b0c57582c315915b1664c82c317e15b0e16282c717d95ae6034889727195ad615e86a10d46376ab48c79b1aed453e9ff85d89aef32a467dc2c715fd30b660082c515fd0b9e2fb96c30c460b9c312915f079230b432f8cfb04c25a64b5c914099f7457c8cc8ca70eba464a616d6c30c460b9c312915f079230b413091412d2244bc1138cfb185130b68af96b523310b9eb6187d70f820b9c61682bd1aed30b6b618d77185a5b0a173c2e70c4a3f94330914f196e5a6e2079192a29f5b0c3eb87c105ce18948cc865f0cc23f948a782b1058e2b8c36c969a91ff1b8c3b3891111fd5a6e57f8afd15da1e741cf870d081a465c5618af3230e16a425b514f9952329c3878c6e985b0afc5a183a316350b9e3eb87c12d8630b41734cfb857a0afc15c8ace85cf1f5c3e096c30c4a4664b4b96c305ce0b0c600839917cd0b9eb6182e719f644ba480c8e712021b8a67dcbed04523f92173d691228217dc30987d717da32a41568fe518ae00d436c96c50ce6329c1fe870d07b2225497b969b23060b9ca2f8cfb08610b9e173914f19115b1632e9193081e325ab61c62522dd5ae603f96b904b1)) (q (ReplayFast.packedGroup 6 0x408e4889022832724740c9936cae93161c2c58b90ad8b1fd4b6257478f9a1742b93caf109062bb23e6c8e511c6244448487630f9a4f3ab90d7212e4d047e297811f0a515d160418258ae870aa49b28bfaae8338b470c87111ab1394672887111ac15cfea419709a97252ba8e8d1d12e115cf605c9489822a5222b19c7412c655cee3bb813b0f465ce6a398160ae6f1c545915735873a5b92a44c3df0e865222b99c8730635474612f827723a15cc61cc9364a75b4eb42e84c5398a60aa45f357018e222c02974d2e92e0159c62c885890aee2b1459b967116755cbe59e972d85462c42b95c5a528c95ca664c82af18b5317664d82af18b931a663482af1951318e65182af18c55c9e5788aef08fa2be2b92c36704ad54e63a085bf2a715c8e3fa85d8ae43122c24b8cbc90432084068571f8042006c06255b198062b2c567cacf056a0a845824acf95d60aa45714acb98062b2456582a3159d300e60182b705820aac62b4c03ab620aec1528c02ae2b049419a570ba13209d48b8570595860aac5c256f7822a146a3d4c591293e0e943d456d1896a3f9aa9cc3bf2a71502ea0585d6a1db128487656a3ad8e2bea876c48915e13f9e876918921aa0bec8a4416782ce3f9ab4fd69f208a097c82f569f84ea098c89948a39146321ab3bc7ef0b121752a44d48908c15956139827920a157dea2a86baaa1b1c3c92c4cad84ea42d2621cd15188523fe3f988fe823f047c26a4485995a318c65a86d9090a3332656c49b09125a7c36c8caca6ab003c1fb40778c4201da986cb2905763602978c3952dc94aae3fd945111b548963fc85d8a39b1fe42e85157acaa5c5287bc59d0ad9408e388876298cb34546218332969f120cb72490580820f6a3cad35511151a9e9129087087641f234dc39726c90da6201927685cf0a240ea4077ad72198417396b906d201dc36c8d150db21a6c199cafb18ca0abc652407785ce5ae41b4869b03c201dc13b8275066612cc85c4333a60e10340678b4e80ef12cc03b42c9824a0cca03bc2e72d720da434d865f19de333c2fb85f50db60b9cb5c83690d362bec65b8487050e087c0e886130d82455c02081e9108a212443288f705921fdc03b91cd0f2a59da03bc67b00ee1a9a39ec04103d51ceeaef88448d37078434d93070cc25c2cb6e469b8cc2310c36c8287043e17dc30996d921ee01040f4884525ee241425988530d364a3497f842d00e202ec12491cd052d091e1638aee80ef4bdc2e181d50492091c03b83bd0ef2117c45b87d30e761cf42f949058cbe5a5c3f98c430db243dcb6c92790d821b8c48288b9096642e4811915715de10f4201845aa4f3326c1638af0a39b1b6414882092cc63fca87bc49f195a12345764fd980825c121b4d6b90cc20b9c1b490f704be09dc1398d150db212cc68a86d92dba5bdc7ec50f786d23454b6e82e704be09dc13982bd057e1b6459a848509663f662fa902324ae473414896d1080649e27cbd2f101a1321e31b8fd886d35ae417381e106d2329457d8cb7055e071463286d9199e121c643823d0cbe07d41038cef19061fdc3a083411d3e33a44338ce10a7a4c34a9f4c8795f632dc3cac3370db2333c65287d7069e0d546418cef18ee1d0431196a306fe0e643e08cf086d3310c36c84b32db2310c36c849f2d720b9c0f085f906d208f4311865f040e5a5cb8e83bf0e825ab4b7590f70f2a010c6434369adb2310c36c849f2d720b9c2fc85f7066e197cb4b82390c465c7c1a7971d2d5a0efc3a0879526f243b41b482e3017654323cac7f30fae1b043e08d770e1e49647cb92ab0ec21e54afb571f8fe60cdc62186d9093e1f943f181bd0342068c14b964100fe4af4b8f971d0e823a7c0e79639ac72328ab8fc7d70fba0cd4b5683670f8235dc38791130612496224fc49f090a2bc28e1c1cb01513fce8e184031fe55c7663e82c715cd5c6e0e0839f12195c6646b888aae2703ac26a5705aaae5a3ab81c0392b365bee38c81e8a0373f2c815840120353f2e201840f250517a637985e882cf07847e58fd305ee3ff20b2c1650326059aa06c0f728195b0e0638fd295bb0c3c56e53798fca1f8c0bf9349024e02ec03e81ba97fb1644a4f937902cd2b7627c95f08dbf2b7436f8bfd15f60aac63256b992425b0cb5c48318fde20c2990c7e30fba4fb40e7812d26425b8627e9578adb70fdc05f8296ad6b2c9419e8b1aad1b0af415f8b36a6e30af415f8b4085cf0b9cb5a937112423454b3b82910c4a5c029b8c2e72d6a17dc2fa96db2cee189433093712dc25a3468f961b2e095a362fa96e10c4a0a44b81971308065b729b8c6610c4a17dcb7d968d1a2a087c2fb86130bea1b64104829107ee5c0cb89840d009e5a74221843326e1345668a82bd057e0a9c582571780b6086ab82d70308065c4a7eac233044e3f52b80d7012e095c568be90d305f6451ab89d13704ca45eab88d44509695b76b6e82bd057e2cc2b87c081014d5afe82a843d230530a613e917a95bb2b7415f82a705722b2a490cc2912425afa705d18704fa413268fcd1f057a0a9c68446a18d421a8c7055707ae1e102cb83570f9fc610348c24d1f9a3e0a8c6e456f5829e0df2715ce2b0d4a381a04ec09d230610e48cb530580be0862370c89700dd0c9602d832485cf1894b5a82e70bea1b8498296db0cc208e45a78fdf2e1a) (q (ReplayFast.packedGroup 6 0xddca8e8378a233052c12c4d379a6e0cd24edc58f198d27664ec89db0c21319e6338ca69aef2e341578b848993132429645d58fd6070c2ea4d3783520df2621c1db03be0cba496c68f2c351f369ff87648bab0e942c8870f0f9a1752451d547072604e4a8347d38c7219aa36ac6850d71127e36e819b1885121636a96488407072424f419b8db21b3c0cd8ccf0b8601dc4e889d3278e5dcc3ee8afb0166080c8988ca519060eec0e287c919c204542428cef06821f4c67481cf0bbe24a49ad859b19e22e74673839f121a04ec69b47d395f60714b51849e890b1f74242449f8ff60d0429d85d913622392101c6d90d9e066c6678afb01665dcc36087dd19b2080c24f913106aa19a46418cb710ce121c67085352911127e36c86cf0336333c059807713a2274c9e397730da61f5c36087dd19de44c40e78ca519064c0c1a081c50fee1d0423c87d319c214dc08a89b1093e2234678955d18ed1f4e0e7930308f20eec2e193bd2976133437d83dd19ce118445d88b711221f4c1e5877706fe5d9c6784827973a0e7c67845558fd61c343b1431d922a243c45c887108c2228c18e449f877e1cfc2e187d70d8226c445a882711de117c09b8555083243dc67342038d9e066c66c86d9199e2bec059807713a2274c9e397730d821f7467496a3040644c41aa866919061dcc65b86fb0a7e52249de8ce084071b3c57d8ce9038e1b64b518cd9199e02cc4e889d3278e1b043ee8cef0fea15042ec88e511c222c423083dd226252ec6528c8319c20d044d8419b8406066cbb986d30dae01dc3ee84852ee9066e24f97730336080cb57892d0a6a0d54433950495d3136c88c40ab802e009405549b7a212100c7e8449faee6066c10186d70db21b043ee9279125a0ff424f913106aa5c7443389b707e65414b568aeb07be0ce490c49d5874a2e32429d761196232e429b8cae8407066c10181cf26061b6436796970bbe12cc42992792d5a2ba457589d52d5e24a49ad859b1aee2b0c57b839928b927560cd81cf26061f7429b89d515e92ba616396ad0336080c0e785df2d2e01dc36986d924f21b3c35c885315d25abc494859b1aee10a4650870f2e9a1a7c20d929e95d3066c0e79303058e1f7429b89d5193d2b2e21496aa84071b3c36b80772efa080a4dbc2c70166522464f4809822a1472101d6d903361b3c36986d900ee073c9f686b910a6080c494935b0b3635dc05484290d3e4d1a1f0d239089a420a101c0772ee6066cb5786d70da65dd40e7930310a62b2c23c96970fba44c4b8e8741077e4fb43f986ef0db249e42e1821f050e1f5c36096ad2d9a1c44bbd8763122a243c46688b910e2210c1018af5022a146ca7884bb097a0b3457b87090b3a1cc2101c2c70166591c4db8c9f08be0f841f1953f0d0220241014acb839e4c0c3ee89d5882a52ea4d8c9112eba1c2c94e45bd936626c4308419bac7216f4bb986d30dae01dc3ee9775033614fc2a296af2d2e12161aa87210ee5066e03b86d70da65dd436c86cf0b7a0ff425b8287090a5dcc3ee8acb058e072491288e511c2232c43d88b12efe066c4ea8355277a1bec3b9419ba4f20ff410383512f020cbca7083f315ea0b3437e82dd047e0f7ca24927b15d25ab490b819b06020d82565c6d924f21fe42de87dd15d6550447088b11596591abc0c20706a20b22bbfc5bd00ee1b5c367977d87fa19aa2dec5bd2c715dee34e88fe8b7b5dcc2de892d8cd25b622dec92d0b795de619c8b228b7b5dcc36986d70db201dc3ee969724f25dd4898971d0b7a14eca82cc9f058e2bd22dec74109121fe42de82c703920d0457a922511ca2444bae870b0ec516f61df84890ff216f43eb86c115d6327c0e380b32a0a0454912841911ca23844658843100e146c09b8555097615bc650492d925a1b4c36b80770fba5a5cbba85410f925ababbbd47b0c2124b63fc97730da61b5c36c80770d821f74b4b92792eea122489887c929764ef4b8e96af07ba133437d87412eee0d040e486d924f2122436786d300ee1f5cb72892d06fe5d9c6bb577795d632840e380b30ae659cabbad757058e26e44dd8610a8f70f441e6852893af077c1e887070c2127565788ae728f62bd24e7c9d513ae18424e6c9cd139e1842bb9c6cf2d715dc61a080a0aebb1d0c08a87d70fba232c439975caedf0d1c5f3576d85ba0de2bb5c30d23295da617d914caecf1ae43e05765aec633ac29c8ce2aec7151429e8cdeaec35d8429e853519b55d86669854319c55d7e0599488aebb146ca7884bb059a1c22badd0b12d55209629d85d911ca244405047c989924ef23b4c82501a11d963b487c90ec95d663dd8730aeaf24ec49c8610aea75d4c15d82a32e5e5d2cbaac1cf0bc55d4eba781cf0bc6342668482a5166159863ee83f307ee4ef4a1a801b2cc213f40b6811098cf2bf41578c66aea331641578aec98c7318c57c574fae5e0a94689574d8f2232640e78aeb193631bc398935b0bbe0edc0548b8d0b360e9404984291942106c84656d78a7a5222a28c1c90ff61634a2894ad868a5572601c4831a112b3e67c82a516352b2e1ee96d680ef01dc3678acb043e300c56745d191d222e42e893fd295a15cc56284192e562cea062c0c503755d1e38787f52e8d4eb63fa87110b0e4eb2b90c5cd2e412b2e03b86cf0cb62b2aba5cd0905762c1a9b6c11d2859) (ReplayFast.packedGroup 6 0x2c2424192f0803b15143fa86cf0d9a1b045828cf91a024ff4aa0833d0e82007447290231a19174636780f700ee0a94151972f16362c943338741067a1fd43668b350fae1b04598854509064d5459c801d166e1c442e889150ec5300e36780f7162a1ba49bc86c90d961b3c36680f700ee1f7467f947718864704a0686110dfa0b741d7866718060aec58b8b01073a5aea601cd192d6e33e4601950ca3831b2436586cf01ee01dc15282a31686251c58d861107461c3c37e82dd24f60ebc5968241238133fe36780f700ee505c3338cff279a33e419e8d00a82f1b3c36680f7054a0a8cb978b43166a2c6c59283a3067a505aa39c7c916714de61a7833701ee01dca39866719ff1b3c9e793790d9a1b04ba5801d0a8a4ff415d8cff09062c22a39c34f066e1b3c36680f7054a0a8cb978b43166a2c6c59283a3282f505c3338b30a82f1f5c360854509064d54ba3967116714ff65828d0b1a02300c9fe4cffa5e25cd467f4c039a26300c68553fdaebe343a9bcd379057607249fe5379960a346468093791a1950364f082bb127d4ff658b8b0316262c2a9e7cb1105765d3a9e6c2bb06822c0a9d6c3d10a0549e64eb8508a37746ec8b382612275345e0d5837c812f1a940a8809724f12c569d68b150576345a9d6c2a505462d0294fc7770b0a04ec94f5379838e2c4a93dc68f04ad31e600c80bf18f149e605490c4a2eb37dc15d8b74a25701dc36a4fed81ee09dc13a912526f2432a6bbc2752145323ea548da698d3099489a4c61991e4f3262ec3b706f1315ea9b953498a70cdc11e431d922a23a42ec8197032a0c724ecd6fd25e1127e24f895f0576292a24fc2bd057e25121bbc377149a0aec4b04377857a0afc4a3421983ba076c0ef950e81ef03dc10c866506ed0cce3ee8ddf265a0494b3189d70a61080e3dc873483373fb4117912a81ef066c63380f7093e066c03b86c10406073c494935b260611e419986cd0bc6007434d8c6118d235dc29e87eb18ae314c4ec950503820e7c1a089b1111a243262bc19b0406073c24f80f71252177c19985e30d3601dc00e8c610a7a4d6c6bb8c692b62046c1a7812f2b6e0edc280870f074a4992101c0f700ee1f7410c86c90d960ddc9d68c57003a1b2c36683f3033601dc3ee8c630d36318493c8203069e4dbca3b8c432b6e1cfc3fa86e9046e45d40e483471d3d080e0cd8c610d9a1b041018c5ca4f31274b9351758d9a26ec64d92792802120c1ef86fd22ea0c1493d401d8d961b343ee87c9023a51ec2979401003a0fda9d6c3770cce0862101d50504062762630cc9f15ea0abc63053558172120ca444c5798ae1514bb187c91399315e65a89bf137a14ec30887c9196103de0cd8c6701ee073c0cd82190bc6315ca2485430d35489eb948aee98af066c07b81cf0432178c34d94490d9a1b04adb871118da489cb668c56a44f1b040cd82190d9a0ddc07b81cf0bc61a6ca2495b70e2231b491392e0a4f3326c64f8aeb07be121c90b5227866e0d3c62b4c6d839e178c36586cd0fba52ec2ef93552cc1315e62b8c5d99362bac2438c5298af1fdc4ec87410ec624544668c5718ba0abc4048c6098af2bc44048af498ab07041cb83ca98a7315c64d8c9f2e7a31f234dd751192d086624f819b066503de0cd8c670336547407b854118c503de0cd80f718c5064e266870881ef066cadb80f718da547436586cd0d92066c03b87dd04320cdc1a396cd188651dc62b89bb19360b344eb861105ba32240c992ed194232642b9948308fa5c220c9cc890e2232a464a85890ef24f3c0c994f684330ddc636951d0e2203dc03b869b2a3208640e487f50d9a066c4ec87410ec6245447497210bb1276662a82af15cd086663686cb0d9201dc3ee811b069e0cc410c81c90d9a1f5ca8286fd2e42529c917837f0dce1f0210cc73113b20b7410c469b8e221b3464d869b18fa1d0464c847d27592f960e3848b0bb11a6e4dc86cb0d9226ec30886cd0fba046c1a7833113ae1bf416e821925da10a4a39922686ef066cad840f798da54740cd807717ca56dc36586c90fae1f7407b8337068e5b34a3b8c431bbe26ec5c6936f0c2249e4969940d0272322207bc7110fea03dc1bb8b89171a1d043b1891511d25d24a0b43778e221fd42c5963327f903de38886cb0d921f5c3ee811b069e4dbc1988c431bbe0b3407b896b171a18441bb86fd25a60eb490940f78e221fd42c580f727fa1a6c47289bb10de184493c831297cb066c5f28c5318dd2f960cd953f17ca58e4b8256338d362394b198c7cac731c443fa87cd27f92f965bf8bed17ca162c1cb9742aa7f0d241a38becaa3b066ca245507845e3fba636c49f00ee33bc6748cd9194a541c5ce8cef19b215043eb8c77068e54646788cc70daa31b2a8cc5892e61541e65285410b1631dc34dc3470d35316e1448c5aaa0b1b2c364819b00ee5d5ca8282af135935de6bb8ac2aa0b1b2c364819b00ee5d5ca0082af135d51ce64d8c9908363282a24cc9d18be0abc5794c6998d22bfa94fc16128e64f3a636ccd90b0e4d941bf96a50f820514a8c437786ee16f694f8b87070a31b21bbc37f0d961b243eb83770b7a34dc1cb896a9a6f1f943eb87e30fba500496081dd03be34da94fc39707022e2a93cc37f07160ddc644432f8b1a331a10cc3af192a484a090c331065e048410c437785ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0e201900896572f0c6c04b1996325ad45a04b1996560d1c1a08b1896572cac5914c039c1e4b3c5a24b718e820d045b84be59bf60acc68c4b29873e1d041a088ee96072c945818b2897870acc6804bbd8fde59ca5bac70f0e222daa5b6c1c716d92dc63fb96c896db1fd424e8e9e93e30abc4f845e1833e1782590c2af1a052c0e1588b0296032c845804b5f99fa0b1c1598cf896432c841588b1a962f2c5c1588b7c967f100c9424b3b894e5b8a588c1c116212cd61cf88ee961f2c3c59d82c716692c3e5878b74967737dc1578d26961b2c3459d8df9055e34a259dd2c727c52c365868b7a966b0acc6894b2d9b2a2cf2588c39711dd2c3e58882b116792c369638b409613039c28143ed802a008c052406187da0182582c79f07512b2e56580c71fea0a247f74acba0ba0a24834449fa00a031c841447b88f6127c52a848f14cd229631386b4882722942094ac7859e364a562c7f7079527668fc82f1231126c68b391e105f2496248ad093087a493247fc69f2a5d23be3fb96f8919b013c0199350916b100c94048779f9640aa1b4d66706d24082430c64107e5202617991dc8ec7484c87a82fb23a51b2e1c0839707322ef22e8c6fd24f1146e28d84cd899a174429d8a588a37146c55c45d18a8a13322a7c3471b210cce94492a11dca4a8a146c28d066614f429b8dc08a372a9c29c8a60899b2a8429e8a5c893f120c23e8a5288f729dc544847b14b90dde30b969c82bb07041cb8c55298205721b0c1c1072e530c62a431d8d3e5aaa18ac68d0859090651d8977072e27da03ec07d00f606ea00ec01d01ee0904367892084830074ad8419780b20fda04bcc4f0a72313203bc0870375007607b87dd003a3454898831d012e0aec15e8b7b165203dc15d82bd039e4c0c5ac80770daa11e49f683410fee345436c8b5f093e0ddc9e386c116420e540cb886f04820c545b6853716ce24a49ad83b716fa2b1c05486a529a50c565908077039e1b5436b80f70fba0474a5d88670f924ef4a1a8b6726421bec07a94a90e220c547f6970a84831b5412089b116d9065e44688b518aa0f2c56381970b3e117c20d8b708483073c36b87dd023a52ec9de94352642323a04bc31d039e01dc07b801d093e34541bb93c70fba44c436c8097057e4dc459a8b2516361d0419e93ed0daa2ccc1208361167214dcb46892926b6166c5a18ac516760e8ca2e43618d461b4c36b86d90fba0474a5d87c9277a5a3499086fb099a1c44565424181ee1a8c0e7930308f21b0447f4097863a073c03b80f7003a127c68a8377278e1f748988df9261a5bc459f86d51bae025404b82410a6e379c494935b1bf60edc05483a30d4a425a120cdd70da61b5c36c87dd048237bc388811d29764ef499086fb099a432c21490b0812f2cfc0e793031bae025436a847927da1b646f080b30da60d8404b851b0fd637ec2ce94551bea10a405496f28a37379c38881150a1e0cf43a087d70d821d8c4d88915121e22d4466887108be146ca78841909764fec167856f029e36a204bc1cf1bae24a49ad8dfb012e2f0a1b0c1cf0daa1b5c3ee82411bde1c4408e94bb277a50d499086fb295254cc82b431d80ee03dc00e849f1a2a0ddc9e387dd22621b6418e82bb057a2dec5948b2122ea0d842a0853b16ce1f245b6436186820af44ec9174863b01dc07b801d093e34541bb93c70fba44c436c8287043e0d841fe85d1057e4dc459a8b25167a2c6c18e85410a7651ccb46431d867a1d041df84890b861fd415f87d70d820c744d888b511ca23bc91291cd032e070c2b8845f158a10642a7946516750c7619e874109121fd415f86c10fba2ce418e87c90ec61c44b4645d180ee03dc00e849f1a2a0ddc9e387dd226237e46fb930d2de22cfc2e885410a7609022e8c33d0e821fd436c8de117ca239448889b10ec61c441204361803a01dc3e943339b9614d46f4428d9be2370c2a18de284831f745268de71bde1f249e3401d81ee01dc3ee86cd0d9e1b2c364801d0b9a073c2f18b152ea631b41f9828d26de0d3c08d8c430662090415d82a3281a2c24586861107be0b7437e8b01072a0d1c90e920506660eba120c0770d921b2c3ee811b0662275c1668c430d9e173407b97530d9a1f5c3608241281a2c146858d0f0c22121c059873f0a7a0f7c16e86fd08c233e468288b511660e24465887d0a3a4d840cc8d1106c61de468c859d25da0eb43e142418fba046c1988c4301ee01dc12091c0851b31b436785cd2ea61b2436586cd0d820a341dd82bb05464f343fb8b03281a2c2449e8b0d0e8218442e1853d022a20244d888cf118e23bc43b890f06364a74166870b2cd60ccc58b87770aaa2c3c2658b0a86671b3c0e789292e022c2a146c6cf0b9a5d4c36686c1051a2c146808d0b1a1e121c05996d6851b1b3c2e697530d9a1b041528b35164a2ce405c853d291211ec599401d8d9e1b3407b80770fba300c58a801d26de0d3c12093cf0cce5d2c146854505762c045848395068e2d3a146c6cf160a1b34685848b01661fd436486cb01ee01dc36083332e96343c2a2954107be540a120c6c90d961f74a3b89d7059a07d436687e50fae1f8c36082a505462cd44a380b925820b7458d8b2d07120904146886110fa4d841b08b3b02724bb4562401d81ee01dc2e886670d9e4f3c366974b0a8a007415d93cd1602) (ReplayFast.packedGroup 6 0x1bec37b93bcade3181c39a56ef823a50baa73d4e70f455bb63d19495158911b6237846d10ad59b637c86fb2cd95b9e0a7878d06f14e7e3a4939e9217242c3b056dd8c461cb2b66c3cf0c4e5b32aafc1cf2abd05260a4802a88db06ac236856ea92f525c1e5547f835615ba21ac435266943de0a7947e8bc316742f090f68f0b1e143c48610adb3022421756d78c761d3430856cd8d121842b64c5ff0d71516633d9458ad6b010cb5a56bb89fa4fa2746c4fd1d19234646088d0ad6f1d249de56b582fe513274ac0431d294f2e13c835b05124f2ab57c4e12be1237e30f88dead5b00bc03452aba612383e31294a9047604c2702c7f90bad37f60e492aa9807300c7078e05091637f2b55c3c50e961fa2753c08b1d4d5a8602f96a0ad4b195c3258610ad47005401180a6a5934b2410e56a18c920fdab4bc7510a5d5a360b3840922ad542e1b7950aac931b3c98796490531526e2ff85f70ce12dd638082e096d32c7c5ba8b68910304e4a4d88812aa13feeba096711aa61c3c70b4ff79ff610047fb5685ad0a2a745608711140d5a16b388a9b0e1e27f2b41d6ed261d59ce00c80bb04364c3ab38c70d2e6d1c0e38186ff0fd1598e3a687e90e0614c271dce3d1ab61c3c71d56618d0e1af2b2bc0bb25f5592605d825aac733c1c31e819700be4c3ab19c23b2611571631f821a913322fc44c55af8df21bdc3f455ab8472500aac8c7712eb118ae31587349eb31e0c1be4f579eb23d5c0dd558f8c4219aaaa0c7470e8a1842918d23109ca48eaa9fc11b039e1d2ca0c8353025e57fc3b952a986a64aa2a9bc74b226154d6328865d26e554ce1f59524aa5f1ef40c451dba3b648ec17c915c80df148c02e83f880db1d24297400180de00040364cf98e221c346ac4b4399f22d0aa8ec6890861546e32287e8aa1f59e43354b03867a2c0a6d8cd3b1b6148769dc8188967f2cfc8164bc397864872580cb5f160121869e2829d0db22182a86c10902060f1ca0e81bb0286524214fc1db053d54161a792e28e331c647634db19b9a0e046d85503ad5a31daa7bd4cb08dd379e300866a96cf2d9c6f382c7057633625b3cb67166d53aeb6e8aed2cae32da5bdcb7b057633ba5b3cb67057a2bca6f3cc9d2d1a379a6a5c5351535147639f853d0a3926fe4df8d4b057e2c6a4dfc2bd2dcd26f64de89bf005553563008196a9a717d4ad74d9f83be045c08d8d9ea9970fe402c8856a9871a44214431b8d0e1ada0ccc88d111221cc43d8199063553062d687c6a97f193432c9372a94f1f5c37654818cae192c9b9410182360cd207dc64f0cb64dca002c101000a03ea402cd6b1a8e0b1c58f41e5900a0792a39c22f280d519627c87e6a8bb00c4b4244c98e9a132287bc78121ed512e0e78928a82f1b1ca4048418d1e2102a06c0352d05501e30c95c4a7c71e04b9547c98e9a1f22164c75505914c1632493048d1b1a34b5053378756546a66ac61519a915462df855081fb0ce407e52258b7e5352714c5c329d5388631093369b234f8c9128e290a66388261acd9106860d2c6bc4097812e30d26c8cd91067e372a234c4692cc549e63729278a7fb4a349e6c443279948b69168443089a41fa916d22d088a421a9e1c6d9079e4f0c18a53fb89de1f9a82ed32920b948969f1854124494f8e70a8e170a7638429d3caa5155e12f454c5329a74e4ca29e7c68d08514f362228433215d4f0e01193c6a74f0a14137828120814ca6994904704d64182994c28326511b6e22590b48c7318e436d511ba22a13c426d911aa6f3188435c53618872429a72dc5830b1e396a9aac61f0082563a986d30d208d22f602094ca903322f440c49018ff224042eb5351887a3f629a7cbed17fe0d045f4532984e20a1489a532180f25642986c43d22c91f9e3f3861f008252fa978c34b068631f2970c0d709ce4e9a963c035274121a64348d06a43f089490f52c18de61c7295ac44306ed4a7e378871ca53b1394a1f52818a7a150c54952798c724936310866ea44b14dc70e4c4b809a4ca261acc3b187214ec61a4097812e14f42a28c4aa43f0134019934f03d547869c686e1806a1b828e6d1cd09b613bc95a51cda576139495751c188064122705ce0b04ee42e413a8e0aa29f4ba407b511986821a9a858c5791c69417684b91bf04d245ba811c0eb09a1402609d85792c79400e21e8fed8c3e3f627e5c2692e053e5ea03911927bd3a7e1e684169ca703c42844e3fae721e92441d49f1106526a6fdc4cb0b711e561cc879518a937e621e921e9bef21bcb264def8f925dda604c7f5181136a63fa853b229e38fa6cfc2e30c1a4bba6cac1a90362023497744658d1a11942144cfd839e0d3c970419983320d8a5f2ccfd058e2f92695c5a10f7d34960e38d2481df4f0c22580ee9a53167ca224d27871a367a692c0930b1e512a68cc48b1b7d1e562cc87948ecb242c3b24d1392165bba688d3c120fe031c8014b218836429a479c0930902423a43ec2cf11e621f4aa3420580aa0812581cb211605343e1c5838d1789342e1d2929e9a0b12047294d038e1e1fac0e283472aba242c94e4d018612444a67fc5a70f8933e6ad58cf91bcd33f65f282af1a5533e61578d2496872cdc5b382b116152cae0e485d8962f2c5c5a14b2196560b1c5904cd19f2e175a647c7f50e7e14ec6684c6d87d653e2621c11b2845)) (q (ReplayFast.packedGroup 6 0x1e4435681ff11e90a1613884ed1d8e205c0ffd2f703f30a24b44413d801a3eac30b84ed03660f0c0db81a5035a0f143f083c72b2a3df433c843b027a3d9416b81ff02a23c8475a8187050a01d40fc809f1df6205c40f943b1142227c21083db0a9608ecab88f570a5a3e6418c82e9097a34d216bc03b1e423ad20ffc13d1eca0f1c1e195951efa10ec0068fab0c2e13b40d981b7034a06b4ab58f211d6a07e477d943b04763d5c18c82e9174d07e603a82850cf20bc499a945b108a2134450881d0842027c2a583932ae218b47cc413d878e0f0caca8f7d087600347d5861709da074c1e28f211d6a00ec03a813d1da203540ff81fb0f763e8c0ab84f5174a2edcaf981f9288d07fe0068fab078e0f0caca8f21027a06940d681890f760eba0fdc3c3076104f67be800d1f561f6c0d68d230ada3e8cab88f990a9a1384434400d8c2e13b40e98e6707860ee41e3800d09b2139427c84f31f323b447d18f2701ce3d1c379813d03fe3bec02081fb1e5e56547908f7d1d6a19e421d8075086a4cd4141945b108a21343c98797114217cc40e8da50c6e18d4318809b0166522a0fdc1ff1df6010400684d909f23b442798fa309ca3e640738f271e8e04f4379861709da074c33d826b03da211497b81f10be607ec16b800b051209220fdc4ed03f65a2422741ff801a13947cc84f91da2039c2798fa309b207fc227d5791d6907fe00684f91da213cc7d184e51f32039c26c967d1eca1e6c7938f470c2e113414281ff1efa565c79786ad114e39c20ffc00d09f23b442798fa309ca3e6407384d92cfa3d94142844d0d323c9c7a3813d0de619e466a413d85f20bd4b958efa801b185c1e183c5078e113c79795951efa19e421d8f211d6a00ec48d8075112a227c44d88a1105a23ec210800d1da204f417d830d1e8e3d9417086072e4904f633c84ed027a3d1c7939326827b07c40e986f301aa17cc3fe81ff05ad003642784ed03a6399c1dc958b1df6011cae58f470de617cc31a86311d02013400680dd027a5c4c38d871d0fd61e4c3cc949311e15c4e31281b3036e06940d682ef25f208ec7ab558b87860f1499a82f92e25113eab5844f1f32562c226843b08923ad47be8e951f45113e073844f089a10ec2248eb51efa3e8c2af84fd284e181c26a444fae423bec22797291d69113e0738f271e8e113c9d88fa306b613f4b95d67d1ec95ca6b908efb2e4f18949d5558bae423becb938f470de612ec06e958b2e52246c9d58eb4ae5319ec30b84ed03a6225497b85f327563ad4039968903fa00ec3fe57278cf6185c27681d32b963c9c2748ed11f3200ec039891b01ae1bc444a87fd25ee17cc0fe9688ae430f0c1e2826b2be20c3c17c8ed12e2753f47a3558b9f3213941e183c50bee17e43128efb2e2657c417c958aae270f0c1e3826b04ae3cbaafdc6010bf219c2a58c5c9296156ce2fc86b49def187477b48ff892a23faa6ec4ed045239b2a62c5750836175ca62855c9a4b125c69253918bea180439a4e5181861c0cb89407784aa020c03b44358c3210d271dce3b2ce239429c2c689085d41f6329865f0c21088e1118e90a0d70f246a14df99bf241fc219907c9bf311146fc5055a0aa099c8354f0188863c024e0c1dd25d227029a8c4db09de4302864c443270910d601c828308693f662ff85f70cd93ed630185fb0cd93ec630585fd0d693e9630485fb0d690a7e0ee829e9f374c7c60c4f93a9f24c141644f83868e0e6438783129eef1d2c1984f4d85e605545d44f35806e055404f4c5198a22132791cc8119320d046644f019256111422090c89dab2ba488f84e7255d2ba62788ae88d5b19ec3564ebb979a38f42c88e369d0b02449c84c47988e3c047428f4d006a3b547c18f351f623b7475d843d1eee3c8c1ea4f779e6a3ec476a8f83188e3c0476e8ebb087a3ddc30d8fb509b23e927bbce85006a3d349c68f23913e20546238f011e463a1279aced51f06311c7808e85006a3d3430b96e9113e2054791d3091e4656ca76ace85006a3d34af795f92aea3cd475d8fb100e6113430b8271018e3da2623ced5188e187c7428f4d1fb23e6c2e385cb1eee4dfc7c98f830dd610ec7d84fd99daa17142e58fd91eee12d47c94fd99d0a3d3430f8c471f3708bc7ec4f778b8e172c219937f1f053b5676a8e849ed353749c64ed59d7608bc0638ed51ed23e0a76ac5c70b9657bc76a8f351f961864a988fb09ed3311c30f8f4d26a13c8e2e485cb009a013c7914ed5aaea11347d84c47ae523b54623862704e657ec7b44f4d87fa17242e584032dfa3dda623cc471dab097c79a4c47988e09d475d4c479f6a311c1878f9b2e4e5c8403f972b1e9a5cbc0f882d906b23b52b97c30f007a187442281eb045e3a12b95c07f06ce3b56b069728988f5c9c76a8275188d21b630e886d253d311e6238ebaae5309dc7d8572784e63da27cdc0d701aa3e6ab90c6f30de23e6e7a695e51f35381624a8e04ae3b4a14272927cae175c2c87984e521dd5c2e27c84e723f55c2630f840f1fb15c160399703ae06179c2f2886b90d60922b81c1e90e7621142f592f704911cee39d81e8ae03073c0964df79bee21faa71c147039a167c0c548c98afa247a2bfc57f29c51ca646b88c88e431ca439086108daf0f1c36b87e8adfb18f41f9414d8b3a4c2a0a4c14d02915be623c8416ade7) (q (ReplayFast.packedGroup 6 0x34be1cf80508d970144365957e9a5b48bc8c482fd24b133de881916f061e49aa66accd50616074a66accd521ba0bd48664cd585e60c348a84c4d8f621fa260fc70309a92eee95384f922212ee60e185792815104e2a28412976f113421e8f849763010401d904a974f112c21e8f808d0b1a1434387e8974b0aec61340c580fa031247ac61f11e92e8e6378ae505822f9a5bdd12121b20be48784b4197e20aec60f4b37a78e184434592fa965f0adc15d8c2a96172d0456f82b515f92c163a59548921b2becb638ce8862b53cc18a890c923717dcad2435f86be03c6078931e921b4bfc14c4903860613c42b1457f817a15fa392c71f0e4a184247ac0412aae0f62453c1cb2a1a04ba452d50916f64dc4b494885a9e64bfa434c3a51b55218e2a085331899216e86284db217d20b69a890bd09ca431a40fc44500760f5a40bc81705560aa459b48179a1a0b04585479f8b7216d43cbc55f0a1117ce34585f28f2701d404d4719967a14ec59c46db94960b144a246ad888a032c56946918de60b6231acbf119320b0457746318c6a18c233fc4410db518d6219843d216918c69448445215518b61ad8bbb049517ceb06825701060a722bfc42510ad158e30f95a0895f1edc45244878e9214b2227c1c30af2175a21ac68b2c810d0e1a18d2e885f071cb9143b982365c5a1d4c37f04e65a621afc7552e290d761c682cf2a0254f4a78422b809a08aa174cf9b283d08ae115806a85af216c43182ca85a71a442b1842e85a3118cb50428b8cae550212ecea7288210aa122c08508ce10aa121c6010bf219aa100c563298507f610d93d900ae4bea06fc0df107907ee23183f683db0be4185830f21d1074e0e982f7061247a20e9d10505e243ca0adc207053904f63a592a881a704e41c98162813f17dcb784053a76a1cba028d56d0d96343c5dc400d80a23b44029808f001a3e9c0d281ad01a63d940c3809f02aa3d1cac68f271f56142488a830d1761027e0068fa700a6023c02880d31eca3c4c797835b013d034e1e181a5035a0eb4a9783ae813f01447688053011e0f0c0d281ad1eca061c7a64051801a3e9cac0805080a700347d380511dba3ad2028c09f00a23ad4121956a80a300347d3809f1e263cbc0fe87b91df604f47a3804109da0f0c134805105ee0ec4768815103063e8c46f844b0e3101460068fa7013e3c4c7978efb04d207f43dc80410c3e07b4426881d00a23e8c2258ec702a207ea028cefb001a3e9c04f8f131e5e09a430f804103da2124432884d113a207442288a125ee01cc0fe813d1e8e13b40e98d231da203543fe805500a601447b980d30d0657cc21e93b703aa4c84b1484212b360f5c763835f0516121c23094b90afd034e6918ed101aa3c4c797826900e61ee41bf8e6709da0ee47be8689114a1b7411082892b920b2c1248201048a0714065867f06320d744038f8d1c522224231890d1ac5027e0fe8efb027a3d1c020861f001a3e9c1e183c71eca0bc4168827f02b607b4426881d113a034c79795950d1609747be801100e20084af9843d09b23cd404f8ed102a20442069c2f104fe07b442281f125ee01cc1ad824b0c5a4edc2f78f991efa0b6437d84fb0abe034c26a42d185a23bec09e8f471eca00347d381fd0c4e010430f83c71d6a55aca908f2f06b6099c3168f990df613fc39a42d19df604f47a38f6505e207f4020861f001a3e9c1e387910f6e056c75a956b2a422e8c797884b06b6099c442862d07523e640a880e709fe4b0a0adcfa31df604f47a382f103fa010430f87db035a09fc22581ed2d5e5a2c4268f991da22074ab8815b0ada565c79741fd83fa3eaa142c6211b6d07f677d813d1e8e0be40068fa709da0f0c1e3956b03fa3ad4a908f2f04862cbc7b2424387863c320fec00d1f4e0f0c0fe84f31f46090c0db8f64848707f42728f9901ce136409e8f47008200347d383c3078e09fc77b8845109a4bdc40e82431e5e5654345825d1efa0044038843d0222054404f4243a79613b20fec13d1e8e0be4020861f03fa3d9413f8ef72be2211421e844b1efa3e8cacb8f2f06b6090c31684fd1f3107f60068fa707863c4c79782692be2112c7d181b7830655a209ecf271f3256347d584e907860f141e394fd05c20b7c7688607004209744818f2e801b0f0c1e2800d1f5604f47858f46827b00347d581fd05a20a1497b8845027a3cbc30b804104d606dc0f6428583fa00347d5828505a3579c77d428583fa04f47978617008209acab581b703da212c442828502a205fc0c08f651f460d6c5824285827a3cbc1358617008206dc0f6884911ee07f4ab58043001a3eac1428cf7289a3df2142c26b0f2207ec7b2835b0f3e18b49db8fa31f323df40ffc55f2ae106de0fe956b027a3cbc1358041001a3eac30b81b3078606dc0d281ad05e20bac7b28f5702fe34b41d884af1f461e440f4844928b107f609e8f2f0cf6185c2768eb5089a00ec138807303fe3bec14281511d8e205c40e92f7109a36e4b4481fd03d90a1609e8f2f1d6a07fc77d82851eca01cc138803b089a19ec30b84ed07860ba497b8db92d1207f416b945a83fb074c16982d10be607f43fe42e9878623d435682d78f220ec2142ce7105e24bdc422933483ff3ad401d844d027a3cbc0068fab0c2e0a140a881ff1eca055478e8ed083ff09c427683c30762) (ReplayFast.packedGroup 6 0x10bc15e82b1058e40ac941804f006a01a4405880d10a2211c64391ad046e20ac8c94947885e199c2fd86090d710a9e15382bd13850a9e05b89e5054e270a473c6c50d8623664f2899314cd22de217866712c222dc4f780b70576274a45bc28725ad22be39c873f28f6255a456c7d50ee510be74f842f115e20d4456899706722652456cfb51d3e22b409e84b51326506a457ce9f085e198c4d48835068e2652217c479079a0f4445784ad0cc6268c49b89a9038e1fd42178c8f11ca26844888cf50142265a457c9a7106a0b1c49b48ad82360d4ca1142058c6e0812455d12109ce4ac2441c7d50f8122062ba973e906b02dc4f0455b8a26156a411c3cd079e3c9a28cc8f10a26146498a855a88af0f341e786cd095611ba089c11308ae26420f6c59d08a1074e0f681d28ff30c9c10d475f879e0f4409d8139139643dc4da45e1879e0f4451290f714b5174e0a885b48a6314c455c87f9157914c63f987f5156d115e55d8579156511461e783d11de1044e08985850b222aaa089c98b0aee262205bc0b70d9e2932068d461297223aa05bc993147e251c1e783d1149a28f424080b71492034451190f7148a106c7be8b21079a0f3c853909b095a28ec20090aa81a302dc5248947132628fc51e8481149a034452885e1095a28ec51e83d328962902068c0d1016e29244a38993147e28f40128017079e1de4a228975014a06fc04985990726034c856882f083621eca2b85691489034605b8a49128e264c51f8a3d149a114452880d1037e25d42d49755022511464a38a3d090217842d384ad022729041e98a3a81a315c41de8993147e120405985c3079a0f3c1e8877908a225d4049813907262204069823f105e20d443d88d5100e208ca41811301a22914a2b82990ade1f542988a43022a282410397551332018c51d44518ef215c41de8993147e120405985c3079a0f447b985a9148a290420d9483027e236446e88d5107622dc48e811308ba117c3e584510d324d2c2568a3b0a560f7c52140b7928e264c51f8a3d09020f3c1e881c7110615c405b8a4521ee288c3af85d314a21fbc3bc85d711c64ddc4848457149e034c4ba85a314821c3421d87a081a7024c06944578ebe264c51f88ab08ae17344a38a3d090229341e686630cca28ec258899900c6405a455c8830ae2251c4c98a3f147a12040e385d314a21fbc2eb88e107a20f3c05b8a4521ee288c52680b30b862ef4aad88ab149e22b452183df0cc628ea456c73928f522ae1e68f568ba70f441e780b7148a43dc51183bd0b8e220c2b88947038e264c51f8a3d090202cc2e183c725da1e042d089750fd215bc52080930272067c0d485d3149e1fd4a2989308ba75aac3a48a09148614cc08a93f30ba51d7e05b8a45110615c44a381c7132628fc51e84810166009400b83cf07a222ac3af87cb0fde117c52888b125da168447080a51482174c3e8c4db21511d7e4a38993147e28f424088830ae202cc0e388ab016e29145268025002e0f3c1e885d719a2238447188b126ee596c22f84030fa228ec3af8a5125da16840528a412152136c855475f87a20f3c87b8a230ae2034c4ba85a31482198c3af8a4e9157264c51f8947147a12040e388830ae202dc5228a4d079e0f44049897527c6168c6dd8a5114821dd43f785d711c624242268451879e0f443d084e525261bac94340b7910615c44a381c7132628fc51e84810166106c4568699016e2c8422840b7915622bc45888e7016e117a456c993147e28f420d88830ae2251c0e385cd0902293405983cf1efa4ff42588f8d0bae238447188b111aa22b422f948313764bac3e78a23012a294447590af12ea09ec1d5908c9f1b1fd43318a4e9efb009400b80a69107251c51e8a4d004a005c0538993147e12041e78883148a15d420d90ad164302544dd4883879e0f4487b8f0d0ad2159c511897503561e04a218a51047e220a526ca4d128e0afc4dd45e1947a251c0128017079e51ac2f08975014a29140498b209ee7167c7864f658e4e4eb27abc7390e7e52ec52149938db20f341e780c308ed0aa64c982c1055224fa4c9c937055e264a7a6c74928f53d1e95684e525713cd61e683d11b093cbe1e8853f0a8614d455c96b715413c9e366846e9e1b051c2b449e1928e26ec15289e0833306644c14f0b879e03bc53541998332051c54a8145145a06ac09b9445152e29044aa87fb03921dec7858a81091653145354f0b879a0f3c23b86d90d9a3bee4f382b315313bde1638a989d6b030c97a4199833227f23d2c43d14d50666a638199153a1e941cc8a408f4b1e94a228a968f4b18342fd81990e6a2a742b48a95079e15dc93487a524ce593c53547a58fde15dc3bb86991dba1e948b68927060a224446d8a40833318342fd81990e663ad43c187c29d6b17ec30681990e661f1c54d8029079a0f4451682e50396062c0c68edd25a2049ca2a852b152e2a4c39f853b1d693b46185914c9d6b0cdc5208381039223ba0ccc569152a18340148eb5142a0b8c99b8a2d0ef60b3c1e881cb2d6e29042ef8a9306720e0454b87430332236a75ac60d00521d2c520941905ca1e0ca9487c5296654844e29131056a267a740c353289d39c6b2a916a974b2e9456d4e6797da5dbc5ff4db9839654aa6dbc2b7056a2cca6d2d6b12d7d358e57682c1192d34d65c682c11585)))) (q (q (ReplayFast.packedGroup 6 0x17ec30483d10a222164504904f227a4ec435e918c94130f3c1e88303207644341ed90e293f7183401482e506ce0d641e783d113f6282428892952182463c1ed91ce94130f341e79275214a45f48e383db80ea10f401c861f04d21a0c51283da93f70f341e789fb14121874182921520f646cc03a95f304d21a0c512d5b9112928261e683cf22e644dc824861b2be6225497b8263276d27ee2fd860907a2144442c8305209e44f49d895d1231921661e783d12442456c84091b500ea10f413486830496100442c968e8e2721741e683d10e2628244e985010f2a0c144fd4795879a0f448fd851123e11c4e511885d079e2a9c3ca85010e261ef453786a71b4a0c14457d1f5087a41da389c85d14462a9c3ca85012832285c4de83cd079e0f4455488350672477483691d723aa476438995f30802583a3cad419142e261c1bf857127ea1c2c3dd8aa9115e2a842cd8a6f153e1ddc09d883503821fc419c94e7089a1e52457d3f50b9a1eec4574a2390ba18342fd818302fa16a42d185ad27ea1cbc3858a2314122aa45508a9f1d02285c41a83392ba5288e30680291d020b8a504c3cd07a2272c4e9830313f7475428891d893a70f341e8914b0a22451a4e5c3cd07a243bc28890ea90bb26f44e5885d0306274c4f7cf3513fd274e1bf860d0052009400b83cf07a2274c4b782e305ca367c87b8a0113de14f459189f386a61d2c3b949ef81ea27dc4f7813b28463a7c501883508f21fec5dc49ef86a60d3c5918fb50a765d5450149d3879e0f444f7896f13a614448a5907523e63fe430f87e7087a013c74249ef879a0f3c1e8853d080247ac8a391ed20e247c430f86f1285657ca4f0c2310ac521764e589bd10b927761e683d119ea046c549812f039e255454b88350a720b1c29d8a571532198c54d49cb8c1a00a42fd87bb0e7a1cbc4e582e306a604c24e5c60d0bf60f3c1e8872f1e9a27fc4e9851120ea272c8f949d3879a0f3c8f59071139710f44fc49bd89b200a400b83d1137a59ec88d49bd89b218342fd96069377097c13a9068936b06bc3f4485da7ea27f239ec50110ed0d6e30f873c85b303741ad82d910ba4eda4d7c14506e926a6020886d89ca21b24ccc2c71069265630f95e292eb042c282494793f6264c4ee493b86160c2489046cb9a5e1b2a102c205268d22be1e783d1115e16d245bc60d0bf64d6c39a48afa1ee0ec2454c397106921e61a982e290ef00a400b967a908f009400b933a840b10ec102471b80725c121a8c0b704b10c664c992d685432954258841b1ee6296a05ac835016a0a84014801f004a005c4de82bb1291081622690aa816b02d40f3c5fb002e4bca05ac0b5079a0da42fd86091fbe211c0f382ab0632100c7f7820510a2211446f827710ee0d3637586b88633079c15583cd1fbe187c42383cf24e20d4418c823d24320d344ca435183ce0f348d283cf24e23f7c30f884706d20a842fd86030cd656ec36e887704ee19e421d933f11bd0c661e68fdf03ce3dd41e8927d0556211c1b482a10c1a00a42fd86030ee24a14378871b05f20c2c8f7924505c60b941a8836b0cde1ba4b5541e7908e0f347ef8369054217ec30183cf07a2079c11c95ab0cde1dc436e86eb10ee09dc18c840324e25c74a1f4319879e0f44812901d253a40b218bc67908761aa20f3c3cd1fbe187c42380b506d20a841e78319080608bc9389219069a26544f981e703d6081cb34884b13ba21e418b434d86060c1417582fd22124a148f792452bfe0d9c1ac834d23890c661e68fdf0c3e211c1e7901d200a08b418c8303060a0bac17e8fd1205a3fdc80795ff06ce0d647fa834d84be4e640f44319879a3f7c116861f108e02d41b482a10c0626544f981eb040e212c4ee8879062e56ec43b843b13f10c5e4ca87590cca0d341588a04816b0f3400f860307a20c5c4548fdf016a406418c821b043a08e44c980b7200a0ce41a089fb16460f7cb5b89fe86330f34306831700520b8c4548fdf016a3fdc1e7901d0c3e211c1b482a10bf6180c18c88af05f222dc81648a98c1a0c5c01482e30bf6005c97c88a904760c6205ac3d1079a100c93e860d062e00a417191ef0dea0f3c938803506d2599c15085fb0c0608bc05a83190e360be494288b78ee219ac39995bb0dba136443b8277287d1c6e30f83cd079e49c41b482a107a2079c0f5966910961d643b888fb0e3502d6117861f07a20f34201927d0c1a0c5c01482e323de03740eb83cf24e200d400f86030436087411c8993016e486419c8341164627ec0f381eb140a2114b5b86c3016a52244ff471bae3a1c6c94248af87a2409406e86f5079e40741e6901903a218241558fef03d6015442287fd10a207c403c8075190e0b647fa8fc7050e0d64ace4319879a22bc20191ef24320c648d248af879a3fdc80283191fdd22a600f8603046e086a0f3c6dd0dd64a0c13b86790876079a423c03500823f8a406c6172dd110be17c93a0854310bc10f85fb002e0a8405b941b25f20aae89682212a0d0a8674f842f05560a841618960854311e4256866312c622bc4ae87f505420d2c4548b2a854302dc49f82a112751a7605b89e4855710bc16082b7055602dc4d7442f906a22dc1fe842f054e0b1c3348947101a1a7430685fb079a0f3c1e8843b203a4a44938804f2b7a136427287332535203645b83fd079a) (ReplayFast.packedGroup 6 0x145e1e783d10a2710f494a44c387a24d42210c9cb0612274a1c2c09b1e6a092c2ac82b1087a0e142d3859b14f629f453984210e1614044fc81cf106a3a04507845986721c4a1a8c3cd07a20d42210c59b0b4e0f4428483e381ea20d4539813b14fa1ddc2b881c10fe238fc13e89c2870b054413387a50ab10d4687d851121fd099e014801707a213641a8409b82a23cd41258029002e0f4404d80df04ce1564158843d14d60d4627884db022243fa133c151079e0f441a88835070a099c516435182a20f3c1e88533106a0e141338a3281bf05442b883cf07a22a4c5538aa11e5e296441a80df070a28c4133d0f70b61037e41a87fb08e22a1427880df153e04ec5dc84890cc62a9206fc1c3079e0f4487b8a310272502c23e8a6e81373cd42b883cf07a2026c06f8aa1153e070c87b85a114622aa43bc95470fde0e4c451815590f603d448e93f50e161e8a06fc09b09b2092c1e683d1107a14e406f82b102a60554288904906160c24852850120690556827830b06124304280903a82a7009430483d102a6144482787e70736099c05b825920cd054e0128609079a41243f3826707360d4483140df8a721364261815501be0f8c0a9841d879a0f3c1e891730a2245fa1f1c3cf07a20f8c288917f221a0c2c280929487c70f341e79173220e0c2c280927481bf055429c84d9079a037c28883e30a02144c86943e38a22136403a83cd007610f41ea88951136228447d84210bce17bc1f1917d04fe22a445e43e3a7420e9438b40df8a7213641e683d10cfa140406f927f22ee0c2c0a9c27f0fcd037e03a815502a614e40e183d10a2e037c1d283a7007610f43f383d5231e22549d088a12765037e03a85c107a200ec21e83d5112a226c45088fb084210742f385ef0be20f8c22c87170ffa3e7c06f467d82aa0f4486b851384fe22a43f344c38a72070c26c8571079a0f442ac8075007610f41ea88951136228446088fb08424cbc20e85e70bde19f434084c324861154a0a871724be29ec3938a7c8987070c2e084d90ae2144428984c31eba035c06d816121f620bc280884324921fbc38b483d879e0f4455590f70b4228cc53b8abb072620ce2ac843d0561026e79a824b01362a8441a855d056225740498a76813720cc79a883501362066542847192ae264c15789e88137092c419883510be026c23882b1103225440498a669033264c49f809313c911c61cb894681370abc04d844f872e250204dc09b015e1fec0e1813b0ae20f341e7844f281611e42388950889f152c0a880f52c4a4fd2158c3cd07a2422c2889090813721c42ac85390ff60eec0e1813b0b7e0a8c158883d100e4ddc470963b2012113c03a8037086e026c40c84a490e30f341e885150a2e490a42fca8f132627c44b1485d873e1fec0e1813b2816175c07a88e327ea2424385868290b316fc0ce883d11e2235c2ad48338a96054479a824b0ae216d422d8aa114ee20d420d85590abb18342fd86090c060e6c4e64559879a0f3c1e892410a22492a22dc13b079a0f440e1845b14de29ec29c872714a6142441a80f50ff627e41cb96f92815116e41a847d0836070c09d87fb0bae238446a845b11620c7222dc7fb03860f4455387270a1203d4a05839713dd0c762ae85590f9e144422d40b988360f04a5786c7017222cc71488d70a2a1562188c41b2739092e79a885d137a183401485fb049621dc549831115360c7439a883305c60d4c4ee48339396274c1878794863b1eec4de824b06222a6c549860d00520c743ca89f305c50c763de89bd04960c4454d8a9310ba21dc535860d00520f3c6d2830f060a272c43c86a6862326f41258a9310ba21dc1e78759250214ec52b8a9706225a143de945503da2cec4c18a9514d625545408da50126106c187903686235d542fd860d0e6600a43ca82e319fa3ed2125c60d0bf6092c3ac831127ea1eec3974311849621741e7850103060c444c3853b0a7a262c4bb85a7039e178c4bd89911f4a2634387831c86232174188824a8ebf08bcacf4311830603d41bf8571106a0d1c3fb81c107962234447886f106e3e0c43988710a76248c1ed8ab2849721741bf8571079e0f44125833710b203d40c1883506220d4c4c7875f111e20dca088873146e43dc558475f91b65c6c55c944b15810c460c1883501ea0cdc1bf85710c1a007c30187370ebe0d5410d885f1342261c438883310de249c1884871879e0f44a088873146243dc54f485f803e180c10d89d310be53c4493899690bf007c301821b106a0dfc2b8887510e220dc44488db1246217c4398967124f08bc1108fe892470dfc2b8944b0b42262c5558873838204ec0b0475f86fe2a9c4c78a1f13a60704a788875106e05940b082750ebd217e1bf883507b62a7c5598a1929e221c444488db2e362aac2d4898890b3092c9fa87bb0c1a17ec39ec7710e5d1c4e2b895d30d06248c4938873112253c4b8d8aa10b52261a341c7770fe21e8a1edc3cf07a243dc2d183b0849721744de860d00520f3c1e88a230e260b8c17290f704962a9c582874b07b63a040e785b487b714043b9424b8c1a00a4172836706b20f344fd87bb0e7a2164125868310be0f6c83d83032069217e1e683cf220e0c0c90a4683a3660c0c870424b879a0f3c8699173226e412401f8075087a1a0c131824b10be22747ef83d490b3)) (q (ReplayFast.packedGroup 6 0x217c52b897728aa060c438c7352235217e1e683cf0a6a0f7c4c18183220e0bdc4fe483d88a60f341e784d9070a0f7c9369543089a1bac1f14717931216a438b45e789020f3404988390836296c1ef85e7213a10ec37590a28d3b0eec1e0869c90730f341e783d12136144485445e78bce2aba40cc13b08363aa471447d194f62b041e78fa5157a4ff434f84a707c6106c547424b9e6a092a3d0c4890d8624022f3c2b3058e02dc4f5438594ae16a44bb424b8bce2a841258a93070a29641e98a6e8f2b21dc88d4385aeaa2a941c289568bcf092c54985d38a8214fc5538a590ab320d4210c6630cd22a9416189a0849718342fd824b06fe10842ac8aa70bce174c4c3818304cd174e5508aa90fd60f3c1e885d321ee28c453781391a4a255a2f3caa90fd60dfc2b885a90b36261c5378a9f0eee04ec4ab81bf0126539c38789fe8ab3092c2108aa906fe15c42ac8aa10b52166c4c38a6f153e179c09d8a8508364e7446e88392aa2255a2acc09b0496108441a81c915520dfc16683d113fe0f6c54f85590e160bbc17d85092aba060c4478987106e40222acca9f1552574ca0c8339142d10861bf8571079e0f443dd87bd0b5a169c2d08509130e2a8454f8a6f01ea070c09d93cd28160b563fd883484970b54553824b1552169c21087f51541092e16a824b130e026c1668a6f0f222a9c30685fb079e27fc39783a50e1e4b7422dc43d24a5108612589870b4e2a842ac8a6e85ab092c4c3809b0ae21d6441a82d51552169c2d08aa1153e116c40c42d5859a27fc16a9419142d0b563f8839f079e0f44167833914625c6c87b888f11162a7c41b89090eee21cc17d87a28497026c2b884210b52168c5548aa114de2a7c4ff8835079e0e642388a8508fa106c6fe82eb22c9026e30685fb04963cd404d82d5130e10843ca87a10f2a10841e887d1021614223e8caa90a021c2c4ff85a3153e072c7408835142e0e6422c479588421e545548835073227fa3d2c4db24bd1e5641a8a6f15261e543d28f73153e106c542899308ae4b2a3cac3cf07a21e523d2ca9308422aa42b8860d0bf60f3c1e88aa10b5e07242388dbb150a1dd423e94150e6a11342614421879e0f442d693e3152629bc54f8835084211c4542841b0f2b136c92544218c1a51545508541154e20d40e58029004a005c4ff838114624cdc1718d9f06a604ca16ac09b1e6a092c15082d50f2a10844bd85ad14f9108604d824b1e6a0a8416a87a502aa092c04d8f3505420b543ca87a50f2213643e88a7b084227e23d2c79512f615c40e585a3021629dc53993f5030e1fbc3bb870b028a1e8c51494fb12391e5653b853314d50c6655d853315390b561258f3501360a841e783d110660b543ca84d90a6616bc55d90f7063228ca3cac2d5049620cc3ca87a515391e56125809b10660ac416a860d0bf61e8416a824b013620cc1588421140e042c0e58187106a05141c389f488431834014842105c6042c0e58e808843274c210830b0a021e523fecabb14060e6441a47d18c1a17ec3ac853b152e1e86085826686330e1c41a42d58496026c79a82a110660ac42d682d50a6e14ec54b42d5879e092c04d8f35054220cc15893e30b5a15c43898f2f0a66297455c8aab097a198c16a841b06322a2216ac3cf07a247cc854844d09e213bc949910d05aa145a389ca9b152e2a5429c8a570cc60c7641a81c91532381424a88e11162235438987a11502518c18e47a193262d0a389c41b1502264c4f382b312a90ac641a896f072a25aa150c2b1054251544c18535039e25dc2f1893513322632150c2b1079e0f441508991153a3dcc0e68535156629f453184bd0bc63e9459d8a91083642a422683e285430ac4150897b0be320d40e78a6b0a6a294c2f18fa50aae3dcc45b89f907324b6a2abc71513f10a8641982b10ae20f3c1e882a10b6e43dc41a838712e50a8641983cf07a23dcca3487130e2e1ddc2f884570f4a14d425e82a12152155c46a844d09de20d448e87f10f411e9641a839913f917c67b987130e2e3e942f785f113261a0477d89548d033e941e885350d02297a38bca950a6a296a389d469039a3dcc1e885e3094e3e942f785f1152a2abc340c69f116e47322f8c3d108362a0454684bd0d3e10f485f45ef879e0f441f1869f274e113485443e3879a0f3c1e883e2856316a42d382b087c74a4c2889272856326444bd883302ab20d41cc896e8137026c0aa853704961a044198a6b0136055412582b1106617c43ac85a70b360f8c2f746818136055429e85371152054c4fc8093128117c604d81550a7a14ec29b824b0be220cc33e88a902a519f6049895c8be314ec53b45ef8c1a17ec133c72f27e9055604d8f350496099c55085410fea2a4c5378aa1038605442b883cf07a2156455485b521ee28c445183932a8e1de40aa455992ae168454f813b0ae20f3c6928093092e24c407a93f50f6e27fc1848da484cf0f3c1e88267155207b42d38a6f153e2a4c9408a591676255c542809308361f42133c95704ce2a941c2c2b3058e02dc4f442678ab229bc0498457150a0f34479908b095a100452c409b9e6a092c1e7809b070a099c54985a70b3629bc5548a9f0ab2179c542841b211a024c4ab45e79326115c4f4895705662a922acc3a513fd099e0a88267106a0e5c4ff4385870a20d41cb839b1365) (q (ReplayFast.packedGroup 6 0x16a4a2a872d1f4a446c54c8a9d0d3e0f8c20d8b3b10b514562108f3501be00dc0128017014a16a47b98ab10a6e2a52261c48314c214dc52b44838a7a352a210c037004a005c21084718b520292210c037004a005c0528f3501be1084125803702a206047b9871708e214d41b0868088e32a644cc89548843092c79a80df006e009400b80a503023dcca2a9469094e108454c8669106a0b0c4cf44219f4a0f4476a85e706c22acc34f8aae86c30f3c1e884bd083613c4886424b806e18342fd83d1015606042d4945510e229aa055c0ab006d037e41a8037011e15c44ff851515421fec06f82b1154e0d1c133898709860d841258aa884cf18342fd81810b5a099a06fc515154227fc01b85710c1a00a421080df05c6285c28b8381072e28c499b898681bf1d6401b8353160a146406f898688432a844ff85710c1a00a41e783d115520e642388a850a2e285ca0c82e521ee2a7c28c89870b66108442e848314b114660c0817b1d01145e2388a8508420ce452c84831bf9145601b83d10a2a02ac0c085a9116e446c5494515806e009400b94550149130e1cc870f068e1fdc1e783d103820d84b76813702761dd42b78a9e889f13bc26d923485b31bd416c43db8bf6005c97c8355079a0f448e992052416054c2a4851101ba1bd446884c0878314cc29d8a9a85632a4c2a08aa6854f2a4c7978a58849704ec2d08a9e83cf0ce450d41538802103c805403783ce00da058c2c31069026e1aa8130806f026c1258037016203f40a982a7152e14dc55c82b10f6e1ef426d84c31066145c17a8a0285630b34a0c8a1b079e0f442d790f714660b3c50142a7849602c407e803707a20a9c284810b05621ef41ed85b4856300dc0a983d1054e14241258a030216262c058809b10660bc417a867d20ad0a9e153824b016203f43db80fd1f4a18343319510854f092c05880fd0bf6182435e8153006e29747978a97049602c407e87bd0b5a20cc4c5855d1069054e12580b101fa00dc287809b0a6614e40a9851b14ae0a9c15887bd048220ca158c2cd2832282c2da854b0bc20b3c4fb42a78bf618242d686bc82a7092c29d8533016203f401b85710bf618241e882a70d6a1ef44198153056216b41e041538162092c07e85fb0c120a9c35a87bd10661edc29c85330136113c049815305e20bd482b444f889e20d220ed45110690f069768712854f092c29d80b101fa00dc30685fb0c12180c33186eb1046258c5b082a7012a273a153c3cd07a242cc288909c85430e7c41a41ed87760f0405b89ec82c71b0c3628a89132627b2069c1c30f4102c601b824b14ee14ec29c8a7b14a6198c3348a79133a0b144a64037849600dcbaa80d31f4a03f434e80d3049600dcbaa8fa501fa29f404d82cd129a29e447387ed02c629cc3bb80b10b8215c40f68a6b0b5225ec0df813b244a14620f6c0d3049600dcbaa8fa501fa29f404d82cd129a29e447387ed02c629cc3bb85c10a1e15c426c85370b6e1f442ab94190be2283c1bf8743284a4efa0b1c0b10b820f3c1e890f70b363dcc5148a6b12f60ef409c87790a6e06fc53d941929d2283a058c0b30162236207ec515079a0f441f1843d217e144485140d3849600dcbaa81ed0b4e2cec06980fd02c625544ac89510836107422687b707c503f612583d1107203f43d38a8082c7169ca2a850f07a2024c15089830f761e5207ec24b01360f3c41c841b152a130c3dd87b7106636941788a0081a70a9c53c40378496026c0698a530a6a00dc2d38a6a806f0b34529853d0ae217bc2d4859b12f629ec5398a7d28325b8c5078479129a04541df8777027606fc01b8a671326115c4f28a790d8a02c43f68858806f06fc3a18115077e1ddc09d85350b8202cc1ef92251076201c4478925119e22ec417851f282e118406e86f513ca1f2c05b839f2e361a0c439933102c600dc07e45ef94a60a1629a8a6a81a70a1412580d312aa14d44a4441d879e0f4425e84ef25290a1612580d3050a026c2d3859b0839179e548869f15191456226843b107110761e78fa5279a4ff42e082cd12922584259896512b214f44c9869f0fda1ddc4b1893f28320f0436289430e86210c47e86e2850b073c3048457260625244a8853512aa169c2cd8959083620e4226828507c5034e125841d01a6145441e86810a6a5b8c42d84570bde51542d385e690b72a042d4897e8bdf12cc4c985ef0b522634159896c8bdf3e942878a9d087a17ba340c38512ee2954a2a84570d02298a41ec0d30e2e17ec30483d1107220f442f843b070a25dc52a885b28aa115c35a483d9072143c1508609079a12f42888385092610ec84e90a30f7a0a1228ac41d049618241e68093107214542d3883d0926217c288843b213a0a14851485f879a0f44200909e907b29544c9845713c60acc52f45158496024c41c8151083a034c1e885b70a2a295c3d3c4c30f6e10ec42d40d38a96166c0f68f730bce024c41c80d30a2b14d4540899308ae3bea069c093037e15c4069441d849615c41e783d1083a152c87b859b03da3dcc2f381bf012620e428a80d38bc2295c53183930ef2034c26188370e1610ec49287a68a2b024c0df80b30b820f341e8853507be28b454e909f1d4a04e4069851528e9179e4bb853513051076240824b039e143c04d860d0bf60f442f382a10e2e106c20e8839107a) (ReplayFast.packedGroup 6 0x1d0c01440ab806a566201bc0290e522322014c4bd2ded009623e8880803f0e641a388da802f02d479a802507a2007c06f80b127da262c00b85030a0a03f438580f514062aec1d2802902262aac01b8837124a1a0c41a4037827605840df895c8053037c01280b127da00dc55b801701fa2aec00f898b14060e941e8850501ea140c385860d00520f3c87b8a3305ca506450d82cf2a8e21fc437964d067619944d1403781be009405893ed002e03f455d8a0303da007c4c580370b82183401483cf07a2058c3f680ab21ee159c51982e50eea506450d874310f902ae06f802501624fb400b80fd15761fb40b1801f1316280c1d283d10a061c2c0f680370b82044c555813b0eee4efc492891d110e156c421401781be00949f68a97003e00a400b80aa8163037c05b80b1140502de01b81370a6e037c0aa80b7006e04dc39f80df003e00941e8850301621c2c4c5851b0cce14c441a81c1072e0d1c4858ac4816f04dc06f801f004a18342fd83d10332140c28280b10e5e03d44c589a308a2079c05b89ed01720ab455b40b98c1a17ec39780df004a1144555851b079a105c06f801f131625740df813b006e11e42548a771512160c05c41e795560d240e08397158a223c41b88730b0629da0ccc0370a6e037c0aac1e7098504de06f80b11571037e01b801f004a18342fd83d10b9a14cc29d80df1536146c4c785030a0a03d4591872f08a22ac4454813b079a20d43fd96f91771037e01b85390a66007c01283d101be25dc4c186690a06141407e89670e1603d44b7899102aa20d41e783d1039252b41a2888d2ba621bc4c4831321ee0b344b99419059e25c206fc0370a66037c1508835072e281c07e89fc81bf00dc29c802507a2037c09b81990a06141438580f50482298c06f802507a20664281870b0a0a03d41208579027658f49bb88e3026e092c3318abe84974e6c4b242418af2070c3f7973a8333037c09b81c3006e14e429985cd14ae0c643318a9911fe29aa09bc0fd006e14cc29c8a570cd2267c3318955058a2a6207ec0251ec9037e0e180fd05aa037a07ec0370a66173401283cf07a2140c54a90f708a2159c5168319115a0d4c41a89fd2ab2285206fc0370a66009406f84510e4e2a5206fc70b006e14e4012860d0bf60f3c1e887350a0a03d406f90f70ad2159c0cc95ff026e1dd42c8941914c6281c51c8a210cd20b3c08a874313560d8c19d973310fd037e0e180370a72296c5598a0101be2ff43d4808f0d3203f4539419981ea1c2c1e783d121ee15a42b395ff026e1dd4a0c963d105e20dc43d89250f46281c51c94ff144100de00f8025079e0f444c380371526140c282870b01ea27fc0588aa1038606643938aa90b221fbc1d2973b153e43dc51895ff114650641678a168333007c4c38037152602c455081c307a2009428289ff01ea140c30685fb154e1cbc28d87f508a22a7c09d857901be502c1d089c681bf0f34b7c40b1804a4fb201bc0250ba600da055c111004a0f4488b401f815602c40129445003e1564153401f804a51140588f0d02a2183401485fb0c12090400f8a970332037c29c817f2832295c78582e50cc60eac35b401f804a17ec00b83d10a6614d45558a0314ba12f433489a325f2007c1a9813d283602dc1a292e72465007e4d18025003e180c1e8821b09d6462c8d58225204d090601281cb07a23a0488b80df804a511405881510c1a00a42fd8017152e066450a853914ae19a44cf80df075628b417289fd25f2271416781e313a5037e0588025288a2a5c29c8a570cc602c453580251e1a2a54a228a97063215dc18e40ab816202ac26183c101be079e54b89552eaa3bdc41a40df8782009429b93ed157102c601283d112e902ae01282b1006f4fb455040259e6a092c13384cd0a36037c01b860d00520f340128a5d1e5e2a5c5018835015606140c085190b5a168c9fa8a1b05c62aec3fe8aab0e160ce422c835107b6100417b9162804b00941258f3504ce146c06f85330a72295c41a81e7016211e4411847a83cf27dc1a28665133502c62b888350ff607242eb88ed112227dc6fe955d048216b453140259e6a099c06f80250a72297c4cc8948804b092c55b80b10496099c55b84b904963cd4133851b06aa297450180df006e009400b8a7709220d84052851903ce20d2133c24b055200dc1428f3501be2adc1c28ab90a6e2a5c012801704ce02921c2c669016302c44d142a9850a3cd406f80370a6614ec1548a99157a19a450289a7004a005c4b08a79014a125c2d6841d157d0aa64cc82a90cd202c449b4361879a0f4490b851124510aa61258f3506c2037a142c037004a005c0528285030205c40bd82a910690d864ae853b12c50aa6a16956b026206d40d886672d060aa2142c24b1e6a037c1428a970cc60f02142c24b1e6a037c29985370cc62ae2125c24b2eaa00dc12584571e6a037c0128017108e02940a88f730e2e0a14529838506c22952142c03707c60f7c14243e3804a005c23842859e6a0a1406f43df9e6a037c29a824b08ae00dc0478025002e02940a885a91ee651a438b885b12aa11e441a841b01660f7c0e2845d081e2082125c025006e005c052824b08423cd406f80370c1a17ec1e881810b52515439684832236295a125c5150842092c79a80df006e18342fd8025002e0f4405281510302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x390c2c28bd28e4b1c5c5ec857717a11c8613e8ed68e2f15e42c88e48815b1a742e285c7075a1c4c17b8f4506ce3cb413580ad19891c4e34e85c50b8e2eba37acfa1061e3be2271c54d09c638d2371c5c71d9a3b9476746db8d8a3b6c76282f91d911b165f08f5305ee3c220ecc69d0b8e0764362858b21611b165e8857317991afe30385f90d711aae34e85c50b8e172c7178e310af22f2a0acc69d0b8a171c7218bd30a9a05647b1469d8b8a172c355869d08721afa360c6211d611a76aba869c8d7f1104b0946ab8872172c2e386ab08521afa355c4390d561a2435fc6bf08823dea35fc6eb0d551ad600795d68d571a7422484391f0d1a762e385cb26fe11242258ebe83b317142e381d917b62f4c2bd8be283b317142e3960103b238da340c6d90b960f1c728467d88a214c2316c58d1bf900fe01f843907a916de31285b68c2b1bcc30a879b0cf61c7448392f703e218b232ec0bd01821162328c14f0f1a517c1bc85f1032243da320c30f21cd18463a487728c1f12846d445d18b0a1742306c7711e31182e263852a8407189c10146098c461cd2302cd551aae14cc6a9460380ba597a2fec65d0ca20efa265c7230996140a2fdc141031117c6045869504b117be6fb95008bcf45c417d91448bc3030401545d385762b422e8c13b286e5c64b8d45c3a60a11ccb5045c184ee110c7f645bf84ea031c0198c5128e516de11d81348b03188c27f86fb0ee21cca2bfc4ff1e350b5e13182d72d1115b630285fd0ce115a68d4840d1fdd079627e93e083a307440f2455d8c7e076c31193132b5e1a4c1df4031806201aa066c0cd0001156e320951a8ab30d1c689955c802f005c4534557802e2cda2a8c0170e4914c600b94f48517005c145451f802e41f228dc0170f09146600b96d68293005c0a44141802e050207dc01701f5145e00b95348a2b005ca404505802e5502266c0172a19130e00b94be8913005cb524485802e533a241c0171b2911f600b848488f7005c69b4471802e59aa230c0172cc9117600b949088b3005ca8a4457802e4d8a228c017278d108600b9526883b005ca764419802e24ba1f6c01728410f8e00b940087bf005c49943db802e244a1e8c017272d0f3e00b9372879b005c97743c1802e1afa015c01700550efe00b8610877b0ef412f9064877b44ec131904c86d30da464843a5a5fe09749e796568727005c98986930e410e163cc86aa86d309d413b90ca86c74c2c1d84361835a26d2125c5f904950c462c0831086a30dfc66a431d88f23c0218cc7811a550c4e02088de85ab4b3c60142c5808220aa161c7fb16550ac698c94dc855b1b3c0ad42a980fe542a153c6d10afd0a9600b828700465072150c1c32815092e30085d084330d1c58841d98b2a396a09cc3811a1d0186060806081a31fdcbb840af804602bc49c8023055e26e2057c2a3054a2512039c03b1d8d009e08e806c8047092c011807301a2009c245829f12bd01ce125807303b607749bd895f128a0af449c4073849655540ed81dd26f601cc0578a4a80e7008c09c824b05420b1c1ac8027053e269403980b3038e07640ed81dd2aaa0a5c3ee86c10fae06ac0d88219143a314c3fd83bb11b637f444785711172118422f83dd083214bc2b68aa3155a1d0c08a85508543092c16381df03b60774aaa937b052e1f5c68b8a34804f009c0ed81dd26f62a2a011c02304960a7c55a895b058e291a14fc1db03ba4dea09cc24b03b607749bd8138850b1504b3b42679eb20eb209cc13912be0b04525413985861b6a068c0230496009c09c80d112b504e6011824b004e12842468a8681a312244a7407393a2292c1c18a34804f030c36c829e8047092c0ed81dd26f601cc011944503b216ac7d896a31381008e12581db00460c5412581db03ba0a5c0d180270bbd02be15f80f6804f092caaa81db29e607749bd8297015e068c3ee821900e603440d587d70362009a01bc743006d009e2b881df03ba0df49818a6512f2289c4a58a0d0966170c09c81bf004e29b420a852e804f077c0ee837d144e0ef4534860f004e143c08a93dd107615bc46e891f14e103462ef83ed03b2169c7d889c080e707740ed824b052e55540d1937b03b2099c1f685df00e6169c06840738496076c0ee937b2aaa0a5c0d182670bbe0fb40ec80730b3a03467d8914e80e717f412581db03ba4decaaa860f2786099c1f6802703b2135406892e927fa01cc4e440d18bfa182c35c40738b7e17f412581db29e607749bd95550fae0a5c0d581a30c1e4f0c0ef837d04ce177c2b883ed0fba08640d880af0d82181423c852d2716034414284bd00e6106c508894f145625f41df8115037e04e498a891e80e707640ed81dd176242a48e4917f234e49bc131807304420154b81428587da26044a98a1314fe024c0df811510310346517898515462a0c3bd841b01a1099ea2281d903ba16ac7d896a3229d092e4d689df057624f2120cc6922dd07b682382632269079e12f827520c107363c087c2833307342d4818881431fd4050416395be2b6429d8ada82c31b9cad74155a80a311207cc03f01f20f6209bce131b5a3864708835d1b15044e88a911b115503f66a18dc31af237146e6835d1b39037e1b4840f0816100480b40b9802e1e1c3c596a4816f0e4c6a740b58386163c24b809319a102c630d83d88053) (ReplayFast.packedGroup 6 0x3d540568c470a023d9c2db87711dda55dc7b68e790c3209dc019822f03d20554426823910263c54026806b07fa10241ad8f5e82ab17142e4819502aa218c62745859df21444b04454d89b223d41fe840106b63de2285c3372bc104d631282370269141e2e485cb07f5138e11495cc87f718f41fd44078802100c741436586ca3a0c2038f8e84d709ac7b782f11ea5101674582f91ce90eee31f866e86cb10242028e7c86b717242e596fc855b3a0c7398e7f04e314449a9426b85f20c2c79f420f840639bc1108e72840708a41178ede83e7171c2e486db27261bd476741d98c3a0be496041af8de21bcc77c95e51dcd06761ad861f290e24120cac5c50b920554624415d8a7a395a0acc1c90a761cfc2ac41579e8a14447a0413f96c616245b940ad8d3a17142718d5f0b8a171c34e84e31c8633142b885c90b9604fc0569393033a065478e95e703e605640088bd30856055c0ae41958b8e17240569393027e171434e84e31c8633142e581d926fe3e7413b8194833b171c2e480ad272604fc2e2869d09c6390c66285710fb2172c3df87851c9e080c0ec937f1f3a1e647c5854d1f4102b609f85710fb202b43df85850f0a06bc0ce82038a1607be31294a8835f04fc3ec8571015a1efc3c28585034e06bc0ce9727031252a42fc95c6815b17242b881a7035e02b40f795a32c6a57740c441ef8ae202b40ac813f0b8a171c34e84e31c8633140f781d983b2080caf78f391e0a09c477142039f3a0a0c0ca41ef8ae202b40ac813f0b8a171c34e84e31c8633142e5937f1f3a065414081ef0a9a3d8c7a2817f05ee3b3a0f7cf611e8605fc17b8ecc83b33afc7498eb304d6153474c40ad827e17142e3869d09c6390c66285cb03b216145e9872b015a3c74af392f302ae0044009842b2c6a0576756854d1d6502b62e284e30d3a07642c287271c9a04fc66285c70b96057405695ef26fe4ba20aec4e30d3a17145e981d9027e331427f96352baa055c0ae8e9282af055c390415d9d3a3a3a056c5c50b8e1a742718e43032a17142e3869d09c6390c09f8f9d198a0a0c5e9813b0fb215c42c287c51baa0d1c3fb815d05ee02b42a68f4282b3069c0d78f1d2bce062209fc5c50d3a138c66287250b8e172ca98813f0c4e05640f782ad1b660e2410186070df61af43dc87230d55080e2e28a75041e080c6c942ad8fb206bc99b8ec306f9083e31381b50fbe0cc419a863f07da1cf2101c5c5198a36cc1c482cf1e223cfa0f7c159027e171434e84e314ea331439287d9036a06bc3ef81d90b0a2f4c39187b907da0e8479f83790c7e36cc19a8ac682b304fc2e385cb2a62171434e84e31c86331439287d9037217240d793930dfa0564ac095ff25ca06540f18c41055a07bc2c28bd30f720e84371837b2a423a8a0f7c72503720ab40858571034e06bc3c2820327ae54840c641598b8e17249c981ef027e171c2e595310b8a1a742718cc50b0a2f4c3dc83a11d9605647b041ef827e1bf42b881a7035e062c3cd93a8832b3bcc2a68ef8827f171c2b885c9027e16143c28195033a4e4c0858506833b042c36d4195834e06bc76e9581031104fe2e2869d09c61c9409f8dd50b8a0d141a38c410cca393209fc5c50d3a138c2e38e430fb215c43e1813f06fe331439281b9033a06540f783ab1baa36cc389877b111221eca3883651a4208fca2141ef8d3a171427185c91c82067408a8d930b8e390c3ec85710f8604fc39286b30d62172ca988a75198a2f4c1078c4103de078c7798ee90a9a0d4c77c8dd51c9a57943fb86c50dc60572107c1b9036a1f7c156834f26de377c10783ad06624b4c1df419d8b8a1a7427185c71c861f642b887c3027e0dfc392819d1ba904fe09d813f17a60eac6d9419d833a07145ab419d877617142e58e31198a16ec389888f033a02cc5ab47138b8a2b1472682b50cca3102371c5c501222d5a2bccf671dfa0c2c7d644e38b8e1a7438b81af0ae215e439487130eea1b8c0d3930909c60624ae187951df23a4caf784e11dc655d465f82711e091b8e37185731986078c61f46e3997e078c61e44e38ae21f8c3ec85c50b8e172c9bf84e32b8605fc35580af0f8a1f0c64693d7266e548403f92e52a2e1172271c5c90b8e138c36d877927261b8a271c69d0b8e4f9c3ca86e305ee1e6c78c86fd1e8a138c7a1479b836a069c3b8812e8ef31a742e485c70db64e4c3ca86f5061e138c7c547758e4a1c5c33385c50b96199416a85c50b9612c42e285c91cfa3e3c2078d908e2f15e40da942c8e2735742b98d5a8d57171c7b08ee51ec515e62bc87250d3a15c435581d90b0a2f3c38b8bd70eea2f041a387128eeb15e434e872517222f043ba83950e251dd60e48bcf0d3a15c435581d90b0a1c5c5eb873f0a7623ba38bc7d90fbe4d5caa4866306fe0cdc5e08779178d15e6392869d0fbe171c0a887170af22f7c35581d91986374c1cd87751c8e552433183371c061de629c8b4e8eeb171c29d873f04323572392c69d0b8e1c943ba85790ef11e1634e85c50b8e1ca47218e4f0afa38da392c7850e491e562e38ef91dca3bca3c2d5db02161a743ba8785197e38e415e8dce8f0b1a742e385730ef3391466182bd1ba51dd62e28e4b1baa171415e8cc48e531ca42c485731c911ca671e85771c691c9634e8b9117aa0af45e045858d3a17142e387251c9e)) (q (ReplayFast.packedGroup 6 0x3bf42e285cb096a01ac3758fa9045e0a0c9aa8eb7087657e47bf4155ac0a17142e582d51f1d036e2e385cb086658da06cc3fd06b658141b28f74815b57840d78195015a3a2c06c85c50b921dc41018d90815b06d40d3812d0e1603640568c472c1639fc37884dd01b606541668e6f0082055206dc0ad188e582c73f84dd04d503661668e6f00d602b462384d9037218740ca80412826226c47d80db2c1639fc94f81b5285a036206dc70b032a39ac28484bb02ae036a0dcc0ad188e3a2c2808e6b03720656200819483730b34737861f015a311c74588f91cfe01ac97041afabc206e40f981af03c6080e166806b015a311c0da85c50b92069c2e38b23025a03d4b05820304d650b42808f091f42141c3f383dd0a22105c6b78d71176609cc23c87f5041f04ec5dc420380d617142e485410a6e35c20f1c5c90b8a01acaf081f3035e2c8c38581b9059a06d4107826b285a078c10182710472305429d8c1284e31c2c107806b0ac63b7c01a95932819080e166820306fe172403581af164606d4385820f04d650b40568c47034e04b4b0580f50eb60b342e581f5283e105c23c8271045e1612138c06b015a17142e485c71ade35c45d9813b0541078e0dc806b0e16083c2e481b5034e04b40f1828104e208bc609428180d6087c2b1427180d657840f981af0b8a2c8c29d870b015a311c3ec85c704e258620f1c0ad188e582c07a82cd0a9a078a138c06b0b8a305416685c90b9609c49e486eb082e507c1014271859a18fc101426b80d617142e48d690a7635920f1c0ad188e3be4b058ec4835f1d640dc8771035e078c107c0ad188e13c42778edb09b6582c7d041af83720b3403580ad188e3c240d795eb1d8a582c77c84dd258d07ce0dc81f300d617142e484d90c0907ceaf081b903e61dc43ac82cd00d600d41078f09035e4e82107c1b903c701ac0f141f380d617142e48d551aae14ec59141e3845e158a0dcc5c50b960ff4204841106b612c47b841578c3650a2018c8150061055603593a11d1501ae0da81a72bc21b1403540db8b92171c73a93931cfd036605695e9188d01ae0f181f3050210c426c806b080e036406d8f091df239bc30d803507b2225444f889b0ffe230440a88d304e2142a06dc4d90c3e01040da81a7025a101c1ec88950ffe0554af087e30372036c156831f29fa1cdc1b3860104724bec10b40db89b2187c02083d9113e20543af40d9886201ac20383dd09b2078c0f9828104d616ec7a98ee71cca3d1420281570de200cc027940d112a227c44d87ff1182205446983e907ca130425f80670a92151c31786330166036406d81c709161d6c7148553277501ae21884d903c60a04135820f032a141c035840505e63c3a283ce8b05e63ca20cac3fd06b6103c73d406b836a069c096861d09b25784035819505e6141c34e8f16832b141c73d406b89b201041ec889f109e2054025804102aa02b46238183032a15e4117806a8af33a24b1182770625083e0f182810b92172c7848eef1cde582401a941f281a103c026889f102a083a218c155015a311c0da81a72c2204b20f1c155015a311c2e285c71dfa15e476981830b623a0c26c81e32c063dd417983fd06b50bce01982f32825078e26c8e83006609ac7a481552bc2171c2e584072826225444f92f7102a567c36d821f03c63c7c18f869d29fa1cdc9ec801906ce181c1438f31086207547bf457985023eb41878efc85e7225c36d4283850611347f6428182aa02b462395ed2bb5055617982cd2bc209ac0568c4702aa39e47378e7506121bf473585010c19055617982cd2bc209ac0568c47036a069c3b8862302aa3b9c14093a282ab08bc0aa42818a0204b20aac57905e6188caf08771059a07cc13580ad188e576c07a850127460554abb8f451ea20a04389457985e602b462385790a023d9c1848ed28af3188caf0877104d64e8c7a442f3859a0bcc2bc8f091ede3eb41398e8b0dc61c4e26d86f5881e23d2371c579059a08bc78445798af23d9c2bc8e79081e503444f8815059a3bb401985c90b961b6c78a941f0ebe3d7a36dc033009a0894035469d84723f322bcc30b059a0bcc0f985790a9b39bca06889b11a6227c40a889511821ffc207803509ca1a74285ce630de202b42dd96090b0a013c2a484c107ca151c033875b01b2036c059848b038e4fcc2eb42f3859a07cc77c8fa106163d8a0f9c0ad188e12ec47c960b03e50b36af085b72bb509ae28581b5034e09ac17a82f305e2153416681328a9b153476d42cd836a069c16686c58b6e04b2166c6230ee202b462388f91d8a3be477e85010e6655dc3038e6f059a3b7c11c93f90dba3c142e385cb04f610a426d8035287e3bca166c771015a311c2808e6f0db623e477c86c505991b6e2e285c906b636442048eee859b0b343ef81b503ea0cd4ab346c58cce136c0fa81b90fc60a745a1426babd609aa355d45d112e00c2135c2cd02aa576c285826b0d5607bc77446ab8a1602b462395ed04d615342db8efd0b6e39bc0568c472c163be426e840f006a503444a889f11822054ab096090d3b07d4026820f841e01aa2a6cf5b0b6e3c22135c2f9015a311caf682cd080a02b462395ed03063eb40ca8fb9015a311c2e285c704ee08bc2a685b0832b02b462385c50b8e58520aac50b1eaa3b2c0aa826b0b6e3bb20aacecb0a16) (q (ReplayFast.packedGroup 6 0x1724933925d0b4a1612051c07f01461f4488186330606157431195ab24211aae30f841524c6491c02780a90fa21aac88147ef851e0a44a9d9013078e495c067882100fe10cc22080a924a2499c3e8869526d64f4c96f82d32c9618cc2d183790aba188cb2246338c66440a3e8c07f055a05cc02d835a8147028c9a48013220633dc18182f72422366c8f341e784aa02bc0f3868b0fa21b3c3f784350c4220e49878265835609922e9c5d310770ad415b8b309073188421a86cf0d1602bc31f83bf059a0514054482b9b820aec5a4482383962312187d213061e43d23fecb4115a51fbe12a87d10d9e079c345827504e602bc3fe9649261e53cc82c824d0356088431086eb0f4e0b341df863b0c7a4d64a8e87ef15aa0aec61047fd84aa1f4436781e70d1609d413983c7015e188431f83bf08ae0f4425f909925ba424435e87911f8200cc117886c8ba7174c60e47e98d6e0f1c148863f0fd11de63bc92588fd319ac3efc50504d51f6635b965129620efa3e8c6c103cd1f2e23b84b488ab033c7e041e784be09cc12a944103ce56a48dc87cb0fa24decb5091b70dd646ec1ff8455168e0aec6df47d184e6097c3e58255288212cc8dd87d129d51f2e12f827303ce0954a2095a923720ff43e586eb0fb246ea3e5c27303ce0954a2087cb23760ff412f827303ce0954a2095a923721f6630f84331fe208bc06791e08f971aec25a94550151099616683bf0c760fa435e425584ca09ec12a87d910663f94b4d82a284cb1f64419882284ab099413087d904aa20cca9087df1fad09963ec8255106654843f4425584aa1f640f687fd105656c212ac7cb10661f6412a969904ca098413d91411e0620e2132c7d92d3220cc12a8eeb22de099489a8839925a586c2ff85f70d2609c433547cb9066347c3ec883b04c220e4a9087cb1fad20ee4198d1f0fb25b2c7ee48398fb220d63108eb103d920cead8866718c92066130827b22811f8e8b2845522c507b60f6826104f241023ecc7d904ee09cc3f1881920251f8e3ec825f04e60954ad88c6504721f8c415c6e52a3e1a2c2f980870f4d208630f91e08fcf1b943d342558fce09543ec95b1047a2084411cfdd2d960a8a410c7fd04ee404c3fe88198546201e20792628ffb18fc057951f0d16188400c808704ae0efc969878706f11fbe846908b08aa423a3f6c30722e11f9e3f38255226a09948b787d90fd31f7c7ee47e784aa097c13b91bf0fb21f8e7f887df98ca0a8c375840d23751f66ad886671a290a8e68482bb05462c1a3e8c40d1fe11f2e207913e8f335b243354255ab623454130827304aa09ec8a0879907921bac333913b1a1210347eb47a980fa029a12ad5b11a2a1994ad88d1504aa1a2c12b951f010e00743d3c0af0c9e18841d4c2cd077d0956ad883a900fe0954b0d85ff04f609cc7818799015e08f43d387a901460f340a288030d3a11723d4c00f0086513c10e47a7875201fc13d82731e060f240d081a3055a436c17f8ace8f331e64139826104f609e4899915f2a4241123d1c14103691e6e072802a8f33454c12f827704ea46c4908952120f11e165938b5106822cc216dc2db04a600aa2b5d6eb18d631bc1a08b22829305242b5475ba9761c8239ec785163212745ad875b06821cf230ec7dd0dd900f630e803d2b4d1e4e13a87928f2b186430e91248f27032c01c96fb0f110f061e0852a8f1300e43c940d981b22c8a3c2cb2d1632363c1a097788ef7461495382f923ed1de618790fc8eeb0c3c932475f87a20b8a16cd2a123ee472c92a82d925111d6e593848b1b111cf668c8b308e530f0c05c81b881b303642a2853d1ae11c965bd830f05ee47fa390d765197232c429d8cb48e2f1dcc3a282e28b83103411785c08e0708cc8f047018a4e535a37bd00f08064912378c6211e491b8e3ac96710a82162495c46d7878a046c0da45e786aa310a0e9c1d30bce4342211c4230f1251fc23b46c5849a052ca4e92fa8a8f13ac2a346a18b36177a097c11d025d1a7602d805703691a1627e95ac8c6749ac67b84f90ac503860708169036918be28095788c1b021c0da4605861e5192301c6a11c550c6e31083db06350dee0a7837b06f24bfc4eb90f68b931cb42e486f70df2172e37481b88b93379c39645c7982e302c5918341181d01ae03586028abb01ac2ae455b80d6156a0b0c06b02c10e4e03583928b8b01ac5ba40c580d603122ddc06b0d0916160358c1e8af301ac6dc455380d6313200bc06b002d01de03580768a9b01ac36b454980d6408a285c06b2cc5141e035965289bb01aca8744cd80d61332260c06b2d0501f6035807c897f01ac381445780d656ba218c06b2591101e03596aa81c301ac070440580d659e21f4c06b26810f960358e2087a301ac380436580d654aa1adc06b08ad03ae03580ea859b01aca55429580d60a52156c06b25790a860358918850301ac9f2427180d64e52135c06b07a1080e035931283e701ac99241e380d64d7a0ddc06b260106e603587e8836b01ac0dd41af8396523a0d3c06b0e062b820cac5050ee500966188c2f180a30e460d8025186d0556035860307ed036e1cf8dfc81b3355c29d8d54815b14e472c406b815a05540ca806a819311540678b5280d73e3c06c8e83059a3bf4035861f082e0f74b018225243e4d5406480db1d6d065606c8e83059a) (ReplayFast.packedGroup 6 0x3f72004c00901463f94002c009013a095401f94f30012019c00280a3050e53ac41d9639016209ec8948fdd22c6321c42a889d101a4bfc8b240b1800a095401f94f329d60024b1c883b01460a1c8978fe5006a587c8bd403f8012028c01f81f1007e0024051827b032d00fe051816304aa02c40048067052200fc31f916f000a174c32d80a9048210ec8b2869527a64b7c16693f084832d1415d8dbc82c709ec00480a304aa02c4033828f000a0f1c0f683a90ba608e40b1915e83e302747ee41979fca0276207809c82c70f2417f8d42807f0014a75400984aa002405880af0c4200fc367937b261e1a2c1328434807f188400482550d821b5414c4009800a095405780090dd6079ca2084b2806306ac0d1818a8013095405886210c7e00fc00280a90012030c14781972b5200c48dd403f800a028cb8394ea800b001412a803f261e068c0d880b10d9e59d48bc80a6813b028c0b1403f8162095400286cf2cea028c01f863f0cce198c04e84ad082a029c007821b29f203e40b1d19304f645aa07cc0f905760adc6138c2b0a76309207ccb0b02c60ad438c40c982f605c40da409d800a0954367803f0dd9019e0518819048100fe0588255000a1b3cb3a83c7015e1884375863f0cce029c007821b01520024061828f2b5246ec0188633283e0efc3aa85ba8063028c018826122723f5c89b8433019100c67ee91650fc6033c2198b5280131b3c05794430aae10d40a282cc800b02c412a80052d7a0ff405180090152029c0a88043075200c47ee912904520272018c0b104aa0014b5e8009014e010c18a95dd015253cc1fe80a3078e0a1c130827b22823f948979183006206ac0d18293031600fc8c384b52d22538c8c98b670b0a2ba201fc2290866033c01a804d057100c614e801d0cd22482004c00504aa02bc35f86210d721a2c1ef4005807e0ff405880a304aa0f1c054815104e600c41d4841500ce0aec15f82b707aa0a44b10802d013a09ec7f2919322f613c4004959f0c26186c40891992636157400293f905fe08e48af409d9fba45bc8b586170011019e01f8255016200c420a8273075202a40a883fd01460f1c0f8809d0522588401680f904f63f948c9917b09e2013c0338811102a4c6c44f8005281a517417f91990c26457c2ae83e784724fe207cd16f0d4610ec352844922ca2df4b25916c806302a402181812c425104b88400989e2517407c889f001200c21eac0b10152028c12a9441096a538c6f08dd726fe37d420d916504c244e204ec3a9016202a40518255288212d4a7181f126fe0274b488b6709e247421d4c0a321b609ec8684273816202a401f8255015e1aec89586bf2d7259d410580a7008609cc14786210aad0d360898b6684e7510497d84b50356068c2d5818a83db01fc3e89348807f02c4054803f014609541e381ed04c209ec8c391411fca01fc14780cf0fa2436c0f884330882460c8cb869526d65a042d1918d09ce2d9a0f8cb59057a2cca0f6c03f0146459c8b7844301463f7401f916f22ce033c1fe86170e06454c11c892083af1b84449403f8d8202c412a912b2cea46ec0538255016244ac97d81a303565104ad480a307fa010c01f826122723f5c21980cf01521aec5ac937d03ae062a01fd5a91fba44d48b290d1019e10cc01f916d01521aec5ac937d03af16ac5ab403fa2ca10cc27a803f112a226c45088d326421f8ca0f850f22d6173c2a340b181465a640f6868b0c420d3405880a303ae09e482696990c4207b43458255078e3eec067840d04e61b3c1d480af0c7e0efc22b83d120ae410c17a8b1c81630ff405181d704f25a6431081ed0d1609541e380af1f7600d413986cf0c9a0efc3778457097e0f4482b904f2086186c27280dd05ea02c444a889b03e223ec34883910e390ae6034969d10161794aef4273814620d4b4c41d781465a640f6868b0c420d340eb80a304e63f720ebc25503ae028cb4c81ed0d160ae4a7583a9a61e59240d587e70ba50ae605196990c4207b4345825503ae1ae431080af0d9e4c3cb24864d03560ea20ebc0a303da5a6412a80af03ae0ff40f38fdd0dd609ce0519167082239c20f3c6210d161fa20ebc0a303da5a643458621069a028c7ee969903da1a2c31080af0c7e0efc12a8291078e075c13996a1278a53bc28c878703e61f620ebc0a322ce411c01780c703da09548b19525009e075c034880b0ffe22840f385eb25fe45943f18075086e107a0f3d16303ce0f9a0ebc0a322c6013c823802f018e5a640f6868b0c4202bc31f83bf04aa0a441e382b907a212fc8a2916925fe075c06e91650fc601d421b84a5117e2002139c0a322ce411c7ee802f018e5a640f6868b0c4202bc31f83bf04aa0a44147916b088a09cc355845329de215c1ea916d2c864d9c3d386ac87ab173c27584a311320f52355c0a32d3207b43458621015e18fc1df825505220f1ca0f87d90c67199c25f82e884e70f1c10f8c190e9e12fc0dc82e90f0e53ba0f3d2ff0fc5028e13b827303ce028c4039012814709dc139825f03ce46fc13a909704aa0a1c05194f32342088431990130db653acb1c86aa8db71054355d247190e215440986da8c67495c8d0822100fe187c809804d019e5a74219831524a1028e1e3828f0522404ca9d87ef0d56028c2b184d9015257743e891030c6613d4273855d0c46)))) (q (q (ReplayFast.packedGroup 6 0x188ca01975501f204c498382330afe4c7c2e34367965e2c2a15dc03d2b6211ac98742418d9e1d4a033d309007b0aec120803d00ce19a4b8694ea8483019c1aa82408577001403393450135019e1b3803d00ce22940e7801d057602bc00285ab047608e414e89bf036202ec05f812d08b22d9c38885df2b220da2033c01d057600f42d5823b04720a740d181b1017602fc1b388a500ce00f40578da7025a150422c8b6686cf0aec00e85ab04720a7405d81b103461c0c0024335849e0d9c13e83348b5716ac3c28c57007a229415d823d040e02c44df4785800a007415d8753acea58ac09845ab803a0aec095c625046e04aa15dc03d18c909063128752807b00f433380af000a0aec9a584ab2c7216ac11d8239261e4dec0d181b1017602fc97f87850d4609040778da7025a1164415959110851e16b6f80048b570aec01e86650cce21643c2823d18ae1f4410385aa8f0b196c11b94a928fa4c3a15dc03d0cce0aec11c94f309624d2a15dc859000a196c01e87e32952369c98392e90cca199c0578c57047a081c10482bb0216116412683ac8577103c3c2882b0576372c2a08dc690b300f4332801d000a211eb3a962b0fc704c411c878ba8de4c3a01ec03d0cce0a8c3c5970c8fa3199400e86ed0956199c11e96a10d451e2e32d96330ea752a409843598d2e0efa01ec0052dbe00f43a98665162a199c15187d10fc500f600296df0cca007479080052aca0d9c1ac807f2c561d4c58a86670546087c3f18545015206141d5872f00791e1e423823c85530aa413845fd9bf616d22f5c78b0f0e17f21bec5eb0bca0c8c1be461b8c36187c30b91988e5f188c22b872e807b151c01e485589e2448a351c6a3260d213e8ab840302cd211e31f8430908713bc1b4425fada6097c7f942bdabaa0af241ec457097e142241dcfc7080642823ccc6210f3120e621c9298906b0a4411e48218fba1dca0ebc40f03ad202e3c3878b0a3d03c6078932c8bd318f4b4b45e5878606e427bc1e30bc909ee2f594b0807b09ec27b92bb232647f401e80d50bd113de13b914d232a13dc8c847538cb64eaa348c7d5101513de06a86f309ee4bf434846a388061d4c20191c104ee428a1ffc6a307fe0ef2016c02d00ed1fe63fc81b890330a8c58a85450fc520466569184901b3c4c1314275886642b2131c27504be098c07f42759dc209d474b46b78b761ada1b7c69306dd202e34b827c8e6b1e34b7a46a38d46097c13a906282c3189c0b08734900f189c48d86b69003115ca8847fd82fe04c23fcc55b07f21d341f6436f86de095a3f7c4bf27b91fa619185ba8fc75d3c15d972c8fb337346a1870f1b951f462a291d08f4f01ac1fc42158d3a08523a9c27518511d463da81b880471b3c1438023078e1c9635886b30f661c7613e81b886d71f541b583308e332e9415a82b716791c0eb15812c8e030f1c14c92fb00ae1aaa10dc05704350bee8b0914305f6433a377c45902591b866db87fc8db7303c15d8acc8d5b1b3c1438023078e14140dc40b5816602d2355c28104351a9619381b88d47412413191368c27032c0678fbb04be3ef22f5c6870bcb1e1c1df45cfa9621d441df45778e820cf4604454796f61c94bb4919489cf0dbc1d744b7963a0aec6a144a5a9de507a09fc13f0ae615dc5b5446b8362068c099441f8f160efa1eac3c70ab64e2a0c9c51b03250db6022962081630cf41a380b0857f40f421d9036857b0eb41db875f1eb10ae600e84e684fb1d4c3a783be84f34df413c427ba23e09dc86c4279892e5bfa033d175057a019a139d4b127e107c60f8933927d909962f9829884c31a2c1df41f1a8824b3425b83bc832f26ec8288263227d02c659282bf1b01027617c907280d31ef41db4067857e2cf201fc36d010e5832016c36d036900263d981b8800b00149848009000a1294016803f18c2189411b823b25e652a40078011002609642ff869300ce09940348403083e09f478383f908d60b249f7827280cf129401f80050c4a08ec04e94a9001209ec13c83c91f9240f417f83d51a8500fe01684a5000a18a497980112a3e00fc0cb806700d300b400482a2807f129401680050c524bcc008951f047600fcac0800904c209e41e48fbd205e0bfc6a1840f20d100b62528005043e002414382b90a8e189411b92f329520994a7981f1001e00b4783804d04fa100c6438855102658c403480b1206516ae58c82bb1a8616166bc833d1b950ae62528005001209ec13c82b90a8e02741e48625046e4bcca548fc929e6003c81e8f0705fe428c2018d428a8f001431492f3002208dc2a3937b261e1a2cb0681ab0fcd151e0028629046e0ae4ac0947d0daa0a72273ceb105311296b93800489471994632441f84ca1034b4a441181f61f121eac40f218909f6923827d2115019e207806680bb017438043a98d7a1df41df4009800a002498442b984760012149c5bb0aa61af2139d67f04b20de430382e2801300240028625047619a400e883302570a740d181b102550996809827d1f81095697f93fc83e3416413e91a080cf019c8de41979fe2098c7e04009801200120b1c6470ff102c613e80c72025027604e827b04f2421a01fc03f04c209e482f40a383ea13b41e883290b760efa04ed07904fa4842033c263212500fe83c82632361002611b9308800b028c004827b000a) (ReplayFast.packedGroup 6 0x331429d8cc0901b432486284452549159e275856686b302bc1ac456789de2152196c81718462b5c1578c0686330c642d084ff0acd00fe01f81db06591f8e13a928b087a42da13ac44104e90486372863f02411f4647a91588b0b1facb76454f8b0a0ce42a747c5868e0cf46bd4785897e14b23b2c0ed0369089e11384ec8ebb13b41148e768ea71d4c224844b1d791d4e7d7844d1d7105760ae8e5c8817102c2009216829700840a596168e7b113480345998b2a166472f42d785120b5a39ac7f1292d19fe33f90c3088a4a8a05bc0b71a7104e609c88688e5b181c34980f30371158e2b193bc86b30f8c1ac47198e323f0c21d8fc88e33113421e901e8dc317345ee86e0815b14fc2a280ac8e0716e42b08508826f04dc6a946e19d7616242c58bd884eb111413a46db992e32e41a38c708d5b32e464b834118fd1a8e3888bc287db1acc1f683cf2961173e2e781b88c671c3c2a28765003d184e1e280490dd90e7e63d839f18dd174e1b789d51951171e2d58fdb0452449a07bc00501ed16ae110822f045a3faa2bfc7210eb6158e3ea85ce8a170d241ff8ca68113022421544e7a7a65db49f844d3a00a08bc8ae44b788ae3c6215cc2b9096e32d42a18cea896f14fc2a08cb887ff0d141a58b22873f0e7c5c343b38fae1f121bec7f70fe233ca1b7c399072e2e821b4d5c110510afe92b844d211d0aee15d82bf19d614dc66f42bf857e14cc67142bb99b60aec66b426784ce0eda1a1d2f1194e0cfc6424335aa96134c39a428189da0a0215fc541057714ec66942b9995e336c2a28cd6856f1f7ca0742b580d22eac1ce8bb485470e3c5d5427f89a6044a13ec38307362ea2111c2232ad509ee22b872c83e330bc0f88d1a84ef02340a0814b076509b61e181b481f3305c07c4263a0ba4154136827f2281097e182856283ef10342058ff483e307dc6c341978d26095a090c3c5077e09f41e8812082cf1134b59415782ce11348378157057d059e881815723cd04ae19385e481f3171c591834b068503ce31d8756816359cc12b4069872a0e841d18bc480931ac435983cf0e3900f63d9966080470cc401f87dd1b050016011892100d2008c01e8621000a08e41aa82b8800b01a4011803d000a0124058866929d603cc0f882372b0251f414b40f38cd201a4a208023007a18840028c2d275612cc9f6823d259a5a8412f40b180d20124a708023000a0074452812b25f602eca3e962b137e02c4b4f406980463452033c547081e059a024c03d00461b0201fc27d0661008e01e86e50c4202bc0028197007e012433386630c9a01a4033944326f606ac0d880bf2b8a008c05183310faa589a034c6e504820d5c0949517004613341db4067807a065c1e386e5015e1884024864d0d160efc22b83d1000a198c333803f2b025d5403396732a1652c407c82770576476a033c27d28ed012601e8005007e56040cb80670dd601242e9827b288258e41ff4049807a00fcac0819700ce1bac332804926f60ef411c82072d3e184c58c40498c9e199401e803f2b02065c1e380670dca1bac31080af0d160efc1319525009208e41208265261e142c12680bf08b25b8c06f8d9105aa2042024c03d0dd65b8c05781970c9e188434583bf04c60f1c37284bf1b0a001401f952508ae0f443329581047a037c1038069096e36440244069821601a42814049807a00fcac080670dd6204439e91da807f065c01e86e50c4202bc00283350cce193401f944326f606ac05f95c500460adca3e403f832e0cd4002803d007e04c41e386e5015e1884326868b077e12fc1e8824101e6199ca3380670c9a199c1e386e50dd6188420b8049054a14c415a805f02c60a8a19ac197078e00f43728621015e001419a827b28864dec0d880bf0c7e500cae280a305523dda19ac7e3032d0a8e2f294ee84f71a2c13d87b309cd09ee1e386210d5a1014a074263878e1b9437586212c72030ca77827b10c1065e033803d2b6220cc15182632b0220340cb42bd82160eda0cbc03d000a560432780670dca1bac31080af057a065a131c067007a0cd478982632c6655ba1b3c6210d790cd695588330546019c01e86eb066a065e0cb840b07790cd6ad8864f10660a8c01e86e50dd618840578005057b1a2ca8f836f077e0064a5883f901bd0ade1be83ae856b193437286210aae18cc9874067807a001403395b10dca59d4b158131048215fa033c03d0dca00144238005268a199c332803d0dd6001461685dd1032003415195210c9e1b94098834f01be4ee415e81792dde1e9a01ec067007a2482120c1b10d5e0a72033c03d015e0014ad883c70d9e090403382a98cae192c3b7826b0e520eba033c067000a00f4ad8824105524ba433185d30d9e0f1c235930f0aba184443086a285531b3cb3a962b078e51bc09882a9288509de36d82b7056a2c6a120c36900ce00f46d382772eaa03e400280af2b62090497483350d9e0f1c9a5841506ce1f54a5d436783720c9c1ab4335823a196498781a3017602fc096845d06ae0cd41d6427780ce0da46d392e9007a0d9cad885d30a8a1c640e7930309561b8497f96391b4a100413b8d7686d3090401e95b10d9e0014b3a962b06d21abc2bfd1c302590da636796752c561e2a043c0872d9d0aee2e382b7163109060338005007a56c41208c5706ce369c15d875d06d2)) (q (ReplayFast.packedGroup 6 0x1224225844d2479122684384492109121e17a830d21cd09ceacb827288f70114b87444f8e461cac1df40a580fa02921ffc44f24610e4e2f483bf0a321e121a4c4572db90d0e93284e524b50c663678530859b0d2460e8c11068e30ea164d4cb2df9094e1a1934e8047008c9d7846b039e04cc36b81192b8a0b82116d7552d7108669f882cd27a5085e28086470405084e3c083188243017423b40f984a60ed2011c0232d7100fe0ee8392804700fcab9846b015e008c37283ff012d008e2358097007e03e4098846b015e198c9d781210dd2008c0e58109026612140d9808b06e2170a011c131004600fc23582ad01f20484331800517f62fdc5648b7f17de2fc429c8093040a20ec16882e082434d2cad840f9815e04749ba84870c22069443e86fb091100feb5c803f08d6025ea2195b0807f5ae4098846b00460ab401f8097281e1bac31d863d297611ea04bc03f026211ac1569409004603e49718121012e369c5ff8bed17ee2dfc39f821917cd048601182c929f200145fd8bff17de2b242a2965905a2048207cc03f026211ac15694090046085c08e822d08f203e45fd8bff17da2fbc5b88be8807f077432686590ac60f1408d82130d161b941df83d1007d084e109813108d60ab4011856d09524bfc0028bfb17fe2fdc5f8853b040915b6011847a8ac7084c098846b055a008c10b86eb08f7001423d42178262502401180f90ac62fec5ff8bed17d22fdc5648479038a085a156c1dd008601fc79083cd0559158e01180f908f72fec5ff8bf7159214ecb2c42138cb204c4235802326ea06940e594e50ac611ec1648f93265a03c498f870710ee084a23dc47b09524bfc0028bff17da2fa488c8bf08ac7196432681dd0d161b941df84bf0ac511ee08e822d8c3a14bc60c82e0844f10543e542178682323a090c20517e1008e011822d044e04c4a0485ab03b618fc1dc81330346085c31092790cde0ffca2181fd10be04821ffc68b07fd085eb5c8131281216ac31f83b90266068c0ed80230cae15b4a21821728321d2c3b995ff0dfa11ec394456d81ee08b40118131281216ac31f83b90266068c32b822703b61bb42b6855d00be1dcc3a293f10b8711dc258456dab8a1aaca0c88ad017257fa1ffc6570c960a2c1c9877286e318f43d3434987fe372c1a48d42804708b41138131281219cc26985ab0c7e0ee409981a300461ba42b680050e424cb43aa931f1f2606e49b48371288515b6116867300461ba409894090b5618fc1dc81330346072c30994030c46503c26995fb29364ebc60c95c503fa006400d825b01f21c8415c875b10f21f541718c5c804704c41168673281216ac31f83b90266068ca0784d30ada526c30e85c700460394002872105721d6c7c9810d0b86017c3ae94428c272ddc0f6944328d9171e1168673026250242d5863f281e18741dc81330396134c60c95c501be1d6c5bb8c3518ad08b60989409045a134a285c3ff0a1631ba116c4e72d7203dc11685c700be184c37584168c27171c1168613042256c2309c22d2992171c31f83b90266072c5bb8131281207f407c834325fe1a9c31a40f981f2315a116c22d09cf198cb5c422dad72171ca3695c50c7e0ee409981a30cb208b4367863f03b6155c051874f28ed08b69d785c70c7e0ee409981a3026251b436792fb03da1964ae281cb03b6502400284e7082a12a4a7c92ff10221a9c1168da489cf529c30984e727fa18d2309c613076d171e09894090b550e4e1c986f889a7134c439823309a516ae2e385ab1fa9222e20283be91031d241fc487f88764a5a0fec63f03f919b6311866c90fb1a3c349820290f74c1420b4879a9f214a4b8b84fd27ee14ba252c4a526090c2e185920890ef093c17246f98ed609ac22b86088c8f1be43d686088a534c7c60c85290a56191cb8b4875881e10048004873845a3f8a187c30f22a521c607482e488fb11f4237486f9a4e376a1c0c381073236d22adc55b07f1216669d8db11ab11f8e1858d008ef31de48b3431d863a24aa1a8c4991a0909d613a88590fc5098e994826283a70d440e9455ba74a156a42cc44b26c106860d481a08ecb05e40b781b48d231f7434840e981d21d92170d6b9261e56c2136c607085103b607680e904da0b823cbc7970a19122e42c937d16b2122c719486d85ea0c2c8a446ab880e1aaa1d3c3a70736353a434c0e51ca517f62fe850890c73f649bc485f878a1d2c2dd471d878a1c7242ed3dd0225216ea2093d31d6921665ab8e31091a392a42acea72dce5652270c4e1256120c675a84b48f27114414e475d811600aa38dc5f52d911b4630395b284ff136413f4635800a18d230ac615087210f48294615a096112c8c045d3999633146398b911062322a0d0c1a1030d07b6ac281ec886f10dc3c942db83ba0b6a204c4092b3d138e02684e28b7b0bd430a4557815e155a134c2690e3513360e584cc84fb09f42de406980d2174a1b7c39506dd09f61ca827c899716842654531aaaa14c214fc29f01f5092e303824a87bf02bc1ef42cb800a0b2a113c2270eb9108e36884228d8b02ec3624313800a0c4a423c6b30d6202bc1df428183ea0a02421c0351ed1104e3fa841289830f1c26048298396487240ccc9d17ea0b0457946e1a44610cc91545998dc216645ed4213a65a084c4eb481786120c2c87c48119992) (q (ReplayFast.packedGroup 6 0xd3c08583ad0786002428c85210b75050e0e58142856b0e9c15a42278ebe21e43c98627044e0e4c3d5875f0eda237a113c87928961e4c43c87230c4e1d7c057871b0daa1974b66946f044d237e07b8c65078e06e23c9c79306aa04aa3c9c8790ebe23749f68c6526ce1e4a45ec75f0aad22a607b8b6718ca13841e3857a8cbb02bc35f84b50cba22f2004c71b0d7e1b543ab800890f31aec3afc6670255139e454875e894b0014adb43d5800a51220b8c0a9008605c2095c4e70255086ea21821b05310e4e35f873286cf2374286432587aa0a72095c8df10f204ac05786e50c9a01241ab412b91be105c057835702560d9c345937b106504ae372864d0c420c9409584a4864b18840fa832511c613b41c948e383ea13b434585bb064e07f246fc6eb2d7123763de855687130e841c48b829063189c13d40178362005a2a6c5510a0a1532140c281043917f62fe85b88b27022c12e458da022031c84a45878b0e35a46ba85931abd161e2c38d5b0b1235822c3c5870b1a35b21fdc3fb082d1e6e8b691e505d6483a3c9c415106101261e280488a3314646f742fdaa460bf22dec0af0f2509be13785bc87470e8c64a478d8a025d620efc1df0f3509860ee826084ef006413b47038f021c0a15bd279056d1cb6347872c8147077c051437b8f1a0dea070c04301c1172631185c88c670d1c31948d9881a4ad20cec8710339235e32a83be91a732a467d8cf091a30bf439b92d0891b24348768af9091a3332467c29d04ca06ac9ef48c987162faa45fc14103190e8e1ca8389074636aa45ec46126ce089a123cc99048e331a45dcb8d173a0b1c56148b98b062e6a45bc68b1f2e5262459c47f2dce216a431c0f710230a6463247e995f233a41638ca28aaf5ae444285570fd21afc31082391d620f7c63247e9ab021afc96887370c421fa21c7cb8117ce0e3c606455790c61c6c35f946f102218a42ab8c6490232214962881103a606441a64811910a1aeca2586bf116e519c45981d30a12143440888690b4231b426b48b7a58a4aac40848b3896a22ca3f4c6d50d721c6c05780a30fd208f2151c27d1a720a8c63741cd8b3a0732442c0052a0515d644285f08ae715cc2ba8d68902f4bec63247edabfa1cdc08d8578861f0684a17430da31242ec801928e860335846a283871a790bf618682fd06021fb4868430186020bfc86e430d861e205c8b0830d219d0c2e1858d2d06020c148b34763882a11da2d5d3f90b550c2e696830b22b10c0e5808b0316190bf618182fd060a4412176c2ed0ec503a607482de8eeb1dd449d976b21b11fa61e287e88eeb44043ba916a916709e43bc4499acba126209fd6a108e60dca087c13f021d22ae8ce8511233d0f0607383c091530f0c16f419d833a4612453c5a52b05228e1a89586877708e41dd48958a06225426b489b97ca2c5a1a8d44106a1218643080bf01860fd21a8c3512d4217d4b6d489982262012114c22904423f8244bc7ab09b92256584850c89cb40b42729024912723d407f457d961e2c342a08b42852f0a9414b410f96ca2de42be8b6e820f041c08781548933224c7138499092a2d323d2c3512609050e057814310511b2e26781128c0b13bc3d245e1839e1bba289d11d0c0a4ae2245c513122911fea208ea71d690dce9e2931f2b0d0d46a2096a107be535414b4279891609e41a843618aae061e0d581a3030d0c8615292fa8273021475740b786420c8c1b983610369014605b80510d9604e205bc6cb016e014222dd30d25ba10f422d82f923bd0d461a88b5d08fe5bfa05ec0bd0bc1224eb2e92d51c0d11d623a80bd2709040608083569103150c29a8e608b8f590c2e3482d90fa04b2289c82d09b613bc289445b88b6426217ac2f5136121f60bb816d036921e69ed841690ef37946868da12e7e3772438d2a309e64a9a436c87710d91c16a7e87370e0a54a21b9c1b506e621c2439cfed22e115ee25f93e089c3138443945759ace15d46ad44e189e613ac27045738af635742b98d5e90ef13ac27992649057072c41548739e8e13bc26d92b290db498427792688b33166475d485f8faa1f742e7457b8b0e15ec6b94143831a050c22e483f8e6e0b8c08b812c9057063c9ea95fc82bb05746c848118a1206440e948038076413217ac86d13b10bc640182f105ea3b42178d1ff05e24652401d26523c60be48b547e38d125b62076c0ed05c50576056815c8f534e142d882748ef31de43f19189061a4352354c10b1005142e2858e6682e305cc3d440c582f605c406245638ac61aa22b7c51b0add1f161e395b085df1f1417783470672365a3e5c82b195d1f161778d7d067a37a23c2c0192c191d7657c809317350c1e7ff80c720f10bbe5918d47068234ca176c2ed060e0bbc87442eda20a0bb48f44747879e1f0237ccd99067237c20aac06b036a055405e802a88ab4aac37c40cba01a032c22a469b800a1a6a37cc23d0045153e2a786f88e5737643e28d448c1b020c30646f98df22c8a383c48f09262be237ccd310682350a339cc7319920d1c64c402dae8a00b203ec07d269119be072850687e70fcc1fa85ff107d0306b7e83f9003203049c28856882302bc208464781ee1bb231dc005244d184e07d87be8bd31d1c44045c788ce06d223ec85708fa03041fc45c3adce16ba2b6c00515d9158e99583d68913) (ReplayFast.packedGroup 6 0x2e7435d869f0cd22e7c387833d247e140424440d1804601a45cb80d10df201b43348b9e81a32e3c391853901a103e65c793af08d6008c1c48b8701ee25a40e7944b083a1b5c0a48b9f27da140445687730e8a19940f7851f11a2550c35d842501f21a5a0a4c38928962e845c38069172e2b0c052c53d1a062e32036c53b01a101a61c4811d00d22e3c3998b9d0292182c6c2806d2ae202940c8406d80d22e3c0a494f90e662e7403681310cce0d5a0a4cb87023a0524096956b02621ccc5ce8069171e0cdc08e83ef01ee25a45c886cd17420fb420a8646829301a45c78733173a05240c8c667004505261c48b8700d22e3c1f58b9300da2e7c3998b9d2eaa2e6c3fa811d171a05241e387e1078a0f0c5c2951317122e2c13e86c72a722e620a4cb8d02520cdc1c48b8700d22e3c3998b9d2eaa2e6c381811d07de1f244b4807d172205244238ba106de18b20a4c129021a0fc41f58191014a13fc28093bd01de1f540a482e283230294280831c80db01a45c78389023a2b0c03681910e925adc9cf83dd1742544c5c98b990b622e74b2388b111c255145cd93ed09fa5c022d8c0690cc62e3a034cac300c62dfc0348b9f171a1994299c2c7173901a61c48ac3170e2e340e283470a2e073ca2586a1174201a45cc85df0e1e1ddc2b885848a2f2e6c381854501a10e2645d8b95004e2e6cbaa8b8f172a0f4c5c840278b9a1c0c56181c70b9a03442a085330a7e2e7c5cb8b8f004e04749cf83dd172602cc0c88ba107122ef4361866317390646b5b874901ee25a428b840703722e1c0c88b8907862e345c5827d075a0b3c79e42c38cca170a068c5b10e662e745c682c311ca24443fd8ac3055e2e1433280d1173d0f3e1e381b907d20f3c105964881a32e340688b8922621ce439687668e671b7445d472d868e2e1a391cb8f093a2b0a384c66900451c0e5cd86f99722125c56146cd95861e440e78069171a2e6c24b862c8d931054783403b8076536ca5246a5976e34fc755467d932a03fa02ac63700a919769c392a48ca31ba410184b683f718f420a81fa8c9b1c343e69676864706e419185c48bfb060c1d645f9964614d437c428f8cca199c0aec00510a502b60ae8d91015a22020f6c28f03d91796019958884b307741e6825b04b20a942bc45d38d16077436685cf0b96547cba2801910ae11dc25487f88b9711cc75a84a910c1170e00285b08b6f4ee40e7806b0956073ca1a83f48b6334d45bf449b815257dc25c449588ee22cc42a415f837e024c0af4491892232ac65b849519691246248849a8b4732d49b28c968923123c2488ce88937331424d8cc68b17209c65245659a0e4c7487841578b1e055a1c5c38b072e32222b0cc991bfa331202ac28900aa21aa28dc5210c8a1bfc3ab44c782d606ea238cd6b1ada1a7c6ad4427a66e170a114c7d70f81066e114819a87c736941178718874f090c78c439fa9760aea1c7c5b10f520c721c4c3890b1616245d043419b82362c1a08e16871333b42cb8b9a868b0e3c1c488c916fd0cee1a2833b18f90e4e430847e856b01a415a436386c62e3c1cb8c9686f7558c06f4363872a0e845df43258892265218fcff503aa407218ac44910710ad615a839e81131594044416782ce5a9a174d54b06c5055e67288b91989029600480a502ae02bc33184c30f821efc17486672b96060c1ab83230ea219641f182dd07590ba63338157014a002405784c30f7e13f43e08105021a198c1ab83c50cb211c43a8874f064e19f441940a5814a0af40ab42e3848a022446240a5814a199c331815710d20d5c18f810d063256c20d3c5e50cdd029605280090cc60b8c2818667034d0b8e05281570012199c20b86630cb2193405784fd06ae1874a5381010e124c141748211077e0a9c22c40a582ae12b4254810b020a029418a834f03220b7c17185030c02181c2fc837b0b690c56ae584ad0cc60d5c19183150b6a140c9c9841529f10c5699185ca814b199c18a850302ae04140868129024e042c3318357078a1ba420a84bf29f2029426b431582ae04340858667095a16d40938129014b5b9c02884ad08f202bc3318357078a029432686590dd216dc002851b1746174c0dc871d08b60c9c21383152b61055e00481570cc6199c28481a78cb2193430e86ed26961b244eb887b0201055e0ab8663015e199c37484c306ae55aca3781b9064e0b820abc50d095a055c2da96ef034e1b3c120942c834f072c28484a90dd255ac41e81a682af0024331850d0a1212b423c80af0f2e168c2b08157078e1b3ca37930f0d4a0c920abc009015256c41a783b707fa06443288051000a055c2e941a7834e5c7c26b415782ae5d6a1c0c38110dd0d662218358864b1ba432c864d095a1434284883d0f3e16d41df8325098e1cb2192c64d0cb20c921acc445212d0c962fe85b50e060d62113c00518cd04ae3db88dc801304ac334875f0256002431382390caa089c19296f30e650c964038627015e1c8c23082611021089e3af80090c4e0e4c057812b0ebe00241138417100e08e43d5872308c20c9463243678c4e0e4a0adc0f702b63192004c2270ebe04ac0578879082e195433083cf06ce22f43de800916ce237c29084e0801304ac1a78879117a1ef41b386610ebe22a4ab5800886cf04ac11386610caa105c43c875f015e0d9c45e87bd0a06))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c17e80d9054600142b5920c80ab030423a95308093064c05786e5004a193c024866701561bac310818f0d7a58740f986770d121a2c3aa847d05925b8c707866705aa0154194823c80ab1d54332866700aa1c8409f83bd02361aa405440558eaa087c93b91f7230a4a2491591cb000a0bac03c805523520cac810804f0066074406a80dd22224a840b895a303ca18c40ce4193869e009601180090049063e34383a8827f5b8c056411facb215b2012c0ab0dd6188405781930d7a04fc16187b3056e1e043ea877d0f6218f42ee8025287a50249c780df0a1a063c008811f071e37fa012c6eb0c42064c35e80ab027e1ec42ee83db0f06592405782b70c7a14543ea878101be0784ac18f2705aa066c01241e1800a2bb43ad9658832702ac2dd949b0ede008a09fc621015e07cc202828b0ce1033eae2878503f902ae1e395b10dd60694981800d078e199c33280a3800a1a6c113854518c5019e03381ef001a1bac06f863d0dca188405783fd01461a2c13084bf08ae0f44055816310c204fc42f81930b2502aeb83800501be0ff4a908373055615a4055840d1f8e1394222899481471bacb838067000a037c1fe835100de0aac2b480ab03ee0a2457180052cb2033c02182c5108a4bdcb87831e80cf0034375800501be1b941fe81d52e0e019c1a8806f08aa0aac2b480ab0146124c0678fd1132a2b7426c84f5205a40a43b882e280cf0ff437580df03aa003431e86e50c4202bc13080672cb2548421a8861084252c20eace0f28cd028e00686e50c42037c31e83fd03c2019c1a881f700de15a414481d480df0d4437286210c7a1e941b993c5114608e4037852101460cc20eac00515c5019e13084bf107a115c1e8806702262c7a055c00d015e1b9436e9707000a188406f863d204200d416288451096212497b88c110ca088488881d52cb20b2c14491cb04c212fc22b83d12542019c5dd80aa83ab0034002952123960a240ea92892b061a242a583bf097e115c1e892a1254e2eec2b24221800a0b1442292f720420884b2c80432a42472c14481d52e1e4a22110c0050c3e312a0ebc44d06ed035e3648239288251b2055c0d7262d002e3dc8806800300048cd8ffd009a075c8a882250156002c8fc861f081a0884067969c8443002c8fc84410866111428b40ab9ffa088412491f50002466c02681d722a20894879800b23f21034b8584f50156480422184450abe480cac19076849300048cd804d03ae4544112800b23f2103421980ab8c3e02aa110c00b23f200048cd81d722a2187c2718ffc81a3103c115400b8002466c0eb915100162114189400b856647d414381d722a2034490186190002466c110800525ee21444608c8723e255ec23191af008219ecb44824920ee001c005937f082a1cec2a583f30bda143c26291fb0abe48048ff84eb06490ace068920308760eea143cffd0002466c0689203009a0a1c8f884030a650a1e0eb91510002466c189884911ee0a248d780d124061864002957b23ea0c5c1598c4a81a300048cd80d10ab20a1c1449521235d1566000919b0dd6075c8a88313108a21440688221190e47c420a849a81a30eec457868901a10eee8ff80012336075c8a88221000a5c247fe4001800241dc7fe80c703ae454411780050c3e0b144268813103a22741dd855923f216c48f8805f03f516c602784032d591566206881e877741dc0eb915123ea22bc3c440019ffa0eec000453383ae454411780050c3217921ddc1d722a208bc00282c5109a227405483bb02fe43ca000c1d70002074c879800503ae45447fe822f2aa6213444e83bb83ae454430f945d23fd00067fe8533240600048fc85590dd6075c8a88005045e0b14426881300660eec20a91f1081247fa1ddc62123d2075c1dd91dd25a241aa000c1d722a2001411782c5109a204c067840d000114ce7fe91ff000a075c8a8822f0a665c2217fc1032ba9075e0eb972720ed075e17f930903de3ff410f90f3018e075c8ff42ff811e0bfc226844b115e480c90086290d12574217fd1e92c66477400283c918de0bfc0f790f28ab3103c8ff4533889a112421d8517a0ee480474a91f4890f08ec9c7407d8252049c03e42ed85da121c40490f8893b11347b543f190fe4ada1f7c76310ad00ee30b803a85531eb4154411f823e1b2a1c4cb55093a38da1b7c04d044a17920c4c0af0026006caee85fa810f59040438188824355c49f4877d0f7d03b60d88120816f02dc076433d800a0ae2171c7b710610b0e31187ab0d621b94154c457111509f605782a8832302b422c946e82c753ccb1c414989564c4207cc127034103463759378814b08e40b1406d881e1c62034d35b0961009e5c88069172a009c5cd8733173a5d541e98b8e80d32b0c5c6853305862e7c5618b8d055e2e142e180690cce193c5c78517039e557cb7185df172202a4add859b074a1c62034c069172e0e24052946f277201b45cd81cf0dae2e243a1944b17422b0c5c681c501a22e7c5c385590a7a03e45c740d1814a0524098406d814a04c4034806d172d02960348b9701a202945cd806d8df201b45cf814986aa170a052c0d107122e1c0348b971586512c5d08149171e018c5bf8355014a2e7a0a4c0d1025203e62f188ba81a30e245c3802308d64ebc0688b9b039e512c07c86d71742178c5c48b910152) (ReplayFast.packedGroup 6 0x509c2af8607048a1354b3780ea832344842078fd2831f437c11590f880b700d47e94057831e015cb5c821f00ae002402d9113093640fc0c880052d862bba0c8c0570012126c0c8903e80b7016c86e8005033e07447f6405ba8ce06b43148057046e016c86f80f7000a08fc0c941ad835a015c0c8c43d0321074602b84450866110435d903f221e448c45380a883234d9c887405d9c3e380434f8e2280af3f4c02b903f018e00bc0028025224a1b740c890e500ba437411782830b7e1704201910f222655ec885405d804a44940028057207e3f4c063844d0c2e074402e81d9ad3a001e003884283a33f4c119963321f10646226861706d1015e012912500ae443c33c80051fa61b7401a8617087601742b1405780ae11ec86e40579fa6015c02ec40f2241015e01291251fa6170488986dd000a1e54117803303d2212447b8317221e1a34040884510a21ffc76c8fed0892448c16981b900ae437c0268191221610540fd805d00b203245bb41918c6e230cae7819080af1b7400280250f2a44947e9822f006607a442488f7062e443c2e091131fda1124891884d1026015c0fd910b081244820d6cedd207d067e2068fd2833b09c4011419b868e31da0c9c29918b5064622992ff21c9063e6a690f880b73ac4872405783ea13b45bb805700b60322067c0cf04c9062ea21829b0c9e0872053c043014d053e348947680fb023c03e414b81ce5b8207fc4eb0019023e04780ab878e3192047c7c51c1e087c0a58043011e02ac00280ff0c360b144228849014e4d0c97b88f70102053c36e84ed03160c5c7d7933d00fe0b9c79b418b89da3e147c0933d00e201fc79582892d0d053e04780ff058a212447b884b11f6052c30d84e90dba053c7db8f4f2b6a076433e879d08723dacb5a8f84829f0c5c22483852bb23e24acb8f3a82973c740a587712ae5052e0a59573078a4b9427681f50fc204020a5c4ed03ea08f410f83c525ca06cc0d287e1011e1dc42c0814f001a14b417f862f0bbe062c00297650295062e39880ad001253620a7cf21035a05fc133414b89b2224a09fc6270586225a083c1cb2a8503661d180d9020d047e0e593b90315041e6a78c7b0706350206cc791122e0e441ce8d38817302e4098876f01b202bc07b872881b302e404d96b88173040c08480b906aa049c2bc82a52b6102e608f93d703960f0c0a2810901ba02e408580af08d64b8c9ba80d9066a05fc01182771016041ca20826d0295047e0e583c3028a042406e8083049a1b5c083c02325561e1a06ec0af090902e697180b881b3051438283748173060c0858109020605141e181cb015e02e405e882301b2109c1bc89af16761f5c1b88494817302bc0a281830172036406e40b9817203641bc40dd828a02bc213837928d217ac25940d9a5ca1c5a05bc3d1016d03161ac82be80f3044c2848e1680df133c9f4943480cf0f1c35886b3015e1b9c1e7885f10c25104a7983930b96216c105814f04320eac42387bd0dfe0ba2024cb491bfe125c70a4025804a01bc11c86eb0dca1884024868b0be61af42ba80670bba4c0c3de819f0fcd019e024868b0c421af437580250c9e02bc03782390dca17cc21080ab04c2115c1e884bf018a199c2e990f705aa019c45b8ef50a0601e2033c0250cce012434586210d7a02ac375864f015e01bc11c86e50be610842e982d504c212fc87b845707a2031411d8665049a4c3c46780bf03223bd4951877b0a0615ca024c0250cce0124037823926f6031437586b506f61a6a024c0c5004a012432786650cce02ac37586e50c4202bc06c818f03e61d5c25f84570a060a3c033811e81b30314012806f0476012432786650cce02ac37586e50c420a4c3ab83d108ae58743de800501b259641788ae481b304fc06ad44b0e410316012806f047608e4024864f0cca199c05586eb0dca188405783ed01aa037425f80d9077e09841ef86890b76146c2928f2701be0314b71821f05aa0ef45768c59061a0abc3ec40c58d6a031405440dd9b0a02ac0578621004a193c06e83bf0b76149c343868900de08e413083df01aa1b941f6823b0092199433386eb01b25b8c73480af0a121cdc08385b521ee11b41da82d5000a0bd405182d8820f05dc0b6810681bb1b9405780250c9e02ac1f6961c81ab1bac2ee86e5015e009432780ab07da01bc11d80490cca199c31080d5097e0efc13086890b76146c2928f2705aa036406e80df000a0ae44388cae81bb037c286817104ea0ef465540d98dca199440040d58dca02bc012864f01560fb433280d51002140a06ac6eb0bba1b9405780250c9e02ac1f686650cce188413d84e1067a009433380670f9501e6147833280df1bacb7180251c1e0124012864f0cca199c10f80ab0dd61b9431080af00f2063c0f9806f0eae0b2430384bf07a2115cb0e8f270f220b54002857f230a4a84953877b135101be05580af004a193c03c80490cca199c37586e507da01bc79382d5043e037c0028cb9196a2bb465d8c7f0d5a071c58987d080df02ac0578621004a193c0c781f310be1a2c333806f047901e631080250cce02ac37280af0c9e1a241df84bf08ae1bac0c786bd0b9e015426592ed015201e4147800509c219fc65f40798c421a2435e80ab0dca02bc012864f077e12fc3758667031e173c02a92ed08ae012433287bd2c86)) (q (ReplayFast.packedGroup 6 0xd6c0b0c16101b2059a1adc0d9091501662cf85a928aa072c1ad828d01720b6c08c805906250d6e2cf818f823a02bc0e5942f0626040c084816d00b202f40aa818f0c025aea037c11d0a5614bc3a6806e86b304c42d48333051a5b8ca2a80b90b3e02bc0e581090302060c06e801905b652840d8833d09660d1c1a8828d0692059c38c840f10b10d4e6a485351a8d0d466e78dbd0a6a37421a4c465084a0d2413a87450ee50d263c7851f03390d1e36884610de211da19ec4550c7e19941dc43358b525154398432d865a19945a1433383964dd20ecc01d03b10cc61cc85848657001462f42fb85f60e541ce8d6c85f733741cc8c7485f303bc0b142f787c2058a0dfc44d02c504fe057813e80af03dc40b400185f606fc02b82f7000106fe17c8640833f009c0e081bf15d50036006819e80ef003403b418b801a062a09fc00d027d0ca6006860c8553003415442c3801a0b0a13ec00d04f90c9600685b68647003419140b7801a02da18fc00d0ca10c5e00684c686270034416430d801a1e1a074c00d01d1069e00681a68603003439242ff801a15ea17ac00d10f90ba600685c685cf003433742e3801a12da16ec00d0691032600680c882ab00340aa42db801a156a16cc00d0fdd0b4e0068370807f003401f42cb801a1d92164c00d0d550586006816084f7003413d42bf801a1d4215bc00d10790ace00687a6856300343974215801a0852155c00d0fbd0a8e006869c854300342e4406b801a01aa14dc00d0ab90a4e00685c4852300342a9428b801a1522144c00d0a0d0a1e00684dc84ef003425f4275801a115a138c00d086109be006840484db00341f2426b801a0a82134c00d04d5080e0068202837700340dd41b9801a06e20dac00d0369099e90691531ffe1c4c9054257801a0a442ae41e3abf65b72039c4f500e506265f68dfd17f504f6a0c8353027a27ccaff8130827b04f41a9874b015e20843948256827b506416e8189027a0d4c05786230c7e099c1df868f03c5099e006863f083e080a130c2db2945078e9d794a2831350644f986fd03c60ebc1d682e52bfa1eec0c441e38e9627cc09e863f28321bf40578623077e046c1a9836b03c6237a0c4c1cb0311095eb5c953718c90926a0c83530e964fb4a9f81cf1d021dcc16e85010c11088e0e783fd200a04cc43381190806558c90c41f785822bfa0cec00d033907d63ea84f682c707dc006800515de088c64081f5066e03dc31a863b015e199c3328239048232ac0b18cc9053a1d0405f80bb16da33142f08c73197e12dc3888543167d088e31a834f03eb18d431d8223047a081c0fa81f70cce1994012800515de32ac6408cc91e461d045b68cc510ce05246608cbd0a7a50cca3c4247801a072c3d142239c1e18d20fcc1cf083907de002824683e700949a540db8b22036a0edc00d0c9e009405782a103ed04863df8781024106de01286ba8367118c1f941a5801a076c38e81b90a0a0d5a07fc00d0c421dac32985bb0aa21ada055c82b2c59023e0a986f680e713cc02b404d88062332016c36318e2350c1cd8bac801b01cc006802d04923a84026849c805b00b4026c3c7004a3192016c24900e60f0c1e386a52b2a00b4419869b07a601342748e9b1d7a3a5c111826f1d8101361e384ed2b62087c1e186a52b2a113479b8f03051209a40268e8680e70f1c31d402d878e383cad8400daad607bc3ed83c3001a00b42b880ab004a55f2016c3c7094a02ac00695cb011e01cc016844d088a069407f82f91f2a1bac7db40ff9dfe03fc78141a5ab963d3c07f8f4a80e73a6c74882f91d8100b600682b12b9606cc0d283c700e600b407f8eff1f663d2c799861f05f23f2c0128b5e81ff0f0c0db4073801a0f0c2fe87db078655f2006c2b1000a023c27683c30fca0f1c0f98223001a3bfc189861f108a213442492f71142207447b80ff1fda0ff40398faf03f23cccaca8f81086e10fc7c8407383660f0c0d283c7005a1ee479983b102a201ca07fc6230ea62e9c3dc80251e49003611182b1000a13b422580ff132a0034736840f2a99088e1118249811e55aa04cc0c7013108be6e08c3305822d220cbc4f90ace13d495c40ed881a4e3203bc5f100ee065c93d80ed037108661e28755054107de10c865b055207da115c0051ac62fba112c085017a10b2110c22f03d1038604780e081a300d40684171811e05c210cc025082107ce69181f2842f023c1ad40ed8fba03b2060c63d0181079e10f85aa83bb07740f341fd8c7a0b220fbc0af0e8d00fe311803e83e7085c3c641e587020c020f0cfed2089076601286ec83a3166c9f6415f8eee161209dc0b30276106c0af882f1162235422f87cf11d506b605781cb117d067e12b825b048218320c9d35d1e0d064633088d6805b1a2c789802c831f14b4295864507ed03ae002881880b7136442e40579fa6015c0c990dd043e4c2202bcfd3000a064402b91250c2e016c81f844d018e076202dc057224a3f4c0c990dd0c4a064402d861701d60f5c44f881527023f4c0c990dd0322016c0c740eb9fa6064c86e819100b6015c89286171db2110c21d84492226443c89180eb07b2227c40a819f031f08dc11d818e833f3f4c0c9938321b903ae26c80eb0225064e00281912242015c8928ed90b8208bc88982831fda23d481f843b09b2044c2b3910f01d7) (q (ReplayFast.packedGroup 6 0x5ae207ec30f2706577400287c10efa1e0c17281d3174503860c381a1062501ce2b3819700e64472024c0490712123c2498b648157049c09480e0813f0c541f8406f80de027c057846080df3ec4a69806e813f04fc3d5820280df1184311958f00de0efa04dd5ff0dfa58b405583ab01721cc204cc005005e026204ac095004d020e17a811080df1a1c1014059800a0882003cc5700d634441fe922d03c201647f6915922be185c00388d880d7315c1fe8415009b01ac353848907c201348228fbf0dea1c4c27784f1210242240ff9030809b1cf403780c70c3e0a0c026921a80df11348af406b83c201640638fed22aa457c02781d680b33fb47ed403b8212040c99b93d70fda020c12c4029a7da00ec02c8109020600a4baa805d85ea016e1528c6480b300ec0e581ef00b2060c2ef4059839600a4baa81a9023600ec0938023061a087c02c8709015e04241e681190362042ca2a86bb07fa016c38289af25a2036402e818110da201202ec03b024e515408d81cb00520ff4baa86bb021601640d88119015e04241e687090046087c0d4830d00b61c144d780d9023a050ca6882630d0a15ac133405b842e022c12680d902ce38eca96887280b300ec08580292eaa515435d8731013e511405c8b3b1a5206040c1842901b2059c0b1403b807608b4014403b8052198404d945500760cd4029403b807600a4a17811d022e33f49559755039601642ef859f030a074c2d484d1113101660e5883f04fe092c5b3403b805250bc08e81170352026cbaa8829034206642cf975909a20d3201bc3d501ee128c16e8112805351142d4859f00de16a402d802901720572014c03b00b65154014818300b201ac01b405980b216a401481090076016c2cf9455039602bc235813325c6121408c837b05b621d407e833d00ba12ca07ec2ef0a8617e202ec821069211da02cc5a9005205b40c1803b00b651540e59391056600de06c8152805300ec02d85a928aa04c4a17811906f601642598029051e1dc40f14029839616a42cf80fd00b600ec08980370052515402e818505f6054a02ed3b928aa0ebca5e405980ba557ca178119023651bc098803b00b6072c2d4859f01fa515401b837b00f21cc407481b70226406c238968d046a016203cd431285d0176aaf942f0232167ca2a809b05b611fc36f403b826e00ec0e5805d00f216a42cf80fd04450176a2a8137017200ec42c835500ba5b8c124807900b6072c2d4859f01fa02bc08181090302060c0b6812700d60c4c15280bd048a085408388ab03e20584245403b826e5b8ca2a80b900f2016c0e585a90b3e03f40a880af026211ac09981090302060c08c833d10b20f3416d84b300e20d1c26d925d0076424202ed455026e092405c80290b3e15c46c68e1b1b5e017419c8d5480bb388c1c38777169607143f88e0107961cd4447805d110e557ca418e0c826f01e402d80290b3e16a42b8945503963fec0af950502360b34a178313026e040c08482a50a6e34741578b4a82bf3fec2a781370a6e388c5a58d551c3607141cc815e826f2c8c7128b511c5a0e640e287f10796525434140798052167c2d4857128aa38647088b491c2607143bb80791c2e04dc1a08ffb0662354a09bd505045d01e601485a916920714a2a8e19017209246d68d8b2ab2354a02dc1cb0b52167c07e945500b60794098942f066e046c03c80b9026e088e3b8811280f3079402d81cb0b52167c07e802928aa1cc408980791c3238445a48d031aa5079602d81cb020604240c08183044607940938313054a1a6a0f2c5a928aa072c0a880af08d604cc971848500e2079405c96e3067a21642599093068e498c01dc603089a00ea0f2cffb0e62153c91d405b80b60794111d3c500d611520f2c05b030600a404781e50792088a0f2c0df0302167ca2a81cb024e09b41898245031f08140b1405b839616a42cf80fd00525154098942f28de04641bd80370d5e016c3b88113065a4c3c02c405ba77251bc09882a102262cfc02c84c106560abc5b44059896653cc5a14037a85e04641bd81172772167c2d4945503960c94159846905b617d430080b904f6016c5b34029a8aa16a42cf8059031e5bbc0988337285e046c01481cb01fa00dc05c877102260d746a3403782320dec9dc82a1022637a41698deb167e1c3c6a340299b82370c6e68dc51af200a401b8743118e367448780b90aaa372a0c7d469039651542cf805902da16a40c7833305a604cc07e92e303ca0cf4398828d04461cac3758350851b37042a7923083cb072ca2a816d031e0ccc169846b015e12cc1a381cb28aa167c02c816d0b52063c19982d301fa4b8c0c1828d0446023c1a8872b017207921a8d01b03020b3e226883a851b37046e18dcd1b8a36f46e484bd0d3e4aba0c7c1030212072c0938313054a060402c859f28aa5b8c122826d040a18ea035c1cb015e049c081810902da0bd405e806b07e903f6342946f051501be0e5818f00dd01662cf805901fa04742978d852dde1d34b5d40fd86b20cdc2cf85a928aa072c1468351017209241aa835b03620a2c07480fd06a60d7429a8df3167237b46bf8c251b461c54031838d059e17bc26f8ff886bb37ac6f18de51b420d746be435badc611e405c859f0b5215c4a2a81cb015e50bc1898103021206040c195ad054a091405e810710ee) (ReplayFast.packedGroup 6 0x196c33395ab08d64ebc0158237004a193c02886d70236073c03f84c90a321d5499682e504d60edc130407f8cca5d92028c0af043a062c128808b049a14641d680d500a2481c7ff915320f216fc908407b8cca196c33395ab005608dc012821f0096017c03d8875007348e48419005093e457401c934d280d01ee332820d0ad5011680d8fdf107611344ca402b80562ddc015934900f601fc0c5804500fe020432d8025015e1a4433386652b56193c0d3814e808b199400e402b8cca196c33395ab0c9e00ac0b98181288a010c332865b0cce56ac01280af008a12140c08081013e058a015c16902e6010c057802b013603c409281548137228c0f69586805705cc0b482a3015e53e401586cf04e100ae02194f9043a59d41e0802a810f0094327862301de007413a93f080f300040544077993e328c6538aeb0c1e3292022c10b0159005e007801901b9000600080170e4e042c0228078802f011400080af01ee5ae41718515002d0116000800d015e011401280fe808b000400687b90f6e01149f5802502160d9a022c001001a189c3d580af058600241434031824e1332006c0f7039600c4006816f0002011413a87af037201840da817f28dd01861aa834f023a03ca022c0310ffa0036000800d0062579c0e580af076652dc030816900ee011415686d725f60c32022c1690212040c0e5807b054a011422e40778002003401894b700c20ecc0ed81090206042c1aa80ab074e0a944194061801a047a018c00d000200c478e88288063003441480f700620004085835505c5016e0e5832904b100c6084800d0002042c04d933700621ebc02d92e9002e20d493d405b806200043d7810b00b61f7400b405b806205ac00087af02120034085809b039602bca3b81b9043e0c3431186cf0da611442a68243007715ac0034031821200340e580af035a0064242400d800216b43dd87ad0062016c0068077002e16b400087dd00c204f4a3b94cd0dfa00ecaff406182da042400092e5266e1f7400087ad039602bc11e830d10820184241829480ef00340b681090002040c01887bb0b5a1eb40e580af06aa03e4a6681b5044a0a9405e808705c60c7c31c405b83963c740704031a68600360068130802f080c171400d800216b41aa80f705c5000600b8001006200340c18c65004a08a444181da801b003409840459bbe0c32018c01718ca02bc00080250c25005e00680010062011400b86cf00b606bc081810906320c8410493d3035a009403b405b81fa005e0228031001a0004057805b2c7e032400b829881930034018804500b61f1c9e9813100ef05fc17c40458062011202dc6c101ee003400080af04ca005e97d8209002d01163c1962e8063016c0f9805b00c211cc018800d28aa09e403b8045010e1c6c35f95810c520d82043d3fd02c5011602295dd1dba0db4152822925f501de185888480c31694b2594410749016e000803100b60184033c6670cd2155a030c0010062016c05787c10efa1dfc0c8405ba8aa4f442588067053e1f02018d48d001b515402d8061010e0eac0068077019253bc01887b504f2221407b83231fcd00c6018805b10510326018805b105201dc006808700b651542d285ad02fa12d4340834c80ef3194006c025010e0eac1bf803100c2003419b800128aa03249fb861d0ae216b40be82390cce11e425894f300ee4ba41ea856105720f4c2d140c9810e000405780f7057e184a043c03100b60c3a018c0310756021c00095dd069e0b7a043c08701fa018402d9455000a319444280c3091a5b42043c031030a05e41d580fd00c2003402d800128aa0b2c1a7811d01d2001402b8885010e4f4c2a3860727c6225415d4031806203f402d87c7298216940bd810701920474145834c820f06c402d942e806300c400680fd00c2016ca2a87bd0aae126c24c8779110900c607e805b020e00c43e18783086a015a083c0fd00c2016ca2a83ab0f6603dc1918009093612647f3888481fb009400080af0c2603ecafa40618476000202ec061048d016e07e800100b61f1c114888303b60172080c29929e612d412a405d82060424093805c80b703f400080af0306184c0ba81030212016c18b40fd8002033e1aa8009012f00943cc400d86aa0006000800d015e56c405d80ce807b142c083813d06762fb419c8be8801b008c000800d02d205cc0dd400d801a008cb5c80f705c2025c35986b1034a00f43d881cb1ca9025e04b96b8819f02fc22e400d8002042c000800d030603ac09084e0801b0014067800d1745033e11480010f821e0c173400d80021f1c0b6817711065304a04800500465154006835702021b5c081810908320bc4324839e801b02bc3e085152d71000600280012d7203dcad880fd07560dfc0579455019e003428a819c801b5ae43238479022e02bc285800d0ae21efc26196e50a1a0ae208bcaf905822fea006c1891bfa0b0457c400181ee5ae407e83ab015e51546518aeb00024da414482930602191c23c800d01af1454203400d838e142c6538c8f193e14a41af4001800251bc170400181fa5ae407b8ba326122fb4ad88117015e0eac0678647042204642858001064e09ac0dc81cb001a130c06b884f0455046628a82c8822f0cec000827d06ad033e18080ce8227046ca16410798de2f9c285833f027a31aa07ec0fd004a)))) (q (q (ReplayFast.packedGroup 6 0x2b240e28063003e045a031c03900b25ae200fc28511da224400f8ba280a7018401c96b9000a014c08b8059895a058c1e9822a80a7014c1a5805900c200142a0951917450186002803d00c60184075803908f25ae4002806917fe30040368071004d01b60028c0100da01ec5fb406d82360014a6f931f00da2fe2034c06302360184075800500a60164160806915ea537c98f8af700db12ec2e8942d004d01a600280730e7e00e4b5c8005095a00a41158027033e14f459a4063800a01841be803908f25ae4129806d00c601a4029805905822bd403e8117095a00a41158027033e14f4594407d83922092034c06300c201b4002825317fe30045fb811500d2009c03dc02900e7045c0ac8ba280d300e423c96b9000a036cb8d8117111a12b425588cb045614745f94063800a094c03080eb007211e4b5c8069004e018c600807181b65c6c08b888f09560744443816317e60c445fc406380725ae400280590582018cb8d8117111e12ac0e8888702c62bc41888af680db00145f482c115cd01a608581cb06ae04ba031c03908f2001402c80db26da009a030c0eb007211e40028ca715d60184014810b1946071c0898253191e5bbc64f4061800a2bac5f68ca901d600e423c96b9004e067c0308ca3095a12ac0e881630456326c650809300c602cc3b4831080c300140cf802715d62fb46548ca701d600e423c96b9293e238446a80610466018c647822b193e12a40b18c9b00460c4465094df06ad018601c8479000a009c654819f194e1fac57596b900c208ac20983dd007a5b1464787392da9018600284a902c602d464d4059800a07dc6544053800a2c2c1608ca680a315043264039ad72009432340338066016201bc6f3008210ba016c3550e1100ae00280c71895006e023862b0002044200cc0b104b500360b1800d0056014c01c802d0032006c33281d90bb608e400e8e0f004a51bca1a80b7261e129401b85a7051e063a01bc3b70562074a00dc0190072199c012801b09624ff200dc019007200ac11c86650cce00940288204803301a401582390cca199c012801900a2006a00cc02b047215d49bd80690072014c01686650cce009404480190abe01840a6859b006d01869bd8005043e1b7438380a30962472c95291a92cb20b5c85a4019805a0804044802b047215d49bd80690cca0074333864f085610a400c80850c0e0fdc00d80df0146176c0dc8061036901a6029802b0472199c034404f80da063a006c025001a00e4029802b066e00b42b880050cca199c03880290e0e5bbca3793b9297a072c027872109820dfc631822726ca071c6478c9e803700e40168667004a193c057880d031e006c039407180a600ac33280050cce2bb40148cb9066e32d424b81c7191e5bbc658403980a600ac332801d0cce02a401c807b0d3500e6016802b00a602a46168665003a383c038803900f70904a1740399fbe023c01c8309094901c602980a90d6a199cb77956280d31e2c34d4039936e103c01c4053805600b4029818100f9014e333802b047200b4332801d000a009432780af03b2014c034857526f6006c03d807100a212c404482010bb606e42cd8245085206d4303806080f700140398aed15963162039c2cf2035006e0d981fb08c6003c00d8123096202242ed815480d300943338665005608e4102806900a305240284069800a00ac01286670cca00740168053040a01c40ec84b100d2169c2cd8005004e00943338e0f1b4a087c020802d040a01c4280861b03d22134409871901ea19940368cb9196631c40668d0b197501c63328667004a0a3c15c8d85029200a40c9405384ee160427e96bb1d1a0814bad806d057232bc65c859d19f1012674a8130805b0124016802b0cca001432d8667004a01e40298643123601f403d966d26d6027a024c02b04721994333802500920c7495f93ed09620146a7980a2809300ac0128071013e020405393ed0a1a01cc012802b00e2027c05786130cca00740028e0f0cce012432e84b108c6119c02885990b0e151c3ba8179016d01c633280050cce01c403dc07d288a01f408582b880e3001433286670a1a4fb415c402b826200ac22a4051a052464445a8512805b19943338025010e4afc016937b27da028a027cae515da2bf45758af90c662bfa022c1c915d500e62008fce805b00ac332865b0cce56ac098402b800a199432d86672b5600b401c802b15da1b6c028849e805b009433386650cb656ac0158039000a0114235810b009e03d432780af15da32e464b802d004e4f0424f8d110fee0c1c37482bd01f60354a258273196a084c1078cb2809f510c34d404580721994333854f040e1a6a01cc0050056199c012803900a2013c022818e80a3199432d86672b560a3c43382b8809f20340b1404585a2406c0df883a807300ac332865b0cce56ac32780af275e11ac03d8459008a00e49e296a10a32219c212808d04a2028a01cc0450072199432d86672b5611ac9d7804f29f215aa027c6650cce15ac39081cf0dad011601c80af00f61164332865b0cce13640158237004a193c10f8045015e4f14b508519054e118c1028672807302bc03d845900e200ac11b86650cb6199cad58025043e014491c9083200a457401c94070b7e013c426922324322074168844724550146057807b08b20414086810b0cca) (ReplayFast.packedGroup 6 0x3401484b90d7600bc0bf8078805f00a425c81cb031a05c435a811d007a53aa001c001028a0364014800d02d205ac085814702a2087c084816d015e05040258003021e12e40654003a12a404401780050b1a0194407881b0132000c03a92d90fc6493a028c397072a009a026c3a10715011e2408046803713fc00d40478b0604ea021c623055100f61fe837a80731aec632801901ee003c0009581110a00f4103804302220c8434580388087000400c8c65007a081c05486bf0e6e058c4429581000a009c01080e327be0e2cb068057288204e40828b670b2a116c3db836706aa1e6a01ec0f7001e14c407288ce8073006407b800f015e0414a2585310072082c104844f08b21b1417e403b80f207ec17c402b809a0122007c10d001d005601c8c6480275d64bad400f81ee00640068c65001e08e414e81a30072218c00988a516ce010c00888850e220054a42825d05c6058c360975a802b00640068b67002622944428711001e08e402380430e621aec30d8109056a0edc80a909922e200ac8d1401380d2003e0078047003208f4006800518ca2d9c0478207002619a445285410ad60122009c019008e08f40068c65040e003c0478b67000a53ac29f80490ad60064006800f29d6021c00c8047001a08f4632820700c218449e2400f8032011c006823d001e31945b3820700260054a75803d06f6037c0308610802b0064023821f000a010c33480590075004e00c8047001a003c00a823d16ce319431f80f7002601ac25380c3288200f432f807300a218440ca85e905b2108c1c9403d808e006411e863f007901ae00c8047047a00340218c65040e087c002808d096619a42b5806a807b00f4044408d801a016425940898032011c00694eb047a3194103863f000a003c4528867110a15ac1fc86a2810f12e406f40858cbe080c0ca40418082200a03cc31d02c5014601f87728073006401c8355114900e6442803900a20212022c005010e2b9a01cc08f066e001402280390732236c0e4888f11d20a145b3936d004e036c03bc479092254cc2464039811e001457581c7194a128400c834f18fa15dc2a2803929d5014600c8885069e0014044808f066e000403c8027033e53ac24885450bb223944768911112231540508c7c808b1d6404780050e1e01140ac8af5058e3382022caeb038e01da01cc079003203dc11c866904820a740d180bf008a00e40964045811e2d9c19b8005010a229402881c7008901e600c800d011a002403c80f70202058a047c0050fd1023611c8018807302bc0868459020a00e2044c7f70fe63292043cc7d058e320a042c00511a50206121864280ff4bfc34a82e880fb03140b1406f80de503201ec623007901ee20789e08037039c37d801a80df227c40a80d080db046cb54405f8c4249341aa803c80ab024c04a4053804a014c095870900a71ec41378621007a0094029813100aa1ec41378621007a017c3db88210c220bfc1ff87ca80ab1ec41378621007a017c3db85710d32169c2d085ad00da13f402488210c220094060805508de0b5491492170a2238745e48e1f01a63832036c5ad0b421ec41378621007a017c3de87b71042184428482b700aa135c9c995d505da37e46a8405f8f620ff402f862100d9017e1fe805f0dd6014e02984b880bf1edc41083fd0f6209bc31080af05220aac3a480490d1207f420540538b4e1ef43db81cd0c22009435f84cf00f50126802805300fe01f4024816280a7058c02980492471014e01280812456017c031805900a5018e03782430e3e1b4202fc025010248ac360808507fa008c201823d243218fc18d805f00c6563a042d23b00fe00148ae84d311ea13cc1ff8131029648da040c025000a457426982c5109a227430f807f08f2103407688f508821b8491b8689095e509c918404980fe10ec2249223009248da03fc07f2472009484193672666058a03fc69905ed01f676e923880f70ffc5b3407381ee0a6c02b404d98ae21d402640718bfe17dc01e406d84de00f2034c3550031018e259877328821d2c1404061ab0e095c45140598012008c3348025009e4fb2029c6c1096a5104632404f82561aea01ec671001a19aa01cc3290641007e0068019803e00f400c80f72b62545c0298023014a06e43c0801f015e5ae401c8059293608ac375800102c602a403084ab0852013a030c019000202a40b180f72b62545c02980a503721e04b5c83e9066e007c057803900b2500c31286eb000a009c23c84b102ae11fc23183e3068a062202cc4c3004602940dc405381ee56c4a8b80392d721bac00f8019000202bc00282e126f6068c0d880bb00a6526c10c869502c602a425682050dde0aea029c2e103465ae4ad8937b29e600e4375801f0032000405780f72c921e0c1f4871d0eaa196411580a9000a058c2ba84b1040a24a4bb0403d86ae008a00fc01900725ae4ad880af01ee000437586570c96145406b82ab04061c043e0824f07590066b5c95b1015e03dc00f813d0cae192c0ce821b03ea1a4c00c401f80725ae40028061003e00f402c8ca2807b001400f8ca700c232a42a08053004e00145d1803d0ba9014e002801f194e32a40308aeb038e16242a0870d007211e4ad880af01ee2e8c01e85772e8e0e8c6d48c7d06fe1b1464f951708ba5bba00fc061000a014c5ff8c01000a)) (q (ReplayFast.packedGroup 5 0x416c85d90730046081c972400b8062005c85a801b006a382c7e2840f0036413430f836f20b619249c4866d2176002c9fd4037881e006c01b904c806b42d47e2840f002e006c826821f006a00de47a8fed0e2613bc278928d063a42cc85d81ff207100d600b801b1c1500c600e90b521763f1427787590036413420782f3006e416c8398355271100b644e940d2169006eb19813120fe42d47e2840f006242eca5a801b2876416c859800901a2136c01690b880633f14037813520b5007e00f94ea800f079c003402f81ca077c1948296805b00d430b95be803b1dc400e802f007200c42b886230ee2007c1f380af002e0cdc38587bb00861eb417182750bfe3f6467f81b90a0213ec1a787390eae51bc6c294350b7a0fac0de8279161e00b458640398062007c05787710c4601c404087d3008500c69f6801f002900be3b882b0805b1fd43b093ff0bad005e0678018801742ec04e904c80130034031800b001204c2005c00d0cd2002c01c4009801a00243b8813f002d00863028342802300b467480190bce00640088355004200b46748ca519de1fdca2a80270382004419b8c7700a23154a258049111e33642ce88370cea339a010c049002215c46788337005a33a400c802906aa2bec0cf80270b1633bc6528c77076e1c3c2c2877719ce166c398802f01524262008cc83194a00f40168ce918ca2bec01880270022336409880f5004201242ce805319ce331c0548047199e510475386a6809300b49f68ce8804303d40138ca519e2162c2cb971b111e20dc0178164802300b46748ca501ee02bc0fc944b0022008467883212e3608fc12688891c12324a018c02d005233a2016c031194a00b409e8c83007b0ce463b4031994a33bc0cd802d805a00c44ed8026806300041978cf0805b00c401e8ce10a7614e4677802d196d00f601e8c76805b00b400c403198ee4d9401896c0807b173463280771bfa01441cc800119e100c69b2800100a100be02a8091198d005e3b880808007006400195050206042c0848029039602bc00b80bd005e037401894410db2022c1f740318cd2003401e402f8006049c11c802e802f003401484b50006072c0248031002e4dd41fd40318206042415281cb015e00c4093823906ca31e2024c10b000619a40009505001a040c08480290092121c3988b01003a226c5a18b0f161a15f427386e303060bc2024c10b005200f62be8303009100be0818109015e02f402e4003801a00a425c80030306040c0859579000204240068029039600bc2d7807d01b2109ca2f80b9048601c4036805a805f003405786210de2534caa7848300be04ca001c0010006) (q (ReplayFast.packedGroup 4 0x22943a0801f000a558c433808f092215acb624007839e00c412880dc80030064006805702620ab40ad80050e120004330856b000d000602c81b7000202a401280110016013c0b1800503aa006410f800909b20ff431086b90d1223d430a4011803219a40054009804a2d9c00580090022019c00c4011801618840048019004a005c09893af0006195400884e10f7a3c9400e85b28023003ca1c400980120062005c1b7012e00640008025002e1a6401686210ca6126425c86d526ce02a40b180050022002c30880270eba0154a7b81c30b1e1e845784033810e007a018c0af010900b605780fe804702bc2f0401d815e15ba00dc0af04d1002e7e2800b004a006c70580232176007400580250059008e7e280230036413430f80328017002c83f80170032087c00d8fc51c1600b601b90b480173f1400d904d0c3e010400c821f001642ec18281eb004700b4426400b9f8a0074005801b209a187c85a840f000a007c01b836f001221ec82d400ba16a002c84e8401082e007a00ec01b209a08c400e907e801742d400d904d001641fc7e2840f0462240c81c800f216a002c01184ef217613ac85b907f003641347e28231081e240c81c84db2166568c29180e709b20a940414023a0fe42d400d904d1f8a08c42078903207201ec179825f05d6) (ReplayFast.packedGroup 3 0x19001a00640008239003200044428355114a319407b829d0362005405f80bb00462d9c38881ab053200140148027039e005c096800f005e539400193ed2dc601fc0b1801327be01340b34003801e044407382b5076e1cc4010400188d600640068c6501ee0a7411b80010032003402b8c6501ee0a7409882ad0006003c104820b03ba002432f803f115a001c00595630bd200ecb5b801b09fa16e2005c01901ee00346328057053a04c40078009041600fc45680070065002600c800d18ca03dc14e813100ae07740028003004e0ab4104823702b6087c004856b0055002600c800d008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34469 : (runProg 6 (evenMask 217) (s34469,get4 s34469 0) p34469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R Z6820 u68 68),(R u1 Z3 1)⟩,⟨Z939,(R Z4404 u90 90),Z7629,Z939⟩,⟨(R u34 Z1820 34),(R Z5207 u86 86),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2531 113),(R Z5755 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z6976,(R u65 Z227 65)⟩,⟨Z1094,Z4624,(R Z7787 u108 108),Z1094⟩,⟨Z2034,(R (R Z5343 u86 86) u102 102),Z2034,Z2034⟩,⟨(R u49 Z2717 49),(R (R Z6010 u68 68) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3829,(R Z7123 u108 108),(R Z485 u12 12)⟩,⟨Z1301,(R (R Z4799 u72 72) u90 90),Z1301,Z1301⟩,⟨Z2181,(R Z5432 u96 96),Z2181,Z2181⟩,⟨(R u113 Z2953 113),Z6220,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z715,Z4162,Z7268,Z715⟩,⟨Z1501,(R Z5059 u90 90),Z1501,Z1501⟩,⟨Z2356,(R Z5605 u96 96),Z2356,Z2356⟩,⟨(R u127 Z3153 127),Z6614,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3392,(R (R Z6864 u68 68) u108 108),(R u65 Z28 65)⟩,⟨(R u24 Z971 24),Z4468,Z7661,(R u24 Z971 24)⟩,⟨(R Z1896 u33 33),(R Z5260 u96 96),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5777,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z273,Z3642,(R Z7004 u108 108),Z273⟩,⟨(R u24 Z1183 24),Z4680,(R Z7818 u108 108),(R u24 Z1183 24)⟩,⟨Z2050,(R (R Z5368 u86 86) u96 96),Z2050,Z2050⟩,⟨Z2768,Z6058,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z555 79),Z3875,(R Z7166 u108 108),(R u79 Z555 79)⟩,⟨Z1370,(R (R Z4823 u72 72) u90 90),Z1370,Z1370⟩,⟨Z2229,(R Z5477 u102 102),Z2229,Z2229⟩,⟨Z2994,Z6278,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z743 79),Z4232,Z7351,(R u79 Z743 79)⟩,⟨Z1517,(R Z5087 u86 86),Z1517,Z1517⟩,⟨Z2380,(R Z5656 u96 96),Z2380,Z2380⟩,⟨Z3198,Z6672,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3465,Z6902,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1025,(R Z4528 u96 96),Z7697,Z1025⟩,⟨(R u34 Z1935 34),(R Z5281 u102 102),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2632 113),(R Z5803 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3697,Z7026,(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),Z4732,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2107 u33 33),(R (R Z5384 u86 86) u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2806,Z6098,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z3996 u72 72) u90 90),Z7200,(R u79 Z645 79)⟩,⟨Z1401,(R (R Z4857 u72 72) u96 96),Z1401,Z1401⟩,⟨Z2254,(R Z5531 u90 90),Z2254,Z2254⟩,⟨(R u63 Z3025 63),Z6416,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4278 u86 86) u102 102),Z7443,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5139 u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5710 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3225 u128 128),(R Z6720 u68 68),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3538,Z6935,(R Z139 u68 68)⟩,⟨(R u24 Z1078 24),Z4584,(R Z7723 u108 108),(R u24 Z1078 24)⟩,⟨Z2002,(R Z5321 u86 86),Z2002,Z2002⟩,⟨(R u116 Z2689 116),Z5858,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,Z7073,(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),(R Z4783 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u34 Z2141 34),(R Z5405 u86 86),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u24 Z2875 24),Z6174,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z694,(R Z4040 u72 72),Z7237,Z694⟩,⟨Z1468,(R Z4881 u72 72),Z1468,Z1468⟩,⟨Z2327,(R (R Z5558 u90 90) u102 102),Z2327,Z2327⟩,⟨(R Z3093 u52 52),Z6504,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z864,(R Z4328 u96 96),Z7581,Z864⟩,⟨Z1782,Z5179,Z1782,Z1782⟩,⟨(R Z2504 u128 128),(R Z5729 u96 96),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u127 Z3259 127),(R Z6757 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R Z6828 u68 68),(R u1 Z9 1)⟩,⟨Z949,(R Z4428 u96 96),Z7636,Z949⟩,⟨Z1827,Z5219,Z1827,Z1827⟩,⟨(R u113 Z2535 113),(R Z5759 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z6981,(R u65 Z238 65)⟩,⟨(R u24 Z1130 24),Z4636,(R Z7798 u108 108),(R u24 Z1130 24)⟩,⟨Z2038,(R (R Z5352 u86 86) u96 96),Z2038,Z2038⟩,⟨(R u113 Z2732 113),(R Z6024 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3847,(R Z7140 u108 108),(R u76 Z496 76)⟩,⟨Z1305,(R Z4805 u72 72),Z1305,Z1305⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5454 u96 96),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z2961,Z6232,Z2961,Z2961⟩⟩,⟨⟨Z719,Z4172,Z7277,Z719⟩,⟨Z1505,(R Z5075 u86 86),Z1505,Z1505⟩,⟨Z2360,Z5609,Z2360,Z2360⟩,⟨(R u127 Z3164 127),Z6626,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R (R Z6874 u68 68) u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z976 24),(R Z4480 u102 102),Z7667,(R u24 Z976 24)⟩,⟨(R Z1918 u102 102),(R Z5265 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2574 113),Z5784,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3665,Z7010,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1187 24),Z4692,Z7828,(R u24 Z1187 24)⟩,⟨Z2062,(R (R Z5372 u86 86) u96 96),Z2062,Z2062⟩,⟨Z2776,Z6069,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z603 76),Z3880,Z7177,(R u76 Z603 76)⟩,⟨Z1382,(R Z4835 u72 72),Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z5506,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3005,Z6292,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z747 79),Z4248,(R Z7378 u108 108),(R u79 Z747 79)⟩,⟨Z1525,(R Z5103 u90 90),Z1525,Z1525⟩,⟨Z2387,(R Z5660 u96 96),Z2387,Z2387⟩,⟨Z3203,(R Z6684 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3491,Z6908,(R (R Z87 u68 68) u98 98)⟩,⟨Z1046,(R Z4540 u96 96),Z7704,Z1046⟩,⟨(R u34 Z1941 34),Z5296,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2636 113),(R Z5810 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z366,Z3718,Z7032,Z366⟩,⟨(R u24 Z1204 24),(R (R Z4768 u72 72) u86 86),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2112,(R (R Z5388 u86 86) u102 102),Z2112,Z2112⟩,⟨(R u127 Z2834 127),Z6120,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4012 u72 72),Z7220,(R u79 Z657 79)⟩,⟨Z1409,(R Z4861 u72 72),Z1409,Z1409⟩,⟨(R Z2266 u12 12),(R (R Z5536 u90 90) u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3050 127),(R Z6432 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4294 u86 86),Z7462,(R u15 Z768 15)⟩,⟨(R u24 Z1617 24),Z5151,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5714 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6729 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z164,Z3555,(R Z6941 u108 108),Z164⟩,⟨Z1082,(R Z4594 u102 102),Z7729,Z1082⟩,⟨Z2009,(R Z5326 u86 86),Z2009,Z2009⟩,⟨(R u116 Z2693 116),(R Z5954 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,Z7096,(R u65 Z446 65)⟩,⟨Z1289,(R (R Z4787 u72 72) u86 86),Z1289,Z1289⟩,⟨Z2146,(R Z5412 u86 86),Z2146,Z2146⟩,⟨(R u116 Z2891 116),Z6188,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z702,(R Z4126 u86 86),Z7242,Z702⟩,⟨Z1479,(R Z4887 u72 72),Z1479,Z1479⟩,⟨Z2343,(R Z5568 u90 90),Z2343,Z2343⟩,⟨(R Z3097 u52 52),Z6520,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z887,Z4348,Z7587,Z887⟩,⟨(R Z1789 u33 33),(R Z5195 u86 86),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2511 49),(R Z5736 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6766 u68 68),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,(R Z6835 u68 68),(R u65 Z20 65)⟩,⟨Z960,Z4438,Z7641,Z960⟩,⟨Z1836,(R Z5225 u90 90),Z1836,Z1836⟩,⟨(R u113 Z2540 113),Z5768,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z261,Z3619,Z6986,Z261⟩,⟨Z1168,Z4648,(R Z7803 u108 108),Z1168⟩,⟨Z2042,(R Z5359 u86 86),Z2042,Z2042⟩,⟨(R u113 Z2743 113),Z6034,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3860,(R Z7153 u108 108),(R Z510 u90 90)⟩,⟨Z1309,(R Z4809 u72 72),Z1309,Z1309⟩,⟨Z2191,(R Z5459 u96 96),Z2191,Z2191⟩,⟨Z2981,Z6246,Z2981,Z2981⟩⟩,⟨⟨Z723,Z4188,(R Z7283 u108 108),Z723⟩,⟨Z1509,(R (R Z5079 u86 86) u102 102),Z1509,Z1509⟩,⟨Z2364,Z5615,Z2364,Z2364⟩,⟨Z3177,Z6638,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z6889,(R u1 Z37 1)⟩,⟨Z984,Z4492,(R Z7673 u108 108),Z984⟩,⟨Z1923,Z5269,Z1923,Z1923⟩,⟨(R u49 Z2607 49),(R Z5792 u102 102),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3680,Z7015,(R u15 Z308 15)⟩,⟨(R u24 Z1191 24),Z4704,(R Z7836 u108 108),(R u24 Z1191 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5376 u86 86),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2781,Z6078,Z2781,Z2781⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3884,Z7187,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1390,(R (R Z4849 u72 72) u96 96),Z1390,Z1390⟩,⟨Z2241,(R Z5511 u90 90),Z2241,Z2241⟩,⟨(R Z3014 u90 90),(R Z6332 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4258 u86 86) u90 90),Z7423,(R u79 Z751 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5108 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z5671,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3211,Z6696,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R Z6912 u108 108),(R u1 Z100 1)⟩,⟨Z1065,(R Z4552 u96 96),Z7710,Z1065⟩,⟨Z1948,Z5311,Z1948,Z1948⟩,⟨(R u116 Z2681 116),(R Z5816 u102 102),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z375,Z3725,Z7042,Z375⟩,⟨Z1241,(R Z4774 u72 72),Z1241,Z1241⟩,⟨Z2131,(R Z5396 u86 86),Z2131,Z2131⟩,⟨(R u127 Z2846 127),(R Z6150 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z671,(R Z4020 u72 72),Z7226,Z671⟩,⟨Z1429,(R Z4866 u72 72),Z1429,Z1429⟩,⟨Z2304,(R (R Z5542 u90 90) u102 102),Z2304,Z2304⟩,⟨(R u127 Z3061 127),Z6444,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4302 u86 86),(R Z7481 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2475,(R (R Z5719 u96 96) u102 102),Z2475,Z2475⟩,⟨(R u63 Z3241 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z194,Z3572,Z6962,Z194⟩,⟨Z1086,(R Z4602 u102 102),(R Z7771 u108 108),Z1086⟩,⟨Z2025,(R (R Z5330 u86 86) u90 90),Z2025,Z2025⟩,⟨(R u116 Z2697 116),(R Z5966 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,(R Z7102 u108 108),(R u65 Z452 65)⟩,⟨Z1293,(R (R Z4791 u72 72) u86 86),Z1293,Z1293⟩,⟨(R u34 Z2151 34),(R Z5416 u86 86),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u49 Z2920 49),Z6202,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z706,Z4140,Z7247,Z706⟩,⟨Z1491,(R Z4895 u72 72),Z1491,Z1491⟩,⟨Z2348,(R Z5573 u90 90),Z2348,Z2348⟩,⟨(R u116 Z3112 116),Z6576,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z914 u90 90),Z4364,Z7604,(R Z914 u90 90)⟩,⟨Z1800,(R (R Z5199 u86 86) u102 102),Z1800,Z1800⟩,⟨(R u49 Z2520 49),(R Z5741 u96 96),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3268 63),(R Z6782 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R (R Z6851 u68 68) u108 108),(R u65 Z24 65)⟩,⟨Z966,Z4452,(R Z7655 u108 108),Z966⟩,⟨Z1871,Z5245,Z1871,Z1871⟩,⟨(R u49 Z2548 49),Z5773,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z268,Z3635,Z6991,Z268⟩,⟨(R Z1177 u88 88),Z4664,(R Z7810 u108 108),(R Z1177 u88 88)⟩,⟨Z2046,(R (R (R Z5364 u86 86) u96 96) u102 102),Z2046,Z2046⟩,⟨Z2753,Z6044,Z2753,Z2753⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3866,Z7161,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1343,(R (R Z4813 u72 72) u90 90),Z1343,Z1343⟩,⟨Z2199,(R Z5463 u96 96),Z2199,Z2199⟩,⟨Z2987,Z6262,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z731 15),(R Z4212 u96 96),Z7292,(R u15 Z731 15)⟩,⟨Z1513,(R Z5083 u86 86),Z1513,Z1513⟩,⟨Z2368,Z5641,Z2368,Z2368⟩,⟨Z3194,(R Z6654 u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z6894,(R u1 Z41 1)⟩,⟨(R u116 Z1005 116),Z4512,(R Z7680 u108 108),(R u116 Z1005 116)⟩,⟨(R u34 Z1929 34),Z5273,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z5799 u102 102),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3686,Z7020,(R u15 Z320 15)⟩,⟨(R u24 Z1195 24),Z4716,(R Z7845 u108 108),(R u24 Z1195 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5380 u86 86),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6086,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z3986 u72 72) u86 86),Z7194,(R u15 Z621 15)⟩,⟨Z1395,(R (R Z4853 u72 72) u96 96),Z1395,Z1395⟩,⟨Z2247,(R (R Z5521 u90 90) u96 96),Z2247,Z2247⟩,⟨Z3018,Z6344,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4270 u86 86) u96 96),Z7436,(R u79 Z755 79)⟩,⟨Z1553,(R Z5127 u96 96),Z1553,Z1553⟩,⟨(R Z2400 u102 102),Z5701,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3221,Z6712,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,Z6921,(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),Z4568,Z7717,(R Z1072 u86 86)⟩,⟨Z1990,(R Z5317 u86 86),Z1990,Z1990⟩,⟨(R u116 Z2685 116),Z5841,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u1 Z421 1),Z3738,(R Z7048 u108 108),(R u1 Z421 1)⟩,⟨Z1260,(R Z4778 u72 72),Z1260,Z1260⟩,⟨Z2136,(R Z5400 u86 86),Z2136,Z2136⟩,⟨(R u127 Z2852 127),Z6166,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z690,(R Z4032 u72 72),Z7231,Z690⟩,⟨Z1447,(R (R Z4873 u72 72) u102 102),Z1447,Z1447⟩,⟨Z2317,(R Z5550 u90 90),Z2317,Z2317⟩,⟨Z3071,(R Z6476 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4310 u86 86),Z7572,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5164 u102 102),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2479,(R (R Z5723 u96 96) u102 102),Z2479,Z2479⟩,⟨(R u127 Z3255 127),(R Z6751 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3585,Z6971,(R u1 Z213 1)⟩,⟨(R u24 Z1090 24),(R Z4612 u102 102),Z7780,(R u24 Z1090 24)⟩,⟨Z2030,(R (R Z5338 u86 86) u90 90),Z2030,Z2030⟩,⟨(R u49 Z2706 49),(R Z5988 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3816,Z7117,(R Z481 u12 12)⟩,⟨Z1297,(R (R Z4795 u72 72) u86 86),Z1297,Z1297⟩,⟨(R u34 Z2156 34),(R (R Z5420 u90 90) u96 96),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u113 Z2943 113),Z6212,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z711,(R Z4154 u102 102),(R Z7260 u108 108),Z711⟩,⟨Z1496,(R Z4900 u72 72),Z1496,Z1496⟩,⟨Z2352,(R Z5598 u96 96),Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6600,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z934,(R (R Z4388 u90 90) u102 102),Z7617,Z934⟩,⟨Z1815,(R Z5203 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2527 113),(R Z5750 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z6812 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R Z6822 u68 68),(R u1 Z4 1)⟩,⟨Z940,(R Z4408 u90 90),Z7632,Z940⟩,⟨(R u34 Z1822 34),(R Z5211 u96 96),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2532 113),(R Z5756 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,(R Z6977 u108 108),(R u65 Z232 65)⟩,⟨Z1095,Z4626,(R Z7789 u108 108),Z1095⟩,⟨Z2035,(R Z5349 u86 86),Z2035,Z2035⟩,⟨(R u49 Z2719 49),(R (R Z6012 u68 68) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3830,Z7126,(R u76 Z486 76)⟩,⟨Z1302,(R Z4800 u72 72),Z1302,Z1302⟩,⟨(R (R Z2183 u98 98) u108 108),Z5440,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u113 Z2955 113),Z6226,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z716,Z4164,Z7270,Z716⟩,⟨Z1502,Z5061,Z1502,Z1502⟩,⟨Z2357,(R Z5606 u96 96),Z2357,Z2357⟩,⟨(R u127 Z3154 127),Z6616,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3395,(R Z6867 u68 68),(R u65 Z29 65)⟩,⟨Z972,(R Z4472 u96 96),(R Z7662 u108 108),Z972⟩,⟨Z1911,(R Z5261 u96 96),Z1911,Z1911⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5778,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3649,Z7007,(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1184 24),Z4682,(R Z7823 u108 108),(R u24 Z1184 24)⟩,⟨Z2052,(R (R Z5369 u86 86) u96 96),Z2052,Z2052⟩,⟨Z2769,Z6060,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z556 79),Z3876,Z7169,(R u79 Z556 79)⟩,⟨Z1371,(R (R Z4824 u72 72) u90 90),Z1371,Z1371⟩,⟨Z2230,Z5489,Z2230,Z2230⟩,⟨Z2997,Z6280,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z744 79),Z4240,Z7352,(R u79 Z744 79)⟩,⟨Z1518,(R Z5088 u90 90),Z1518,Z1518⟩,⟨Z2381,(R Z5657 u96 96),Z2381,Z2381⟩,⟨Z3200,(R Z6674 u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z6904,(R u65 Z66 65)⟩,⟨Z1038,(R Z4532 u96 96),Z7699,Z1038⟩,⟨(R u34 Z1936 34),(R Z5282 u102 102),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2633 113),(R Z5807 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3701,(R Z7027 u108 108),(R u79 Z346 79)⟩,⟨(R u24 Z1200 24),(R (R Z4752 u72 72) u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2108 u33 33),(R (R Z5385 u86 86) u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z2814 63),Z6102,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4000 u72 72),Z7215,(R u79 Z646 79)⟩,⟨Z1403,(R (R Z4858 u72 72) u96 96),Z1403,Z1403⟩,⟨Z2256,(R (R Z5532 u90 90) u96 96),Z2256,Z2256⟩,⟨(R u63 Z3037 63),Z6420,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4280 u86 86) u102 102),Z7454,(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5145 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5711 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3226 u128 128),(R Z6723 u68 68),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3546,Z6937,Z160⟩,⟨(R u24 Z1079 24),Z4588,(R Z7725 u108 108),(R u24 Z1079 24)⟩,⟨Z2004,(R Z5323 u86 86),Z2004,Z2004⟩,⟨(R u116 Z2690 116),Z5886,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3759,Z7076,(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),(R (R Z4784 u72 72) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,(R Z5406 u86 86),Z2143,Z2143⟩,⟨(R Z2880 u52 52),Z6176,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z695,(R Z4044 u72 72),Z7239,Z695⟩,⟨Z1470,(R Z4884 u72 72),Z1470,Z1470⟩,⟨Z2329,(R Z5565 u90 90),Z2329,Z2329⟩,⟨Z3094,Z6512,Z3094,Z3094⟩⟩,⟨⟨Z875,Z4332,(R Z7583 u108 108),Z875⟩,⟨Z1783,Z5183,Z1783,Z1783⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5732 u96 96),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u127 Z3260 127),(R (R Z6759 u68 68) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R Z6830 u68 68),(R u1 Z12 1)⟩,⟨Z950,Z4432,Z7637,Z950⟩,⟨(R u34 Z1829 34),(R Z5222 u90 90),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2536 113),(R Z5760 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z6983,(R u65 Z239 65)⟩,⟨Z1142,Z4638,Z7799,Z1142⟩,⟨Z2039,(R (R Z5354 u86 86) u102 102),Z2039,Z2039⟩,⟨(R u113 Z2733 113),(R Z6028 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u76 Z498 76),Z3848,Z7144,(R u76 Z498 76)⟩,⟨Z1306,(R Z4806 u72 72),Z1306,Z1306⟩,⟨(R Z2187 u98 98),(R Z5456 u96 96),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2965,Z6234,Z2965,Z2965⟩⟩,⟨⟨Z720,Z4176,Z7279,Z720⟩,⟨Z1506,(R Z5076 u86 86),Z1506,Z1506⟩,⟨Z2361,Z5610,Z2361,Z2361⟩,⟨(R u127 Z3165 127),Z6628,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R (R Z6876 u68 68) u108 108),(R u65 Z34 65)⟩,⟨Z978,Z4482,(R Z7668 u108 108),Z978⟩,⟨(R Z1919 u102 102),(R Z5266 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2576 113),Z5787,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3671,(R Z7011 u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1188 24),Z4696,Z7832,(R u24 Z1188 24)⟩,⟨Z2064,(R (R Z5373 u86 86) u102 102),Z2064,Z2064⟩,⟨Z2777,Z6070,Z2777,Z2777⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3881,Z7181,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1387,(R Z4836 u72 72),Z1387,Z1387⟩,⟨(R Z2237 u108 108),Z5507,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3008,Z6318,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z748 79),Z4252,Z7384,(R u79 Z748 79)⟩,⟨Z1536,(R (R Z5104 u90 90) u96 96),Z1536,Z1536⟩,⟨Z2390,(R Z5662 u96 96),Z2390,Z2390⟩,⟨Z3208,(R Z6686 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z6909,Z88⟩,⟨Z1048,(R Z4542 u96 96),Z7706,Z1048⟩,⟨(R u34 Z1942 34),Z5299,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u116 Z2678 116),(R Z5811 u102 102),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u24 Z369 24),Z3719,Z7036,(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),(R Z4769 u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2115,(R (R Z5389 u86 86) u102 102),Z2115,Z2115⟩,⟨(R u127 Z2837 127),Z6128,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4014 u72 72) u102 102),Z7221,(R u79 Z658 79)⟩,⟨Z1412,(R Z4862 u72 72),Z1412,Z1412⟩,⟨Z2295,(R (R Z5539 u90 90) u96 96),Z2295,Z2295⟩,⟨(R u127 Z3051 127),Z6434,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4296 u86 86),(R Z7469 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1629,(R Z5157 u102 102),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5715 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6731 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3557,Z6944,(R Z165 u12 12)⟩,⟨Z1083,(R Z4596 u102 102),Z7732,Z1083⟩,⟨Z2010,(R (R Z5327 u86 86) u90 90),Z2010,Z2010⟩,⟨(R u116 Z2694 116),(R Z5960 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3763,Z7098,(R u65 Z447 65)⟩,⟨Z1290,(R (R (R Z4788 u72 72) u86 86) u96 96),Z1290,Z1290⟩,⟨(R u34 Z2147 34),(R Z5413 u86 86),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u116 Z2897 116),Z6190,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z703,(R Z4128 u86 86),(R Z7243 u108 108),Z703⟩,⟨Z1480,(R Z4888 u72 72),Z1480,Z1480⟩,⟨Z2344,(R Z5569 u90 90),Z2344,Z2344⟩,⟨(R u116 Z3099 116),Z6526,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z888,Z4352,Z7597,Z888⟩,⟨Z1796,(R Z5196 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2514 49),(R Z5737 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z6767 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z6837 u68 68),(R u65 Z21 65)⟩,⟨Z961,Z4442,Z7642,Z961⟩,⟨(R Z1843 u52 52),(R Z5229 u90 90),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2541,Z5769,Z2541,Z2541⟩⟩,⟨⟨Z262,Z3620,(R Z6987 u108 108),Z262⟩,⟨Z1171,Z4652,Z7806,Z1171⟩,⟨Z2043,(R Z5360 u86 86),Z2043,Z2043⟩,⟨(R u113 Z2744 113),Z6036,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z512,Z3861,Z7157,Z512⟩,⟨Z1311,(R Z4810 u72 72),Z1311,Z1311⟩,⟨Z2192,(R Z5460 u96 96),Z2192,Z2192⟩,⟨Z2983,Z6250,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z726 15),Z4196,(R Z7285 u108 108),(R u15 Z726 15)⟩,⟨Z1510,(R Z5080 u86 86),Z1510,Z1510⟩,⟨Z2365,(R Z5621 u102 102),Z2365,Z2365⟩,⟨Z3182,Z6640,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,Z6890,(R u1 Z38 1)⟩,⟨(R u24 Z987 24),Z4500,Z7674,(R u24 Z987 24)⟩,⟨(R u34 Z1925 34),Z5270,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u49 Z2608 49),(R Z5793 u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3682,Z7016,(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),Z4708,Z7839,(R u24 Z1192 24)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5377 u86 86),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2790,Z6080,Z2790,Z2790⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3885,Z7190,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1392,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1392,Z1392⟩,⟨Z2243,(R Z5514 u90 90),Z2243,Z2243⟩,⟨(R Z3015 u90 90),Z6334,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4260 u86 86) u90 90),Z7425,(R u79 Z752 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5109 u90 90),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2397,(R Z5676 u102 102),Z2397,Z2397⟩,⟨Z3212,Z6698,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,Z6913,(R u1 Z102 1)⟩,⟨Z1069,(R Z4556 u102 102),Z7711,Z1069⟩,⟨Z1977,(R (R Z5313 u86 86) u90 90),Z1977,Z1977⟩,⟨(R u116 Z2682 116),Z5832,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z406,Z3729,Z7044,Z406⟩,⟨Z1242,(R (R Z4775 u72 72) u102 102),Z1242,Z1242⟩,⟨Z2133,(R Z5397 u86 86),Z2133,Z2133⟩,⟨(R u127 Z2847 127),(R Z6152 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z679,(R Z4022 u72 72),Z7227,Z679⟩,⟨(R u76 Z1430 76),(R (R Z4868 u72 72) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2312,(R Z5544 u90 90),Z2312,Z2312⟩,⟨(R u127 Z3062 127),Z6448,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4304 u86 86),Z7567,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1723 34),(R Z5161 u102 102),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2476,(R (R Z5720 u96 96) u102 102),Z2476,Z2476⟩,⟨(R u63 Z3247 63),(R Z6747 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3575,Z6964,(R u1 Z200 1)⟩,⟨(R u24 Z1087 24),(R Z4604 u102 102),Z7774,(R u24 Z1087 24)⟩,⟨Z2027,(R (R (R Z5331 u86 86) u90 90) u102 102),Z2027,Z2027⟩,⟨(R u116 Z2698 116),(R Z5968 u68 68),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z455,Z3774,Z7106,Z455⟩,⟨Z1294,(R (R Z4792 u72 72) u86 86),Z1294,Z1294⟩,⟨(R u34 Z2153 34),(R Z5417 u86 86),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u49 Z2921 49),Z6204,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z708,Z4144,Z7257,Z708⟩,⟨Z1492,(R Z4897 u72 72),Z1492,Z1492⟩,⟨Z2349,(R Z5577 u90 90),Z2349,Z2349⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6582 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4372 u90 90),Z7606,(R (R Z915 u86 86) u90 90)⟩,⟨Z1812,(R Z5200 u86 86),Z1812,Z1812⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5742 u96 96),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3269 63),(R Z6786 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R Z6854 u68 68),(R u65 Z25 65)⟩,⟨Z967,Z4456,Z7658,Z967⟩,⟨Z1873,Z5248,Z1873,Z1873⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5774,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨Z270,Z3637,Z7001,Z270⟩,⟨(R Z1179 u88 88),Z4668,(R Z7811 u108 108),(R Z1179 u88 88)⟩,⟨Z2047,(R (R Z5365 u86 86) u96 96),Z2047,Z2047⟩,⟨Z2756,Z6050,Z2756,Z2756⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3868,Z7162,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1364,(R (R (R Z4815 u72 72) u90 90) u96 96),Z1364,Z1364⟩,⟨Z2212,(R Z5464 u102 102),Z2212,Z2212⟩,⟨Z2989,Z6270,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z732 15),Z4216,Z7331,(R u15 Z732 15)⟩,⟨Z1514,(R Z5084 u86 86),Z1514,Z1514⟩,⟨Z2375,Z5649,Z2375,Z2375⟩,⟨Z3195,Z6660,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3460,Z6895,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u116 Z1011 116),(R Z4516 u96 96),(R Z7681 u108 108),(R u116 Z1011 116)⟩,⟨(R u34 Z1930 34),Z5275,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z5800 u102 102),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3688,Z7021,(R u79 Z340 79)⟩,⟨(R u24 Z1196 24),Z4720,(R Z7848 u108 108),(R u24 Z1196 24)⟩,⟨Z2083,(R Z5381 u86 86),Z2083,Z2083⟩,⟨(R (R Z2803 u86 86) u102 102),Z6088,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z3988 u72 72) u86 86),Z7195,(R u15 Z622 15)⟩,⟨Z1396,(R (R Z4854 u72 72) u96 96),Z1396,Z1396⟩,⟨Z2248,(R Z5522 u90 90),Z2248,Z2248⟩,⟨(R u63 Z3019 63),Z6346,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4272 u86 86) u96 96),Z7437,(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5133,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,Z5704,Z2401,Z2401⟩,⟨Z3222,(R Z6714 u68 68),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,Z6925,(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z4572,(R Z7718 u108 108),(R Z1074 u86 86)⟩,⟨Z1998,(R (R Z5318 u86 86) u102 102),Z1998,Z1998⟩,⟨(R u116 Z2686 116),Z5843,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3739,Z7051,(R u1 Z424 1)⟩,⟨Z1273,(R Z4780 u72 72),Z1273,Z1273⟩,⟨(R u34 Z2138 34),(R Z5401 u86 86),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2855,Z6168,Z2855,Z2855⟩⟩,⟨⟨Z691,(R Z4034 u72 72),Z7232,Z691⟩,⟨Z1452,(R (R Z4874 u72 72) u102 102),Z1452,Z1452⟩,⟨Z2318,(R (R Z5552 u90 90) u102 102),Z2318,Z2318⟩,⟨Z3083,Z6492,Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4312 u86 86),(R Z7573 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5174,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2495,(R (R Z5724 u96 96) u102 102),Z2495,Z2495⟩,⟨(R u127 Z3256 127),(R Z6752 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3589,Z6973,(R u65 Z221 65)⟩,⟨(R u24 Z1091 24),(R Z4616 u102 102),Z7781,(R u24 Z1091 24)⟩,⟨Z2031,(R (R Z5339 u86 86) u90 90),Z2031,Z2031⟩,⟨(R u49 Z2707 49),(R Z5996 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z482 u12 12),Z3823,Z7119,(R Z482 u12 12)⟩,⟨Z1298,(R (R Z4796 u72 72) u86 86),Z1298,Z1298⟩,⟨Z2168,(R Z5424 u90 90),Z2168,Z2168⟩,⟨(R u113 Z2946 113),(R Z6214 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z712,(R Z4156 u102 102),Z7263,Z712⟩,⟨Z1497,(R Z4901 u72 72),Z1497,Z1497⟩,⟨Z2353,(R (R Z5599 u96 96) u102 102),Z2353,Z2353⟩,⟨(R u63 Z3140 63),Z6604,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z935,(R Z4392 u90 90),Z7622,Z935⟩,⟨Z1817,(R Z5204 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2528 113),(R Z5751 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R (R Z6813 u68 68) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R Z6824 u68 68) u108 108),(R u1 Z5 1)⟩,⟨Z941,(R Z4412 u90 90),Z7634,Z941⟩,⟨Z1823,Z5212,Z1823,Z1823⟩,⟨(R u113 Z2533 113),(R Z5757 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3602,Z6978,(R u65 Z233 65)⟩,⟨Z1096,Z4628,(R Z7790 u108 108),Z1096⟩,⟨Z2036,(R Z5350 u86 86),Z2036,Z2036⟩,⟨(R u113 Z2727 113),(R Z6016 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3831,Z7127,(R u76 Z489 76)⟩,⟨Z1303,(R (R Z4802 u72 72) u96 96),Z1303,Z1303⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5443 u96 96),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u113 Z2956 113),Z6228,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z717,Z4166,(R Z7273 u108 108),Z717⟩,⟨Z1503,(R Z5073 u86 86),Z1503,Z1503⟩,⟨Z2358,(R Z5607 u96 96),Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6622,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R (R Z6869 u68 68) u108 108),(R u65 Z30 65)⟩,⟨Z973,Z4476,Z7665,Z973⟩,⟨Z1913,(R Z5262 u96 96),Z1913,Z1913⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5781,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3656,Z7008,(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1185 24),Z4684,(R Z7825 u108 108),(R u24 Z1185 24)⟩,⟨Z2053,(R (R Z5370 u86 86) u96 96),Z2053,Z2053⟩,⟨Z2773,Z6065,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z557 79),Z3878,Z7172,(R u79 Z557 79)⟩,⟨Z1375,(R (R Z4827 u72 72) u96 96),Z1375,Z1375⟩,⟨Z2231,Z5491,Z2231,Z2231⟩,⟨Z3002,Z6286,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z745 79),Z4242,(R Z7365 u108 108),(R u79 Z745 79)⟩,⟨Z1519,(R Z5093 u102 102),Z1519,Z1519⟩,⟨Z2384,(R Z5658 u96 96),Z2384,Z2384⟩,⟨Z3201,(R Z6676 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z6905,(R u65 Z67 65)⟩,⟨Z1044,(R Z4536 u96 96),(R Z7700 u108 108),Z1044⟩,⟨(R u34 Z1937 34),Z5292,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2634 113),(R Z5808 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3703,(R Z7029 u108 108),(R Z349 u72 72)⟩,⟨(R u24 Z1201 24),(R (R Z4757 u72 72) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2109 u33 33),(R (R Z5386 u86 86) u102 102),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z2815 63),Z6104,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4006 u72 72) u96 96),Z7216,(R u79 Z647 79)⟩,⟨Z1405,(R (R Z4859 u72 72) u102 102),Z1405,Z1405⟩,⟨Z2259,(R (R (R Z5533 u90 90) u96 96) u102 102),Z2259,Z2259⟩,⟨(R u127 Z3045 127),Z6428,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4288 u86 86),(R Z7456 u108 108),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5147 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5712 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3227 u128 128),(R Z6724 u68 68),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3547,Z6939,(R Z162 u12 12)⟩,⟨(R u24 Z1080 24),(R Z4590 u102 102),(R Z7726 u108 108),(R u24 Z1080 24)⟩,⟨Z2006,(R Z5324 u86 86),Z2006,Z2006⟩,⟨(R u116 Z2691 116),Z5902,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3760,Z7081,(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z4785 u72 72) u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u34 Z2144 34),(R Z5408 u86 86),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u116 Z2886 116),Z6182,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z696,(R Z4048 u72 72),Z7240,Z696⟩,⟨Z1471,(R Z4885 u72 72),Z1471,Z1471⟩,⟨Z2330,(R Z5566 u90 90),Z2330,Z2330⟩,⟨(R Z3095 u52 52),(R Z6514 u108 108),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z885,(R Z4336 u102 102),Z7584,Z885⟩,⟨(R Z1787 u33 33),(R Z5193 u86 86),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2509 49),(R Z5733 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z6762 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3352,(R Z6832 u68 68),(R (R u1 Z18 1) u33 33)⟩,⟨Z951,(R Z4434 u102 102),(R Z7638 u108 108),Z951⟩,⟨(R u34 Z1831 34),(R Z5223 u90 90),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2537 113),Z5762,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z244,Z3616,Z6984,Z244⟩,⟨Z1155,Z4640,Z7801,Z1155⟩,⟨Z2040,(R Z5356 u86 86),Z2040,Z2040⟩,⟨(R u113 Z2738 113),Z6030,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3854,Z7146,(R u76 Z500 76)⟩,⟨Z1307,(R Z4807 u72 72),Z1307,Z1307⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5457 u96 96),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z2977,Z6242,Z2977,Z2977⟩⟩,⟨⟨Z721,Z4180,Z7281,Z721⟩,⟨Z1507,(R (R Z5077 u86 86) u96 96),Z1507,Z1507⟩,⟨Z2362,Z5611,Z2362,Z2362⟩,⟨(R u127 Z3166 127),(R Z6634 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R (R Z6877 u68 68) u108 108),Z35⟩,⟨(R u24 Z981 24),Z4488,Z7671,(R u24 Z981 24)⟩,⟨(R Z1920 u102 102),(R Z5267 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2594,Z5788,Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3672,Z7012,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1189 24),Z4698,(R Z7833 u108 108),(R u24 Z1189 24)⟩,⟨Z2073,(R Z5374 u86 86),Z2073,Z2073⟩,⟨Z2778,Z6072,Z2778,Z2778⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3882,(R Z7183 u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1388,(R (R Z4838 u72 72) u96 96),Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R Z5509 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3012,Z6328,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z749 79),(R Z4254 u86 86),(R Z7390 u108 108),(R u79 Z749 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5105 u90 90),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2393,Z5665,Z2393,Z2393⟩,⟨Z3209,(R Z6688 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z6910,(R u1 Z91 1)⟩,⟨Z1063,(R Z4544 u96 96),(R Z7707 u108 108),Z1063⟩,⟨(R u34 Z1943 34),Z5301,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u116 Z2679 116),(R Z5812 u102 102),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u24 Z370 24),Z3722,Z7040,(R u24 Z370 24)⟩,⟨Z1235,(R (R Z4770 u72 72) u90 90),Z1235,Z1235⟩,⟨Z2121,(R Z5393 u86 86),Z2121,Z2121⟩,⟨(R u127 Z2840 127),Z6140,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4016 u72 72) u102 102),(R Z7222 u108 108),(R u79 Z659 79)⟩,⟨Z1416,(R Z4864 u72 72),Z1416,Z1416⟩,⟨Z2300,(R (R Z5540 u90 90) u96 96),Z2300,Z2300⟩,⟨(R u127 Z3056 127),Z6436,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4298 u86 86),Z7472,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2454,(R Z5716 u96 96),Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R Z6735 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3560,Z6959,(R Z166 u12 12)⟩,⟨Z1084,(R Z4598 u102 102),Z7769,Z1084⟩,⟨Z2016,(R (R Z5328 u86 86) u90 90),Z2016,Z2016⟩,⟨(R u116 Z2695 116),(R Z5962 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3764,Z7100,(R u65 Z449 65)⟩,⟨Z1291,(R (R Z4789 u72 72) u86 86),Z1291,Z1291⟩,⟨Z2148,(R Z5414 u86 86),Z2148,Z2148⟩,⟨(R (R Z2909 u88 88) u128 128),Z6192,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z704,Z4132,Z7244,Z704⟩,⟨Z1481,(R Z4891 u72 72),Z1481,Z1481⟩,⟨Z2345,(R Z5571 u90 90),Z2345,Z2345⟩,⟨Z3101,Z6528,Z3101,Z3101⟩⟩,⟨⟨Z889,Z4356,Z7599,Z889⟩,⟨Z1798,(R (R Z5197 u86 86) u96 96),Z1798,Z1798⟩,⟨(R u49 Z2515 49),(R Z5738 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z6772 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R Z6838 u68 68),(R u65 Z22 65)⟩,⟨Z964,Z4444,Z7652,Z964⟩,⟨(R u116 Z1850 116),(R Z5231 u90 90),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u49 Z2546 49),Z5770,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z263,Z3632,Z6988,Z263⟩,⟨Z1174,Z4656,Z7807,Z1174⟩,⟨Z2044,(R Z5362 u86 86),Z2044,Z2044⟩,⟨(R u113 Z2745 113),Z6038,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3863,(R Z7158 u108 108),(R u15 Z531 15)⟩,⟨Z1314,(R Z4811 u72 72),Z1314,Z1314⟩,⟨Z2193,(R Z5461 u96 96),Z2193,Z2193⟩,⟨Z2984,Z6252,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z727 15),(R Z4200 u90 90),(R Z7286 u108 108),(R u15 Z727 15)⟩,⟨Z1511,(R Z5081 u86 86),Z1511,Z1511⟩,⟨Z2366,Z5628,Z2366,Z2366⟩,⟨Z3186,Z6650,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3455,Z6892,(R u34 (R u1 Z39 1) 34)⟩,⟨Z998,Z4502,Z7677,Z998⟩,⟨Z1927,Z5271,Z1927,Z1927⟩,⟨(R u49 Z2609 49),(R Z5797 u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3683,(R Z7017 u108 108),(R u15 Z315 15)⟩,⟨(R u24 Z1193 24),Z4710,Z7842,(R u24 Z1193 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5378 u86 86),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z2800 u102 102),(R Z6082 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z3980 u72 72),Z7191,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1393,(R (R Z4851 u72 72) u96 96),Z1393,Z1393⟩,⟨Z2244,(R Z5515 u90 90),Z2244,Z2244⟩,⟨(R Z3016 u90 90),Z6336,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4268 u86 86),Z7428,(R u79 Z753 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5114 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2398 u102 102),(R Z5679 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3213,Z6700,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z6915,(R u1 Z104 1)⟩,⟨(R Z1070 u86 86),Z4560,(R Z7713 u108 108),(R Z1070 u86 86)⟩,⟨Z1978,(R Z5314 u86 86),Z1978,Z1978⟩,⟨(R u116 Z2683 116),Z5833,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,Z7046,(R u1 Z414 1)⟩,⟨Z1248,(R Z4776 u72 72),Z1248,Z1248⟩,⟨Z2134,(R Z5398 u86 86),Z2134,Z2134⟩,⟨(R u127 Z2849 127),Z6156,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z688,(R Z4024 u72 72),Z7229,Z688⟩,⟨(R u76 Z1440 76),(R (R Z4869 u72 72) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2315,(R Z5545 u90 90),Z2315,Z2315⟩,⟨(R u127 Z3063 127),Z6452,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4306 u86 86),Z7569,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5162 u102 102),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2477,(R (R Z5721 u96 96) u102 102),Z2477,Z2477⟩,⟨(R u127 Z3253 127),(R Z6748 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3578,Z6965,(R u1 Z201 1)⟩,⟨(R u24 Z1088 24),(R Z4606 u102 102),Z7775,(R u24 Z1088 24)⟩,⟨Z2028,(R (R Z5333 u86 86) u90 90),Z2028,Z2028⟩,⟨(R u116 Z2699 116),(R Z5980 u68 68),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z459,Z3810,Z7107,Z459⟩,⟨Z1295,(R (R Z4793 u72 72) u86 86),Z1295,Z1295⟩,⟨(R u34 Z2154 34),(R Z5418 u90 90),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u49 Z2932 49),Z6206,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z709,(R Z4148 u96 96),Z7258,Z709⟩,⟨Z1494,(R Z4898 u72 72),Z1494,Z1494⟩,⟨Z2350,(R Z5583 u90 90),Z2350,Z2350⟩,⟨Z3124,(R Z6584 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z917,(R Z4376 u90 90),Z7611,Z917⟩,⟨Z1813,(R Z5201 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2525 113),(R Z5744 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R (R Z6788 u68 68) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R (R Z6858 u68 68) u108 108),(R u65 Z26 65)⟩,⟨Z969,Z4458,Z7659,Z969⟩,⟨(R Z1893 u33 33),(R Z5258 u96 96),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2550 49),Z5775,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z271,Z3639,Z7002,Z271⟩,⟨(R Z1180 u88 88),Z4672,Z7813,(R Z1180 u88 88)⟩,⟨Z2048,(R (R Z5366 u86 86) u96 96),Z2048,Z2048⟩,⟨Z2765,Z6052,Z2765,Z2765⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3873,(R Z7163 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1366,(R (R Z4816 u72 72) u90 90),Z1366,Z1366⟩,⟨Z2214,Z5467,Z2214,Z2214⟩,⟨Z2990,(R Z6274 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z741 15),(R Z4220 u102 102),Z7344,(R u15 Z741 15)⟩,⟨Z1515,(R Z5085 u86 86),Z1515,Z1515⟩,⟨Z2377,(R Z5653 u96 96),Z2377,Z2377⟩,⟨Z3196,Z6668,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z6899,(R u1 Z43 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4520 u96 96) u102 102),Z7683,(R (R Z1017 u68 68) u88 88)⟩,⟨(R u34 Z1931 34),(R Z5278 u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z5801 u102 102),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3690,(R Z7022 u108 108),(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),Z4724,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2084,(R (R Z5382 u86 86) u102 102),Z2084,Z2084⟩,⟨(R (R Z2804 u86 86) u102 102),Z6094,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z631 15),(R Z3990 u72 72),Z7196,(R u15 Z631 15)⟩,⟨Z1398,(R (R Z4855 u72 72) u96 96),Z1398,Z1398⟩,⟨Z2250,(R (R Z5523 u90 90) u102 102),Z2250,Z2250⟩,⟨(R u63 Z3023 63),Z6406,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z758,(R Z4274 u86 86),(R Z7439 u108 108),Z758⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5137,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5708 u96 96) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3223,(R Z6716 u68 68),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,(R Z6927 u108 108),(R u65 Z129 65)⟩,⟨Z1075,Z4576,Z7721,Z1075⟩,⟨Z1999,(R Z5319 u86 86),Z1999,Z1999⟩,⟨(R u116 Z2687 116),Z5848,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3741,Z7052,(R u1 Z426 1)⟩,⟨Z1274,(R Z4781 u72 72),Z1274,Z1274⟩,⟨Z2139,(R Z5402 u86 86),Z2139,Z2139⟩,⟨Z2859,Z6170,Z2859,Z2859⟩⟩,⟨⟨Z692,(R Z4036 u72 72),(R Z7233 u108 108),Z692⟩,⟨Z1464,(R Z4879 u72 72),Z1464,Z1464⟩,⟨Z2319,(R (R Z5554 u90 90) u102 102),Z2319,Z2319⟩,⟨Z3087,Z6497,Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4316 u90 90),Z7577,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5725 u96 96),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R u127 Z3257 127),(R Z6753 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3591,Z6974,(R u65 Z225 65)⟩,⟨(R u24 Z1092 24),(R Z4620 u102 102),(R Z7782 u108 108),(R u24 Z1092 24)⟩,⟨Z2032,(R (R Z5341 u86 86) u96 96),Z2032,Z2032⟩,⟨(R u49 Z2712 49),(R Z6004 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3826,Z7121,(R Z483 u12 12)⟩,⟨Z1299,(R (R Z4797 u72 72) u86 86),Z1299,Z1299⟩,⟨Z2169,(R Z5428 u90 90),Z2169,Z2169⟩,⟨(R u113 Z2947 113),(R Z6216 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z713,Z4158,Z7264,Z713⟩,⟨Z1499,(R Z4902 u72 72),Z1499,Z1499⟩,⟨Z2354,(R Z5601 u96 96),Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R Z6610 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z936,(R Z4396 u90 90),(R Z7625 u108 108),Z936⟩,⟨Z1818,(R Z5205 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2529 113),(R Z5753 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z6817 u68 68),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R Z6827 u68 68),(R u1 Z8 1)⟩,⟨Z948,(R Z4420 u90 90),Z7635,Z948⟩,⟨Z1825,Z5215,Z1825,Z1825⟩,⟨(R u113 Z2534 113),(R Z5758 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z6980,(R u65 Z237 65)⟩,⟨Z1129,Z4634,Z7797,Z1129⟩,⟨Z2037,(R Z5351 u86 86),Z2037,Z2037⟩,⟨(R u113 Z2731 113),(R Z6022 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z492,Z3842,Z7137,Z492⟩,⟨Z1304,(R Z4803 u72 72),Z1304,Z1304⟩,⟨(R Z2185 u108 108),Z5447,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2958 113),Z6230,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z718,Z4168,Z7276,Z718⟩,⟨Z1504,(R (R Z5074 u86 86) u90 90),Z1504,Z1504⟩,⟨Z2359,(R Z5608 u102 102),Z2359,Z2359⟩,⟨(R u127 Z3163 127),Z6624,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3403,(R Z6870 u68 68),(R u65 Z31 65)⟩,⟨(R u24 Z975 24),(R Z4478 u102 102),Z7666,(R u24 Z975 24)⟩,⟨Z1917,(R Z5264 u96 96),Z1917,Z1917⟩,⟨(R u113 Z2572 113),Z5783,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3661,Z7009,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1186 24),Z4688,(R Z7826 u108 108),(R u24 Z1186 24)⟩,⟨Z2061,(R (R Z5371 u86 86) u96 96),Z2061,Z2061⟩,⟨Z2775,Z6066,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z594 76),Z3879,Z7176,(R u76 Z594 76)⟩,⟨Z1376,(R Z4828 u72 72),Z1376,Z1376⟩,⟨Z2235,Z5503,Z2235,Z2235⟩,⟨Z3003,Z6290,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z746 79),Z4244,Z7371,(R u79 Z746 79)⟩,⟨Z1520,(R Z5102 u90 90),Z1520,Z1520⟩,⟨Z2386,(R Z5659 u96 96),Z2386,Z2386⟩,⟨Z3202,(R Z6682 u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z6906,(R u65 Z69 65)⟩,⟨Z1045,(R Z4538 u96 96),Z7703,Z1045⟩,⟨Z1940,Z5294,Z1940,Z1940⟩,⟨(R u113 Z2635 113),(R Z5809 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3716,(R Z7030 u108 108),(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),(R Z4765 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2110,(R (R Z5387 u86 86) u102 102),Z2110,Z2110⟩,⟨(R u63 Z2826 63),Z6106,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4008 u72 72) u96 96),Z7218,(R u79 Z648 79)⟩,⟨Z1407,(R Z4860 u72 72),Z1407,Z1407⟩,⟨(R Z2264 u12 12),(R (R Z5535 u90 90) u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3049 127),(R Z6430 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4292 u86 86),Z7460,(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5148 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5713 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3229 u128 128),(R (R Z6726 u68 68) u108 108),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3553,Z6940,(R Z163 u12 12)⟩,⟨Z1081,(R Z4592 u102 102),Z7728,Z1081⟩,⟨Z2007,(R Z5325 u86 86),Z2007,Z2007⟩,⟨(R u116 Z2692 116),(R Z5935 u108 108),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3761,Z7095,(R u65 Z441 65)⟩,⟨Z1287,(R (R Z4786 u72 72) u86 86),Z1287,Z1287⟩,⟨(R u34 Z2145 34),(R Z5409 u86 86),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2888,Z6184,Z2888,Z2888⟩⟩,⟨⟨Z697,Z4124,Z7241,Z697⟩,⟨Z1478,(R Z4886 u72 72),Z1478,Z1478⟩,⟨Z2342,(R Z5567 u90 90),Z2342,Z2342⟩,⟨(R Z3096 u52 52),(R Z6516 u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z886,Z4344,Z7586,Z886⟩,⟨(R Z1788 u33 33),(R (R Z5194 u86 86) u90 90),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2510 49),(R Z5735 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R Z6763 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R (R Z6834 u68 68) u108 108),(R u65 Z19 65)⟩,⟨Z952,(R Z4436 u102 102),Z7639,Z952⟩,⟨(R u34 Z1833 34),(R (R Z5224 u90 90) u96 96),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2538 113),Z5764,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z247,Z3618,Z6985,Z247⟩,⟨Z1167,Z4644,Z7802,Z1167⟩,⟨Z2041,(R Z5358 u86 86),Z2041,Z2041⟩,⟨(R u113 Z2739 113),Z6032,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z503,Z3858,Z7151,Z503⟩,⟨Z1308,(R Z4808 u72 72),Z1308,Z1308⟩,⟨Z2189,(R Z5458 u96 96),Z2189,Z2189⟩,⟨Z2978,Z6244,Z2978,Z2978⟩⟩,⟨⟨Z722,Z4184,Z7282,Z722⟩,⟨Z1508,(R Z5078 u86 86),Z1508,Z1508⟩,⟨Z2363,Z5613,Z2363,Z2363⟩,⟨Z3175,(R Z6636 u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,Z6886,(R u1 Z36 1)⟩,⟨(R u24 Z982 24),Z4490,Z7672,(R u24 Z982 24)⟩,⟨(R Z1922 u102 102),(R Z5268 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2606 49),(R Z5791 u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z300,Z3675,Z7014,Z300⟩,⟨(R u24 Z1190 24),Z4700,(R Z7835 u108 108),(R u24 Z1190 24)⟩,⟨(R Z2077 u102 102),(R Z5375 u86 86),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2779,Z6074,Z2779,Z2779⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3883,Z7186,(R (R u76 Z614 76) u108 108)⟩,⟨Z1389,(R Z4842 u72 72),Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R (R Z5510 u90 90) u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3013 u90 90),(R Z6330 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4256 u86 86),Z7422,(R u79 Z750 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5106 u90 90) u102 102),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R Z2395 u102 102),Z5666,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3210,Z6694,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z6911,(R u1 Z92 1)⟩,⟨Z1064,(R Z4548 u96 96),Z7708,Z1064⟩,⟨Z1944,Z5308,Z1944,Z1944⟩,⟨(R u116 Z2680 116),(R Z5813 u102 102),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u24 Z372 24),Z3724,Z7041,(R u24 Z372 24)⟩,⟨Z1236,(R (R Z4773 u72 72) u96 96),Z1236,Z1236⟩,⟨Z2130,(R Z5394 u86 86),Z2130,Z2130⟩,⟨(R u127 Z2841 127),Z6148,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4018 u72 72),Z7225,(R u79 Z660 79)⟩,⟨(R u76 Z1428 76),(R Z4865 u72 72),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2303,(R (R Z5541 u90 90) u96 96),Z2303,Z2303⟩,⟨(R u127 Z3057 127),Z6442,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4300 u86 86),Z7478,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2465,(R (R Z5718 u96 96) u102 102),Z2465,Z2465⟩,⟨(R u63 Z3238 63),(R Z6739 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3566,Z6960,(R Z167 u12 12)⟩,⟨Z1085,(R Z4600 u102 102),Z7770,Z1085⟩,⟨Z2024,(R (R (R Z5329 u86 86) u90 90) u96 96),Z2024,Z2024⟩,⟨(R u116 Z2696 116),(R Z5964 u68 68),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3765,Z7101,(R u65 Z450 65)⟩,⟨Z1292,(R (R (R Z4790 u72 72) u86 86) u102 102),Z1292,Z1292⟩,⟨(R u34 Z2150 34),(R Z5415 u86 86),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2912,Z6200,Z2912,Z2912⟩⟩,⟨⟨Z705,(R Z4136 u90 90),Z7246,Z705⟩,⟨Z1482,(R Z4894 u72 72),Z1482,Z1482⟩,⟨Z2347,(R Z5572 u90 90),Z2347,Z2347⟩,⟨(R u116 Z3106 116),Z6532,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z4360,(R Z7600 u108 108),(R (R Z912 u86 86) u90 90)⟩,⟨Z1799,(R Z5198 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2518 49),(R Z5740 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R (R Z6774 u68 68) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R Z6849 u68 68),(R u65 Z23 65)⟩,⟨Z965,Z4448,Z7653,Z965⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5236 u96 96),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5772,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨Z267,Z3633,Z6990,Z267⟩,⟨(R Z1176 u88 88),Z4660,(R Z7808 u108 108),(R Z1176 u88 88)⟩,⟨Z2045,(R (R Z5363 u86 86) u96 96),Z2045,Z2045⟩,⟨Z2750,Z6042,Z2750,Z2750⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3864,Z7159,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,(R Z4812 u72 72),Z1341,Z1341⟩,⟨Z2198,(R Z5462 u96 96),Z2198,Z2198⟩,⟨Z2986,Z6260,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z728 15),Z4204,Z7288,(R u15 Z728 15)⟩,⟨Z1512,(R Z5082 u86 86),Z1512,Z1512⟩,⟨Z2367,Z5636,Z2367,Z2367⟩,⟨Z3188,Z6651,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,Z6893,(R u1 Z40 1)⟩,⟨(R u116 Z1000 116),Z4508,(R Z7678 u108 108),(R u116 Z1000 116)⟩,⟨Z1928,Z5272,Z1928,Z1928⟩,⟨(R u49 Z2610 49),(R Z5798 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3684,Z7018,(R u15 Z318 15)⟩,⟨(R u24 Z1194 24),Z4712,(R Z7844 u108 108),(R u24 Z1194 24)⟩,⟨(R Z2081 u72 72),(R Z5379 u86 86),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z2801 u86 86),(R Z6084 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z618,(R Z3984 u72 72),Z7193,Z618⟩,⟨Z1394,(R (R Z4852 u72 72) u96 96),Z1394,Z1394⟩,⟨Z2245,(R Z5520 u90 90),Z2245,Z2245⟩,⟨(R Z3017 u90 90),Z6342,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4269 u86 86) u96 96),Z7435,(R u79 Z754 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5118 u102 102),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R Z2399 u102 102),Z5688,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3220,Z6710,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z6916,(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),Z4564,Z7716,(R Z1071 u86 86)⟩,⟨Z1989,(R (R Z5316 u86 86) u96 96),Z1989,Z1989⟩,⟨(R u116 Z2684 116),Z5839,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3735,Z7047,(R u1 Z415 1)⟩,⟨Z1259,(R Z4777 u72 72),Z1259,Z1259⟩,⟨Z2135,(R Z5399 u86 86),Z2135,Z2135⟩,⟨(R u127 Z2850 127),Z6164,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z689,(R Z4028 u72 72),Z7230,Z689⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z4872 u72 72) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2316,(R Z5547 u90 90),Z2316,Z2316⟩,⟨Z3068,(R Z6474 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4308 u86 86),Z7570,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5163 u102 102),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2478,(R (R Z5722 u96 96) u102 102),Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R Z6749 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3579,Z6970,(R u1 Z206 1)⟩,⟨(R u24 Z1089 24),(R Z4608 u102 102),(R Z7777 u108 108),(R u24 Z1089 24)⟩,⟨Z2029,(R (R Z5337 u86 86) u90 90),Z2029,Z2029⟩,⟨Z2700,(R Z5982 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z478,Z3813,Z7111,Z478⟩,⟨Z1296,(R (R Z4794 u72 72) u86 86),Z1296,Z1296⟩,⟨Z2155,(R Z5419 u90 90),Z2155,Z2155⟩,⟨(R u113 Z2940 113),Z6210,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z710,Z4152,Z7259,Z710⟩,⟨Z1495,(R Z4899 u72 72),Z1495,Z1495⟩,⟨Z2351,(R Z5585 u90 90),Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6588,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z922,(R Z4384 u90 90),(R Z7613 u108 108),Z922⟩,⟨Z1814,(R Z5202 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2526 113),(R Z5747 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z6809 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R Z6861 u68 68),(R u65 Z27 65)⟩,⟨Z970,Z4464,Z7660,Z970⟩,⟨(R Z1894 u33 33),(R (R Z5259 u96 96) u102 102),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5776,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨Z272,Z3641,Z7003,Z272⟩,⟨Z1181,Z4676,Z7817,Z1181⟩,⟨Z2049,(R (R Z5367 u86 86) u96 96),Z2049,Z2049⟩,⟨Z2767,Z6054,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z551 79),Z3874,(R Z7165 u108 108),(R u79 Z551 79)⟩,⟨Z1369,(R (R Z4819 u72 72) u90 90),Z1369,Z1369⟩,⟨Z2215,Z5470,Z2215,Z2215⟩,⟨Z2992,(R Z6276 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z742 79),Z4228,Z7347,(R u79 Z742 79)⟩,⟨Z1516,(R Z5086 u86 86),Z1516,Z1516⟩,⟨Z2378,(R (R Z5654 u96 96) u102 102),Z2378,Z2378⟩,⟨Z3197,Z6669,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3463,Z6900,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1023,(R Z4524 u96 96),Z7687,Z1023⟩,⟨Z1934,(R Z5280 u102 102),Z1934,Z1934⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z5802 u102 102),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3691,Z7025,(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),Z4728,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2104 u33 33),(R (R Z5383 u86 86) u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6096,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z634 15),(R Z3992 u72 72),(R Z7197 u108 108),(R u15 Z634 15)⟩,⟨Z1399,(R (R Z4856 u72 72) u96 96),Z1399,Z1399⟩,⟨Z2253,(R Z5525 u90 90),Z2253,Z2253⟩,⟨(R u63 Z3024 63),Z6408,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4276 u86 86),Z7442,(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5138 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5709 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3224 u128 128),(R Z6719 u68 68),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,Z6934,(R u65 Z130 65)⟩,⟨(R u24 Z1077 24),Z4580,Z7722,(R u24 Z1077 24)⟩,⟨Z2001,(R Z5320 u86 86),Z2001,Z2001⟩,⟨(R u116 Z2688 116),Z5849,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z429,Z3756,Z7067,Z429⟩,⟨(R Z1282 u90 90),(R Z4782 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2140,(R Z5404 u86 86),Z2140,Z2140⟩,⟨(R u24 Z2874 24),Z6172,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z693,(R Z4038 u72 72),Z7236,Z693⟩,⟨Z1465,(R Z4880 u72 72),Z1465,Z1465⟩,⟨Z2326,(R (R Z5555 u90 90) u102 102),Z2326,Z2326⟩,⟨(R Z3092 u52 52),Z6500,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4326 u96 96),Z7580,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1770,Z5178,Z1770,Z1770⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5728 u96 96),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u127 Z3258 127),(R Z6755 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3593,Z6975,(R u65 Z226 65)⟩,⟨Z1093,Z4622,Z7786,Z1093⟩,⟨Z2033,(R Z5342 u86 86),Z2033,Z2033⟩,⟨(R u49 Z2713 49),(R Z6008 u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z484,Z3828,Z7122,Z484⟩,⟨Z1300,(R (R Z4798 u72 72) u86 86),Z1300,Z1300⟩,⟨Z2172,(R Z5430 u90 90),Z2172,Z2172⟩,⟨(R u113 Z2952 113),Z6218,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z714,Z4160,Z7266,Z714⟩,⟨Z1500,(R Z5057 u86 86),Z1500,Z1500⟩,⟨Z2355,(R Z5602 u96 96),Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R Z6612 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z937,(R Z4400 u90 90),(R Z7626 u108 108),Z937⟩,⟨(R u34 Z1819 34),(R Z5206 u86 86),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2530 113),(R Z5754 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z6818 u68 68),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34469 ok34469)
