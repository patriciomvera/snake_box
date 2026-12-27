import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37394 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457325) (lf 7453367414664683094076) (lf 155655)) (node (lf 10805813393) (lf 113260972589096) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 105015306240048) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 828743699055116308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 756683911430455428) (lf 3441009) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 954858784151896110) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 122608834707526) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 909820588183601188) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170764) (lf 14362894422) (lf 87970662170764) (lf 87970662170764)) (node (lf 4094058517) (lf 1008926169741606984) (lf 4094058517) (lf 4094058517)) (node (lf 15034138836) (lf 891787497708060680) (lf 15034138836) (lf 15034138836)) (node (lf 17249018101) (lf 9002812839971183280166) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698373275) (lf 954855485616750616) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 1004411578487455764) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843297) (lf 828739301008605196) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 891816085010481200) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 1098981670956695612) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 8855446054063609479208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 1004406082942500914) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461608) (lf 9002812830075578630164) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 9150666024534118629430) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1044957723861254236) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 882803388063301668) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161436819) (lf 79167790186512) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 1004400582565707784) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 882780299124572168) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 1044926379995037734) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 14362001432) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 105015306240036) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 7453313345080875483148) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281824) (lf 990902974870536240) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 9002956971651933814852) (lf 13221601413)) (node (lf 22542605918217) (lf 113254932742188) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 1004406083345154104) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517093) (lf 9002857866071852417044) (lf 16980517093) (lf 16980517093))) (node (node (lf 79174300680324) (lf 10940022812) (lf 79174300680324) (lf 79174300680324)) (node (lf 8781505959233624260750) (lf 116562057658446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916693) (lf 9002641686692668473352) (lf 14295916693) (lf 14295916693)) (node (lf 2023543) (lf 103359462211620) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 79169669398544) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1004400582834143244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 6936642381429482881036) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598973) (lf 828755795293700138) (lf 16980598973) (lf 16980598973))) (node (node (lf 8117414157133615939724) (lf 10469343260) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 122609640030244) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 8560172032700990390284) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 882803388868755506) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 9003002015344788996178) (lf 13355901063)) (node (lf 57727649128457) (lf 1117012562409111596) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465169) (lf 1004411581171810364) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 8560280123490093989908) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 138549404860460) (lf 13892706439) (lf 13892706439)) (node (lf 3959873587) (lf 123159932829786) (lf 3959873587) (lf 3959873587)) (node (lf 12617996332616565440534) (lf 1044909887320260616) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577650871) (lf 1044946171204288548) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 136349106503696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136351858475176) (lf 122605478903828) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053717661) (lf 1044912086343516172) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007735) (lf 1098971775352045610) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 1116978477548503068) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 1004418176765280294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 81369229459476) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 882806687403638840) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 9002893916859104002108) (lf 1204357)) (node (lf 303139) (lf 123156577386536) (lf 303139) (lf 303139)) (node (lf 12101532530700077006856) (lf 105015977410608) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 108807751456828358694338600) (lf 81369229557780) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 7896161322331974303790) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953392339) (lf 1099000917913403462) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 101158828245028) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (node (lf 7852154901) (lf 8855446078252865290324) (lf 7852154901) (lf 7852154901)) (node (lf 16644833492) (lf 1044909887320358920) (lf 16644833492) (lf 16644833492)) (node (lf 16712114361) (lf 8560118003799113007142) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237020685) (lf 4832198680) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 122605479264276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 909804095509233676) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 1044938474622779440) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 9003056046445689634876) (lf 2483101701)) (node (lf 100616656707719) (lf 12214255660) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738821) (lf 1004411580500721714) (lf 6241738821) (lf 6241738821)) (node (lf 1925227) (lf 7453313349478921994260) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 630578717038575624) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 1044932977064558628) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46731190542357) (lf 85771570872336) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 105012487913480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 8560181037701221892104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 846770192460939306) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 16643981336) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150198940) (lf 105015977410596) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876131) (lf 9002839847275296391180) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 127550328799280) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 909835981749305414) (lf 1006706695)) (node (lf 57727649128487) (lf 136347495497772) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 1004411580903374904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16913400042) (lf 8117450179329202356244) (lf 16913400042) (lf 16913400042))) (node (node (lf 3154255887) (lf 95668450738220) (lf 3154255887) (lf 3154255887)) (node (lf 26941189333009) (lf 138552290541646) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832804037) (lf 6789068426640514777096) (lf 14832804037) (lf 14832804037)) (node (lf 8121147447) (lf 1098981670956531748) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 1080943082922672144) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1004410478438940684) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 9002677717688710758412) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719037) (lf 7453331375972059414570) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270359) (lf 1116978477548273692) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 134153237332004) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 7748542315054057996300) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 990889780731052082) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 1135030259721961516) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192783) (lf 1098983325056270396) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 91262686642212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361882121) (lf 12215148598) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 131956428636256) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134423) (lf 747672310303211528) (lf 14430134423) (lf 14430134423)) (node (lf 66528306077753) (lf 990907372917112868) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 1008885487811231760) (lf 1269787) (lf 1269787)) (node (lf 16644513960) (lf 1004396185324437524) (lf 16644513960) (lf 16644513960)) (node (lf 1135030266232520860) (lf 747674509326467084) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 97861903990832) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 9150666010240467468316) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 1099000915765919782) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 1098959680723779604) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 9002893914660080746552) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 9002902924058358759484) (lf 1204359)) (node (lf 1400995) (lf 927833887450136616) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 12818448432) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404841) (lf 1098959680723877908) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033385995) (lf 3375481) (lf 5033385995) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 116560447045686) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133604958691475) (lf 1044957722653294666) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880243) (lf 111055640854564) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 3825508373) (lf 1004379691844468744) (lf 3825508373) (lf 3825508373)) (node (lf 67626206978123) (lf 7231952413996934955016) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712016057) (lf 7453367402570055188518) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127537679366701088780) (lf 11677319192) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 1044940126843371540) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 1044912086343614476) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 107757508788272) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 9002902928456405270596) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 13825065004) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436383245) (lf 945860937054306354) (lf 5436383245) (lf 5436383245)) (node (lf 1925323) (lf 8560117993903508357140) (lf 1925323) (lf 1925323))) (node (node (lf 1946296333) (lf 89619861536784) (lf 1946296333) (lf 1946296333)) (node (lf 96218744414351) (lf 8043735281518988918842) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 6567671468958578475016) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 891813885987192868) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670547) (lf 756683905188560912) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 1004384090159480844) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 1044909887320621064) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 93463857463338) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121508719763613) (lf 981901273039798296) (lf 121508719763613) (lf 121508719763613)) (node (lf 516155) (lf 108864469516324) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 846753701128798220) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 1098999263142838320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 8560280150977884684358) (lf 4765048839)) (node (lf 31339370061861) (lf 1117005965339246636) (lf 31339370061861) (lf 31339370061861)) (node (lf 1071978770998051014) (lf 945860937456959544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 8560181044298291658772) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 10939334700) (lf 5301985295) (lf 5301985295)) (node (lf 62125695672361) (lf 131955623329876) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295802005) (lf 765686706262540296) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 945863679390810148) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 9150404794865009737744) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 122604942393356) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 801717702841630732) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549853) (lf 9002857878166480322602) (lf 16980549853) (lf 16980549853))) (node (node (lf 188431) (lf 113260167282716) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 1004400584578973734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1044912086343876620) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 9003056040948131495986) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127555698237606) (lf 113261375242286) (lf 127555698237606) (lf 127555698237606)) (node (lf 7583965257) (lf 122608700489796) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 909818389160312868) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82209907429036952849072140) (lf 589859) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089971177395601554) (lf 138554572243056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164807) (lf 7231889363602151653384) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710125199416) (lf 765703199339659302) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361555) (lf 8855446040869469945872) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 1004400583371014164) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 6936741460621285212172) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 882806686598234160) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 954855485616783400) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120453701) (lf 860290894329774122) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 7748380189865518874644) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 8117477220718175928376) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 9002920938456868274236) (lf 1335435)) (node (lf 1368103) (lf 1080956277062434856) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 134155384815664) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835899561) (lf 7305712375291212873748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 136351656640566) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043744303020015894674) (lf 127558314950736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056519836713138) (lf 127550328537124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 123156241842248) (lf 12013723795) (lf 12013723795)) (node (lf 7852236837) (lf 1004393985495842824) (lf 7852236837) (lf 7852236837)) (node (lf 138003542139091) (lf 7305757404690416893960) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 9002893904764476096550) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 1080963973643681816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 122606686879780) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 9002812825677532119052) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 1098986069003108400) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 1044942872669454404) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 15033172012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052440094292082700) (lf 1044940128856637490) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16846250187) (lf 7453331363877431509012) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 13086588952) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 15033172040) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509764628) (lf 7305541231908302716936) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135043461982863572) (lf 1098979471933243428) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 116558702747794) (lf 8264898028930557345808) (lf 116558702747794) (lf 116558702747794)) (node (lf 135801968418983) (lf 860280996711710732) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869853) (lf 666609713080860684) (lf 6241869853) (lf 6241869853)) (node (lf 16980599029) (lf 6936777505910978658346) (lf 16980599029) (lf 16980599029))) (node (node (lf 121508719730829) (lf 92369446043676) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564855) (lf 5369225252) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 7305793435686459179020) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 9002839868166017318962) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 1044946171204337738) (lf 13355786375)) (node (lf 57728185999397) (lf 1135023662652096556) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 1098983324787834936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1044916484390387732) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 117658683621420) (lf 13892722831) (lf 13892722831)) (node (lf 91882494582086001678942224) (lf 123159664394326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134704470204565) (lf 846751500763168776) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 108857020432420) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 117657408552976) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 1044957718492545036) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 891789696731217932) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 891806190077001770) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319055) (lf 131951865233436) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 1004410480183771174) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 828743699055018004) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 8560136028093227171896) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 127555698237576) (lf 123156980039726) (lf 127555698237576) (lf 127555698237576)) (node (lf 7583965201) (lf 1098986074036666436) (lf 7583965201) (lf 7583965201)) (node (lf 16175194345) (lf 828755793682972708) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520417976457) (lf 13825761358) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825623077) (lf 1080977167783411784) (lf 3825623077) (lf 3825623077)) (node (lf 16711868629) (lf 801715503818473480) (lf 16711868629) (lf 16711868629)) (node (lf 16712130793) (lf 91264834207782) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627475) (lf 1116978477548142616) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393243) (lf 1004406080929234964) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843423) (lf 8117333081340843999244) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 990893079265738800) (lf 2023663) (lf 2023663))) (node (node (lf 6509830173) (lf 7822203205952626606120) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453641) (lf 1004413778987139114) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 765693305882492948) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424553) (lf 1098979471933440056) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 882808886426894396) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 116559507521576) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874249) (lf 122607492284464) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 846758097833033748) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 92368171745412) (lf 3457393) (lf 92368171745412) (lf 92368171745412)) (node (lf 90068884532266470469812234) (lf 1116988373153153070) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 1004418178912763974) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 93463857414180) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 14631067738) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852236851) (lf 1080987063388209224) (lf 7852236851) (lf 7852236851)) (node (lf 136354475983060) (lf 909801896485978120) (lf 136354475983060) (lf 136354475983060)) (node (lf 141303956283577) (lf 7231952430489609371686) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 1080956277062172696) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 909832138022010900) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695248) (lf 846753699786522636) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1827007) (lf 909830483788398640) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1089541) (lf 3293509) (lf 8560235109484052758588) (lf 1089541)) (node (lf 100617059377319) (lf 11677319212) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432453) (lf 882810542271004722) (lf 5436432453) (lf 5436432453)) (node (lf 1117020816129425576) (lf 6936804515414115024916) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350157) (lf 12482838586) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995625029) (lf 1098999268176199772) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 891810587452260388) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 9663873040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 860288693024784392) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 8560172030501967134728) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 1098969576328790054) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 14630469656) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 122607492284452) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 828739302619283468) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1044946171204288560) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 8560280149878373056580) (lf 13221666949)) (node (lf 57727112241189) (lf 119852807815212) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 882810542673657912) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554573144292) (lf 7305793440084505690132) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 85771571798154) (lf 13087506460) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941189365801) (lf 123159127523406) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206611) (lf 666607514057605128) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147507) (lf 945859281344233508) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910035) (lf 927820693310373904) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 860288693293219852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 7231790286609372577804) (lf 8389402717) (lf 8389402717)) (node (lf 139105067049149) (lf 9002839863767970807850) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414155484147122316) (lf 85766739165212) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 120959097602084) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 891789697402585100) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 9002893911361545863218) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 9003056058540317540434) (lf 13356032135)) (node (lf 57728185999369) (lf 1135026961187029036) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 1004413780195098684) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 9003001981259928535060) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 138551552344108) (lf 13892968591) (lf 13892968591)) (node (lf 3959840787) (lf 131956025983066) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248573974) (lf 1098953083654012936) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 120952453726244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428896601853558792) (lf 138548129792016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16644513974) (lf 860278798225293332) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232520916) (lf 1098955282677268492) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974959) (lf 828760191729549360) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 8855392004271011168284) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 1004423674323501094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 945837291111481364) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 7748515317645549535288) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 891816085681651772) (lf 1335429)) (node (lf 319523) (lf 131952670539816) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 107764957872176) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 945837291111579668) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422562) (lf 8043735274921919152174) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605092925651) (lf 111063492853834) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662547) (lf 103358119936036) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 16107044899) (lf 5570207763) (lf 5570207763)) (node (lf 4094107685) (lf 14965792804) (lf 4094107685) (lf 4094107685)) (node (lf 1794139) (lf 1098953083654111240) (lf 1794139) (lf 1794139)) (node (lf 17249018089) (lf 9002839861568947552294) (lf 17249018089) (lf 17249018089))) (node (node (lf 51131384569877) (lf 113254932512792) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 945860935041040404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450596896) (lf 76971183046668) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067569) (lf 1098981670956531760) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 7453376426261984362564) (lf 4630585349)) (node (lf 127005875314855) (lf 100060390408236) (lf 127005875314855) (lf 127005875314855)) (node (lf 5033730061) (lf 909832140035276850) (lf 5033730061) (lf 5033730061)) (node (lf 7181262891) (lf 828743700665794580) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740152582155) (lf 3383707) (lf 24740152582155) (lf 24740152582155)) (node (lf 26941189349415) (lf 131953878499386) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 6124949611188743929864) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 1098976173398310948) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704458261) (lf 702640711539064848) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957927) (lf 1098983321566609416) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 909801896888844296) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 882798990016774186) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 16912449560) (lf 121506840682645) (lf 121506840682645)) (node (lf 138551150198940) (lf 122608163455012) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925351) (lf 7231970430594467725324) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 134148203872304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 8117477228414757322822) (lf 1543577607)) (node (lf 31338833174537) (lf 138546787188780) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 909832140437930040) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913350884) (lf 8560172037099036901396) (lf 16913350884) (lf 16913350884))) (node (node (lf 5301739535) (lf 107214061027372) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688745) (lf 117661971955796) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443482325) (lf 6936642379230459625480) (lf 16443482325) (lf 16443482325)) (node (lf 7986896951) (lf 891820483057057828) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 1116971880478507024) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 1004411577950584844) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 747674506507878412) (lf 6241820701) (lf 6241820701)) (node (lf 17249050845) (lf 846770193803214890) (lf 17249050845) (lf 17249050845))) (node (node (lf 270351) (lf 95667980976156) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 134155384815652) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 8117477196528920117260) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 1098976173398556722) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 1135043453861691436) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 1099000917242314812) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 828753594659684388) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398541) (lf 13087719478) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213598867) (lf 136354475212896) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650887) (lf 8560036922513145774088) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 1098993765584617508) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959660571) (lf 1080943082922901520) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 105013292957716) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 8560036924712169029644) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 990889780730806320) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 11274649640) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 105014769352746) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 747678905225494548) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 891813886658396216) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 909830484191166524) (lf 1335431)) (node (lf 1466531) (lf 954855485617012776) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 122609640030256) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835915945) (lf 6789203541226405904404) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5033517067) (lf 3408249) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131685) (lf 117659958689846) (lf 26941055131685) (lf 26941055131685)) (node (lf 133605361377491) (lf 1098989372571549770) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 5369102372) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 16644333688) (lf 10403094675) (lf 10403094675)) (node (lf 7852204069) (lf 1004384089891045384) (lf 7852204069) (lf 7852204069)) (node (lf 51133398212635) (lf 828737103596027912) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360888) (lf 882796791798988838) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280084) (lf 927837185984806936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 1098983322371915796) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 1098955282677366796) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 945863679390810160) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 909834882237677636) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 14227767340) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241787917) (lf 1004418177570586674) (lf 6241787917) (lf 6241787917)) (node (lf 1925291) (lf 9002839851673342902292) (lf 1925291) (lf 1925291))) (node (node (lf 3020038157) (lf 10939924496) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971431) (lf 13825065032) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 6789032397843495747592) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 101160438923300) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670533) (lf 92368640737296) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 105012755988492) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 1098953083654373384) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 1044928579018031146) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 1008922871206674456) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 122608834625572) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 8117414146134136815628) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1099005860212703280) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9003056051943247773766) (lf 9597689991)) (node (lf 26940786647049) (lf 1135020364117164076) (lf 26940786647049) (lf 26940786647049)) (node (lf 999912930287337614) (lf 1004418177973239864) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 9002902902068126203924) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 13086818348) (lf 9731956875) (lf 9731956875)) (node (lf 62125695672337) (lf 136353669906516) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443416725) (lf 74770012209160) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 990899676335603748) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 9664266256) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136281) (lf 1004418175020449804) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 828739301008506892) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549821) (lf 7305793452179133595690) (lf 16980549821) (lf 16980549821))) (node (node (lf 86441664369572614215221262) (lf 116558702215196) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125358554259650) (lf 860288695038050342) (lf 125358554259650) (lf 125358554259650)) (node (lf 2007269) (lf 1098955282677628940) (lf 2007269) (lf 2007269)) (node (lf 3522841) (lf 7231970454783723536440) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127554691580040) (lf 116559910174766) (lf 127554691580040) (lf 127554691580040)) (node (lf 5436416017) (lf 1004423676336767044) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132323209296) (lf 91264834125860) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82209907429036952849072136) (lf 1335368) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089973376418857106) (lf 138555109113976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116066455) (lf 7305676339897124077576) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 6936741474914936373286) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 85764859985944) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393267) (lf 860288693830090772) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 7231889365801174908940) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 891813885987192880) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 963862685005742120) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 882810541734133802) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 9002758786880050085908) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 945857082321141816) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 945859281344397372) (lf 1597579)) (node (lf 30239724216359) (lf 8265069178910537269288) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 860288695843356722) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 801722102901522452) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 138550679928886) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929188018558074372242) (lf 1098993770618060882) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 134148203610148) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 131952334995528) (lf 14161207443) (lf 14161207443)) (node (lf 7852236821) (lf 105012487651336) (lf 7852236821) (lf 7852236821)) (node (lf 138003542139083) (lf 846751502105542664) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 909818389563260966) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 589848) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 105014769303588) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 6936804511016068513804) (lf 843843) (lf 843843)) (node (lf 17249018097) (lf 108857020432432) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 1098986069003206724) (lf 10000343173)) (node (lf 1384489) (lf 16107044908) (lf 1384489) (lf 1384489)) (node (lf 1495245659191197708) (lf 1098983324385181746) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16846250155) (lf 846758099175309332) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720901) (lf 1335320) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 16107044936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804051) (lf 7453115184498247565320) (lf 14832804051) (lf 14832804051)) (node (lf 1117027414004498644) (lf 882808885621522468) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 8855193839290336739344) (lf 116558232961156) (lf 116558232961156)) (node (lf 135801968418967) (lf 105012756086796) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605853) (lf 6272559594774731063308) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 9002812842170206535722) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6936696433977169445004) (lf 756690504137375772) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 12818448420) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 7453367388276404027404) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 846774591849726002) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 1044956066809086032) (lf 11208351879)) (node (lf 57727112224777) (lf 1117010363385823276) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 1099000916973879352) (lf 5436465225) (lf 5436465225)) (node (lf 16175194319) (lf 1098959680724140052) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 117660831105068) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 131955757547606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002017000365523092) (lf 882780298319003656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 1044943972181000228) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619751945) (lf 119856431841296) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279021593) (lf 1098983321835044876) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218709) (lf 909804095509135372) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056891) (lf 8560181056392919564330) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 136349911810076) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1004411579695415334) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 846758097832935444) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 9002857885863061717048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454789) (lf 3342697) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 131953073193006) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1099000917779185732) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952553) (lf 846770192460890148) (lf 17248952553) (lf 17248952553))) (node (node (lf 720655664502898824) (lf 13826023502) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825623061) (lf 981901273039798344) (lf 3825623061) (lf 3825623061)) (node (lf 16711950551) (lf 828737101985349640) (lf 16711950551) (lf 16711950551)) (node (lf 136905775456441) (lf 1044926379994775590) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111123) (lf 92361929850904) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 882810540257738772) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 8560054939110678544396) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1044936275599491120) (lf 2023647) (lf 2023647))) (node (node (lf 2214797329) (lf 100066832859176) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 105014769614890) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 8117333085738890510356) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 9002956965054864048184) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1106053) (lf 3244337) (lf 8117450201319434911804) (lf 1106053)) (node (lf 15100813457) (lf 117659019165736) (lf 15100813457) (lf 15100813457)) (node (lf 12101424440460528091144) (lf 105015708942384) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751488355205487820840) (lf 882786895388868628) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 92368641532038) (lf 3482023) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816082649227) (lf 7822347324439237607470) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 1004423676470984774) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 1044928579017981988) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662154376) (lf 14631329882) (lf 87970662154376) (lf 87970662154376)) (node (lf 3422855189) (lf 1135043453861691464) (lf 3422855189) (lf 3422855189)) (node (lf 16644751572) (lf 74772159791112) (lf 16644751572) (lf 16644751572)) (node (lf 16712114409) (lf 7305739406784581795878) (lf 16712114409) (lf 16712114409))) (node (node (lf 33537051025429) (lf 1116985074618007576) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029098) (lf 1004413777510744084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600452128) (lf 882782497342357516) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445859000902036996286) (lf 103359462211632) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3342661) (lf 8560280145480326545468) (lf 872488965)) (node (lf 96218610196615) (lf 1116988373152940076) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241787979) (lf 1004410480989077554) (lf 6241787979) (lf 6241787979)) (node (lf 1117024664621465768) (lf 7231952420594004721684) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 113262180548666) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045651) (lf 1099005865245966440) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 97861903990820) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 954842291477086224) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1004406080123928584) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 9002893888271801679880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 9002956955159259398182) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 15033171992) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685099164) (lf 105015708942372) (lf 12685099164) (lf 12685099164)) (node (lf 1990885) (lf 8117396131735627300876) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 115454224498736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3277139) (lf 9003002007648207601732) (lf 882786900221427845)) (node (lf 31339370061863) (lf 123151745351724) (lf 31339370061863) (lf 31339370061863)) (node (lf 100948774286038799349235726) (lf 1004410481391730744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554573144292) (lf 882786896194338836) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 85771370446980) (lf 11275624488) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941189365777) (lf 131955220676686) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330785941) (lf 666607514862911496) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 990895278289027108) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910023) (lf 954842291477250064) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 1004403881369075724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 666609716033650700) (lf 6510321693) (lf 6510321693)) (node (lf 17249050869) (lf 7231970447087142141994) (lf 17249050869) (lf 17249050869))) (node (node (lf 8117414157133615890572) (lf 954848888547016732) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 122610311200804) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 8560181039900245147660) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 9002902918560800620594) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826477860678565896) (lf 1080987063388209196) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 62127843434569) (lf 1004418178241675324) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 9003056024455457079316) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 11678277678) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 136354072559706) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134471) (lf 747672308155727880) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 127550328799268) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598984) (lf 927820693310603280) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858475176) (lf 1004393986301149204) (lf 136351858475176) (lf 136351858475176)) (node (lf 1008927827197329564) (lf 6936723446222775697420) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 846774590507466800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826971) (lf 9150539909450900865052) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 1044957720237375526) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 990873288056274964) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 8117450199120411656248) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8117459208518689669180) (lf 1597573)) (node (lf 352291) (lf 136350717116456) (lf 352291) (lf 352291)) (node (lf 6107553867) (lf 122608834625584) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 990873288056373268) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5033271307) (lf 3309941) (lf 5033271307) (lf 5033271307)) (node (lf 1053937981793255562) (lf 9150539919346505515054) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211795902611) (lf 122609103142986) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662515) (lf 107756703318052) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422773267) (lf 16107462768) (lf 3422773267) (lf 3422773267)) (node (lf 4094107669) (lf 122606687084582) (lf 4094107669) (lf 4094107669)) (node (lf 51133398278219) (lf 9002812823478508863496) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 9002857875967457067046) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569869) (lf 116553870049304) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 1004418175557320724) (lf 1548349) (lf 1548349)) (node (lf 15101304993) (lf 945832893065068556) (lf 15101304993) (lf 15101304993)) (node (lf 8658067553) (lf 891820483057057840) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 891820483728162884) (lf 1409392645)) (node (lf 100617059360903) (lf 12482723884) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738765) (lf 1004413779524010034) (lf 6241738765) (lf 6241738765)) (node (lf 1958123) (lf 7748461254658811691028) (lf 1958123) (lf 1958123))) (node (node (lf 24740152582149) (lf 3408255) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941189316623) (lf 136351925076026) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135158293) (lf 6272523563778688778248) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 846777889042399268) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704491029) (lf 7822122127965194256400) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957911) (lf 1099000913752653832) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 8560199052099731406856) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 891806189405732906) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 113254932742168) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198940) (lf 107764957872164) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 7305757406889440149516) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 990907372917112880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 1044943972181082182) (lf 2617319431)) (node (lf 57728185999399) (lf 1008919572671741996) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 1004413779926663224) (lf 113813078204559) (lf 113813078204559)) (node (lf 16913400036) (lf 9002893894868871446548) (lf 16913400036) (lf 16913400036))) (node (node (lf 5301723147) (lf 1335340) (lf 5301723147) (lf 5301723147)) (node (lf 62125695688721) (lf 119860995244116) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832803989) (lf 9002677715489687502856) (lf 14832803989) (lf 14832803989)) (node (lf 7986798647) (lf 909834881834975268) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 95667175669776) (lf 12282159251) (lf 12282159251)) (node (lf 3825655833) (lf 1004413776973873164) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 765688905285795852) (lf 8389369885) (lf 8389369885)) (node (lf 17249050813) (lf 8117414162626811232298) (lf 17249050813) (lf 17249050813))) (node (node (lf 221207) (lf 102265050841116) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 1004396186532397094) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 9002920912068589207564) (lf 1908965) (lf 1908965)) (node (lf 3424537) (lf 9002956961756329164850) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160329) (lf 100067235512366) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434513) (lf 1004411581708681284) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913489) (lf 846767993437601828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44533509398537) (lf 12483584058) (lf 44533509398537) (lf 44533509398537)) (node (lf 837769598262853778) (lf 138553498501216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430036119) (lf 765686706665242632) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 1098999263142838308) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107144219) (lf 8265069165716397735952) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 122605479002132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232471708) (lf 765688905688498188) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105567) (lf 1098976173398310960) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 92363808931880) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 860285396771553322) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 6789149498030877360148) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 8560181064089500958776) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 8117477222917199183932) (lf 1597575)) (node (lf 3020234789) (lf 981877083783888936) (lf 3020234789) (lf 3020234789)) (node (lf 129207314800843) (lf 127556167467056) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 6936777493816350752788) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350187) (lf 123157516910646) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605092909203) (lf 120959097602128) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 115454224236580) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (node (lf 7852204053) (lf 105012487553032) (lf 7852204053) (lf 7852204053)) (node (lf 104576584825608357357895706) (lf 8560117987306438590472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 7748515307749944885286) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 981880382318559256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 1099000914557960212) (lf 33539064438813) (lf 33539064438813)) (node (lf 827459) (lf 6789203536828359393292) (lf 827459) (lf 827459)) (node (lf 17249050873) (lf 990899676335603760) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 8117477227315245695044) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 14362001452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241689613) (lf 990896933328093234) (lf 6241689613) (lf 6241689613)) (node (lf 16040943819) (lf 7231970434992514236436) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020136461) (lf 13087408144) (lf 3020136461) (lf 3020136461)) (node (lf 131403384971407) (lf 14227767368) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 6936606350433440595976) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 990893079265738788) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85771907383428) (lf 756683907067609104) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669463) (lf 122604942032908) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 8560280116893024223240) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227422780) (lf 1098971775351783466) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506572181645) (lf 1117015860944044056) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 111063492804644) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 8560136003903971360780) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 6936804531906789441586) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 945866977925791818) (lf 10134560903)) (node (lf 57727649128485) (lf 981901273039798316) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998050958) (lf 1004423675531460664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449731119) (lf 9002920916466635718676) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 113260637044780) (lf 9731956871) (lf 9731956871)) (node (lf 62125695639569) (lf 138552693194836) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330671253) (lf 801715503818375176) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 1044942872669356068) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 113259361976336) (lf 14429905047) (lf 14429905047)) (node (lf 3825541145) (lf 990896930777956364) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 846753699786424332) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 882798990822244394) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 119857237147676) (lf 1319067) (lf 1319067)) (node (lf 116561454579844) (lf 1004403883113906214) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876165) (lf 81367081975828) (lf 1876165) (lf 1876165)) (node (lf 3375389) (lf 7305757431078695960632) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 117659421818926) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7584096337) (lf 1044942878508122180) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323012656) (lf 1044926379994693668) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849055752) (lf 589891) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8929061901273685835922) (lf 954876376337989704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 765686708812726280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130805) (lf 828753594659766310) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550643867) (lf 10469212184) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 1004403881905946644) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 7305676342096147333132) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 909828284765110320) (lf 2056415) (lf 2056415))) (node (node (lf 2214830105) (lf 95668786282536) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 891817740988891178) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 765693303735009300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 990893079265935416) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 990895278289190972) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 8855364989270316662824) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053955576127045770) (lf 1004403883919212594) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621465828) (lf 7748434233061047418900) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898317) (lf 963870381587365942) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206032956583854226) (lf 1099000918718709842) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 828760191729549348) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 1080987066810892384) (lf 12013756563) (lf 12013756563)) (node (lf 7852040213) (lf 122604673695752) (lf 7852040213) (lf 7852040213)) (node (lf 121510733373595) (lf 8560136001704948105224) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 8560199068592405823526) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186389) (lf 13825064984) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107757) (lf 122606955348004) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 7231952416195958210572) (lf 843811) (lf 843811)) (node (lf 17249018081) (lf 1044943972181000240) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 8117513256112264724548) (lf 13221568645)) (node (lf 26940786663461) (lf 16643981356) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495245659191148556) (lf 1099000916571226162) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 15772246187) (lf 8117414150532183326740) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 1597464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 16643981384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916741) (lf 8117197971152999383048) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513980628) (lf 891816085010481188) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 819734300642869264) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 122604942131212) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 666609713886167052) (lf 6510321749) (lf 6510321749)) (node (lf 139105067245757) (lf 6936804527508742930474) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117288054694580748428) (lf 8855193845887406506012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 14965932068) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 882782498147827724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 8117414167024857743410) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 1098999263142838352) (lf 13355835527)) (node (lf 31339370061833) (lf 1135024762163740716) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223439) (lf 882810542942093372) (lf 6510223439) (lf 6510223439)) (node (lf 16175194287) (lf 8117513229723985657876) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 123156241842220) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914660876304) (lf 136353804124246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 891787497707962376) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1098987168514752548) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 123154966773776) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 1099000914021089292) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890928797) (lf 76971182948364) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056887) (lf 909820588586516522) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 138548935098396) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 1004413778718703654) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 882786895388770324) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 7305793459875714990136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 756683911430455428) (lf 3285391) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438747504683) (lf 136351119769646) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750363153) (lf 1004413780866187334) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663541480) (lf 882798990016725028) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 720655664502898824) (lf 14228676692) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204083) (lf 1117009263874179144) (lf 7852204083) (lf 7852204083)) (node (lf 16711950549) (lf 846751500763267080) (lf 16711950549) (lf 16711950549)) (node (lf 16712130745) (lf 1098969576328527910) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627467) (lf 11274616856) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 1004410478975811604) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 9002776796880513089548) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 1098979471933243440) (lf 2023615) (lf 2023615))) (node (node (lf 6509830169) (lf 837761894499958824) (lf 6509830169) (lf 6509830169)) (node (lf 57729796874309) (lf 1044940128319766570) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 9002776801278559600660) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195179) (lf 9003056044246666379320) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 1138821) (lf 3309873) (lf 8560172059089269456956) (lf 1138821)) (node (lf 123156108116112) (lf 119858042454056) (lf 123156108116112) (lf 123156108116112)) (node (lf 12101532530700077023240) (lf 122607894986800) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807456308923179341512744) (lf 891794094777827348) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92368641532036) (lf 3506545) (lf 92368641532036) (lf 92368641532036)) (node (lf 129205167055019) (lf 9150512897748741242926) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 1098987173548294214) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 97859890708516) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (node (lf 7852154917) (lf 8855419056655101018196) (lf 7852154917) (lf 7852154917)) (node (lf 16644833494) (lf 990866690986606600) (lf 16644833494) (lf 16644833494)) (node (lf 136905641238713) (lf 828753596270444582) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 360472) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 105013293219860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 891789696731316236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 990895278289027120) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 9003002003250161090620) (lf 1409359877)) (node (lf 127005338443943) (lf 1135002771930857516) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436432397) (lf 891817741525762098) (lf 5436432397) (lf 5436432397)) (node (lf 1117024664621449384) (lf 7305739396888977145876) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068316686594672508940) (lf 116560715481146) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 51132995624981) (lf 5460866824533992112136) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 990889780730806308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946361877) (lf 1116971880478343184) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407855638) (lf 1004411577682149384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 891787498379329544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 828755793683021866) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 16107044888) (lf 88521223348365) (lf 88521223348365)) (node (lf 16912982202) (lf 122607894986788) (lf 16912982202) (lf 16912982202)) (node (lf 1876163) (lf 8560117989505461846028) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 120952453726256) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3391829) (lf 9003056050843736145988) (lf 1105927)) (node (lf 26940786663433) (lf 131948912115756) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 891817741928415288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16108044516) (lf 7748515297854340235284) (lf 16108044516) (lf 16108044516))) (node (node (lf 85771571798148) (lf 13087604776) (lf 85771571798148) (lf 85771571798148)) (node (lf 62125695688749) (lf 136353267253326) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470319253) (lf 6567707497755597504520) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 1044938474622779428) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 1008885487811002384) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 1004406080392364044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 8117234002149041668108) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 7305757423382114566186) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270363) (lf 1008892084880769052) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 127556167467044) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 909804095912099852) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 9002920932959310135346) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 1117015860944044076) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523123217) (lf 1004423675799896124) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040714415) (lf 765703198936973348) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175837705) (lf 13087653934) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 138553095848026) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650899) (lf 6789149491433807593480) (lf 16577650899) (lf 16577650899)) (node (lf 66528440393785) (lf 134148203872292) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330428900450345582600) (lf 954842291477479440) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136351858475176) (lf 860280997248581652) (lf 136351858475176) (lf 136351858475176)) (node (lf 9298167940976811344028) (lf 7231871351402665394188) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105595) (lf 882803388063301680) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 9298140883638609985564) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 1098983323579875366) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 1044916484390027284) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 8560172056890246201400) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 8560181066288524214332) (lf 1138823)) (node (lf 1368227) (lf 138549740404776) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 122609103093808) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803303) (lf 1044916484390125588) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578863022218) (lf 12214403126) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361361107) (lf 1004423676739420234) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 108856349163556) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (node (lf 7852236857) (lf 122608834625599) (lf 7852236857) (lf 7852236857)) (node (lf 51133398278171) (lf 6936804508817045258248) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018041) (lf 7305793449980110340134) (lf 17249018041) (lf 17249018041))) (node (node (lf 85835946946058649289785356) (lf 136347495268376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 1004423673115541524) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564941984) (lf 990868890009862156) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 909834881834975280) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 127005875364007) (lf 589868) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787973) (lf 105015306485810) (lf 6241787973) (lf 6241787973)) (node (lf 2056427) (lf 8117396136133673811988) (lf 2056427) (lf 2056427))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060967) (lf 138550948364346) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327672045637) (lf 630578717843881992) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 882806686598234148) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 83418980732527781374738436) (lf 9150287701274697891856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669491) (lf 860268902083624972) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321755) (lf 990866690986868744) (lf 6510321755) (lf 6510321755)) (node (lf 2072701) (lf 909820588183650346) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 954876376337989656) (lf 121506840682637) (lf 121506840682637)) (node (lf 16912982172) (lf 122608700391460) (lf 16912982172) (lf 16912982172)) (node (lf 1892547) (lf 7453331359479384997900) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1098993765584617520) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 1098987168514834502) (lf 4764803079)) (node (lf 57727112241161) (lf 1080977167783411756) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 105015709139000) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 891794095449096212) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 1597484) (lf 5301723143) (lf 5301723143)) (node (lf 26941055115281) (lf 123159530176596) (lf 26941055115281) (lf 26941055115281)) (node (lf 16443416773) (lf 747672307484622856) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 107757508788260) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 100065222246416) (lf 14429642899) (lf 14429642899)) (node (lf 8120639543) (lf 105012756348940) (lf 8120639543) (lf 8120639543)) (node (lf 123709890978005) (lf 76969035464716) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224522429) (lf 8560136020396645777450) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221199) (lf 10469572636) (lf 221199) (lf 221199)) (node (lf 5704851525) (lf 860285396503117862) (lf 5704851525) (lf 5704851525)) (node (lf 16443580645) (lf 990868890010124300) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 9003001997752602951730) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 40134926082057) (lf 40134926082057)) (node (lf 101166412513416) (lf 11677532206) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223433) (lf 1004413780731969604) (lf 6510223433) (lf 6510223433)) (node (lf 70926084153393) (lf 882796790993436708) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 82209907356971112272592904) (lf 13087752250) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089973376620322978) (lf 136355548954736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16577650839) (lf 6936741458422261956616) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259417144) (lf 1099005860212703268) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107389979) (lf 8855364976076177129488) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 860285395295158292) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 6789167508031340363788) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 846777889042399280) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 927833887449907240) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 860288695306485802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 7231871355800711905300) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 909828285167910968) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 8560199080687033729084) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1008898681950765096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509461643) (lf 134153237332016) (lf 129206509461643) (lf 129206509461643)) (node (lf 132506789388457) (lf 7231925398996240449556) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131661) (lf 131953610063926) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929206034056162730178) (lf 122610311200848) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 120952453464100) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 4093943829) (lf 122604673597448) (lf 4093943829) (lf 4093943829)) (node (lf 121510733439179) (lf 7231970428395444469768) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 8560172046994641551398) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 12214255640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860077) (lf 105014500835364) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 6936777489418304241676) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 1044942872669356080) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 990899676335702084) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 14630469676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495245659191197764) (lf 1004423675128807474) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16040943787) (lf 7305757411287486660628) (lf 16040943787) (lf 16040943787))) (node (node (lf 80999653353768227677749252) (lf 10939105304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 14362001480) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 7231754255613330292744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863588) (lf 1044936275599491108) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954848892909928580) (lf 7600815242275805528080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 1004393985764278284) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 9003056017858387312648) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025498824769596) (lf 6789203553321033809962) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121508719730837) (lf 1117024657037197336) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 122609103093796) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 9002857861673805905932) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 828760193340211250) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 990902974870585418) (lf 11208302727)) (node (lf 31338833158153) (lf 1117009263874179116) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 1044940129259290680) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194347) (lf 990873288056635412) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 113262784528428) (lf 11745239183) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 119861129461846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007206549) (lf 828737101985251336) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 1098986069003108388) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 116557896908816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639529) (lf 1004423672578670604) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 882782497342259212) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980353213) (lf 8560172049193664806954) (lf 16980353213) (lf 16980353213))) (node (node (lf 1319063) (lf 123155772080156) (lf 1319063) (lf 1319063)) (node (lf 125357547602052) (lf 1004406082137194534) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 801722100888141844) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 846777890384609336) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962468488) (lf 119858445107246) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510223377) (lf 1044957722250641476) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991730552880) (lf 93461709930532) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79724190736521) (lf 1597512) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094107699) (lf 1008919572671742024) (lf 4094107699) (lf 4094107699)) (node (lf 15101255893) (lf 8560054936911655288840) (lf 15101255893) (lf 15101255893)) (node (lf 136905775554745) (lf 846767993437683750) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698127515) (lf 85766739034136) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393259) (lf 860290892853379092) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 765688907835981836) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 101160438923312) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 783718698971414568) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874311) (lf 1004411579963850794) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 6936741465019331723284) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 1044936275599687736) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1044938474622943292) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 8855419032465845207080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 860290894866645042) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052579048063144) (lf 8560090972305744085012) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350181) (lf 8855401025763917086774) (lf 33538393350181) (lf 33538393350181)) (node (lf 8929206034056095482002) (lf 1044956072647655516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599349) (lf 846774590507466788) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 702640708586242064) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950965997588) (lf 860285394489851912) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 138003407855819) (lf 7305793433487435923464) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 990883183661285414) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 14227767320) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107741) (lf 12818186276) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 7305739392490930634764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 111056043720752) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 8560235113882099269700) (lf 10000375941)) (node (lf 31338833174565) (lf 16912449580) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139655) (lf 860290895269298232) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980517099) (lf 8560136008302017871892) (lf 16980517099) (lf 16980517099))) (node (node (lf 702640716170477700) (lf 89620667007004) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 16912449608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416787) (lf 8559919828922833928200) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982748884) (lf 909830483788398628) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558702747780) (lf 9664036880) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 860285394758287372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 6789068428839538032652) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 7231952432688632627242) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117414157133615939732) (lf 9150341751067296202780) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 115461539381284) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8117450174931155845132) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 9002857882564526833714) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 1099005860212703312) (lf 11208417415)) (node (lf 57728186064937) (lf 1008926169741606956) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965263) (lf 1004410481660166204) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 9002956945263654748180) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 123158389325868) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 74772159692808) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 111056043720740) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330320810210796666888) (lf 131951059927056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416630952) (lf 105013292859412) (lf 12416630952) (lf 12416630952)) (node (lf 139103322218653) (lf 990868890009763852) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 1044928579018293290) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 1080949679992668188) (lf 1269911) (lf 1269911)) (node (lf 43435608825863) (lf 122606687223846) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 891794094777729044) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 7453367412465659838520) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79174032212100) (lf 3375473) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827026554891) (lf 138550143057966) (lf 58827026554891) (lf 58827026554891)) (node (lf 62127843385361) (lf 108864469598278) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 891806189405683748) (lf 1990771) (lf 1990771))) (node (node (lf 79724123619464) (lf 14362632278) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094058533) (lf 1135023662652096584) (lf 4094058533) (lf 4094058533)) (node (lf 136354475983060) (lf 882780298319101960) (lf 136354475983060) (lf 136354475983060)) (node (lf 141303956283625) (lf 6789203551122010554406) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111115) (lf 92363808899096) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 891817739512496148) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 801717702841729036) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 882808885621522480) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 11274879016) (lf 6509830161) (lf 6509830161)) (node (lf 44535120437257) (lf 1098983323848310826) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 801722100888240148) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440941) (lf 7305793462074738245692) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p37394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbce10982f28523084414843ef878e0fba1f5c3c707d50f9e1e383e687d30f1c1f4441d8792107220fc3c9083d12761e5849c8a5315ec29445258af61492291c57b0a45149e2bd8526a0ff0f2483f458f8af2163a8bac3c722e9452e1e5914aa267084489950dd8426437285fc3b9217d4646020909ea153083c8544845808621128c7c5cf0d6d463632e867ca317040c02d8234a31305848c3c8630f9b225c3e642bd846208dc2f682bca30b045c09e5183806a0f428c0c5ad0d6d1fe644b87f89e33010c09a480f912e203a446c823111937be6f78f18a2ff1334043517d8be217a4389517b8c7e19042de517982fe04e28bbc785056e07c28bac0630be60fba8b9c0df01b600821e8c3bd07a145c67068f87030e363a8b7c2cf05a2257a78ac7210ab21d626f8c99b151e0d444ff449b8796126a6f7cdef1be212d478a4def895a12a46f7516d8776035c857503d895a40f281fc4b5095a40fa8b5c5cd0c4545a63c8854122be1f760fc886b0326206c3ee4ee98e460e12769cee91da237742538ed28b1715c42c543d9807a0f628b3c5e90c45459632c86570b79458e0b88020a2c3218c44ac8971129457e2b881f90a82161a830c5e90c3d411601d807c9e4b398c82284ab20c1126e34b849a9e3337cc79284ab1e3145765ca8c9d095631ea8adcf991c2212ac7d7449b8242126a8acc79721c645242de5157879218f42de4387876e0e1a8aac1170939454e8a4914ca2a315f42bc8502a29f0bd4010828502fa0e228a6c057046d452e2bd857d092d45262f885ed0f09451e1e581170935451639183869dd33ba46f184a31bc93ba625884ab1dd1438e3cb90e2a2870f2c24d514190f21ede42e87b6a27f00ec041513d868a0544041513b878e179c1f55139841e17a41194389876e0e2289bc3b70e460e2289ac175038144ce31e80a5051d44c63c4869f0e650afe1dd82bea25f170c304512d857644ae33286610b790a0e106808b050544a620085c307a1449e2198431084e40d2892d12519f603a46c0512581d603b46595123876e1a24346838a9047217441151218e120da288fc5d30ea61ada88ec75509961ae23e3c8190f8d422e2f9908aa23704b40c951198b9a17a487a44558af2036422a511781ae040288ac5710f2612042c45113a1ea1e543c25111878e15fc2be83eea21f0814879470d8df61c343c2410581260a0207fc10503b203fa886c2cb1299442e2de86a70c854426090849e864f0ecc19351078f66207a882c32b21150ba6010909105d20d0a881c09b083544060bb8173083543fe2be864d004205c40f850fd83b607b407e50fb9baa09046f550f98ae216240c890f790c21f5e45287d6a1eb1c7c38e85bca1e7035c08140c79d263be41208d048187030c00380c6846b083c11a50f181361072845c20f211543be0b68514a14b15fc07190a4a1db026c20f50eb8e4a123c29250e98b9a18c4323486790d2219a873c03f02220082872c3b70e56438e32b8784a1c315ec1db872d0f090f5e02183d6a1bf1abc3ac50dd8d2e048417841c58d0e16f436986ba8387070c0ea81c4a1b7090486cc21721af01cc3f487b3913e1eca86ac7230f09434e0dc80c4a1a3213445587c8a19f096c10b50cd8eae1922865c2550526085a864c5a70b420faa863c1b70ad543161ba81f0a18706b4860c0f9017942fe3708155068542f633d86790f0942ee34a872d05e542e60fc81d30b0e1f7c455885ea16f1bcc37f8784a16b1bbc859c7d110d2226a858c1d903ae0afc3bc8344a15f197415f413f8766051c36483290dde2034455889082731c842924087827e002409c4085810e001404250ad8c3a42ae37c870b0f0921de1e48876a15317a4134833100be08da853c111026921de31e80a50839044e39583848223044c08881f08fe321dc3f850a58cce1152851c3bb0579420e2bf866708b1209e10990828fef15fc22a47af8f5e1fda3d2c7a5104d42764138877913a21d241ac885106921161e2909c8ff722743fd47ab8f5621123d4c7a910ed42861e284d107a91fce44f87f2a13b175c84e509f878a17441eb509d89b20f6215cc3bb05711ff63f9889f0ff9426e2689099878a0f6284bc89d0fe142561e283d6a12721943e1c8850f8519360a781530041192632685a30c9142460a8814d0041423e39081770a4942362e6867ca117018c11b5089822a0bc235fc07900f6008235cc6bf0b4a1ae2843d08715320d2c5065087869e0d5c4fd5085a10a0d641a78996a10b2a641a689a8954f0e3c5535083822a1a34178508183ae077c0e04ff1a1023f942158ff0a10310b421a8fdea0ff05cc0bb841ea0fb07640f081c0a0f70cac1b142178412085a83bc20f0b5a0b9c11c506da0e241dc8365067a0ce41ec17b830b1d4941ee7dd82f91d81365e6cb8d55060e36da83bd0771d920be47df5071a0e20c3c17b830b1d5541be837830f06163a6a83cc76f0ece05d41c3507785fa0c4c74f5075922222d416688e6a0e73a2c1838f64a0db41b4838d07106060c6474e50719d720bfc7dc506f9d120c647be506d9d5a3ed41838fdaa0d741a44b68b03960611dc4b5496d88de11cc22d896ca0d311c423a845f15ed419e7db8eb305fe3f5a832c05b00be07c2653c03f027900968328ca7004a00a469c4ca7a0ca330c0178ca6a0cb009c01680331951) (ReplayFast.packedGroup 6 0x199c928526b80d60592931d0dd24c60bba934c63b051d499e3e88810a4cb0c1c68552638d2a1492930c03b00fd497e3f1807ea4bb111c92dc83d10c949660b881310379443608a82ec8e6746548868732a4af127c26d51198f1a44621b2c2bf044a08b41b25255a2e60afa929c3cb0792148a928c0e3057d493e346911ea49b1b3c193523b88fa48ea925d0a52266453a924c0110269466e8cd818ea3cf479c41d52478fc2210240bc7db102d1f060b387c101dd49166e782a11dc5490e3d4859ea47f088c15d82b90ef248fa920c223057e48fe0f38344a47b086c1a58ef4a29f038c8a7523b869a478a91cc067043217dc13b51f3840647ca91bc1110275482e1db920aa46b00ec3f18020a46744348ca523183c2040a917c03d07a948b608a813aa457168c2d986ba8f8b032c3e251bb8f3246ea914c22d05ca0082913c17102e61afa912c0b9244702ec87f51f582d647d2910c17102e6008290fc17903e147d61cc91f490af051c0b2483990ae20e290ec175226d486e0b88131037d48662c5918702cd485e269813aa42b045c260813aa427363c6c284291b11484636c8784a41f1034906c655088d482e393838724131a443c252078c1248163d487e8a407016403f5201a40210d42168f8ea4033e542158fa0a3ff1cac1c451fd8f5a47ee42f8584a3f3151c3c68588a3ef1dcc1c451f58e320db28f9c79f0b1d47c6319828aa3db197406b867d23da040a8f7c2a11aed20be4178864a3db09ac85751eb84460d140f390aea3d3155c27f51e7909e138a8f2c06b01e5478e0ff806b23c3162c8c38164a3bf01041ea51dd85720afc330828e8f831f343e051db8fae21842c251d98fde209207ac06b01ea475e849858aa3ab0f3c2069032a3a71c6c8e8c40d0a29473e0688448a39b1cb429451cb87ba1b3c8e4c14b09c5471e6ae8d770526362a8e2c03f017d206606a81028e6b1e2c2a6816d0e2e103439a88190a29470e38c8734a383015c11a5119a23216228dfc5e9046946f62ea83d2a377080c2af858ea373196c06c867d211a44f422b51b782ee149a8dac651088d46ce2f983ec81fb078407e48199032229a8d8c1ff0ca246668cc8674a35f06043968526a35b0db413d90a2a357035c85151a9a1ee06528d3c0d722a546962e78622a3473e542188d8ea34300e48cfc09b0189467632883dd0891466e3eb87caa33345642c5519787ba101a8bbc7e3010145664338886a2a71974851514f8cce428a89ec5e70c4544b62e883d28f571eac410512988563b3a3b2c87d0ec9446639a910d90fa2182885c24f1d31222638b87348fc7014c02a81f08007000c3f148718b9a187a0e9c1d310e11f1607886750f8a222287cc65b08ad01f6007807ca0c3173483050ef8cb619f2871c4a91c09437e32e82baa1b7048434b82f2a1970014008813ca187083c8ac50b98426453a858c3bb22ed0ba61dc82e8915f174c88548ad8ae242e215ec20f057922ae1dc913c91530eec89648a5841e454a451c1f921f1227e01490da8b0f1e442c3413f86a604fa44ec02b2251225e38f90e2911f0b54886488b841e4462082c62b020922162b990ee90d3076c858485d8072430a42dc79521bd206e2e290ca8503083414045898ae216221f1c3bf07c50ca61d983288443082c110421d8416087210fc20b043d12161e1848487c30efc1f045158ae61452223c577088d1f8640d87e09027206c40947d390361f4a3e2c81b0f89074e43481d28fb721a43ed483f90d220fa40cc86910b51f4643487d09013206440447ef90321fba3dcc8190f71000e42e800291072214441483d910a20f2417c885105d200644288009093225c424484f912e213a416c897105921f645288a290af229442b4847914a211a419c8a51065202e452880a90df22ac43747ad91561eb242ac8ab10a92136455884c906f22ac41b481591562052406c8ab101921ce43e888a900b223c40247bb911e1eea401c89f100521b644e886c8f4722743d14843913a210a3b2c8ad0ec921c6457876490df22a43b2459f90de167a436c86d0b3d1f96439859e8fc721c42cf41d38fc6074a3f0c7e503a51f7e3f081d28f5b1f7c0e940038f5a000a3d3c7a700051e8e3d1800286db0ec41b644e18aea1382271c57509c511162bb8444889315dc22444878786121a8cac5710b0d160e2b885828b0b15c42c251798af645e2774c3b71dd10f661e283d8827315ec09c514d841e45328abc21122ad45161db9144a2ab0f2c8aa51058be6441288ac1ff222944061e49100a2070f2488151098d2e4422876c3c921d942ee10990baa1e30f2487843d7878a0f5a875c57b21d542be1dd90aea327010484a509b8ba2426a089c3b70225423e2ac908ea143010c85042bb87760aea160c3bb058111662bf845885130844144428d84220a32145c211051514862bd852087ab0f141ea43d3878a0f4a210c3c90841106e1e4841a88330f2420c508984264222229c57f08a511462bf845088af15fc22b434187720d021a2c3b906890d1e1dc8346892f0f2c24b438b876e0e2a1c2c3b707090e0e1db8382846f083c11b4233841e08ca11cc20f04710a3e108828e85db084c17642f184260bc224fc3cb093d12661e584988463083c11843ed878e0fb227ac57d09e90cfe1dc833e86870ee41a142f584260bd2177c21305dd)) (q (ReplayFast.packedGroup 6 0xee45e491078e0a42125d8d32f07720eec89c823b04d64c8493d93310b8e0c4c5d88b1516be0fd4015815d096a306c88383d0a4f74cbc93d933186262eb293dc3b9077617a411c8011001e011c0029139047609a413593212662171c99a93372666039493d8313173e039c599527b8d360edc1dc80bf036649ea99bc3f507fe31fa99ac31316294cce01583d1220e01ca998c4a102754cbe1dc83bb227209a462183b9077644e41348c0504d62c8c5d2803704764c8462383f50bd208e402385cb265e085c3f687b700e603b4627532f85264ca45f7532d86a628a2995c5ab0c954ca61db83b907764c76145931d051131d60469329178f2f1c2e285c317592f1e63a85cb178d4ca6046849f16c54c9e2d58642a5d716cc3214ca382924a6c643d0b302c130fe1668a72987319ac3034c318c6243c2613c5d30ea21ad2611c3b906bd306e0278074965716cc35b449f876e49c424f8bad18464c9c17f8c7925ae317224fd27126420ee424f8bc717622e841f98c27174a2cac58a802b18622f24341830906062d7c5d48c1b0e5e1d5c5e184af07a2208443992eb0d49306e1db8c1a9863127c9388ba1184e4bdc5d24c27876e0bf417d82f717922d7c5d4875318370ea45f6c1b703662f0c21a8b32893f0edc60d8bed05fe0c1417c849f18620e9c6134c35800a004409d4c318ea6309e97b8c3e9657099c968449f984e00dc9908c87194a31a45c98c590bba0fcc96a82671656013c24f83d10942021c0db81b3194610d45ad4c2784764b4411d83b9184e0d7c62b4c2784aa096c58d4beda4e24c8461d8b8318722fb411d825b25a22c7a5f6cbed006e309c10b4bed876e2f9c5f6829925ae307a613c3f30ba61fb43f488230f520f4497384a10dca1aec35c868b0ea230c42518c34983700dc93893210d360c1c1898c1b184e30e41f992d50476300499487ed0fd2208c3d483d10d424b9a994c81b17ce2fb296ac3b925a94c9e5d69325860e308a991c7e90f524b9a938c3b707720eec64fc2ef05da16b4008823897070edc1dc8b8298570edc1dc8c79172e308a5c1cc27172e321a5bfc63d014a0a4224fc3b9104a207c3dc87a900ea18241ac86e506c63162046c5d501190f8e11c8005212908c60049098811b2d8c61583d3011a4252084c0e705424362046d321076e0ee41dd8005000e00240118043007a01041188239047616ac2d685d90bd20bd4992808d16fe2ec41828c26811b2e1c1db83b905ea023458a8305163d02361db83b905ea4c8c20f8b83085a0234993810907f6132464f41098412013c1df83b707720bd493887a50f460f8c085810909ba127c618532789922f0a938c7b10fce01cc0598217060a171461c4c2ba4e20f4a5c1cb83176a0c146155325965e2cfc1828b32a4e307b43c0932108ae1dbc0ed9095007a010487e8af70992163a57bd27112da2bdc2308968a6471ddc0f184bd09921492990c3b907764c7e2f9806304714c762d5800f04714c6e31890eca63301fc98bc00f017d135602184d507a94c5628b90eca6271394988c05907d94c3e2eb83d2a61b20443e88160a61713241ea53098d161ad2983c3b70772048434b82f4a60b18c432153038ba24b6284dc04321354c064b082c514f92f9e1db83bb23e12e5e34682ee96c72d8c5cb4bd3836a021a5e7c01702752d8e5b18bcf05f22f4c18392f717cd4bfe1dc92fd8e220d8a97dc5cf0d754be601d92dea5ef0ee497ac70906c54bce0da8ca6a5e31d4435c52ef807a4bb62ea9094a5d71b941b152e987f6177402783e2a5cf0fcc2ee912ea5cb13948a352e389ca4b862f383eca5bf045c09d52dd8bae133c1ec4b63876e0ee4177910d0d1a2d8c18e8be6a5ab4b541b052db8b5a45aa96cc03d21294b5e3a983a6a5ab1dbc1dc877d25a70d7c38952d187720eec02b8230a59f0ec438c886ea59b0e4c55151d9a3b2085a965c5ad07d64b1a964c211041e0aea963c49509e9482634a9208a58b38ac7fc831d1d654b0e05881f703294b062eb9192a57f1e7c95ec2050b1d4aee35586b322554ae60ec87f6a41b0344906525d83fe032c92e858aa56f060439685248e671e3439952b583fa01ac23e9218a567034c06a8020a5631b7c1a352af8a5e103422e9056a55b07fc23e858aa5571b3c0a58328a5533e741fa8f96a54f095c74c486b90d64a9c75b82531ef54a9e130825b1d1121ae67d8d1504aa335a409c58b254a204c43550e78132084487351a9a35246521b6c1f906d94a661a99298a54b0d4c951c1470d920ca2950c601027d4a7e0aa84f4a2331c5c88c529d83fa059294dc6c70dd54a660a392908237047c08d81f0a52f17fc20349e78a86151429789e6a52b070489a8173051d4a4e003800f01054a463c891e183fa4782947c005001e0312946c3b702ea07c2945c5530b1d4a260ba8388a50f1d9c393872b211a16f242bc06b10ad4a1611182c0a507199c0718456911b2234352528185362e7a93fce8b1b060a6c794524d8296493293ec1a9022149ee886906ca4f3026493bc633051949d6146809d0132040290ec3a3243949ce5758abd08c62b1a938c45d08ee11bc4b2471b82ea451226cc4d90d75189e34686ba86db05ac38d853306da205c0ca46258c4a168431351d7a12603c2079c1ff23ae03ca931d26302f60bb2937c5d30d6d49b60268220a4a3) (q (ReplayFast.packedGroup 6 0x31ca9d0c04307a94e7e2be857f0bbe17745f1917519094e763198644a7372e3c2168b84a2b309545b64ca18f52180a64cc68d192304541794c4d98c60bfc5ee8c4d185a31de195882687c301442f083e096b32d6463b93631922108c64c4b59993232845ac842722b132862bd857f220632442128ca100824c2a9ccc4c90a014e5e25093958af215f42805393a2c21bba9c8c84f0fbd444602c911084631694118538f8e1245429c6c57d0afe4d6a995c5a126554e2e2ea9192a6b315e42bd9358a7131d449c0c4cb27014e1e3a885790af6135c2b153858baa4e0e26483d2a70315e42bd8562a6ff15ec2bf80a50c7a10829bec7550acd4dee34682f2a6f31d542b453778af615fc20d8419000e168c84c40cf8ebe1622066c0cd019e1e8a9bac36f074d4dce2be857b26c94dc61a38362a6df010c268813aa6d715e42be8506a2b34d8c6484677a2b219da9b3c1c90b154d761f483e7000a168484a47c5904a1ee43e28c1aa6af0aac10f410f96b2043c5a3935716620c5c59a535796b24dac9ab810f0af207740f2857b010e07049acc7510ac54d5e9b5849916a62d649ab935d0b8615e42be8b5d26ce12a41e8881f0f524d649b6c6e50a0512662be857b09314dae5ac810f168e134c5ae83191669452e345914a8933045c24c536587964422087c10f26af2cd412a8b3ca5ff1d5c0db8566821f4d742e1936526c6207440f935710861ea45ab935926d21b94598810f16ba0c7459a4bbf8c0e2efc039410f8af615fc3a9911f223a1ae42d9868b0d1a2d5c2508b531682043c28684191699485e2bc857d0dca141a3e2c81f0f5220943dc881d0f4a177490b92ff009e181c039865105a607ec3e24b4b969645d459b5369899a4d7a9b3c03716694d969b1935716ae4d7c25084cd07a200d459853638af615fc9b0c63108314d7e2bc857b0eae158a9aec57d0afe10041f98b1116964d6e02c83e8a6b3170c2be857f25ce2d2c8ba8b370bbe182420083e900b22c429abc429086a2d329aac78d0e6d484e3968181071148069009212a6a7150c375916123294d461078270a367018c8d950d5a2c21baa66ac79721a903f60ea80fc998f014410f4cc3998e0c1c1848cc2998f331c18e8cd4a69f18cc1b7828ea69b1d5c9a4534b8e4214829a4c6330c954d1e3198646a68b18c420e53438b5608d29a0c63d083d4cfe9028216a67b1c3c3c2533b8a124cd43cd8784a673158c0bb856ca66f05dc29453358a121b54280531987460bca97fc5dd07f6013c1f04bb18bba0fec5d847e5865608da3d7c7af0fc91fce3f987a6a5fb137428052d786560bc2938c6e1253d1fd610f82d9100a1fd28f1c017018930ae59f82f91855329611e821698574bdc5a14bff88de478a5e4c7530d712dde0dc8b6e8d0b2ddc52a81090d092e86384911c96df0edc1d246858d0a2ed45b7831d18751a165da8307060a2e4a087c10f0d0a121a5bbca5502122e8460f830516ed2e8652a810917412f0e318864a977f0b3410f4ba1862e0bfc5b74b878ba61af25afc7090d712ac6388861c94ab042452a8b5f17522e945d0830315612d7e0848ba116660edc5c38a8b16bd2ed61db92d6970f0edc18492d717912ac697b8bc894ab2e845998a5516be0edc17b8ba9151706cc1d24a5585f62e82084c10916664c1c1db83b907760bb488682ef002e16cc346829117362e1c1d38bbf175a2d7c25583b70f060eec1d281b9211e2f0c26d931b176a14345588a8b04fa29525c3cbc916be0c6c5d44b2fa12e087a084c2df0212172c2e48c2a821304246528b8717fe0424652831d165d32961db83b905da324e00480170181316600780c098a300e498c4b9780122d9e00b80be82132ffc5b38349172e326c0848b92972f0c445b34b918eae192a5b9c1ed03b604025b3d27117fe2d9c6498b72970f326c5ad4b7381ca4c1c5b98b91170e0c7464d83b925fa32925c3c08d0432315c6288b2309560c74026933318b20fd42e78c470e0a179c5c34b9196e60edc1dc8b91063a2e5c62c4b9199364cd418e8ca496e72e4497f8b72a66b09b41dc932f8e220d9a990c3ff2665326e1db83b9172d324e046823d04760ee41af8c0497ff0edc1dc910c97170aac5114b8784de188a5b3c3b7077244349389307076e0ee45ff8b8b16ce12a45cb8b9296cf00dc1db83b907760bb417780170b660a445b38b8707a220943f7881b16d52e1e1fe8b8697ff49c401b808d0bbe4c1c1db83b907760c7417682ef020e005c33f85b30d1a0a445ad8bff193612ac649881b182d324e1de808d04161f9c421886d090e18ac285931b192549c616f83b7077244346158b7b863a2dea90bc4030bba013c303807308da0f825d8c04f176131d62ee8c74a20f01cc8a0860698eb0fdc5f6c6710c0d2ec621f83e097070b1453d4b638bba181a58fc05724c12c56345914282130c4c18e8b72811b2d8c1dc83bb011a31d489c826b265e2ec48839217021200dc0158b1482130ee41dd85e90472004400281091792209c5d08b1f05ee2ea258fcbed266904261dc83bb0bd208e40088047000a44e411d826b2642172c18582f924e2307c5c18b1f180230ec1fa93350366042459f533589a604f2998c1b3018949ee54783531579485e8838bb107720eec2f482390022001490b8c78a20f2ec499783b924f60c448838b92a4f7) (ReplayFast.packedGroup 6 0x206c17c804a82b74e345ed8bb300ae01dc2d6878303de0c14188804b10360cac13382ef06de0af20acc1b3238903369c68bb3274a0c745ed80770b5a17dc2cf83070626012c40d808f8656422203bd111176601dc0258159103644445ed85f7011e0c4c185935f0b3e4e946308afb03b901de888807710360be45d94077a2222ecc1828bdb0bee4ea42cf40498bee17642ef85dd00922c6488880cd0b3e2fe40ad804b00ee0c1c40d8b1d2749056e2fb85d90bbe17740248b19222203342cf81591036318c5b684d3274905668888c4c819b177c2ee8049163217645ed8bf9011f0c14188804b1892206a03bc2f917f101262fb8c2918da100406687750bba177c0248c552749012e2be857f16d1012606685dd0bbe30a4636840100562c342ed85910b32166c2ce857d0ade15fc58e8b6500ee128426584bf07a24e7c5a5881d0216210c24284870a1a143c9d7937f0096056c0ac84e310a61f8402487a3011e2f32025c5df0bba01dc25f8b4b09964e7c2cc84a1019a2c745b2810b185231b4200802b0b220f4440e8843090e143c24288250f721f1c3848b0d0bb615e42b7812f0a66012c2fc89b480ef4e3c066404b80ee01d40fb804b00924e4427140cd8bba177c0f5857d0ef615fc2fb881b18c64e94066859f17f2134c17c8b6d22ea0d144d7c82717a103362ee85df1036318c9d28c2918da100401585910b32057406684a1099612fc1e8939f16962074412810b10861f1c2438539025d03360ae85dd0bbe318c9d28263185231b4200802b161a16442cd859d0af215ec2bf914b22a22d2c37284ab02160f444d989af13622074412881f019a1f1c3dc87a9025e01d4306816d0a66012c3c988ac985317742ef85d9164e314c40d8c63274a133c5b6831117f12db62ee85df0bee4d7c2cf81dd17f20be41858c2916da3182631c31317f1314e2fb8c530bb22c9c2ee85df18aa4e9426787090bae1aec3468c29060a2fe262ac31d17f1314e9d5859e961f1c249b54b0d8afa15fc5879175161931365ed8c4984ce015c3f24c3998c245d45eb4c0f836a15925b4cc2922ea2f425a5c57d0afe2f848ba8c82964f15f42bf83e6963315f42bf8b2722ea2c625a4c4d30a01206e2be857f189245d45ea4775821e08745ac85df0bba2fe49d28775060e2f423bacb590afa15fc8ba85dd060e30a20eec57d0afe2d2a087c59f022a4d7c3bf81ef10360cac844910d0b5a043c1b790a30472001409a813b036613445b4410f8b3e0cac886811526be1dd40ee81e50712303c9e6810f1692070478c4c3784ce4532607cc0f24f130b684b87b09037206c2cf8115187208746168c369873167c9af810f26de2d2261bc1150eea1db40f2803f026a06d40d983890eb20bcc619c5b30b4a192a616c59f022a4d7c0ee81e50c6649e4145828d279a0dbc00393c6981f026401f811504260cac84485b9004208941af4bf98afa15fc9dc4b8f836604d210ec59f26be15ec10e8b35263621149c38bb7175e2e262148bc496630264146481b8efe07bc15f421d8b3e087440d9387163a315417c830b186e319c57dc1150366134c653481b8b3e4d7c9e68b56843b2d642e2859f26be15ec5988b6926362e2457d93af18de00dc25183d1103a209440f90970fde1ea45c7881b189a318c12182ff042e30b414c882717f20c843198099043a0a3240dc57b2636174c3a98c0f10364d245fc4b8fa75e171412c82f9061618246168c630dca493a10ec2a904392e2624c84d3163a314c17c830b186631945b6c1150366329a58ec70916d92c0612a825b16392bee286859f0af215ec2698afb0a7a2c025c2cb8505f20c2c6104b8598820bfc60e48298f7220a25b6c5790afa134c27f4499898e12625b4c10f16912cc6422859fa6be2d645988b611712167c2e28b8925822df401b8b85103e1ea441287ef0ba630e45b4881b16d92e162bd931b170a0f4421484a126b22e3a5c4d3a327162df22cfcb9527aa15ec9af8b3126362e141e08b5916c217141048b6517124f645be85d527b6167c3d48b6d17db171412a8bec987317145b2863322b230e432353db8efe1db4314867d0c8d4f662bd931b08462e129ebc57b0afe026c21053d58afa15ec3408683171a4d945b853d3836a15e42bd93d1899a15929e7c1b7010d4f3608784d516914f2e178838a97ef12fc8a544c38986452a5e6cbf722ea2f329e4c0170279227e026889ea7474e8c1f98b80a78f070409a535fa6c64d7a9e2c5790af64bfa9e1c11502694e6e01785c50542095410b535fa7364d7c266939487c310fc1f04ca19942207a9e0c5df009a093c10f50cf8b8a433a9dfc5c5042d4df60db85790af6135c9be53bd8c660a3a9ddc4c509314ee62ef85dd276f2e648ba8bb2a76b0f0c254889ca7670fcc1e8535fa7364d7c5c253a38afa15fc20083e900b22c4a9afc0a903ba07949d181bb276613249af53a3a7464ece2158b7ca74715e42bd84c90ac94e6e9d1939a96cb15f42bf85df0bba2d948ba8b80a76315f42bf935ca7474e8c9d5c4d127294e8e9d1843527554ebe2be857f0bbe17745ee917518f9491e9238446a75b1f2442684e281e711ac06580f2a75710b46374c6d8afa15fc2ef85dd0a272f648ba8c6c83a7144c28881d2a75300ec13393a780ae020a9d2c57d0afe2fa48ba8c88a747323c9ca84d10856)))) (q (q (ReplayFast.packedGroup 6 0x398608c82f09bf30e24944817d018930b60158401009a4f0461680729a5300e40604d23840206ea690c14923c1347e02c83ea99ab283c1d089b8994f035c5dfc20101f51ee6026881d104a207c84b87b90f522efa642c2cd0c0d320e050828c990307f490c4c7d8ee64a1a1b2c0df06c930ae109922881eb07ec07a42e98b720ba25e3c1091855127e5e3849e98ef14c488c4c6d88d6497242bc1fb10ad229696888a496cb178c5b2476d83fe1db22b1c5330ac504be2e1812e98cf0edc66a4c6581a2483a0b7c16f23a5318e232919c8b0f15c42c34c618f2204fa5a2c151168926c637089b098bf00a48674c558db24b1a629c4c125c93136101928a989307e48fc489d877a2272082c20d0209311606c90f897cb15ec84741dd83ba2f9261cc20f04223d7c1558f20985307540f08100984b23e422d88f298270a7c1498f4a981b0fdc1fe8eca980f231416188cc9807084c1088bf9874e2fde1d7817507152fa6020919e97c721ac128825f19c12f8628b841e827b044409e4bdf807604ea5eec5e30bca1e125eac55717a90c9e364832697b7154c8f94bd9813202548514bd78b12496c2244bd589122f460bb8524979b00f403f4bc580de0d4494e4b998ef21dcc34c9164971f16bc2d3861c971301841f44b6d83be075c0de4b698022053c9654b658c5a17342de4b5384da02125a5c5eb07d52d2602e81f092e311bc239847112e12d1611483449683097413192a6888b032c2358444967b080406a81f096030b4c5174afb895e12d47304a1f967a287c58083fb15f5287e59e8a1f1a420fdc6914b3d96822c0459e8afa9683287c68f4b3d9602100c8164afb95f640e2580c3ff16012cde1f983fd1db12c9659283f307e2417a592d05307fa413a590c5df043d2c6658c8305063a3f2a58cce5b060e386a588cb11060e0c147294b119c320c747e24b0d961a3f4418e8e1e961b0c1c1828e64960310041fa904c95f7100c1fc902e943f287c69883f31a4d287e1fe83f11a51279690482f2936b15fc06c81f09367083c1e385f321e926c625f929e92f325e409589e4935f26bc0968127133d26be4ba812b13a5224631e80a50ab2107a40dc67d04e6196411c47c7852649e46fc47839cae3b8c18e905c8eeb197c2de476d859a032424091d7222917e6051851d083d167604c828e8b370814080459982d207848d6456382da0af2289c1f903250af60fc8194843b1e4494d4209863a0c245d1412f87e6460a087c8950dd500b62bc857d0bee0824087802d0ba62ebc18b8c5f0ea60c441828c45184a1c24055c68d0d6d00b601680ab025e0c440adc30d175504be2fb8512805b17dc289802d01560af410e804b07e6170c0249397006a042c1e88825103e1f1c3d483110c12056c09745138af215f4104cb490b3d04be1ac812e805b02ac12c82bd043a012c1f985c3166a4d7c016939702160f4441287c702b60d54097415b8af215ec0c19379166a06245e240ab82b61c24055823b06d1056e5d380ab04aa301a055c21d00960fcc2e18563006e02ac5a2939707a220943f7939b180d02ae2b18037043a012c1f985c303ba17dc3848b1d0b3e4e5c1e888250fde0c5c18280ab02b64e6c2898b25249e2c820adcb4102b62c42055c563006e170c02583f30bee2c742cf939707a220943f78049103e1ea43038217103a0af40858209043a0efc02793330f460b4c0558b3c8ac7087459a804b07e601242e1935f005a4e5c1e8881f0f52485c30442bd843a012c1f985c317ee2d4c9af802d272e0f4441287ef057a2f02287d29b109a224215ed39b1825087602583f30bee087415e850f27122f12287c57b263610a45db42bd857a143c580451382b6300a287c25904aa301c0ee870902b6143a15ec03500960fcc2e1939707a2207c3d488250fde02a40ee80490af6182430386e50cd61e3c98d85d30a260af434686b70ea2158c10b8311062e1f14620815b1649158e5c48bb68a27174c88f875325d5143e12a830518050af615e8ba3062e308215ec30506022eaa0eec5f703ba167c9af8b37173200fc15e8be9060e0c645e88bd7022a2e3a15ec1eb0ef62c745ea834505f226ba0eec59903ba2fa45cc8311271e2f520eec599272e012c2878bd907e607742e183d1104221cc15e8be10af215f434085130e5e4db435245138a1e2f642cc85790af6158c2898be28b3316645f184cb17d20c745cc45998a1e2f64289c4290a25143e28784c917c62f7c2128513a6c62f72287d397009615fc5ef83f726ee2f7421f8af4857b15f42bd83cb22122f4428784bf0579143e2be857b079644245e8914b057b0c245f441dd806e2e620adc26702b5012e0258076821f133c9ca40cd8eae0eba03bc57d0afe4eda025d395019a4e9403b8b190bee012c20081dc809703349d285f7060e0c74189804b021e206a0eec2bd09a20c742cf40cd8bee143c9af859f03ba134c58e80cd1035143e1888b0f103512661d18758857b15f42bf8512819b00fc18582f9019a012c0d98115027907be1f480052131056e1958360819b15f42bf8c3880ef4e34640938d00ee31842fb8bdb019a2ecc0ad83170b3d056e17f830b009631dc40d4077a71a3034338876d0bee1dfc33e8bdb019a01dc2d5857b176609540ad935f0b3e077424c937d27ae2d2c6428c7d0a1a287c1158267104e) (q (ReplayFast.packedGroup 6 0x23c28cdc5cd0baa287c55d516392be2a5c93389a69bcf0f7436384e2856f51741b685cd04e6089433382b71bcd204e0fe88129bcf0b4c2e685d51696287c4a94ddf8f26162a588c7930b05103e5868de6856f0db42e68273044a199c5a5946504f21b94a2e82b7044608641a4823b0baa4db420748f59622377a478c1f523360582207c6670b7e193c8678103143e07cc55c88f111ea2acc547899b139e11a40a3840e8d9b025c2d485a70176458a365cdfd052637a2207c793016a15142c4886310c22194407883311060ca421e843b0ce61b2c366912f081e490aa32c5cd04f2250c1b654638aa2149aa30c27304460d8c13c52258b52169c912545d945e17342ea836d04e608943338b4b143d04fe2fd813e86db4e1c1b6943b97064b9451d5387a7ca4e1c51d436d86da51725f4c40107f63b2a1b6c5a10b4619a42e6827904e650eca2b936d01b21dcc07f8be9020602a459880632366112c0ea8201047213941ae832b0a520e2ca228ae914f62aac4ec8ae304fa0e3c1b6545f99be3b3c2008ee4a88b0b1ca22944914f15176a038a2ea8b7049c0cb543b8b46173413982790b4219a49b68a3b01b2193ca1d8be90206018c0f9823906ba28f451c94598bf64562a2bc9a728ab0b1c4c853a9a75207c2a29c04f25d62d8aa28c11102ad4676575919d1529513e9b68ab9289b1194561544b86f607c2549cc8123c2051c0a48a93025613e45484a99951e17ec54c4ab795ba17ec55b544983fa193ca029158a88f1b241a986eea88b0b1ca0385fb14f9501623d8469280a199c55951598f2645642c55443823a07c2a1ec0d92879510613385a90b4e49c40aa83470242436c14286bea87f1e4c23d91e0a87b025c04d89b527d6114a4a1c94304e550ee517847b14712fa606c8be9143d435e0148c5f07f6013c86b526790ae499c952543982aa0d12a1bccad1aea0fec6bd5435899a4f3aa19c0ed128104fe3c7813e965f2cbc3f35431802201faa17c47f148211b44a0542d805200dc678542b83fe162c849d09301dd331e2f08cc69287088c1b1447f88fe11944a154119fc2344c1fa8feaa7d33d547ac83f519e9330e08e93e89007200c3f48216914f28bc518845f080e10244f983cf09ee28ca0e3ccc3199a0c14686417181ae169c2d087810efe080405c80bb03420e8c0f88171282247720cbc197038e0662116c7db114e1cda0b8c7810efe424494681f123ba05c41168020a8531bc444d87d102cf059c0e48162832707340c950f78a8e312487b8198a84f27b41698934a3af45bc8eb8a3aa84b0fac06f82b8a8474fe4031866716953a8e88b8ea2a843142428384bb09e926664cc82d312a25072a0fc2d312ad50761698960a83705e435f540983720eba550c039281200e482982b8936f097c1228e74924f249c4a8c3591245249e4a8834d124d26664db8359069e26624dbcaa1069a26da49bc93b126e5066234893897072e0c16982c7129944568a582c7222a0d644c85417940211a450454159416504e1ad89a6a823017c11b5359a6b234541248ce6a6b309841238f089dbb28341688aee9d474d640804ddf9dba377c1848ea2a81f2aec1698952817b025c05e540d8136030292fcf19007202f478c87810efe00e442e925ea3f3015427a516fa3f245bc1698932a81700e49e3540981b60302a03cabb280b0b1c537540395de2a5c57486c9273d50062468020a7cb4f9416382d113e94ffe55d82d113fd4ff61fd8d58a7f706041c553e5a7ca282a9fcc06304694fde667824919c14fd655d93f3958a118c57453d580be4f5285ac6c9216a215a9cbc0db272d4fc62ef93c10fe2181a671ccc319c54ede66f93b71d9d4fbe2338ac4953f05240a38a9ea1ab1a7c86a858aa5371a7c94d53a983c24ea415c53ed909a4e229f5c06109da0fb29f4c37105e54f9e50c82cf12d54f8e0fe93e297072e0c4af523b828e48ea9f1c6c9028e1e449f153e5858629ea8fcd1f922de24ea9f1c58b10c61f344078895064e058418486ea95f7392c57d8e64a7c31e449efc1fd0b154f760d09317800a4c5a9edc38b07492fa607f810308a608045f453d99dce0bf475253d786aa27aa05ec1a101792d9e01f8b668ffb051c8f0421f8ffa087a9eac331046d4f3603183eaa78f025c0d080c4a7732c044a04f19800e3c6216ac9ed05aa25029dbc3f51db14ebe1ee8a3090570f748cb84e3109a20aa4f9ca31145e0f7451a49ef93de27cc4f6482f905e162a9d5c35113d54db610285a30b42443c9b6532181da4c829d4c375014247729d2c375051d27ce1ee89f2a74727ac0378a2ea73f1e44963539781320ae29cac127272346242c5538987ba138a9c3c9eb0596288a9bfc56101854a1e943937983ce03ea9b6c10326b3036433452eba28201ca52cca590d3e295a5b3c1b316ce04d2972ca23059a24fa968c1b901854b2e3518a32a58f4e4c2c552a784460d1294fca3d25170d644c349c582562712943c5a30b421e0407e80fb136a035c334525d8e121422914c6c90ddd48660c08528a41f016489d51f9859e282a8ebc93f05aa27aa8e9d1610b1546b61ad8986a33b1e3c36486730dde2254440518381ae0ae28acc865110619ca8a5caef06b2269a88ccaef222b0b1c53e5111856619a2884ca2d072628fa867c0d7211f080408150538132030278cc00f00fd) (ReplayFast.packedGroup 6 0x4fbc68f8ac501961f7c15080ef0f7a1f0c41b8865088e4ab42c2878d0a562bc43ac925f085236f23efcb371dc90b860b18ae903fa2aec0b880670b9a174c3b5877900f22204389835d06922a5c0a381650f9221341708667158a2a648e58ada85c317342e987790ed61c4c1a481fd02e2019c0b18a97028e05943e4880d0f9a0ecc2b88abb0b4616843b9866914f6036454c8adb07da4aac92682ad05be0b843ef8aab02d20e2c14680a508a52a660fe81650f9a218c27c8ad10a7a11bc2c2488182c62ba40fe8abb02e2019c2d0877915de1e4444086671a3e2b14231858b2532218c54b884f0a220db456d488182c62ba40b88abb0a0e2a644404ab788de4a62440c5a30b4219a406c8aef0f2201e4033878111022764093846f19012a6688a89f382c628ea451c85707ba1b3c9d6486782920db4204d0d102c9058e0b193870cce05c4433840891030804912810090cf0b4450085d50b9a174c2d089ff1a3e25f423282d100ce1dac3bc88671dba1c4c4408a0909fa13ec5018a05079e0f74816488186921e4c8f08c810292281427c812b1405219e23282d100ce193c3c785fb0ce640e44338881141220b48cb8a05079e13dc501486788d2214a204ca3113d617542e685a10c9e28bc68f85ff08ca10244c38853147213f427d8a3313e640ba204ca31145e27ac033864f147a261c2ff84650f1e19cc4408895109e20b43e6835b06da1bc40b38409146a12d451984f71472214e0fe915882c7219c43f866702c605c403385cd0ba61dac3bc88a30e260d7427d834915320b4ca0789551246253c429895895334ee44c38a311452214c51a48a390ce228ca0793b89147219c43f866702c6173432491bb0186228c169941d12aa24a42fd8465016a3742451c0c3285e24fc51e89c10bf602c46e8487f97064b92433c16302e2168c2d0807b03e619a4324876b040a01ec03c85d30b4e16943b9858f222e46ec4338757018a099c1118017217241b2437c36304e1214e0a383dd0d9e138c4288853107a1f4c63181cb02c91b361e783630d99219e102911723764e5c06246cd84e23abc15982931e7d07ce102878101b20404a1e80c5039346ec324416382e2019c2e685d30ed61de445182d302c62e0c4ae86670f26255423481c9283a1c4c1ae8349129e1ff449141c985a625745c1866712aa193c491846903fa5164a07416391460b1c0b19405157229e423286671585058e0b888a3058e019c2ea85cd0ba61dac3bc81c9157229e44d28667158607cc389835d152a051c0b1875d0cde20ac56c84f9159e0f3c81c416382e2228c0e489a50b9a174c3bc876b058e29e40f9871306ba2a540a3826723060d243338ac30b42347c06b8ab900f2019c2ea85a90b4e1e043bf864f02c62cdc14f82a110ce1b344eb4867828e1dcc32781f5024e490c0b281cf02d205b43e487cb15c220dc3eb8447032e102c295852682c719cc772905f11020c743e6816283e7199c56185a11a3e269455c80670c9e1de4575878f0bf619cc440882d232e2b642888a9506a646720e4c171114607242e685d30ef21dac389835d00ce0d243c985a110ce199c68f8a93132e26744cd82672306035c03c85d50b52169c3c0877f03e62cdc14f82a110de25d4366c201020202e436690e70d7e07c408c8b1890df060c0fc8ddf10c6218442787d72396268427c899f135e15040cc41f38b9a1e043279159209a07cc0fc83dd020225d491289a090cf1e4c16394550ffa29b20e4c79300f601e403385a10c9e1de4933866701ae347c0e48867133626744d485fb0ce622044168895232e1bbc4d086c90a22265a433c5a10cce347c3c980670ef251248f0814702922adc54c85118b9a088c69882708393499c33387930ae217342d485a70f021dcc327834904e20acc111936d132e266c4ce89a907661b242fd94590ce6072c0e481f303f2221c43f882b12ea219c41f886f134243fc58884470a2205cc295840b0a4e268a9b6d44926da2af494c8a8ea6db1754943cb3705263d667ac83f31ea9499ea229454914705c403385cd0ba6228a6f3cb2520752cde59b8ece9a6351048c148a38ed6193c3bc8a39145e261c3c9847b03fa45642fd8a3d0e260d741a487fd14510db60a48de6856f07344514171856e475c9b68171056e282c1b6866727ea229e2e687b39a62098412a8cde8f4f01cc3d987a682e30adc8eb936d02e20b4415b8a0906da199ca0b8a0123ae17342e985a10ed6193c3bc9267219e1c4c4dc834903f24e8c6ef83db07ce218c42f84f90f9a20dc501897d089204a40e8816082e30adc1b686670baa17342d089eb02e2229c27e84fb145e28cc1f389f30bfe40be1e7902e914f0adc8eb836d0cce193c867945c82e30db415b91d70cce05c42c0944f114d05c615b8a3d0f1e27ac2fe836d0cce28c48eb85d30c9e28e42348673110e219c3248667146211a42d487730ed6193c8ac8b1103e607e42959287138205c43ac4d319dca094c69853a3856e475c1b686670baa173432790cf28ba287c9ff48a78c9e27ac5178a3d0bfe1e3c3398881105a261c4f58a2f0bfe4e8c4535267856e475c1b686670c9e433ca2e93ff05a23b74a0b8a09137217ec933545d93d628bc5188a39138217fc232926783f245628cdc79110250ade1b685cd04e60adc11286671696466a921c147024e))) (q (ReplayFast.packedGroup 6 0x2c6430b89f30baa174c2d0876b0ef22c943898a2f06920d7429f8067162228e2592c7dd14792c663ee80030cb628f430a89f313d6229e32e85a1105647044534b118f1a2a4a578c255047a33aa4c5c45b131527ce4f9846f08b62932570cff71fd60fcc7f047dd821e03943ee47cf8ba62c943e747dd8006196c425869f0fb92a7e43e873094eb12f427a4a41964a411c1fb903093e7291422e8a4092f313dc51a48819056212e518845b145d20ae415884a90cf1e242a181fd0e671ccc3b09352909b1224938484b9dca08f479048478f121f82401d1c123151f862a181fd0fc11f762e685d30cd616fc3ee87cf1dce0b7401b8802905709541248e72896f098412382531ce9043e00188810c2e043c32d895512a6116c25b865d0b4616842ea853f1a3e3c643ef828d05264a1c7af453f943e4f3413944b7927e043e00184b70cba043c162853f132110f61e7843c8a7f1974578865d0166196c5388461019607ec29f8a7d09fa29bc539806b02561a8c2a483cf01de12e442387be8a7f07ec1ac869f14de01ac433853f14ea13dc539410f8006220430b84b7130e08ec08747d380ae01fa373ca2f00d628c423081fb09ee0f9c4f98a3502920f7482786e90dce20aa3e7c5d30baa40ea087c1fb0006043c51e8a2f00d613f45708a33079e04ac96585490972212c27d87d3146a05240af47cb945e196c51885a10ba613ec27e83e7146a4b2c1ee904e821f000c32d8a3108c2043a2edc06b06b2118406581fb02561a841e781670f921f2c3e78837108e1f0c90684b9085a03ba29fc12b0a920f3c0b384b9108e1f2a087c3590196000c32d866b0b7e168432785d30baa190451f869f0f12417c81d8ee7006e085c3f487a9021e01ac5928d1f1a65043e5b186070892176c087883a896f213400188810cb624fc4ae84b708ba255225bc95d1246196c4aa865d129a034430b864112c6254c0fe87730c9e0e743c6858b10c6217c424883708920f6c1ee895912f2258427c8957025614fc3518a9f096e0d342419271129d2a7e0fe878d0b16218c424812b0a7e1a8c64083f5097125e64a981fd0f1a162c43188950dca0d6434f86eb12f21d8428985090e6624a45ea853112b52136001865b0cba2a7c162899114f229c44268af18c8229fa426c46b019607ec3b9864f073a1e344268543139631dc2c48a7710be21840bb883710fa111c39b840b0d46149c2ab8a72953f000c32d865d0ee628e44c38477153e2b863208a3e953f07fc3c6884d0a861624431885f109220dc5118a31138231949068a37081605dc29385290aae120c51992cb025612da54cc559236d27ce5178a3500d6219a478cc870dd508b605a812704591f061b7828a839f1f041cd8127039e0744478422d8a9a08b40cb49c58f220e7434f85430e6d104e1ac8791082525e603383fb0de20d2413c47c183f602bc09387c0921f1e442c5490b8162270a451d1890b090ade09383590f220adc9c8484d83f6049c058884c9103000c32e885790ae220449f82c312992206499885790ae0b3c1648a2290af27ac16289f490a73d7c2008f5490a305541a34513824e0e7c624854710c621843e687d702be073428941998a8a0e6c09380b523b60662426c39f21ed21066db82a11d9120a67b082ab1e451f8691993548fbb417c12a8ee68f7b15140588dce8d9b0ecc47a83fb038d1b166f482a11a911b0e6a282a11bc1144609389c488270e6c0fe858b10c21f5c093939119020734073818e882321040b687e0881f1f742c4417184c2094c0b843df864e19c41d9cb0d02e3103c0b88eee864f2c647738de106123a92170c04f25d220a403941c7838e338a16ac2d51aa60a4c6b742d585420a5c73c41f3852e355a0e5c2d505a2509a0b8c309063a3aa20b1c3f11da9050e23d8852821b051ca1f4091824e25e2001c10d0b4205c404893870cce347c0b185d50b9a16fc51d8a0b15762b14001814309fa13ec5688adb07ba116c1e7903904aa3b2a0a1c16301224e1c33381710b42347c51d8a0b158a2aec57484630baa173410a87de80072aec50580670c9e3b7430094150006116c81c81cb079e2b6c27b8ad080072aec487890b00ce2ba40fe84630f224b1c43392910b163204a0190390d861b1456d81d10286051442f803524e220dc284844709122b8c2088413000504360b189a6815b479c224409182c6269c0b18abb13e605c42ea85cd0ba616843b5877905c207cc5c1895f0cce347c562809115de1c4c1ae84fb06922a5c54f88a315b502465c18667158a257c0fd93ef055208ec033864f0ef21ef44338adb012213dc2888ad08123257c065857703f6243c4858a9722c60ecc0a388570f921f3c40688370f5a1f0c19384470892043404880ef07be331c05687f28a232e0c111815524e20d1c350812b02422f7c7298e4d07e639920f9c2e102c62aec11d81710baa17342e985a30b7e16843b5877901ca01ec0f986691a3e2b1415482db101221ec22d85110dca1c4c27e84fb04ce2b4456d83cf07ba40e478785df0c0914460b1845b02e2019c2e6864f15de1ef40e5851115b5072e1ee836d10ce21440e5883d089114460b1817113e617542e6877909ee14443668ad08f7b0d241a9827104462a5a170c163157627cc0b880670baa17342e985a10ee61dac3278ae903fa0b845c1895f0cce) (q (ReplayFast.packedGroup 6 0x31257fc65d0cc2191256fc39f13812b662478bd095ab04ac35088f095931a5c1a34a93828e07f41a69394951b088c1ae943895130d345144a87919a233c2de48dfa65a28f246bc21307961a5c2de4869844621a2409c813253248e491448b9916e22e42de48d591aa235c2de48dd91ba237c2de4a85834603120b8c171038d2a0e01c808295030b9c1c34a7f83fa04a48c4915e94d73b6c1fa8ed4931b122c28449738422083c8c146f18a22263409689728ddb1bc43ae86ec94c31d5435c4a5d8cba198452cc0030c8d295e5f1825d10d5294e53782c512a527e653982c3140527164ae82c514f126b60bb849c8b071e342a185830ee6193c42f8861106e21f490691cf18ca102c1ee8a5715c9160e3c685829357118c51749a1945e118c51848a79316118c50045838a86160a426c6a114b1158e2a1822d8f221a7c2c1886310c2225443e86eb0ec244c2087c1f90ac5000e087822d000619044d5410f8006190408745638b0a218405a87d70ac5210604e828c86b728e45188a3703fa243c92d8c64821f000c32e822d1072185c087865b0b4616842e985d510820d6c102927515922afc29f845b1a3e0db694387df05263d7a1adc0030cba20e430b865b0b4616843b5864f0ef229fc5648aed157e034422d853f06b6019c68f83cf15aa0db4579871306ba13e454d89ad15bd0db60fe845b121e4a64431885f1536213c41b836d18ca2b7c4268ae6908308b451f47cb9496294c22d87cb0a1120e651f8a7f0586283a3f0cb050d422bfa3e7c16f107231923e5c7730c9e1de45358a6914a61e440fe858b10c6217c427883706da31948e7920d14ba298c1ed840b091214a40ef84f48a93051c5e2422d800619743e5822d0a92185c51245498f9608b400185490cb619742d185a10baa28944ce899b0a7e116c68f835b079e267c27e8c4913511b1606880ad829602b21adcecf05260a841ad8f54845b000c33c822c86b72cc46de422d8006043c2a485d3040a4afc3e5872f0cb619742d185a10ed6193c3bc835b045a13f438984fb0f9e0d743f0839d0d4604ac3f883af279e06e436247e195822ad456589a115211f3e16188031402262c501845b0d461f82116c7cb06b6000c08785490baa174c10292bf0e5e196c32e85a90b4e168c2d0822d0f9e20a41ce87f09053081445347f19d9221041498b311ea11f3e001865b0b461cbc1ce86a30d3e2b1c5698abd0a9e157422d841915ca0ebc2069012845b0b0c4018a0d06d20e743c4869f06b23fa411687e11fb610c44dc81b91b510d6e001810f0a9217542e992bf0f961cbc32d865d0b421dac3bc835b04761f3c37284fd0e2613ec1ae83e71036099c1ce88290fe20ebc9e781b90d8a04ac53947f1a02240a48048f0d198e1fc497348298d4629ca3e7c0030cb6043c2a485d50f964afc1ad85d3040a1cbc32e85a90b4e168c2d087cf1052229e1d788a70aba1412414c39d1051229e3b98779074e0ebc0ba81b901fe040403d8d1f03ce034c95984f5051a04841c54829a04240a480483fd14dd1f3e001865b0cba168445384f707ce000c32d865d0d3e20a43e748a78d3e1a8c546435b8baa174c32d865d0b420d6c27e84fb13160f9c4538a6086b70da44f789f506b61a7c10a8eb8935b051c05649a18292034422d80ac914f17542d0865b07ce19744d088a70d4608545448a85150230341ee8eda93431a8c4fc4829950e116c54147cf8006197454187cf13421a8c18e8a8d099a1f1c36147658eca22223f0cee710520a845988dd28a931f2c001865b0cba1f844d2878d108e26b42a48990935b000c32e87cb0fc2289430b85d50cb616844cd89a9164a14fa423c45d08de26b23f0c7cb021e000c32d865d0b421dac3278779138a18542e9871306921f841ae881b00ce347c4238a7915862a5455c80d1028e116c3e780ad0d462b6427c8ace908f196c3c68add1525206e07f881b108e2ab6002800f040203123f0c6150cb619745888aad0586280422e87e113152ab632d865d13ea2ab453849c58f96000c32d865d0b42271458886170baa2bac5618ab90a7e116c592cd1f1649312622d8b258d3e1f3a588ca79058628224e2c7cb0006196c3c681fd1622150c8ca885f10c220dc43e89c495bb11742378ab2938b150c3c687730c9e0e744e28889158e49cc55e8ae501a22f5c90683dd0816295e52b8adc963308641384b118cba0e7439b8a7c955b11744534a6194821f3a4d0c5d50fbd211e08180d510351cde34f88468a93266c4ce8543073a160c327885f10c220dc43e91cf0a920f744cf84f9134115262a486a30e6d295e1ce873723861a8c5568ad309124862528c0b528b528964be82c313211f860fe878d0c9e27d450080d10a860e745eb87e107ba1a8c50284f9140502b61ee86cf015927c625d852893df28341618a7c93931a7c433498b93fe0b0c53747dd8a0e213428447cb821e000c32d85a10fba2c444f786170baa1f2c4c4898f131614fc27e8d1f131a1a8c3e747cb8cb64afc4e4884b0f95272630b85d50cb619742d0864f144a294452483b501a214fc22d8d1f13921f3c3518a5693df000c58887dd0cb628f430a84fd09f628bc42580030baa168432d83e7114e27c44f783cf2059296e4c58988939315dc27b854f0aba296c53089c9029210340b681f5248d2c464c380030cb6) (ReplayFast.packedGroup 6 0x196c53881f508ba0ade2a282b6863f075c79141cd8cae000c32540af94ba057c057818392460b144c840af94ba02bc001815f1706058632b864a815f29740af8b83260205840c180af138a1e44327865b14e231b4205846b0ee6104c4e58a99081a29da057c0af2376272a057c65b14e211841ac80af14dd060e0b08a5d129905860af8a5d26022e0c162816112ba060c8dd89288307196c4aa86590306073406180b509ee254c4ac83e708b60f746e141cd824e0e6c0c1808712ae1a840c180c3016a152c6a08d47223a35220b0c00302be0b144598b83116a459432d895501a2215c11d865b12aa1de43c0877f112e1dcc327831f125205844ab858b0ac21064957895a82c30d640fe87910d4204ac3778959144e256c296858710c6217c3e68849112a20dc42a816102ce12e437586ed039a00ac3b0840105c214542118448863f0d643c8839b024e31da0c7c12703ea1bac478889b112607343ed880b031e0a8418f44e18f22138243fc63705151506335887e89c307f42a084e10252457c53f82a310c207343eb81909103003c06f91dc8ddf0524363835915a9073e3638149190e1bba057c06b015e073a409c98d09e91d7635585088d8b0a846cd44e194fe0734270458b8aae2b62270c12922d1119e1a9881286b7243c363939282bf0d6c0af84fd1472000c1ad8c8109c2057c30d86590cb6195c52e876b0c9e1de4233871309f21aa435788cb1172235446488d111c207f43c6858a88cf193c52e8c810cb613841ad815f06ba13e4530415f800629741ad8c8109c2186c32b876b0ef21d740af84670e261b14353864a8d8b196432b88dd109a4afa233c35d08ce196c3278a2f10961b12233c4fb1471057e3ae8a5d06b6320432d864f130e28cc51c8a2f09f628d45118a31127e119c0fd806b02bd1d76001835b190213844c386570cb6196444085810a02228c5198a890eb9228e3bc8b45217e05545a588d709e922064c3834906ba28cc3aec1fd0cb628c45148a2f028e04ac231853d114513864c3875d09c2320432c865b06b629743bc8881145e28e410284fb100628d41f388d313d633a45118a3114520f7410d8f0491a708141a281e702a2166c541810291033204270835b14ba1d7451c87110cb2196c1028803110227aa3aec8db130e320432c865b06b61d744d08a2f09f228d41f393d7275e3faa3aec35b1902196c1a489a1145e13e451a814913d601bc8f0929d0eba1f249f68a3091a3234c46885bc91b7261c2c08c810cb2195c52e80030ef2236c5208a8719d34eac5144a8794ba320432c8233145e000c32b8a870cb628cc3278779144627ac0378a2914c2086c0958b691bda2f7c6734a41a05e235c2808f3f2871236e640865b1342320432c835b14ba1c444f5882b23821eca46cc7530d79232e46d88d922c9232646588c922c9138652e8856880b33a41298e7282bf0f740a491cf10761f34416884f02be101425584e08b17118c1ee8a410b15338e31686689947178c3104a61946228bc23186c49483496c8e749ab80260faa056c0d108c602b24bcc327038e0fe447a46c5944628c451a86c5145121363a8864a8dcf29046f345db841e09ba249c4930d310d6e4c38a3d06b61b9c2ed876b0aba080c2c745db86b61b9c64085db0006195c95f855f0c951f2e2d685b30cd11b9e1ad884d2516000c3e586570dce4afc2ad864a8dcf1f2c4e0800312f2196432d88cd119e24fc8b286ab0dcd25e651f878903ea049c34f8ca312f121364e08511010e4a2c426835b0f96196c32b89ab06c6176c95f8551083238a44e4ca31081a28da4d5c087109a0d6c3e58a5d0006176c28892bf0aa228cc32b865b08321dcc46688cf146228dc8b286a1081a272472a8a611c71176e3e58a330cb629745118a31127e176c517484d8f96196432b8a5d00061dcc94583af010e144435c884d1c8238cc884836320262b7c47047cb99c628ea1adc987147a0d6c51c47338aaa43aa1adc7cb0e664a2c6718a5d0006288c51d88cd119e196c8b28a311e4228cc4d58be506b53c863c881fd0d4204ac6518a35144e28dc296919510c6217c3e6889510aa058437581cd0ec24742513c49317c926ae32d8a31091e0d6e4d5835a8f97338c94587cb25161e446718a5d0006289a471c7810ee61dfc3bc91652186084410988e2944f1dcc51d88cd119e270432b9165024e31dc4e4c38d0722404c516473394724a2c3998ce30f9728ec32d8a31145226ac9f1473399c6297451d865b0e661f2c513473399c61ccc51d8a5d00063c8488489c89e433c841c689c8a05f0d0c1a0815104691cce51f81fd0e65404e1738c83870a320c1c347338f221ccc4e0501182fa0a320c9c78d024e064a7b0c1e702053cfe9fc92709e47079c0804eef8ee61de417388e39dde0d1a470c8e111c616f2409c1fd121e45844094f218cae1dcc0ba9289070e084414682e71e41204e3c888129e43006c8b24f0f82d60e4488d4f0da30e4652777c1df0715064e2a381929dbb00fc09a4ecb8c5a1912754c20f04260d026b7c637166134c68b086ec99c719ac640c003178931de2a281928e670e7c399419383ea465443188610f9a1f5c0c981608e67151c34f873298c74acc0f84c4987d649c25f1c5e30c392f1631686468eeb198c3ba4b25a30e057a564c155159249c2582c00d0036))))) (q (q (q (ReplayFast.packedGroup 6 0xacc0cc477f84261dfa3f9c10b0fe5268634b89a095532aa44eb4e4987ea3e6a427c1f9109d37b64e78a2f072a2a8a61fcded187e3e5c1f88f9c9bdb3e447cd83f31f51237e46f89868cef1e4c33b4b05960a11d42388ab895532aa41ca8a3894eb142453a85069a6b2b841fe83f71fb9213e3c98d348fb7213c3ed4de7801600640624d3588ea4662674cddf0bf619da643ce5d09523922636d3f308f65132631c4f50a0d31868718e0a987f0fdc1fe8f8c98730fd46e24c2587fe3d5a609c3ff1e952f5e3c99198960b2aec2378ae895bb3ba48089144891b142424685068feb17843fa448f891e15b256cc5d301552b562158fee958f1e4486a421d8f22474c10e4ac388d62aca54ecda301ce344a54dc40d1b8d2a262ad875887270e441c989dc950f09e41988272950b1a7c3734a7f862e396a53ecc3f15a129861a78a9a8a6314c44ea4a5d89221254281477f8efe0082520c27904e2289e01c87d2944b424c2c44a07822a3b721adc79106b527e655e835913352686090849c92a325444b0495986b225624ced3b7062640ec82783f51a65265615b84f4932700e403f49918f1a2f5a4c6c55d23e51d6e33c875a92b707542c749598f2201ac23e8bff03a250aa4a6c67118c1243e0e084cd0375104e209850491e30fcc5b148e187e623d246ec78915d9236e09092708feb01443fa48d7855629ba46ac5d30c851dfe3c0877f0232510a469c17d2835234610288cb81b20402417c34304ce0d1a203c82f080d232613393709173084c08e86be914f141c0aa836291473f2c17f8ee6912b3b047dd83072041224e06c8452910b1e44574487f80524362427c1f903fa25d2424c5cf17c5211e2f583e69077075c9bc406581aa0544032482986023ee240dcfdb1c460c247da48138292051c54e480b91ee116c47d47f183ae3d823edc9a503ea275a3e3d06927e91d6e2e68be28dd71dcc3bc85b90d321244010418f8f021dcc3bf876b031d1b2e31a841c8b0717ec69a905107ea410a29fc3dd089220ec41b884f10be4d9c9c4453d812e02540f8452d8f021dfc15982b52751072e0e593e689c31e043bf887f1082431215ec11d06e20bb215bc05d07d5073604b8a84833318dc1464197814207c20c7d149047102be0cd80c48123057c52e809128ae024452e815f144a057c0488a5d031e26944d480af039a065c100865b108e195c3b992750a12141c375852d17aa264c20c92af1329065e0af865b108e1e4400188bd117626444ce897522ca0e6c0fc80b50a8a162442f8861106e1f5c63282bd032e268c0b48733135d063e3b987810efe1de40018a5d015e024432d90bd039a102c32c899b07a6141429e853e8253075491840919902057c52e812913de024409486570cb602bc0018773031e12e448a8ac712262bac8b281990ac2162c20c92af15c90666048818f056e02ba0c7c129015e024432d815f031e2b1c5798abd0332104c270858315d50666094815f15e60e7448989150d722b4c35185090cae196432d80af14ba057c95f88290fe10246094809102be02bc365840b0cb6276c2708aeb03ea0662365c1290cae196c0af8a5d13b60ebc1cd84e10d863b0459882a11b61161e94782388123142405780910252195c32d815f14ba081495f92750dd61386563845b1579024609480910a121ae40438657015e29740af820524ea1b2c57986a315a504a652e818f039a04a405784b909c214b42b086570cb6057c16180030ee6301c50088c7162245942c58419255e281a296c65b015e12e40af86ef0ac2080432b8a5d00061e043b9877f0ef249d436185070ea642f429e8587020609cc05d80b90a5a035410783cb2801138605781cd02520ade25c8508825302bc0e681290816196c0af818f0586297427089b9162207d445380b5056d1bbe56e8ac308b62ae22c3c6590cb6057c05780030f021dcc3bf8779185203fc96c807b1a3e42f42c386eb0eb61bbc1e4890911f6494c95789048eb723cc9438c388b0f196c61285870ddf196432d80ff1a3e1de48b28b6910264acc0eb810089c302bc0e681290816141c0018a5d0f021dcc3bf8779217a196432d876b0a7a03fc139881b160a083c11484e122c914f632b86590cb61de403c8d1f0a7a09c445182388a7b0d8c133927102aa235c1a344e189163122094c1cd0cb6057c0c782c3015e297429e89f9137228040948b1106b21382094c12903ea0b0c95f85510a56281c05a816d081a06443ea8837241a116c4c546eb8eae1b0e6098ec1052a3a0a29ec0af0a7a4afc284453d810e26bc0e68509015e141452e8657040a49d432d815f0a7a1b0c37587510d951b0e3e38de08a7b081432c865b02be000c3bc859b185203fc36181e701a601ec68f8c2509ea0f2c29e46eb8d422b0422d8ab48b0f2b74484453d8cb61e043bf877922ca19345b48c628a5b06cc8c984da8a2b10fc559418f831e3202209c55d257d063e52e8a7d039a02bc52e818f1396104c53c84b98abe4afa209c00311ce23948b2865b14e2195c3b9841314e615842c58419255e29da209c1fd0cb629c422e890f10c6225442487cd0a7a0d6409586a102ce1bb425c840114dd102e2ad92be831f07d432d815f14e202d42058a79257e14ac2ad855114e629dc094816d081a06443ea8855110a1d6c3b0835907361a840c7440b816a) (ReplayFast.packedGroup 6 0x1ad29cac3c90ba64e529f9d3d70f0a1fdc36c84150b7905ee0bd8020a7df07842268528a16b0d4c85a53eda5b203fa9f3c1e709e94f8e0f08528a39b1c842945179830247324adc7990aa2256c8bc52b9a572163a9ebc7250e5216f29e7c65b0fed4f3606c8456a793010c84c53af8c624eba9dccbe30c3a179c22b53af8146107a9d6c00b003a04da9d5c00727914ea62f286d90b794e8e02c8992a40700f490153978c5e18c429053958c6216f29c9c20102014e462d58646a6a700fc9a94a078366281a262c4c522a9430601c90ed089a026c28e90c103e14e260da917ea6f3026c01053718a7a03e44c9536d8132008204ac09501361fda9b3c4a122594d5608b8020a6a706cc8cf4ca58b9632929a0c7930b114cb635386ad0ee94c9e1dc86d70f090ca636087790652086415f530b8cba461a77dc79f234e3bec846910f17b244c49a452e9814a4d02965c06325954b9630a860f0b794b3636a8712a0cb1e7c32d858f03b2115a6eec003211933c6832823899bb377418e83071c2d2fa67a98f5707f633c2485c0b3121529ae66e8be914d54b2e2f983ea99bb338466d83f319b94b0e525869f14913a861bb92689bbb37741848ea0a517197485791f5a5160aea57ec5ab0b46188a40bd20905dd1f860b591f5102e4b0a351c7e10d461a7c57e52c7801e036c11b90ae8d1f1a4c3478784a5571b643c2869309e94aa69a288772523036c851528b81b60a3a943d13b0bce0adc03190aea4eb17a411b46898d121a1c3c2527384ce0212935c26922cd499e391838aa4bf04c40999172a4b7173430e524d8da61b442de52478f3645ec36886a70e2519d6328846d0ce9490e32d92398f3e19f2919c1fb24d548c610080d924620402691c2011a461d5c0de5231a4620364622865b0fee1e5c33e931b0bce4c4c5f2523181b2423a621cc4f168610c46215229837a02a4342515981b242345e187f69df7035c2cd4a7d8ba24262166c2cd1415255e53e8956849b456477d8259049a39a2912c3e7108e48662f78784a41b2f7430e51dda3ba18928fcc5e904dd479e9668abe859b27d41668932a07f46cc15f8667108d3bae964802122e6015c15f4afb9dd640fc57d4f09847a09447844e598016004c0404e4f9c9e39628f1cf911f4e12c470451dd84de17a430e4b01a81e25045808a46954f2a9c51951db9466507c5684eeb9dd6411a8e9ca3d283a2bba4d5c5b11355474651791cf873a2afa8e5c5ad056d470e2d09326a3630204029805908ad45667bd91591d11467631c8418a33318bc3224ce98f1e11ec67451978c2a183c87a518b86d20d0a8c4c6110c2e43d2016c02d16b1461e30d911b8f3619f27f6c5e70c41187e2e685ab0c5e1c3430f4fa3831206347014e4f9c8a0fcc7274f97878e446a799cd9105363cca69acf971b2210ac7d14ae195c234d47f383f11fd9410e31b90429f1b06d47c64c258f32309246ec79111b922163c78884a2f31c84a314a8d8dae2a32564c6e115912da636c8b688b171c942c54a998e422a628b4c6e1287131562f993f8829f053c62a471b87461c6a3e2c3fb0f89074e2b981d2a2c711b48d851619b4e367c1f98d9ca2bf01648fc5131807244c233bc6771bbd3bee77d823f1d31456e2f694229f6b19e47da515984863bd2898d1bb0189446e2f585bc964b07f45925115886a10bc6d151118dd23eaa724c0090022020a1b6c98b1c920db2885c42f084a3e3a87bc6350831438e50c8475142d3be64158ef8a1b3002c0098082961301645a54b078b9a191a4f1c9e3161214cc58342cb93fe2aec1658a6ea1ab11c451050d1807a4c2a862c3f107fa403a861c5eb0896347a85cc0571ff5424e01b80311a7141a62148dc6a0c70a6c7a54fdd9aba108c6ad4eeba0c612ac7324de39bc63bac6f44de3895212d46f14c619fba31848ad504fa09e3e22828c433086a3e4277cce931f52090c77c504f9d16090c77b504d81ae03ea684c5ed046512de25b8d08a08717b4888503199f63dec1278ef4a027284450b8469143132fe7bd8f71080233ea65cccb907e632fa808cebb08563afa7f4d179268939d66b082411ad538b62ea8bc4995732ac1218cbe985b35841278d4a95e30aac61644b7896e2bc49fb4ceb9c4a38cc2548e2c99cb095c6724ccf9cea33ac6708ccf049a335a675cfe904b208fc6754fe99fd2345273ad01104c6092c12b8e74a0234044735824f1d6d404612d82411e113fee2f682349fd3090c6734c2d849e30b27f1cfe3096a12ac7fd4fe39fd212b47f14eeb89563baa7c6c03f098a4612684d0111a123e346695011a022442c734501184b6090477d4fef9a1209646694fdda2b612b425a8f929f7700248f14f8d84b6090c6724ed19da237742568ed69c93262c2378b109a0334047c88f8d19fd34067248f8d07e23402724ce491a093e361fc83ff1f193ed62f18f9d8b9a18827b0cf331f120a6474c4f3fa4e2141a791cf231a0a3ea42008f909e473c8c1fe840319fd3c8e68483ff1f2d24763f88129020626d415b491b9236342468083f319fd246e95483fb08023e3248cc91d123211d448d491d88de11c448e4f218cbe43b44494cf59fc2344c2008ff6984b156c2c7485390a633c467b83fd19e9214e4298403184939ce7398d1d1a2e0ff468d4e739ce6100c20090029ce7401c1ff901e9cbb)) (q (ReplayFast.packedGroup 6 0x4a84a0b8381224217cc8d9820f078e42fc34684078ba652921c0d4b92596021402c8a8311a2101c1c0850923661394041803d00764a4c84594b522b6505c95083bb271a136c3fb93430a3615544164afb8e961e82416c7a10f090e068d984e52596021402c8a8311a2020c01e803b1c92422ca5a915b0be6505c10792a107764e3403383db078e13e4416838104021fdc99c8afb267a44141ef533d8ace15b299cc7010d124e521c0d1b309ca4b2c468908b02aa52d4950914f22b6505c1dd938d03e20e0499c8afb0e124dec85f533989f24ce43ca89318e7e1e12416c99f159e2ad40fe882c8acf1e5449892cc880f4a84a5c92cb22b6505c042938d211652d48d9815500b22a0c041803b007a139420384f92496453c1dd8567070307c4a258381267a302a2b3c8d10402504c60587090e1e1e1487087230ace2b4457dced304aa2beaa09c37d0f0a1e543244da78d661d2c26d4407a97246cc84592a128aa2bbca5c908b06564b2c042805915062344041803d15d2101ca098da704aa52447574da79b4e10c47f34885a9263f9a203d2cb010a016454188d1110a019c1ed94bb080e2aeaa5dc1fd134d52e69508059295f49445a582bf01ae0212950d2a1010952a6347849ca92f525c33e53f3a96a0d12950d29324ee31549f994a90122016454194af063e19f43c387692856421c1b382d5254152de3cb932aa96b17bc3709310a9671d0499551a982d615141ca80b5235152c62348a10880f180420354afa7e6525e2f3916aa54327ac5178a3d130e288c9508a28a91f13ec9ad4f09a5264d12738c5ef0daa4c424dbcf09136e523a737ce6f1ce210ac6b5cd6b047a525a6b5cd6b04aa352a9f9d38d00b20f1c9c3879b1dae19f484685e7241e4c4406c8ddf0c622a0c94990d90202076c9f9841e9daf196c5844cdd99ba3b5aa56c34d13f552ae316862f0f0952a6a549386a53b051c1a9929ca3b3172c8ec54a9a3ae024494b54a78cba522a90fc2b1243e4ef2a52d12b0b7a18cc851544b866e512aa51d221040207c408080b921215286316863323552c3612a8b0ca393494436594a09657168c59546cf943a11ac51044098d9e052420491c8a94321dc15d549f952e0d344d3549d8d16127220bc0dd082d526e35386ad0b79476601b91d907a152669288876a9070e7c557536d842201641e3803926d93c7636b83469e2f1e6ca024ee18c66520a737cee11cde092476a4ee184aa08f478b4e719ce2095411e8f1c9ce33b841248e70a92f09246b0488f911e29ec164895ea92b0364069841ca9273fdc2188da6a923354c2188eb2a91f3c2473582491d6d5236048864b29171e5c33e4f0984aa3c22a44cbd90189521e3b494858ef219f2a41d3bd0516027415f4417882e1fdaa40c75111a94a5e06b82be9bbf03649e7497b8c661672416c47b105a377a498d32d0d5a444a416c863105a11ec94b406980d225ec498806f124125ee036806b12f501a64f6894100d22622428c6e110a1440e7b683051c213b5e8818ed6a8ff1cac1c5490b921625029a1c41f28f64d0a28dc6390a36107aa3ec615249951ee974914f083551e62d685a50c3951de11b913900b6428aa3ac843090d51ce2e89382a8e3145c24e546f860e0c6418e8e14a8db51b418283171f7d51b672082ff1c4151ae11182be832b05ac1cc8194a8d3350470182a11bb5519e2d185b30d79435e12d90d6a8cb0e4c4e65463908a2dea545c3b7151548462be9210a8bb482417a4f0f8a963c3aa2dc5a50c8551662e98646a8ab055437090bf068e088c1b45451800e4bb222ac205013611543c0866328791d6e135875b057d513e10081bea6ab00ec9aa544d86123a6aa24cd09227219f20cbc289013a065aa22c23f048233ea672cce51de93f8e28c849699d73f8c67552a184364a82a21c5ab0b660bcc8175441a656188aa1ccf991b2610c47d5542f934249c2a15c369068944a637085049d9b3b348948ede9d9b109c2188ecca84f1de485c8344a84718c420f541fa00e400c1fb8ffea83b184c30c85bc978f2f1c599541ba8a207c2645c4310856322a9a0cf7f1b0610c47c245758b6e15d2992c3631fbf421456acad51b3a368c2118da095ab2b547f084271fbd2b562188ad4a27b16c42d4861ca20733747e183051c9931e62db85a90c8531762da85a70c85302e36b834297e7174489e4bb5a44206ea5bdcc0b07762dec5f38bf322060a545114bad802e001c09a4b7b98ba2eb45da8c7916f60edc1dc910d264946962e68feca20702341558bf29f471c148d24c979f4634f40c58d82991f083404587a2949b11d45264c738afa15fc0bf4b5796ae323c9c58c72991f15fc5ab857b192e440c6474c978846325a5abcb5726c6323c2138c96a66300fc9984fcd88ea4d0270ec681090d12ae2558e2109523872255c4b509563f32597c5d52609165e04582818b2e164c2c8821f843e0a022cbc217165e1f9c2cb87fb05012cbe59782169307260c09389bca82f3154a0ac0e325951ac601f922c8d531ac435485bc99830eec3328784996332c46608307195150168b2867ca35307e48d4417f8bce0f9a0bdc17f02f54de601c937893470d644d153e788a24fbc3fb4ad7a7ce115a2bac5a90c9515ce2b9857515ad500e0c0872d070d50062f39310a7f3128428453f792a611e455d53f58b9e) (q (ReplayFast.packedGroup 6 0x169c2da8647017e035c1e48a99120a10e44678dd711f608041dd801b0b6a19748b691a728d60a3c463871b081a512c10a8bb68873169c2da864b017e1b1400d85b5234e0a3c2dc801f05e21c6a21bd46f28d90ec61998236873330b412d8e74832b3bb475382fd1d6905de7b58fb1060e3a5a067c3c907964d2a065c65117ad02fe05f865d0ce902fe6eb88fb116a0f241e58461017e23bc8bc8905081a00343de80ca801b006c00680c081970f246e340bf819e242445a8dd711f6118405f883f122d02fe06580cf121222d46eb88fb003600341e4871902ee230c05f81f7016215341cc81951b961f5420688150b32494c4824177878a0f1c1e48887120a23dc2068537206a412c0b7c3cf07ba23f427b89008197033c48488b51bae23ec23083c50792052c48b80cb03ee230c443855d120a23f48ea88f682d70f3c819414b916a006c1e2800d0792157c2a8855b118602fc48288fd11ee02c420683cf1b75032e29583b11bae23ec23080cb0aee0f1c1e483cb0e3205dc46180b102d60e643f0819504f61f543ec881510aa1eb43e1816f028203bc4828599057614a43b884f51202052c4758223118e01b447b41778e3214ac6eb88fb08c2032c443855d120a23f4206816f10b2215441a883d1142111c3af8436819f22d46eb88fb08c20f241e581ff02ee14ac418890522f223bc21c89170f1a1c642c488610fae21f40678915032a230c2ab88fd0d3a1cc20cac0b10329033e0678dd711f6152422088b508c219d400a800d078e1b2430d88f7118e02040368d268d93446c33a454982ee14ac45a8dd711f611840ff8439122e1e342c4885f07960f24418890522f223bc065857713224b3c2a4890107ba23da2a4c445122a05dc29588b51bae23ec23081ff0872245c3c6858910c61f3433a83c7079649c447588bd11ee15248c388c6888b0f1c1e586c90d8e23ac938890088730f2c1e48831120a45e447783b10af605dc29588b503fe375c47d84610cea032c2bb83bb0f2e2f9439088c30f0a05ac21c89150f2246a44674439a64e1b544758901029647f2067c1770a5622d40ff8dd711f6118406580cf0ebe111c41b91fa819f22d46eb88fb08c205dc29580cb03fe033c38a84390b12289442f883712b6111238acdd711f622d4065846103fe05dc29580cf106224141e483cb0162230c54c8557266e245c47e87150f1a1624430887d086f0f241e584370e6212a482a483182ee14ac45a81ff1bae23ec23080cb081a033c21d87bd8166233a067c831106a20dc43280cf088d05de6eb88fb116a118400d800d07924abc4828177118602fc3de4675922222d433a82d3119d256e1fa88f6907f22d400d800d079246ec4ad88c3017e24140588a9a8ceb22d46eb88fb122211b484188f7107e0f3c33a88fd0f1e13f448a48878aa605da41fc3c51f2119d66eb88fb122211b406583c90cea221c41f91b5081a24144ad8c5ca10722d46eb88fb122224243c991629baf199c1e383c901c6116266ac65b08a105de0bb9252910b22d446782c511cd1b162d385b50c8d159e071908287034e3495083bb07023b5c88286c50f361e146eb85668d8b22144f5805925420e0476b808507be49cc8b6908b010600f4965918b1196080444294970f2e492c3628369217e0dbc66a8d551d8210c475d51058bde52d468f908b24a11b1695083811dae4e3402c86c524a20fac2d085ab0bde4a2c633864a8d8b1b1444289eb25420f7c84583811dae49cc949918b078e0a7c9de8349217e30ac1b7803b062251a2362d2a121160f7c362910528a91b161c08ed72542422c965918b110a49cc1ef90bf24960dbc4f5829f0d89375e76b92730c76455a442d2a107023b5c93983bb271a016444286331ce21e6c3c2915724a23b846eb83eaa2af3b5c93992c9078e455a939d0df282e428a8abc5f3252631f41474885a5420e0476b938d110a16ac2f785f32516375e633932a910b4a841ef8d1f24a2453c8458633296a0554949828f22ae4a841c08d1f2316453c3199293051e221412a825f24e6375c6a95273910a097c12a83812542347c8a7863325260a3c76b8d1f2316494484592c900b20f1c0428083185200f463e838706563acc2188eae910b45ac02c9273110a020c01e8ee508623b52939d18b22d622146b0518b80b22a0a442d2a11a3e494484594b5229e18cc1ef9293051e0554442915786de462a442c25104aa4a8468f914f0c66494484583df07024a4c147916b1bae18cc14783c7217e0b94615936d007a22126ebcd1f24a2441476b92c900b20f1c9398a83185231f41c34da79ff23b9c18590208acf45b404243dfa36649449ad4381a34a4a8402c94af010a46cc84592a10ace4414a2a85670e12441402c8083007a00ec1c083df064e0ecc66e83fd14312bee498831928d924c64988de90606375a498c30106363aaa2b3d15b282e4b2c8d9908b25420eec49887f700b20f1c9c6914f296a2a0c4688083007a00ec72492930be6139432490bf041e159c2848afb05ce0df48ab8da70f092bee1798733268524c68d9908b217e4b2c02c83c7271a4a84107941722b6453ca5a8a8311a2020c01e803b1c9217cc1dd81d506f624c49bd82f313ca16cc2d286430ace142457d84daa67349445a582be9263512c86d451f8f0a147ca54482d8e9624c21c0d4b92116) (ReplayFast.packedGroup 6 0x3461548e1801a48d2467c00d22f5231e006916491530034454488b801a222a461c00d222522be00688ae9183003487f41c5801a071245ec00d21e922d600690908c9b003432646bf801a1afa010c00d004116f600685bc916322c414991ee91633a0c14b8d5c914321dca3d90f72521223e69d831d1af9221ea268e86910b083c25b823b21b1217e1b3908702dd16c63b9867c81df078c07745a98b5216c431148598426083c78e4855871a2bea41fc23d288920f601b8ca48a5b14b41cf469d89161a7241bcc0300310ba62dd82e88b6b05e42da401f806e007a41ac6931fc520ce32e946a902b133c987480b980e1cc23eac0991d41105e32f84168dd70034154873122e514fe231853e8a2716ec375410f8a5e043a0fcc1f90a25138679093cc873f18dc2704193873e064a34ec5ad18910b861fd82e08b6f303459b40f588fa03d2174c6db05d10fbe2ba873107de16dc13e88cc8b6f084c38d88ec87df08ec009820f0422002c1f78e771de209040408cec87df2334398820f04220854733821b2462084c009820f0b62084447488f910a20fbc47f8e7f07ba23ca00cc731042220543ea88cd04fa3ca439887d5119a1c6434e8575003216dc16288b31016241c918841d11f22a6400a8902906303643fb48158faa0e3c466480b8aea46ec34e47e19ada0a646a747d780fe09d234ec8c1119a15d46f3821304223ba434e88ec8f9f244c3e788e88fab084c10885751dd223b234ec3950d391f3e109820f06ba033a3dfc90703fa22ea3ded26707491eb67528eb305f637823b6c8510a0901b6036806f11610e661cc8cab19511d7e27e83688e6b16a410785b10c421c44137473191ca1cae107821121be1c62140c05105011c662db85a90c8d1c566bc82931abd1c068318db08d3b084434e86c50d93355414b8e7a8d8b0a4c1508d708d3b084493f46758e421d62328c00d01b20ee40aa86e1105e26d445c809702011826101855d037916e6005801300fd16d6172838a8b5f17a4135914c8b4f13948d94599870e0e0c31d8b308b2f036408145898dea1c043c24585836a026c8e245838cba509a2bbc5df0b8a090c30445718b96170c74c4549807a020229dc79b0e2219f229ac53522163e842118f948a6b3e7c7d384291f2114368398f8a88d70034393872b25c9112664b9170888b196c88d44419b6240740c48e3a859b223c166443d887a345c1fd9006887b0fd41f98d1c8877171c1e8443989424bf2207ccdd11c20eca056c65501590f2e3cd861b0e250f26a228ce4878f1dcc3ac43c588023d6a192c6d706890bd63c69194849b10c42548dcc83ef3fc46d241e58ee21d620b5c78f02d5005622e801483a7158426d4191873629420b7c2d502db3c9c744829b1b0105ae2fd90b482d32a7c430414b88463dd2078c42b203103be0f28784819f1b5c1a040bf805e165a00fc5cb042d006e4db824c802b14bc3e7400d91ee02fc484800d0872245c1e283c70792224c47d8463002a230c54c8905081a4abc8198561079e23f200ac0bf121223dc1e3800d0792224c47d84630036239c06886550ae210e448b83b50b72007c00a83c50b5e0f2c0fc85450b0a217c41b844918ca0f74482890122f2033c2aa843b24e20bd447e8169047223ac1e787ad1e260c947e040bf8872245c2208905001a08141e383c91126309447d816b11f9003647b80bf11fa052c078801b001a41d41e283cf1f2902fe0a580bf121203c4077800d122200541e283c709fa264c48a8b8f0b0623da0a5c439122e02fc48480f1019e2414077801b11ce00344888653116a03241da8015079214d447e84fd09ee24545c788f7117a264c48084450f1e17ec03581fb0292074c69640f181de02a40068911116a006c473852b01e21db448440ef916a10e448b80bf1212052c207855f01dd052e21c8917017e242422089050036003483a83c90796052c6c4850d1b19052e05f890901e2006c00690751b1d03c621c89170882241400d800d20ea244447388b5019214ac2af855b118623f423c81f702da03c43df87d7025a0642077c0b1118502fe45a816f03fe006c473800d1222194c83a8bd6801b10e448b801b11ce22d4064800d0a5602fc48481ff02de23dc2c288650f86052c47e8561118602c4077443b87920f2c8e6414b921214ac0b781ff0b0a218441988cf016610f205fc00d0872245c05f814b11f50036006840f80360f141e48885240103be20780ee82df1204235816f122110e639785a70b6a192a207c06b117905ae206816a82df23ec05fc3c70792335200dcdd711f602fc484801b08c623da00dc43902de230c1e583c9003645e4482816d122e02fc484878d073e07e429d840f024e22f205fc0bf087614ce32e8efa887710e40b783cb0792006c8bc89051186245c1cf8dd711f61cd4488401b817e05bc2d3801b0b6a0a3c8d3864482df02fc00d85b507920f2c21d890522f205bc488828f234d05be21d8905019e0f241e5855511fa14ac8bc88ef0872230c0b7890903f23f3443087d71e1d10ee21c88c302de24240fc8dd711f614cc47b84630b0a218441988cf081a02d421d416f8872230c6eb88fb078a0f1c1e48441120a103429c8549206a412c0b788f68a93375c47d8441120a10342ad88fd02d70f141e488f7101605aa220c551019d10e62d385b50c96)))) (q (q (ReplayFast.packedGroup 6 0x9c0cd90a682b7009c5a483ea80ef015c13591be8097120450d40498fd21ea45b1402d8e2249aa013c209169a2d5ca1a82df04120e340168b71004e012c5e58b6126d61b943888b591ae22ef4024810b095a2c2c5e083f702b62ebc097881d1042207c42188730f52121c24286a50c06137c03b415b969a2d5c2bf84c926ee2bd421f8bb680ef1e2c38b8b4d0ade19b43b2404b805a012c18e8c9d0b3d012e5a68b570af215f49cc802d193a0b7c5ac804b04aa3062025c2df05ee2d640138b9502b64574097881f0f520fcc0249217225d009e0ad82df0afa15fc01384c322ea31cc9c681dd16b2167c2418241009235c418e803327620bdc8ae889d08021ee460c402785be2dc41e18b4d16ae15f42bf8bcb17822ecc03b8b6118e64e34256810b16b22c5c6b8824f0096009c13f881d113a2ebc59384c90b4207ba13fc20b0f460224024820b212e21b43d18b2104fe0aa493b8b9c89870b7c5c0831d1911120e16f8b2d063a2c4a17bc2df18f60c745be42df85be08261048b4d16ae132c104938f0059082617b8bcb18d60c5c1048c3d172a04545a68b57099a4bcc9af8b5c85ef0bdc241407580520134120807489072eac18e8b79169a2d5c9af9389168d0bde5a68b5706320c6c5b0935f27a62cd20adcb4d16ae120c26193bb16e100b617b802d18b6056c6208319174d07ae00b828e82b70bdc0168c5b169a2d5c5d3831d26d22dd2016c2f7041230745a68b5703d61dec5d1802d04320d14413815b0eaa174c3468b4d16ae135e26586bc8413082418082ff05ee0c0c5e58ba7169a2d5c26b87070996454226bcb4d16ae15e42bd859f26be135c6078b3484130bdc58e8309041231045878c6a84132c7410482f70612316c16fcb4d16ae1d549c04209963a049416f8b4d04122d5a58ec2df05ee2d345ab8b1d191a2dd4104cba104112e360029248963b2c745c68baa963b2de417b8b1d18812e8e5a68ba316ad2e162668bde85ef2d345ab85790af60bdc5c28dcd17960c3c5d581b727a1373617b8b8506260c2c6358c8d969a4da45ab42f785ee2d345ab802d1747132c64642f785ee0d240ad8b4d16ae2e143aa911d09961c142cf831105f62e8c3468b86970b2e145e5831516c12e16188831317290bde1a4877b03d608641a28b4d16ae15e42bd82f7099a2e14189830b25fe31aa5c2c2f7169a2d5c5e5830f278a2eaa17bc349169a2d5c413937d170a2e8c17b8baa82b7056c6e68b7506162de26e6c311062e31020adcba702b62d826e3c247264136561a68a949b1b27fc1aa899a9aff00ec09a4b8d971a31ac17f8c3c984317a43104b8d860e0c646104b718af615f4104936516e22e3264ec5790afa1c442834bc18d021a0c5e09373174526fe2fd85ff137d3236382915098df1c441b44b71993a0c745e0420984122e545b0830716e108261048c3d060a2f2a5a8c5b30b4a191a5a6d36316a231bc646938b08662d32638c5d50c8d012e026804f009531be637842f19192d46214842d084a31c49c58b5098b3001462c4d718b8217145e54d2d893a1a2c38e875899630edc2bc87990e4617aa63ec3d507a600148644c658aa24af2556c00700f923fe01c91769167200c55682348f7f09c404245bb8072264c01080f90a7916e625e912c80db173c38380aa8027004c72c85bb00da31f4632406d8026231403688f280271c6410780130c3616e21adc7310426083c3eb8d71055639ac78583071dfd004e1ad83630026002c696435b841e084c4288d7f0026002c03f82730bee23cc38c85bb11660d6c03588ba86b70064109801d0016071c6328135036e06cc8f9891311fe32c43df890701d60d6a6bfc01300160d2469647cf86b20d343e748378ece1e5c41b4d7d9aa636a41838d949af30c74709421d890208726b8c21304223cdc73c83071e8535b642883629abf3da4693cfab060e3a4a67ccd4f1afe0c1c6c94c65842633923ebc2131efa3a241838f628b7722cc2dd8cf90fae31922ddc0190b76349c3eb911e9a4f084c10788c5110a16a438380cf1a4e23a269dc753003134b603f85da8faf004c107800b0e121c143eb4d278e62083c91e4cf9803216ec88f4ce599a6499467c4cab89fa04ea652c213024e325e7088dff060e375263ec8b318cb1cc416488c48b7316e413941e383c6076c9144b4980c22d2231ec0a50c7a0a3262ecec906123a7a624c0e1004130b685292ca88db11b4a0c4c2b84aa17140148c0d809e03b49758c74965f18c42ea85e7212a001400383eb07da107c2258a9f15f642f43c2861d0f2a2cba263c5cf098e1a2c38386ba890f042c243437986f20ea2057c097015d18363bc876b0e25182e30d84448b2318342c8860a8bd717ac90c400d801a3c5a603c00d2949300e00694a2880f00342034bd7801a526a5dac00d24a92e66006947c971f00349aa4b65801a5072354c00d0d512cde006937895f700349eb4a9f801a4ea20bdc00d02f52a6e0068bb494a30034a024a25801a3baa4c8c00d24bd256e0069222922f00349104915801a4622488c00d232d24260069246920b00349264903801a4cb2480c00d25c91dfe006877e91a7003446948fd801a489a45cc00d11711dd6006877491c7003447148fb801a2e6247cc00d16c923de00692ba91df003495948ed801a439a475c00d2255239e0068c7c91cb) (q (ReplayFast.packedGroup 6 0x50f44da8651117229b41918e9e8fa71ba41568e7b052e355429f8ec101f24e2c75d89f51d8e09c41fe940717ee1f4c8d94bf7988a108c6188ebe8fa74b2c328931e8a7f1ba41568e7b052e35549c58ebb0a7e307466c453f8dd20ab473d82971aaa1f4c9c58ebb2876294c33c8ec10a7e27be1f88ebc8fa71ba41568e7b052e355401c89f50fa609c2374c9f5055a006414986c517e21ba42e6938b1e8a30644f7826f19de17a460f86790cf61b0c5fb92cb23664c7c6ef90bf0c621a942de4c1f9826501a4f7cc19055a0a4c36286e913ea01e436189ef183d310661e8f4693df4e2c7a28bf1187a31144f74c3d8cf603e401c920f280213b42758ddf136a238483f919e983f03dc07c803927163d145f88019280e0fc47a3920f0bce5004276943d0b7623047dd4c19855a0a4c362938b1e8a30646778c1d94a60ffc3614c198dd20ab414986c527163d14a1d8a530cf21b0c29f83f11e8d2fde9e689ef9862108c7a446e9855a0a4c36289f5124a00647a7938b1e8a1b0c1fe94070dd21e6c8c38ddd13dd1ba6a0382931e9e024433e879f157a1ba47a8850909a60c446fb49f5855a27d473d82971aaa3b044c5938b1d760ffc1f88cd907023af2473c8e7071127d615682930d8a1b0c4c5938b1e8a0ffc1f88cef07023d1a4f7c6590cae242432542ad80320a7c14a82a3055a35344f789f517ee186c74282710c16461c9c592cb0cb216dc48491ce97ef2e6c5fb85cd0c26191c316862f05bd2fde7428e832716501c1fe8e7c93eb27bc14a829f055a2e6c1518d4d003202444fa8a810cf64e2c73e8bf70d4a1a248384bf79d0618442e685bd0c622f762118e80950317349c8861c93eb0a5414f82ad054635344928e851d064e2c73e83fd13f127be1518295053e0ab46a68e8313164e2c73e83ff07e233441c08e7e9073137c11c453f8072483c04a80c0855f14f406042ad803218f493c927717ce18cc007809d01420a2c60c8c1d1bbe27bc15782ad0c3609c45409186855f1e6c3918641120a0824240865912110ab62cd8b110f360a8c14f88390c961e342d085cd0ba608d46b58713259a352c4fa8a010d8228144c582ad055e14fa4f7c63d183230746ef8633051649dc050809d053e0a8c93c8d5b124a02444f78c0304e235849658d591aba14561fb851493df02442cd82a3053e006458889ef17ee192c3cb870d0afa233c2f286df0be21b746b589fb140a27d45ee8a00983b18cc1459277001e4f9460e86490e461e5432385a10c32000c13887650471307693c86330546249414f911917ee191a60cc633051649dc0508be70032215c5c18c1d0122306460187970e461904138857d09be16f260ec61b1e3209e2540c0190ee6000c4638a81031d306642b8b830c660a2c93b80a124f20a8c492829f01224c046018d610dd2358c607c5d30c95300e00c86110b9a19ec2be85bc97ef17342e98d610dd2358a5eec0ad13152f2e00c8021047205e41728598924b249414f8295054639e493c8d52973b045401049259d5a0a4c1508f3d24f2366a443cb9d110d247e492812b025a247a492c925024e24b25e0c12713812ef618883151d352ede1888e929767193427a4baf8e821c5a489ce931b160a947c248e9922622ec1a988e8975704640ab4ba786220c547734ba3864a0d142f2861c973b0c748814b959d623c1411e8f7294e349dc0b747cf8f9e22ea140c2ab05010b0e1618a7097033acc7bb823d1e0d22c68e380a911623a4c14d8f3096fb0c7471d4b798d4a0bc2561cac312a511ae1db846b04112dd618b83191c212dc65b8831105f2386a5b8ce2b060a3eda5b0c17d16bb05e40104b598cb6328a5abc5cd26092d363aa928e969336147c884271f1d2d1e61f8b091e452d069c585d527d92cf648e8d00966b2fdc1c24a218402180a50dc5e727d510de21b8c5d1bb528669e691b0927724ec50c8935142e4f34a584a1988f6119449c93cd143524ee50c8a211276118c9e68a1c882b105439493e308b1017e02f805b03e12cbe0f0910120fe197c22b4b2d8b8212d49d94a4d88be2932593cc69060e307a590cb21164e397c2578e46964f128c2528e4c9643321c7314b1d8bd216bc33d88e70b7a1b6c10447918f22511c859929c962f1d043254b13814207c2587c41d083618e429241dd81f203dc0ee81f0961717344459198942b1de42f7883107d5009e0138b4891ff009c47f45bb804e16ea2f5c0270bd527960138b2e8b13009c2c44817804e205a476c027243d238601394aa8a3f009c28f482d804e20b2461c02718052296013941a912f009c91b4873804e42aa0cbc027032d21b6013945c9087009c6604821804e4dc23f1c02721811ee601392aa8f47009c4f2478b804e483229ec0270a791a3e013868e8d13009c3444785804e48923bdc02719e1187e013861e8ecb009c993413d804e04f23aac02716791c5e0138bdc8e1b009c63346bd804e4cea352c027241119b6013927c8c07009c946459f804e23b208dc027023515fe01388e08afb009c905457b804e1f8a2bcc027216115be013889689bf009c8a444c3804e2292243c0270e19121601388c28907009c85b4481804e42f217bc02721c90b7e01390ac84ff009c8534111804e0442104c0270f0907c601381f083df0d245a08a571fdd005650889f7142e27f400a8a1483bb) (ReplayFast.packedGroup 6 0x39cc9ff4c7b80ae2a0a4f7c6c50c662c1c4f74c6787760acc2f48c5c93df0ab445c80d70d8a18cc52c829f054236d415686c50c6627bc11188d70c8d306e1898db693df1b1431982a1053e306c65a93ff080227ba60dc29f05420e046d693ff07e64bbc6d54a5994b20afa5becb7d20412fc612a82531a3922e63628633053e2fc49c58c1b11722c1c6334c73a016346c1fa900298cf09cc73981ca98bb187460ec9050909306e5f886c512f60ab48eb82230c92030c649871b17ef2d441784bf18d8a18cc58386c50c660a8414f89ef053e0a845f88db491af16942e98db711ae365a5f8cb0107fa36c2558c4db23b527d63a2868893df31c46d548d7863a42246a046c585260a7c156914f0d8a4e2c7a28c311e92108c7a5489da942191a3e9c0370b8a2d8c43c87b71046306c095889c8083010406046a1a94229648d545998afa16f42f2870d0c950ab655885990d420ab44fa80a924f24e2c3618c4114aa235c14a87d301ca27bc0948cd100560ffc4c5823b04d21844733804d00e61ec43d288e71bda080405c8597123a4d146438e7e91cf006447349ef84da0e044c583f11cfd1f4e46b82950d4227d49c5927918821f4c60e8cd091af1a844fa938b24f231042cc86c3055a39ec4f78cd907fe262c13488d693df1a844fa9279271631042cc86c3055a09b41c089ef131527d655885990d421b2493b89f5183e001c0078c5d10ad2ac62cc82ad27ca09b4a0386a10b9a2fdc14a8bf124f24e2c6688c4107ea2ac473f4bf78b32173415693e504da501c3508cd917e249e49c58c4107ea3af4558c5e715612fc6350859915e317349a386c890eb1a242de47d38b320ab413688568b3321d435087d324f24e2c62080a914aa2fc457882951d0a33442e184010056262c13986a1052a334413082ad0d8604a46068e7f0be64c7c48e832b040216646f64af190ea1a843e9927927163104633940713161a8443a8cd90fa649e49c58c411d8e2fc40728e7b15e239b40548a55055a1b0c5fb85f325964c7c48e8ddf0c160cac10086311d3e467ca46803f0ba6376c1848ec890eb1f4c93c8bf10d861a849c58c41015229541568c73052a3a1433885c307fa501c4c5823b04ce399c2ef860710ea1e9463d8c451cfe30c4643c3e11d0131ee4c58079280e00e407b80f924f2006476b867d0ece31a46fc83eb07da37b404a895a98e71f4c93c86c30d424e2c62082ad1d8e39ec1fe898b04ce235e46b8e6c98d316842d585ad001a52323e9cbf10d42304c35086c90c7a1f4c1519277013a166c6ae8c691bbe1bba635c3a1157d31a635082a31aba501c1fe8b411aad1f4e35086c924ee001c3e946c98d920a541518d4c85870b0c5004bf197e2294a633cec7080233625f8c6a117e249e49c586c318820ff476382951d09310675d82951cf92fc63508c1317e230ac1518d5d080632a2615cec108063362609cec7054635825f8c6a117e20a5415186e91a992fc63508ec117970ff41fb8ebb24063af2350cc2b17960a4c14f82ad18ce49e49c58f4517e209b41348cef1de6304ca03861b0d861a8455e4bf1853e2f2c6158c6724f20a4c9c58f4517e24f944c586c307fe0fc46208cee98cf173414f86c524ee18cc4fa8007001e317460f864698bb020c07f4c2b97960a4c14f82ad10ae50ec1368269183e1b14677938b183a3d1260fc67924ee18cc77080a118052f2e5e5927918562f2c149829f055a1b0c7a7938b1e8a0ff44c5940718ba09cc60f92cb263e377c305832b0c62523479c85d3060e3d4262ecbf1003201ec07b807908463d24618919f0c16230c1b14c2b97960a4c14f8a5324f24e2c3618f4f07fa3d125e5c29f054236d43629277000e2f2c31e8daf1b620ab461580ff04ce35942ef8c5d1bbe31a45f68c6710ea1e5c3d2867d07c23b5c6d64c69853e0a846d883fd168236aa633c5df053e1b14150863d1b5e2fb443a87a507c236b49958d1e98bb0a7c150940707fa36ac2ea83d925ba13446db831d1a8130ae14f86c5054249dc52984031e3232d25e5c857179603fa60fc293053e1b0c7a78cef18563d1a350c04d0b96371c25086a1085e3d449788f4c8a7f0cac98f4515809a177c88342ad8a7e49e429f851524ee001c15687d39aaa18f497690108a2b14fc93c851501fe1f4a28ac53f24f214fc93b8633000e003c050828b0a2a020c60f8c5b8cf2300a60fc53f0a2a30662e693468a2b14fc15682a124ee001c31e8daf0fa636d45e582711832501c6ef92cb1b5a14546d84c19855a14fc93b8007001e36d45e582710c660a2c6d8801907fa0fdc6d58dad0baa17cc8d9931f0b7a41dc85f4bcb8702262c6d683f325da36aa3e9c53f0fa6215c13c826f13eb17a400c92770c66173400780a1051616f483b8727070d22e601c9052851300e402b82888fa714fc374cf1924ed10fe6d78dad087e36c2328c3151d910a2659880990b562f2c144453f855a00644fa86e9175239ec14b8d5527163aec29f865104f209bc66c87d31d8222e45fb492588463afa45cc5e90b9a4b2c8d984eb1bbe120457d931a8fa7501c1ff8ec08ca314fc37482ad1cf60a5c6aa938b1d762ea476087d300ee39b4155865114de0fc461e8ebc8ca30ab43748e7b0fa601dc73682ab052e355429f8ec113ea03e49c58ebb17522494a0383f11d7a483c2f3940127d6))) (q (ReplayFast.packedGroup 6 0x4294646931a924b517c4928cdb08063b52492c3fd07fe3382456cc6b139d0616151938b000206147608ec71ce6110e3388aba830b0a8c9c580010c92061406191bb160225c4a2f418585460ab46408bd9180600fc9c58001221e02ec4929283143e30c49ff8abb04461f1c5478ab91566266c4e78bb91dbe3b646f081470f26110c0c285451159249609486490546320415691ab294216748a28bd9180600241dd92cb214a4c6c2d38931027106be0d781a303e10a560008925052a2f72609c65d0032454c603897b02ea15f25e5c01901ae2f2c6034c038182433c0624bcb8cba469c094857d12f52bc6558804094b3035ca508a589563528463848e581ae0eec05d81750e36180c472805f0c9a2eaa498c82d0e960ce45bc48d79da62ac2412c65d17b200e451283bb003225ec4768179116a04642d783870ece19f240ecba71bc11b263bc876b000602443168ecb17ae1c4a340c3fb28a50a8e34080010d920ab41dd801901fe2074151865d183645b2151c2a30002207434082ad01ae166c3648019117249443e342a380023b041518d5c903b1a0415680ff0002304c40e8d551aba19c44128abb109b529c8e748259aba0ff49778d56903b00041518ec10d0203fc21888248d8b016496593388d031b1434082a300020ab41dd80191aba21346ab93031952207449883f911ae3562498c6c50002207433d82ad0cba1a04151884d1aae173436486330776006484d89310b7a18443f249318d121a94498484d80021a041518d5d0d8a17343648633055a0eec5788ca907fe207432e867b109a00642f485bd0d121a946b183031aa12bc600086810546357436286c90c660ab41dd801915e2197460d82bf1dc249440f0920f180635641f887e495e3006445c92511602483c1f88d58903b000457886c4880f0eec20346c580021a041518d611aba1b141fe83f70806355c6ac920319511b160008681054635743628ca901da254a362c0010d020a8c3648633055a20746ab80010d920ab434082a317964a0c6ae84230d892f2e15680191796494468f8c6916012f2e15680010d921a041518d5d0566503c33e879f12a611dc55c46c590ee356a203c5d3080e27d432246819796000434085cd055a1b1492886c90c663b046158cd9185a191a615d20f26063af41f88eba97971a0415686c500021b243198b01109b42bc94581e118b61f92340c68100023b1c7608bcb18551a0600086c5055a49446aa86c90d023aec976803d04e61f92362c0010d920ab41dd801905661b1442688b918363364616c001055a0eec00c8ec107fe0fe475d8ebd11af27948529286917317343198c7a909b000476386c500023b0461583fd00ae2f3475d46c580021b2431986c50b9a00642f485bd055a0eec42692cb2366492c54f872709022c02426c0011d82355436482ad250621dc2138ebe8d8b000436482ad1aaa18cc362881d1d7520969778eba903b1754404c647294e192a362c4311d811a061e68877202110fe0ab81f080030ab400c86c50c6622e432e843f12f600042e6867b0d0242bc2ccc1e10b311f964ff87d3859e254a340c67b0b9a25ec32e8633077600642f48b1d0b7a15f4094817501850b6e2e9884c853f403c2008d1880031b1421f897b055a22e432e8633294e19f43b487670f3600048b690af03c2079c1c3864b20a6169401c8273192650ac178400191720ab432e867d294e1b1421f809912f618cc14f83bb00320ac4634864b0b7e174c2ea87e511ae39cc16d8d1d200e407c81480290fa64c6c285842f204a4c5481184a90d020f44990881d000251d23e9d01f200e108c80b42dba94e18cc32585d5077625ec32e867d0562235c73980990ba60b6c8018d17201203b44a981030402031401f831d1c690b6ea5386330c9617541dd897b0cba19f4158801918d2235c73980990fca16fc3cf879b0cd60aa401b880925060b6c8298af7007e346c80587d31c75202601b94a70c66192c2ea83bb12f6197433e82b1003231a446b8e7301321f942df879f0f3619ac1548c2d263640fc64e82db81ca4fe41e8882510120b6a64ec79f0ece030c646cbd50d792fc67ed831d1c45235e04c80190072015c82980c501f2256c46190791756180a3f2c23b04a209545f88fd90072015c3f29079018910fe15688b90cba1b1431982a1053e006446b928b215e49446b2828503c208f464685cd0cf6300c2be85bd0bca179c870841b087e2802646c29f0542235c45c82ad0d8a18cc9458285294e36c48e48c8d0c95235e15688b90cba1b1431982a1053e0eec00c88d70b9a19ec2f485bd0d121a946cb4c1b8b9a18cc1358b1d25260a3a46bc8b9055a235c14f82a10d8a18cca5380ff1836235c07f829f054236c415688b9294e1b1431983812506192c43b8c8d8baa36bc2118daa91af0ab445c94a711ad321e90888ce93df09544ff48d7853e0a846da86c5055a0ac445c8633190e36ac4f7883311ae192a60dc2671b36192c2e98c1a93df0954150829f13de27fc2008cb4990f175432549ef84aa0a8414f8057070215246d68dab07e627fa45cc6c50c660ab400c88b901ae29644f785cd18f7319c32249ef93de1b144bd82ad1172035c14f8c7b0c92321c094810304f245141008c8996a23eec96b4c87813225ec1dd801901f2234c35f88ed0232451263dd38b18f6) (q (ReplayFast.packedGroup 6 0x174c8428d1b044a264c03f803b0c1200f4033850717aa4ba4111813f0cba42949658a8e9a9b197491c865d07761af26a5c5b3051d2a3e33e87870f3e2a3c66dcaf715871b9c727831d0fbd2a3e4cd8ab9151e2b0c3fe4af381ae04fc00083af1a36080403d83a7050e0a1466d85332616141a097c3b319ba23d42c8887910460f44097909294c3298457948c98ed21e6c4644d47a66a136c273850698830ddc1d34a95952a31045754d2999e2082268dc00104e609e4111813f06c6089c32e83bb0c66346c1d383771939346e32e82a90e620eec3208c1c9a332a3c55e92a3133533de2ea9348998307f44914c5b8d1e136a592cbd70c19124e57d84929563046c8a1474f8e9e082252cc1b10b1a081a513cd47052e37ea4ccc5eb07d5235e1d283af0e9a2de493348138dbe1b6c2de481195f605ec293480d8f2a0aa439886f710862f5a3d5c63904111b2659293de8d87336c283459980f60312203c5b30dc50f7e17088f486531bdc3818208827f204497787ab027e204c13882250446089c408832907be264c40643df85521cc436486330562289c203807f0d8600ec2cc83df09ca13e462d488f9162223c14982a11af60ff46b9488f8b6e253a3d5c81105521cc440986c9000219241948271044e088c03d83bb027e52843d585d501ae101c3a692cd2366235c2cc949f08e2223a46bd1ab05521cc407c8bd912f6239406245998b320a848b045999d5e3adc1f98eb089e3368c1508eb2827f204c138822304320ca427891d30b32266409f44f195620004154873110261b248d58cef04e220441128223065219243a0874d0eae42141dd820923562b841ef8a1509e204e4974488f8fbe0a84440cdc31b7a0fcc6e8481390224bbc4088267065200044098a5906ba19243a087570ea6223c029805911020ae41d1836f171a103a447d251000201fc4c9800900763304584840f21ba0bb446b836f111d33061dd8c9c902720441338091057600043e4836f06ee0afc06f929706520eec03f803b0c921d343a9820906c652d4207481184e6089411382790652518440885d5178a0aa439883bb0f5618bc64e481187760004408881285a7453c96582d2902719243a08c9c90230acc3338b4b05a729ac14983c4827f0b4c09f92a5028e257c40887d124650ca666092ef06512036361816e8f933b8415d459f8c6616f2194cb0119ee330403382a90e620eec00080d7294201e44cd8a5904e21b2411382232356101c677859f0c921d343ab92cd0e26204c63583291572234410284fd2552229455a8ff1025634fa194c1fd02ca1f244068329151d167e00091ab01ae0eec2cf4a5984ce296267bcb010122330494b8227044630dc68c82a90e62024406b94a1080e421455e8cf70d3e2afc04880010e820eec3a682090eae46ac6778b510dc6139c09c92e915a93466154873101224a5c11380d72942101c660807923560eec000859f81f225ec2cf836f0766110c1934d17802e055a67bcda905423ae24a7ce85052e3582169c94f05a62a5a679ceb305263d02447c2930542223a660ccc1160133c6277850699b70aa439883bb051e193466d443f8cda06a40ce843e99df0dd4670c0a12779336e1ba81f0998303fc6408b0104e6088c13c83bb000246ac3ea8ca2929b25348cd4cb38e821d341044ca386c6327637e870f04113236949828c98e731cc6468d1907e2345a646c3f907fe3ffa63dd4a10c9531ae547834d1335318e85f850698b733ac8ed4c4186a62692616ca97058e29b2615cd0f1fa60fd47ea4c13996636741fa8d9e981b21cc92d4c0383b607b40814be9820607b448e4bdda2d2141a5dcc8e10c952aae4ec839515552b8ea0f90c5203e0fcc8054aa18032234c1c44a259eb23d7a4f8c02b0b86514a1e2cbe913e20f1467949f187e60fd467b49cf8c961c742de49a7891a318a498d27b133524ae4828712887b02d4059892a853f10f414f8ffe91db1fdc9658a1e90132384416864a8f8b1f146d847d381464d12364c6650d911f1607580e71a350ec62f883b08f57307432246c3a93e1664169834d129d166649182d3134d0b164938353058a29b22b6c219011a1a9419c88e10b79142e2b4856d15f627c2156cae913b2043c57142a386b24462011c0111449000615182ad00460a545508000852b45b452c4001855a008c15180190002173414a865d0cf6437c85786330b3225ea14ac0010b9a008c1568c1903972f1415d400180460a8c9c58001055a09cc49281cb22da1f920e5c023055a29640e5410b83c207640df402385460ab4011810b0cba2f6469491a701f22092085c02305460ab46408bd9021634a20c2c7710ece1c4a085cbd9007228941dd80f9235625ec4768179023245143244023855a0a8c01185cd0bd2042c33d8bcb271600040618c1301c60ac461886c3052a3102085c0230bd2173415683bb19022c2c16f402385464e2c00082ad030a19745ec89250046336475d8ec11d8e00ac2e18261181a3af4965924b214a453c143931b085e2024601850b1d8a174c01f93151d92376c76184b50876042c3d58e1c80470004151938b124a0614156865d0cfa1e7c3b3878717b2529c0548019115a433c3e98c0318d20014011803f12624a0c57b86c31d9e337c7728ed91bc218cc2e187c510122cb42e98ee6926319741dd83ed2596) (ReplayFast.packedGroup 6 0x1d5c3a080b90366078c104877f06e91a8603c83b711a607c44528bab06e9127e07b80f900f200e427c849f074e0e943ab80b90366078c460449f81ee03e401c83b7093e225c00b8bf706e9043600a806700060b1c53c810d14d9065631d81948b6f000c5c1453f90ba15ea24fc8d30c9a07c219cc72d27f50776001943b093e0004324874d0e821d5c0ee801500f22dcc95e80910412000c13884df04720ce4631449f800219243a087570e9a02441b183b904121b8495e85068547346c14982a11ae9058e2db87df02c63b6a0eed38b0006005403c80910002515ca0381dd0c921d343a08271093e0a8c10484df15c252d411c41dd8006501c9c5801500f6024400086490e9a1d4c3a0836307720824a5a8335065e077420742c5807202f447f418383060b1498043e38ba62cac32243c58a7a0312161c68924dd02061dc81df03ce0c7c46192790585005600a80030102215a1cfd277073e0dde0078d1685a717ac1f686d9119d07ce85f91b2838f07cc14982a11ae506561bb828a8103065400a80810006000413982790432023452981c70f2e1d0432082d309be0f8c35041c780060054529827904e606540098001074e0f142ea932b038e33dc547853f16690f1600083af074e05d4001801514a609cc13c819501021a841ae832b012216c41c5863d0c66210447643b3929e0a4c1508d7a85870e2c1d541958102000c000827304f2086404681950f2e1d0416986cd09be06b40d0877a832b09cc13c800324f200540408001075e0e9c0d08a5327160f1429f85b10715005607f8081076608042cb8c31000206e42d891b70342300c3f88b4d020626e495f80bb000649e440582c3162231a44778235096e272c32083a32326065400a49cb8b6200040b083a70f3616d41b0908708ba33ca4dcc0010766068405d800324f202e4100808104e609e41078219011a017c0108219011a083c00180010b6231a43bd82d310a716d41d3416182c219f21d9c3b301fd05866ee81608767000c93c800110a602041d783a510161e5c320863f025231a433e8a51291a22cc3bc8eef076524964cc94b307d5071e4dc8cf7038d235e1d783a511ae18fc409870c90a71b3407f474f8f2e0eba366d28f0102000c000827304f2086404683af0f2e1d0416988388b631d9c2d84549804e0fb20cac3c50006249448e82930b562cc442940818102000c9f2827304f20b4c324408180062e0c2a4940727ca0004139827904324c7c04689b90102065498e872306de0d8c3ca84df0472003c5c6819906521b320cac003170615249f28273280e4c7c4dc808103291d0e10081bc8d43000c139931f038f29ac15081c68a93000c9f2864904e609e4a03854905a70b4c000454980064c7c9c583c5800629ac149927907890b4e3a0874d05a50ab626f877a821f00041c682ad00020e3416385490f8e29e40878a768a930b1c4e542d384320234199835d01220822097c7430e9d020699480fd177e080442085ab0ef5000e09782d30d42000c8d3865d0046020401c85490702223c3f244c38f2e258c3a084c285a7000c09782d30d43000c09786a123ad0b4e8d387e50006437c8a792cb05a64e2c4dccc3705420a5c4a78d1b07f633424b1c65d05521cc41dd88f58c7e1e5c32087410e6f204c10442cf94120b3c4ae44dd87760aec851805b1ab50f7e02d82368767448c9694023801e008a168ceb91d3a0c246ec41c7996e32e42008c38832b0ebc00040478f2a1d92001c737294e000409791d701ae000c1d2897b2725000e09791d701ae4d1c00182bf00021cdc3a0874d0776082407285d50b422d443a9875719de0dbc1d181950dca1b5c1af84c32116356c52b8047251e2e341d98cdd004a071c20788f500e645049734195825e475c1b483df05a208544ec81950a8a4af457443df825e475c06b82bf0776082407283df067a07c41028a0923ae13744b080ff07024a0c3e389b9248925867dd8edc89bb0c9c23a8a0a87bf130c8458d5b0dc64a3c5c684dd076600941ef81c692470aa439883bb04120afc40985f1046d1cde0008cef0c6604bc1d383af050a0ddc324864b265619742e98d650e6e0b3c4b1821512460d546b5836912c21a7c75c4d6b8f361d941af801b0986295a39bc12f000233bc1d783a7050a0ddc324932b1aca04bc50786490cba48e40978001071a28246b5879b0e6d35ae0978a090cba00041c68d6b0eca1cde506873712f935ae097878d126625f44fd923b0fc9359615487310776035c100916d03e2017c11b88b501760c7a6b0c65d05521cc41dd879b120a08224dcc5451371356e26f82369ab3082426f8813046d32de6dc8dc107f632da6a9c333041107ce0f98e7c9a37356414b8e7e995b12c45904ca9964212d47924c37a86e0a4c4a793fd195104fe07580ed19520a4c656412f827e04bc86f8223044e346c61b915300b6469c4c9816f261642126a6cd951349346e09f812f21be088c13c8af3a6160d8a547c62f0e4f1c9c2de45bf82562c82097c13f294e04ba011c00500450f2e90886dd0b790dd61d98cdd07fa0c9a097c001074e0dbc68d813f0cba04bc857827103ce232433e412f80020e9c1bb8375050e0dbc1d78af31a3604fc335823b044e088c1128c37132601fc01d803d1a9a128432585bf0ba62a3c37283cb1ce2103c0974a8f8446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1394470887509b5279e0d680c2858b1f5486f407d807201f416249e382b64f7489d49d983ce42a415f42cf815a0b3c23e846312a9275e05093a490bb0a3c94585e9258d0b1642e82c4891b0eec24682ba850f0a1c1b149cb86de0bbc2d9859c850f0a1c1b78813068d26e630d836293171b8492049738d12316a45cccd707fe3aba261c5070dc20d8a05ed3030179043630b86110ee2245408640ad800602b426189b927c9130e45c80ad000600044c583bb01ae25cc8b6865d0b9a528407f8101163a130c10083aa931722e400180ff260602b445c80ff07024a4c93b8015131526e6a508b06891f123c2b4495b8b9a0b1a45cc95b015a202c001800101ae1734a508fb5057e46ac8b387d51ac222e24d1c60f08d612141d5495b8002256c4cdc1b312c1256e00185cd015a4f9433c867b0002202c05491910d0a234c307895b183a192a4adc001000602b49f2867b11a619e44a7c62f10e5235e1db88d691ff502c09448d38b9a2bf43118baf0c95227607b81110d7d223e2e7873d0f152226547838a8e4f173c34486b68bb717a43bd4293a76e0a4c9f4410d85ee0eb2056c003015a043439385db0b9a1be43859303052e1b364708646821f173492d91c30e9a1d043c5410d80061734056889d0152000c2e680ad021a0004a2b872700ce01e403d919101f2192486694070e9a1d042c786cd1112184c37c90e9178a2044242883108de1a140d9810e91131b3400185f722321e2c3c883b918591c9e00185cd015a1c9c388826f04322c2c046872d978a21ca057c03f015d1c9e05685db9502000a2ddc7d501323974439453f8776453c333848d8faa21ca1cfcb8f0d0a046a056c0030002186c3088091015a46441cf8201037206cc0d092bf03c6141c33d82c300f203dc0f8854719e21d0424042c383724afc28381a1036602e405d82010fe224745a687b90586083c1098d6d0bb50b0e2848021119e123416184da873f02b4001861b012200040ee85070a0a102c1d741dd8cf64a3c7dd8de70c2e186c1b681dd257e2ddc40484ef0b7507769478fbb1bce2dbc33d85bb19e207721b6d28f1f76379c30b8c0302520db494b927911ad0bde1db820905ee1c9a1b6c67b0c2e184419f83ad1116321a19fca8f09022a7c3708239050e469a151ca8f2421077624088e1162d02b605680fe82c3141c8b49084815b000c30d809104d64a5c03d807904da000418f80ad0b36081446880d326060e7c89d8a71002a24c44799169067e23bc20982e5074902b60018b730c360244135929704da185c0b081dd11e6000c056800083bb05bc5ee893082c3000c18f8b730c360244135929704da185c0008161241e50049f98ddf119618f4100816f152a13ac2408741075a2984396878d03b905860018b7300024c0c00a8211015b06543198481153e141a00ac2a3038e0fc44584003800602b442b80ad00064f940008161002a00e4056929321a64afc056801502c24e2c001927907020db21cfd27719de2f9c06981f082c302b4001801507024a4c93b839f131502f60548f19017a056434240ad815a005443e8160817b00e405e8f190a7e264a43ec0391e320302374cb8d24c10ece02c827f8f2e0b4c1044161815a000c52980ad002a000c374801511620ecc1cf83fd00b22f340e340ad82c2024400a8079015a000413f80f901ee19f43b7879f10c31e5c28383af0a8f02e42ba895a84ff058404880ad291609fa14bcbe7052d14c64f38aed0a9a275a24fcd2903e109fe00083af02c2005403d80ad04fe080446587690f3e0c7c08083758a1208042ba932b11de347ca10925884ff02b40b080910cf907763ed81dd14c22a542a3853083bb00041c68a61152a4654430887d1112268c5724161815a1e6c00a807b00f200040ee835d0e12058424f80f901ee4e2c32087570b1e19f430587811dae09fc05c81b30efe16fc1ba88f28b7f1e6c33e888f001909fe00093c703e23eec13f815709f213a4469899b0b7e2ad2469c6ef135e393a447c7810172256c3bf85130a01127e0568003002a01ec3cd81dd0dfa058424f863d00021c2432092770eae18fc8f88017212a1f041d18135064e337421784310fbf108c6e5449f800219043ab8741257e425414b82090cb6102637788b0852f1024149829714a910265cd82a116710586056879b02c10e7e00a92ef111d0776056879b002a01e4001800104e216dc3a980ad0006005403c879b04e216dc37a8001074e0bdc60740ad800650ec00181dd0812000c0ee9407002a01ec24f835d015a081446880150002000c27e84fb07aa4d6c447819517ce0e7c64e42c791c21912086c731058e2432056c1dd06ba005403d849f0006515ca038349021a1c3c37e870916e623843ef84f9190202b23efcc290006501c1ea87df0402040442083b311620ff40e347df8006515ca038349021a000404383af135e0dd43ab874121ba1f0429285bf13c6289a2dbd17d0e261b5c11c449f893e000c0ee85b7081300543ef8000815b000ca2b9407002a019c5748a7b152e2b6ca5d8409015a0f6c9e68ac48fbf01e4324874d0ea61d0430687130eca1df441c82708d9b2ba41638a788d4302e44ad449f8b6e0004324874d0eae4af49c5800303ba16dc1ae801500020d24a03945701ee03e403c80390e121bf4387810d121a127c35083a7074a) (ReplayFast.packedGroup 6 0x229c0f8408181ee03e403d807926a209c410c808d0b62469c9e381f1038e1e5c9958239066e02020e3c219011a16c48d3828711860cdc9ed407782da01dc95f80cd8372033203bc26d032a469c03b8bdd00f605b49e386790cf6185c07b80f90002071c325862f0c62377c24f86ef1821071e33c816d271609b43088753038e141c28481dd03660a5a0e3c00111d21f5a0b6c0ff032a00040b688b1038e1e7c2cd92bf0cfa434431682a3a92a0a4a0e3c16d038e196c465867d04021d3a0e3c2a304ce05b418f8363059e084c41b81c6859f0a8c0ca816d06c60c7c150807b00f2141c28486e10d3a0b141d7837511850b163cb864114a10a8e0b685b118520654150807b234e4d4413882a30f3e166c95f8205055a23bc3ab8852854705b41388195234e0a842d89351081201ec03c8c450cb6036498f83b311860eba150c00117d64a0459d42978eae233c24584da850f08640468239296620e20b6c195234e00041368077116205b414393030812166c0698001268a0a4e5a4843108463622143c26d0c220c7c5b986790cf6185c6228ddf119650049f98631040223a414985bc832b0e34000827b032a02a493c82a722da14cc11187ff101e0a1c14b826922da0d249c5821900023c8c68c4297832a49e4299828704f2065493c916d0a660894113897b17ce084430b833f0a0d0a1e93c80d7013218cc03d80f90d85065607f81950c6609b4133916d0f820c7c1b188c9038f52141a3419581fe071c0ca80d7294e040410083ae832b01e40e382710c661f040ca8be704220c7c05e81cb847252dc41c40bd868602f43b487792119071e3198be70422185c308867b0cf216f407f826b252e065442092110b36141a0c1c0d710660d8a056ca8706c5005607c889c800302b400a800122dd000e40e8ba70626396a000c003002a00040e3826b0b9a060c0e540018306005400185cd015a2e0c0008269039500060018001002a02b45c183bb021e17341378b0b0e59071e00a80ad2875060e00180151831056630886790b9a004c2de8af70c621fda09fc6a5120102f6409834280fb051c98692a4802b00040ac80bd00fa000c33d80ad027e1f9414b914f22a622c494381d9059e005426a858e827f02f403e8003015a186c0c190df116209a41358223027d060e001861b000202f433c85cd015a004c0c1826913b20a1c3e44183800602b400980bd0c22173431985bd0306186c0ac807d0cf20a8c13782232136071c84284f118260a8445c42a3804649820e3c07d015a24c4278912512a5056605e80030cf219ec2e680ad002600040ac829722a6437c0f380df0bd2459c93a856d0e22302a0acc0bd015a000c0e3930300fa186c0ac90df04d2088c458813f85aa04fc49341598006184430d81c7017a0eec33c867b0b9a02b400986330b7a060c9c282a304d2276485787b903b20562151c003015a004c05e81c70c22173431985bd030619ec1dd86790d121a9430d930300fa09bc111908509e244944bc8952838f02f403e8003015a00040e387e5052e453c9438014852f18cc14b874118810a5e1dd867b0b9a358438b916a838f02f403e8003015a071c8a790df11624a1c135813f002a254a0e3c0030c22186c05e83bb0cf219ec2e680ad0026000431985bd03060b144b985090a0a163c0eb87b883070eec33c867b0b9a4a1c071924b054640fa0acc58f0a0d04362e6864a817b02b400188570c2201f433c867b0b9a004c00080bd21360a5ca1a810d1162071c21784310e290436319927723e221040ca85bd000e003c00b82f724221b6c21f8134817b02b40018a5300fa19ec05e8159021a076c0c193850b1e271423788b0830701f414b4159817a02b442b800314a6186c03e826b04da3c64538818322d250049818014821b02f405688570006294c308807d0cf219ec2e68013000205649c2848d0b661a3c26191f30b1e04340ea92110a4a42544588005000e04fc22d83ed083e11444aa44c3800619ec33c80ad017a056442b861b270a12342d985cd0002141c58b9210891b02b4001885714a6184403e86790cf6173400985bd0c6222c409f846f08b6271495c895482b302b442b80030c3619e433d80130002056416289730a1214148f98292858b16cc2e68b90852704349084159817a02b442b800314a618442e680130b7a18c403e88b1038e108c1ff8431197502f605688570006186c30886790cf61734009800117ce33bc319927723e221040ca85bd000e003c00b82f70d121a3c90886db0a0a055c0f88a59212a136a03ec001015a278c1dd80bd00fa02f44f180030cf6173405680010fca05648b591670bca0b144214159800602f4056867913c62f6402083bb00024b4433d85cd002614fc24686f9250e16ec4d1829323e60b3a05ec001015a02f496891f3018502f600186110c360004056867913c62f640ac804107764b4433d85cd002614244b985bd017a130c47040bd800619e44f1861b0a0e262c00080ad017a09bc5ec8159077621d49418611008217340098c0705622bdc149893119e5278e056938b000202a44f18b670d09278e00180ad10ae184433c800113ce28244f18875012a0562504c0ad000619ec00092d124f2279c2c789c5017a4e2c529846f015a0a4c5294875a716184430d92d10cf219ec2e6801313ce163c284850709d6)) (q (ReplayFast.packedGroup 6 0x1dc60181290fe219f45a6865b1ff6249425b8b4110d52166412857f81fe19043eb87410c7e35843cd8077115a080444e83b90dae1d9485c8c29063e04041a38d2310b2034c08a857e915b19043eb87410c7e35843cd8077113a1b5c3b290b9074a0c7c1a382e711c522763eb87530e5a01dc3cd948725a521ae03b8a1f13fd07be0f7886a90c301dc7fd88b3296e19f23ebcb4110c21f5c396807710eb07bc1b4886a90c31f5c396807700023c8c4ff46b58d121ad242fc435086232521abc35506ae26a2429cf570536370236ec6dd0be921367668fdc907344547fa84311b4920de7b88f7508523de240ecd931d360a6c79a47d7904a207418f865d00ee42e43bc929303321f5a40ec72d0cfa1e5c995831f1852521c03b9293103a50ac8e08d65075d207603b885f229a45b493b472d8e5a2074601880e90672414235481d903a209607c938b00ee23fc01c80a925262a0c062857b03661a1240ecb730e5a203e33c85cd02da21ca3ffce8d1f320c1c7b347e58b9a51023f0c3b703e11cb639685cd00ee5102396c72d0fc206cc054867b00ee1f9433d93030d0a234a3f2cc0311a51f8639687e10cf223fc2e68de71f76235c1d247e180ee25ec93c83a312c645b494792748faf50ac42f47c180023614746829b1e551cb65b9867b00ee234a09ec03f02791c5667a871508060ffc7f347159a220ff468a4515849e1452361d3a7252622d4a15469da2760f9c00284f921311a0631d828a8bb70ee42de88130d4a40ba2dfc0ff15fa32322c3c5d7212914b60c292cd0f0912e67c48cfd08023dfa0e5c1cb28c90e867458f8919fa096c25c43979d163e2412d8cfc854742fc84241cb87420e5455740bd957e0e5c551407783960a8c03b861b04f209cc1ae8219011a04a43f8918726162d340c740778b0e02f40e5827304320234151807701ca19ac11d8001271604a42d88f230b760e246f6852d040217cc48e452d800214b22ddc84d24f114b67b0852d0532000448d8f61285a3cb467685c528a5161e05e81cb04e60a8c03b80e50cd608ec0008e8b09720cde03180010432023400c92cb0cb6377c2cb80950b6218c4100827f0c9603142e9803f066d14b66698e8f13e23a3225cce8b1f1233f47c085c500521a0205ec0bd0546072c03b80e504760004308826922da4e2c93c812911ce12e41ba852d1bda08042cb8c310a8f151c74884231d19151e00082991e5e108c795452d854601dc0e5938b0c22300c33d86170032000459e8d01040a141c275848111c2245432544b980023e147458ef719fa3dfc02683ff0b964ccc250842f08463e1c7c192f117a6026c3188be118c102f615181cb00ee0064000827904de185c3088219011a4e2c33d8679179604a43f8927911ce14b425c82290ada065405e83430c62285429fcd01239d12e600084b9263e34046f6452d8fe219ec5e58679271600640008f851efe14b42b680bd0c620db2296c587097304a410c808d0402433c2ed42a381fe072e03b8019000201e403d81cb0c361e6c15180f901ee47b430591870b624e2c93c8c310cb218b45a38aa1080e37b48e78bd70c8212e42df42a380ee0b3c151826722da18f419f8b4100020a4a278ce8b066f3e2c18e8e02854701dc0e5861b00f20064138918726160c7c306818f1816174c346800c839701ec03c80770032000415180f7066e16c49c581cb04ce45b493c8f6115420d8c1dc88c3233e101c1ba8ded07fa3cac14c8e8c898703dc07c8c451bbe4c442a3919e83970a8c19b938b0b6203dc07c807b00f201dc00c800104e2086404682891542072c461919f1bbe4b2c61f8ded080d072e8d38219011a16c40e54289904a0a2219bc2a301ee01ec03c807700320004308938b0cf619e419b83b9118606548cf8409080f3e147bf836d88463e0a19bc6790cf60a8c135916d24f209b4308861701ee03e403d807700320db41ba849f066e4afc0e6880903e20b5427784070c95127e0008beb05322e7a19bc3370ddd12360008e8905323c9a1bac0011d260a64798436d800242147b74337987a3112151c07b00f201dc00c800116e630a4167863305460cdc2d8833f06da099c8b6863d23e221046ef838711860b9c1628375076622b2204c39b073a27721d9c00116824cac68f8c3e86eb360c2138f8286db01dc19f82cf066e0a8c3198271044618f44208ddf0b361bba19fc00112250cde135916d183d0a8e1b182a2859f00041678337054a0a7473b433780021f82151c07705450b5631f840b153e1412150cbe705410b3e000927e8547421414bc0011ede36041528e88832b18fc32088bd0e6d05b63a0862f0c9501de03b816d0c1630c414b416d82da01dc3059187116218b40008b41032a0ebc10082a3020106563ab92bf0ddd05b603b879b0c36000418f918d230e14b431e8201075e1d5c5a0853481031b540ab407780ee05b40ca91a7010209e4139820f0432023409487f10b622d3416787970ea61d5c32082c50cfa0a1c95f832b071623ec1d280b90176297401042cf843202345a6932b04720cac5fc408182da185c040864b0c620a5e9c58001038f033429a40818cf219ec0b6938b00ee300c30882c30eae4afc03b816d0cf20db4283407780f605b49e3819500ee020407b80f900f2033495f81c70cfa1dbc43041c7819a4afc07b80f90f02) (q (ReplayFast.packedGroup 6 0x340af865d0cb20fbc3cb91b9116616ea16ac23b07de006c3cb821b0fe2072c33e908d0b522bf48b388132855086e00d879707de072c1dc823b043614cc632840b05aa42e476b8505285e214216ad2bf0f2e19f484690d905aa20b210dc3ef039608ec10d8039081a1de432e90b910d5103610d803900361e5c1f781cb077208ec006867d211a4c0ca4b863f188a43c494990d9274e27cc0628813153220b429a8a31146e103478d823d1dbd086e00683ef0476072c00d90d925261e5c1dc831f2372160c33e908d26062bf48b3881313e61074416872d0a6a08f47898d69086a3c7a00dc3ef039608ec00d87790cb21974405821b040a1fc4401942a8437202c3f883ef001a006c0af81cb0476086c24f887522b6340451748759016006c006815f0cb616ea10dc0ff001a086a405c3ef0036197411d81cb0ef242e4405803910d70da4455480b803608ec0e583ef063e160e1b48582893f08ec5f9849e8fcb11bc51c4791817202ec010473d8b9a31ea361cb7d1d81006e11d801b07de1f9200dc3ef003608ec43a44df8a8628fa203c3730f45006e995801a832728fc0c989c0803700341f78407047616c491c81cb25261b0c00d91c1274e469c06b94a1007a00ec01c828f020230a41c3820106562b6445b84df07022b8200dc23b07de0da400d46c38396521c1f7888504761b0c01c831f2856470406b879087df21ac33c81cb0dae0ee445f856f10d6183c30a823b008e307400c880b0e7a0fba45fc86b109a072a45bd06f1ede2ef4701484d8c2a1b5c3cd83b917711ef60e189c08f230ebc51083a686cf4cac8e0421ba7163c8c51741cb847600343de9087116e072c0488791257e14cc3cf9497270a44e411d8a2906ce288c517821b170222fc5ca47918f7a00343c845bb93e6031a0e5c8b704761ef4843800d06ce28bc3c881cb040a33ec7bb85bb109922de3de800d116e024491c87918476261c5148a2f147a28e40e586010f2122de11d87bd210e003411d8a2f06ce28f43008f7a8f7b08ec43587bd22da00344c38a23145228bc1a8821b039622dc3888b8119ce0e045ca9303117f0fc478148b78e223bd2435c79b0cfa196c00688618b7e28ba1f7c01d001a002c45b83ef117e04d4652485d82a61a820a5c14b1ee121664f98f76909b4c0c9078f7107e23dca2dfc00d0cfa057c2df47bd8f36083ca2491a70cba52848c6908d106621722dfcb41168d16ee4658c452316165a2a4c79b02be377433e86fb1771151e34492fa84c7151c1318ec704ae3472131c25904c633622a3cfd91d5a096c68744df9312292c5228193138512e63de83ae893f141c3708a7488c71b8427f4407a35a28f21d9c21904660e8604684de86db214462a9270866f28f451f8a3108c608b2150c5eb0a910a2625e88fa8397261c03789ea817b1aa49874077a06e449c6df400d80ee003400c82a1017a18fc32081cb27160a2419b867910b2300c29f92790bce151c1ba433785120a849c581cb017a1e5c000867d1e4616ec32d836d06e90a26150938b017a190431f8797001a006403b800118120a2433c853f0bce1c5c2038c450e424672144c2a12716072c0068077000219ac0728f89066e0eca0e5c0bd05420a249c581cb093e0dd425c83a10a8f31141b6453f983a45aa25cc37527161e5c33e865b06db30c42a341cb85424e2c14491a7007202f43cb800d00ee00047c284b91efe19f42d88f6107fa42e42df40bd8542003400080bd109a4e2c42c927906da14fc150800d017a213442c927906da300c09485e7123a239c10081ca90b319ec2e6916d0bd22f2a1b6c00d00022134150938b1efe3e147458077234e21646228c3106d9216667e8f8507fe315477b824113fd151e0008546909b01dc05e84b90512127c33c85cd2656192c4a7916a89730a848c8800d000230241d08c451862101a1d0cc3d054102f615080bd109a49e425c8337a2da0a8400680010cd60394745833707412136150938b017a003403b80010cd603948d38f61076612e6150938b017a000479191ce876712e47458cfd074217140148c550a2a3bda05ec289109a127c150938b0b6200e40068001265637e405e83b3187e0164261484d85420a249c5800d00023d848d385b1007201dc7c28f7f07fa16fc02b88608b7f0004794904f13ee09f46fc89fc85130a8407c800d24f20a248b642a181fe003416786330542006403b884d0f2e19042df884d0f2e0034464484d801a0b3c31982a1003201dc42685cd10b12136006833f109a0b3c435879f0dde232c1008408909b003416786330542006403b884d0f2e19042df800d109a1e5c464c2cf10d701dc8c6929324ed216633d85bf8cf2306c8b68ee1106616fa426c00d00020b3c319864b0baa3dfc19f80010862360a0bcc38902f22de41c24825877222d401081f1023a0d1a3ebcd551d8210cc762472d9d9a21346ab457f9b8a0a6c7ad400d8afe30cc2ba87d70e5a20942ea800c904b216439687d70f364634412857f265601dc60181290fe219f445984b7169a196c5a5886a904b209442c48b98f36521c00685d30e2522b625b89fe90b3216407f4425886610942178dba913b36f414d8f5490b31cb43eb879b0afe30cc2ba800d0baa19f432d8077231a000494981990d960a4c458457f90b215fc32087d70e8218fc6b0879b0e5a) (ReplayFast.packedGroup 6 0x2fa305c019153510261368c6e832710240c94035806a2cb2303c001109d16fe9648bb4872700044f542d98e5622a2153c001054d0b5e00082d685ab000416c424b84960e4a11fc23f05a9086e34a821a882b197c20a45bb800220f22d7c6410c7e003400985bc874308641d0424d884609322d4c00f104116460068ea28b071cd489e45758c5a187a127c24f27e115ce7008e89063a3df22b7cdd51bea0a6c69e415f8002057a2afcf131e22109c6b34293852615265a48f9f0856362a299c317063238ca288c2eb070d130e7cc8e8d063a381224fc003258909161228dee8593254c1648a6e884b0d0c75488b48037109400d4447894e32b482044139a26094c7594411801e08d209fc79b042619e409f422f845e42ba206ceb323b23f82205c2551fed0f2e1ac8ad2858720e416184331b390ed608e81f084970234125824516350e4e0468c05048e2c8a11fc08d047e09145cf42d585aa023203bc01b00ed0d9e00b817d27950ba63cd871285bb4d6481842c390723f92148c2ed16d20bba0a0cafb0d3103461c9948280ef373c82b842b206d01960508290803f3c94654903d1641006e03b91270fbd0036006801b253e0b0c24f8611003603443cb8065001a18fc33c801f257e08142058c650eae0504282841900320cdc4e48c4a8587006c006929f00ca127c9a882dd01a21e5c006867d290e0b140af865b168a09e47bb807b14b60b0c17492bf0816157c9d585111c010b7606882dd093d0cde3208797119e22f490842dd8f2e0194a53867d0cb21034138401b81a2019400d800d13d6060e30d8797030619f2161c67d02be196c42c41838cb2183469d890881a303448b6801b001a060c16182dd11bd0b0e068916d0036003416e800d01a214cc161916d0b5e261c867857501fd0b0e068916d0036003416182dd844627aa161c0d122da01940068b4105864b2c5708a2e8587060c068853300ca45b40068c45211609e4517898700ce15ba0c1c0d10e7a0f2a068c3370586019400682dd257e08143cf84c3030615241b384130a0a153c4258987144628c44e48a35138228dc2b983b501a21954223814903ea10421b3c3b90f3e08148b486e1217e13dc938820f0bd2200c4d086970c2e2bec463820883070b743cf84c3040a0cdc16180650036003433580e511be15242c18feb1eee043499586331e820d9c78381830471160e16e879f098600344254549a276483c40c44c38cb645621b3c2ab0fe90cde19b806504f20cdc00682dd040a1e7c261886085bb0b0c006929f003f2d04032801b001a19ac07283671eee3acc7f0801f0fd6201416e4367801a1f945174337866e0d9c07f932b11650d9e1b3833685870b0c1e5861b109a44e2206c23900ae09e21e5c2c3041e019461988b885870b0c19bc06504e2127a161c61b093d07761e582088307086404680570252017a032c065001a127c133826901fe4e2c0c187970cfa057c32d85908307127c0ee930b03050776032849f04d2099c07f938b0b6204a4006927903ba41ec1c58bf9145e442473941dd80ca09a413380ff271600348c3860b02be16420a0cddf1196165c91891a080cb01943cb8141081a184430d826d06c60ee40ee92bf040a102c632855f01fe24742828fbb24e22b2424e41dd8282103430d836300ca09b430881dd003219e40cac3b90f2e06520eec3b90c36184400682c3074a1c8c51780ff0c22186c5a0928f1bce0cdc1f58d01012207742834337988a196c13f42c381fe1e5c0068201168228bc59e8091058501960a0840d0c361844136800d0a920ee419b92bf040a03fc8c8891d00ca502400c8583145e064c639458388261e4446d8850866f10342a483b90282186c308826d0bee0d2400680ff066e261c2baca2f1472064c1d7896108de2f0471d43378fe204a407f800d04021d542cb891d13e6261c51e8a39066e07f41c6939f00321b044d387908a9305044dc840c89bf0494443440d98de050219bc40d09be0cda0c9cadf147d05060a0801b001a09cc4f54141801a05040ed8205040215242dd81930f2e190431f867d291a196c5a0859083270d240068a390326261a2a4c00d0a921e5c320867d06be057c32d807b212a16422a4c067003600344f58549145e261c2b7c7e50b5115265a0800d0a92182c2c891868283160c1dc800d290e16ec0a087970ade190433e948d0cb2196c1b4807900f60fac84a8c3f145d05062c185bb069200342df807900f6130c0a0879f10c1050699583eb168230cc9379487001a27cc4c385750282237451e457594ce29145428a68828315d4033800d23c205040a483470c0e23bc09092711469181e1dc810111860f12261c4c3119516fe1b485bb803600343cd835d0cfa196c2df89ec8b5328a451e92991471160e2c18362898701ec03c8ddf0cb6467c33e92310ede4cac26145638ac6181a2c1c49f001a182c8c3815f0b064e2c2c8cb47145d160e3728101001a057c32b801b0cd62d04a4a8b470e5a34d45a485910ac7481400f449f803600344f543c987923a2466b82471cd510365248a450ac6292a1f7c65d1a110f261e4883f04a6094467342d5980a08f45d2421b86e60bba0e5c05f0469006e10d801b0f2e0fbc0e583b904761fc416a87790cb21974206820518ca102c401891d0a0a50bc1a3440d8476086c07f801b05aa)))) (q (q (ReplayFast.packedGroup 6 0x3dda50ac09f083d24e6239846f1271283e04f81f0941b0e745074a09934a0d64575430386060c6c7094a058d561acc2de4a01819e00d2164c2c913fd27ee035897c93e31a249fa425184a2097466f484d800a0fb201ac035109924b605a80b31259072e1d081ca93d306d406149c5a59627124f3c11905e1268e4d18fb692f341bc41c89791f15136634484d893c7449454e8f7693b31c5c2de49c990260d124e2d16907ce2e242f783448583199c16049c38ea6192a4dfc93508ee285a4dec00d01850b0607182c0937317a4a3b46e3841217ac37149b786323f5a4d4c0011eed268e7fc83071d65265e8df80112885050e329814293172fc4756497986263a2a4a7c11905e50d2e1a589ea907341bc7b742c3858620e47f0493b8eea11421c3c385070e0a145ae48559ba20fcc6e148539b720a6c7a9482587ee0fc4429455f957a17f455d4469899a4af20bec17d10490b2e18c8a7e80ef378c768401b803601dc165855e819711a4065417d802e05f40f8443790aa10da3fad0012006109c6d546558e8a1ce439b4323a5d24292165c43520d10a9e05a82a6847f077c32a4023836206940f8400380062a0c02c80850072008c3c08a19011a0ee43be83bb00aa00344a782cb127608fc3fa8c7f189e28041ee89fb140a0c8c27a9307185d253e0018a8300b2021401c80230f0228641dc800d182224ec11f8c050fea37c249dcc23004524de23790d49263318455a4023810a003400180f9150615ec02c80392526008c0e680c5165e4e2c29a4925803206cc9d64295801a0a549c3491d835a06840f848ff8c1a46aa22ec5a12301020e0418dd4876b1174527411982320ed2471caab1475231636686488beb19642fa4447a3ae42bc42b401f803e2c84259844690eb1c8c38b484d909a25f2435c77d0ede1c4a0fbcff103ee21d42148da08c031804435484d86aa52b2322c5d311c21ce432247e1a736095499142178b8a481c10b47ab800209548ec417d868e05f49bd46358c6a10623aac11d02321f841774573848a15ca39ac635083d00f618b803c86970d544c3403d860a3d9201ac3550696265a001d2ef006a00f40428b7318520c7c1ab88e30e0a1d54001403d807a18c401a835706921cd4492838111c6097c3d588c51e11207e3ca8712806b00d439a803d010a213478447ab955a1eac9a24035924a0e04471803d0e6a18c4498836906be1b943848085292a040410088ff1d9e3b946ae8ee71db210d4771917f1bc200d440f87a906124b9c48e8ea491ff1cd44718925070200f4318893106d21c24042831f18520d7c1dc89370dce1d5447f49378e6a24941c0803d05964a0c784493180023fdc7f08eb315c220e412a948123b23fe425084b5095238ac97c8ff2924b238c74989251b1600f439a90510c623e9ca40892786263eaa492c085007a18c4a4a81010402238c6c590511f4e3a4c7bb83690e1245fc455491d86563be2471c085007a1cd431894950b362c12462d3cd0cc6183446288ae909b17347da8fed27991eae1c09283059918d631a87aa906b057c8d593868c4318d431c8c9c8abf36f42169032848b2ef46ea83131c21020e18d8e9a807b1cd44718381007a021420493030c4a2dcc614831f11261c143aa8ad5093e0c7c5b98d8d0c4a1c1438585cd1f6a188443985e91746527c636846509f613f495e8a01106a09141a8403d91c60e0439a855f06920d5c426803d25ba020c9d380851c92183402989b701ca4dbc2cd893b000521360428b7318520c7c3aa855f1b1a238c1c08163109a0c44727484d91c6157c1c08d8d02c6094404288930e6a1fd212fc25f04a23b922afd2ef0abd008e0af8023270d157e56a83690e121cd44718381010a2dcc614831f0eaa2134561855e91ff0c74727484d909a2b523aace490eaa0212426c3690e120d7c449884d0b36035c47f82ca92370fc472848ff91fe1fd2426c35f18da23fc871483f86060c64752416782ce07f4786482b82be20b22afc3690dca0d7c0008327065620ac396855f109a20fc2bb89138b8a4cfa426d039109a416247fce6f0e5a0cac58648fb9d260c147b448e9976e3822471d2ef05251d5689f87551afd22a64548e9891ab519c46a48dd91563a4a46dc31d1c11235e42193d50af10d5e1ab897d06b22832467c2ab017d232e1838f68919312146598018917f045c6bf48b38d5a1212205c40b1d6522ae704831d1f5522a6707831d1f65221e3a883e28e070ee436b88e08d831c0c36044df89be325a425c84b0c7922166c58f9f085a3e9a43acff11b3920fe01b883e8feb11c422d8a1c8c0318043fa8aee90d71fd450548618f2a24aa42cc7950eb11cde1dc8736909f40746e781871cad20f68e4883c909b10ac6e8455f8abe35a42158f1a8acf453c8998566900700dc401484ba50621da41fc02f0066350a032c17500c920f6974940316fd20863bc88198ee61a643ba435194062a441a8899e87b3175426883d88d9f173431085ab160d15d62ba8b0688db26fc4f486011379012e49b86cf126e11b4025480b91d60afa401c0311a9d1fd62ff85fb14191b362e987450d991f967b48fab061238223efc5a12721052e0a58f768e7b16cca2d4735801a02121e8c5c319420f42360c6f70d532384354465583ae06ea235c79b08d5187e0268dc68c2f1cac60340bf8536) (q (ReplayFast.packedGroup 6 0x56a331c799151118de395880a880f1d9c203439d873a44221f2c66307c90ad631b82b4921b084c5ce459f8422167a472c013001a243229fcfb50a7d0e7e00e839e85a71da416948c3841e319a447c0b911c921ae1dc88c28d3b179c34e452d90d614b23a4c749111d056600681588adb084c2b644078ee6101a4c5c533278641b24a4c533211241b2053c1df03ce029a48bc91703810e3e1cd838f1399251e95381e7250905ce3268173121d0e761c7839d155d213e09981310041062e0c5884e928b03b40758cbc91d714e44e3481b81622512380c15f0f9250ea191c63315ba47c20f5c1eb04110b0619182c086eb0dd47c2429d95363bf208ec2f105de047489b4299853a0a6438046758f32154433a46eba93218f215ac2b5108111de9d78a0f28450a96152847508ee2522152c94708f2299214cc2a5053235da14ecd5d1d060a7476046db8b5a1b6c81746518dd623ac85145338a66206c4c586511bb5262e187830d1bd114ce4c585331d720c6c6ec47158ed21c524dbc9b71b4e0c3c1898ec0951f20b409c49b79b4e26dc75949dd951e0e2240dc31106160c4c72042fb85f6206a339c78f0ce5275672a84271a91143e28789d513b92afe0f687810fed14560ec8514957b38f4762831d204d2ab61778aab87720cbc4704aa38fee114c33183ec95430c746694a9d86ba09cc159818e8d8f36cc21390148a9b1104165450f8a72153457344e38d8e052428784e2953737ac18e8e6893ab14dc4ea4a999f560c7474949698f3222f4544444192e225a20c5c18b08812a5e68380e91b1d12b67d68e0d095a3ec2315c62b1f051db63b68362952b130479f4a8785e210da3ffc4350ffd2a160d4819d0af52a0e01d8caa92370ff448d4a7f801250c24b7d15f0a09242e238845b08e625ba1b9c32f06e608223fac90b08ad093607887f50952093480d4a7b876e0bb253cc559263529de0098b97166d29c614989fb0aa2508a537c4ed0a0d29b6139836894d71e6495e4071805201c2534ca17263d24f61348c20912b225449e83fd07fe34da50bd14f142d0fa681f80df01c60fa2533cd9908623f0a50bca1725961684a1248b5916a0d8a1e8c4f724ad0f261e883c8831b091c11e8cde8317062c0c68d4494c31ce43a2878a94bb3e1452dcfab06323a4a0b8c4b7065605c426f42b98dd60ae24b4cb0308f211d44b44a59942e3152184c3091f79295e7d38dcf01ce34ba078c0f12011294e0438436949f3e4c7cc84a51f2928de83d8436944f084411382b31839250e4a183689443038411c4a1d90da432a50cc32b193d0c06180803d1d0d285e8a792cb05b2472c15c49fb93f6468c7d349fba0a236142178d8a837707840ec81ba93e30864046497d84e60d743bd47b38f663a4c7d4825b1a09027e04f9344916b193409d88b5022a0d1a1bfc32d065e0dfc07781f0927b3494201904681a30344a324933a1ba422426d490b81ba3122451c05b08ad225682f903b080234ca446c2cb19221d5243cc45701ba508a1e3c76b078d07963b481e48dbb3fa49b043e587ca1b72126c431084609322e3cb27175103c60788db6887710ec2e3888c8eab1d5444a487189f60da2436c1ab033e07c2326c007179d029e053864c908f470c9828528849b09346e4483f8e2e21c241ec8bd0eb120ce88690890d2a4a221bfc1f106fe253a407c68f228d1f1676291d920091e8e85d8bd0885735042158e3882f305e417787cb102d05e61c4817903c21f2c4f34031806235723aac83f11451c563b887790efa0772361c75505e115de2f585bc8acb508c2b2801a85971b0c1658ee7063637822b1c1a7055d07ae31d837d03d621b2294cafb0a510d3e548834f15a514560f081ed054110f64a380b1138d0bee17d831505fa385217dce4105f63efa0adc4d325f5009e01381f102b6037401043d18f8a03ac0768cb4879f37b46c143c99b063e140748cfc85930274589427588de11cc4a34161822a1e8a03ac16100ea09dc13a879f0cfa196c1648847138a13ec84343519ee2360421a8f7884eb058438a8161199e09d44ff42dd887a242a127c4731b150586137807506a20034009879f0cf2093c30784fd0df205842e682dc86a30d5c12742f582fe0fb400780e128461fda127c3c9001a27fc4be893308e601ac689416187722dec1a883cf1be1053626589f080eb053403a81610f36057c33e4075829a058403a80cf0f361b5c389868d001a004c38185d3118e16f432a932a80eb053413b81610dca003433581ef006a3dec7b88cfb1dea32fc2b18e890b8a00ac2bb85df049e145443c83d1055202cc3db8d8100ea49e4095848d1c022d9c7b742c9943e3632125c7f7127603841f641698f1a05a417a414d82c2092c1dc80cf064a1b5c0a686790f360034009846b0f45092e0b0861b001a0b2401a824a8593058440781610c2a186c3cd800d002600d433c82c9127a437c3198833120225ec41e493d8c36003442b42c98cf21854307800d00263dbc50b86f9119211ac8f3424b84960eec6028b23059227ec49942dd890a2384086416182c224f438a893d04ee0b744ff4a179ee2285c67d493d8cf619e400683c904de525c4ff8939282115c60008a2e8ac73dc477a8f7b1d1215c42ef8562907b310c56a86a5014a20f2490ccbf13fd119e490894b128e119c49e4a1787fe) (ReplayFast.packedGroup 6 0xa3b1c01910ba420239ac23b000607ba313c7090c4d1126167844913811c963b787770eb11b0e47e800286ff0dfc36144138ea2104a354c7970b9e1ce431f867913ea276231cd0dd256e498a2b2c667214a4ba485141bf8ac2074c0df83a321b506368c88608818f063406345298432023410788b2881f103c58040818eca02020a4c1492465144e1ee8e06892b18c4a2c4455851a12e21adc00301fd0cee001810284db2344a4742458586310c416414394020d5a04bc00300f61fcc30c9095012d04be2898500812f1fcc382800304da025c3f98245028604bc907807b13c2127c96f864d06b504be097833b001a43a400d433b825e091404b800d0f8e000c13687f3067619241cfc757136d0cee5b986130de61bfc35481438bee050a097c7f30e0a04bc1228003012e09b419d435b86b6140219dc00d0f8e0cec2cc435b8daa2eca097c2450006025c136800d01721f1c09789b72662127a122c7f30e0a0d6c05487f3000601e41cf82450f022afc34293cd166e249427c9400848b000c136807b0fe60d6c1cf861301f250f403c824500410e7e00180d900f20d6c07c801701520e7c3f9807b0c32007422a88310923003487444558ef21dfc40c435b81b2000c3f986190c26025c03c800d18522dcc1ad8017003a11543ba849509f21244551876b0ef21cd43998846892b00743ba801701b204041008c290a02053c24a90c30a52159222ac0030fe62dcc1ad801d002e20c422a85b310e61c9420f445596e620c45b2863910e50d6e3f9800304da184c04b85f702861afc20b80d9020208040068b05115e0cee5d6849e828723cc39889071176050c47242458f9e0d6a10fc5e1043d025e001826b146e025c46887f30c2618643ce86f916e6460c00688e10cd2256a0a5c75714d5025e52280b912c2025c097c7050fe5025e522809701ee000c22a93030172026c51b826b04da14cc1d78a6b040a02a434281f109720ebc3cc8763067604bc0af8245029516662cc8002948b00348988648946f000c0068211146e005c52285cd22624e72522c003042228dc1029117002e49da51bc07b11de1afc04c859a945b173462e4a1984120cbc40b456b875215ac8bc8877067125be4b7807e90eb186c30885af231d16762de88750b3923b60af8571143e23b4a0a931e91474c7c451823893cf016493043e587ca0cda4e8d2c727790cce199823293374e5c298497d9a9e32bc12d8d908ef7017c1d840fb907603ec06b8196876b49443338d52815f03fc1da80af12fa0d740068961040206d40cd90f30c921f7c1bd877b0c3209ca4bec99b01fd22d65d689e68a27035c94b85130c6d02be07f83b5001a00fc4be8019015e09a409487f112c2271c32480b9036a213c0f288b4815f25f41da800d12c202bc3248201036a29ac3f88273136a41ec00687c70ea9272e4e88a2c92fb266c1dac3b50e220ed43f9c00d15011f2e0008a388ec700344e591830f95165e10285968abf1d8c9cf43b5876a03fa1e1c3c30fe50ed651b8a4523760804006827302521fc486789b50abe0ed43ef897c876b00341da8a6304e5157e8dd83a31432157c26f4a37946e0d745238fbb001a2d445434a4985da10da51bca47146e09ca523ca47001a32241394a47948e29141d287230252499c04c82731cba3272523ca45025209cc1d2836320f6499c1119278948b00343244a2d948e11d45224a2b9f0a3dfc2178f8693a311bc2388a64872b00041ca49a1800a4bb24c4c32b0d85253619986fd06c5214663e84f726b902864288155014207c2471c4f713410e560068a2b149229144c4894d148d032e471839501962aa21caca3113a20e5455248eb8a8a23aa4f0c00d0f8d0e3e1c78a2c93bb2a9c4ee49df89d22ac23d3c001130d0efe1df804f0f4d087e1558051043d18062ef8220876b00041da82ca8abf00041da8326880b157c30089fe831b063420249bb99c20b3a2fec5eb07d911b623689bb13c217f44ef46ed8bf61bb241ac00d10692936a1790be93bb3e1c7bf84291f05232600c89dc8cd319a44644a4b89720e0a051c0a308390dee00c88bd10b10286050837b1a96253a521c71509e91f2e08c87ca93cf49dc25c47cb93ce1f2c53d47ad96e21eb2516ca2d07222702322c7710ece191214fc29f145d23ae4758a5e8e534adc899828f0e52148249bc93721c5157e11d855e907b19243ef883c8abf18042af43b5949a0ed45324537948614dc525417d877205f24d2c9a503f625724d2ca9713492b967998e9895bf000451e4add873a143256dc323059d0bfe17f8dfe9593057ca35943a9587088c9284aa19542342a557c15f28760eec1044a63a0f6137a42fc85f16aa10bc5a7452f8a5e298a54bc1ff19812a26649813a807b380c01e8e8a94f729ec5bc4a21800228ca2b1c0c3007e158a2bbc8e10aed20ae630882b003d128e25784a31f5d22765a88c909087174c61986b68dbf227476746b58dbe210a209c5d30d69102e5108458877b0ef41df902a84bf3ddc6c084331ef10946128841284b3096412f840a84b33ea474982591eed29de5eb8905108504ee01f813a94af0e8411c448f9d263e1418b8e08861338f41849026828315a42478140928b295c4a28a96941f3eb42548fb0939b1d4446a442b885638d22b7c0010add271e5a68c5890174c5c53b415b8e0a))) (q (ReplayFast.packedGroup 6 0x1a469748a3992a228c24085cd001a004c308832891473fd42f28679001a004c45181950e4d228e37c90848e4f325433c867b113e1c14393489fa0ba1e0c44f8c951dc60c1c18983191f923fd480e811519220dcc178489f992a1a24352905d1f920c1c771487f89a6497404391bb16bd0f7e0f3834307bd12c60618383899a0e0c8dd91f30c910e0e01f80c1099a03ac82981b309a60e0c90e83c7012a2bdc2588b51111912c626684d3078e48743cb81610ea90e0e01f80c1013603ac2b181e720a606cc2698c330c924f3c57b84b107062232258c0eb0ac6079c01f80c1013619249e78af726564fac0d381b309a62a5436b879b0e06043417484b10ea916de3cd85b690f71a8c8e88fda8ed313349d545c78ed21dc43bc81c489eb13345cb92f281d74e2454590a101521dbc07587770eb204241db839d0b8d04de006808d043204dc27a8273109b316493044f5826e03ac046821925aa42840f4c77f00e904de09b808d04320ee4483909b265e01d209bc61b001a07a43c081ed0ede076c3be803f281a1fdc4f4858f0a12141c26084f518b244ea075c137077221ec01a81371846213462b8ba5011a2c8c60280eb28c521ee09b8002909b04dc3bb876f0776241c84d8705109a189209bc08d043221ec97b887f10f61c1426992f70b9e023410c877d007e09bc09b896f0a1246ec984487f812e09ba43dd2f710f504de01f813714fe025c09e487b9632023209ec0f901ee04f44f8877e9093174c3548a608fdf17348e187ef0c391a2e42485cf0d16231a43cc0d7067520ce3cf918c870705d44198382900f0fa4941445388a20ad422947ef8e161be44ad47d5815e0da23dbc0af04f11eae00c811905e60dfc5b091f686ff1a941bf474f8c6231c20fac1f5130d187e5b091368b970ddc16443338ee21da41d083328b0b1bf4282454b8ed20cbc53d44b18a7a0264196883289571d4426582db18664cac3168c270ba60ca42c443f9a3664a0c45142f585ea0f8e43c9360876b0ca43ac864a865318bc4e742d78cf61734006801309021c5c5cc862284870004129887e84430ff45f64145828a0882019c5d323323b2c19483e2805b3aac0168f011f9600cc7e882430bbe0ed4686802908060b5a1dac033005a1fbc3bf42d79eda08f6000891317d900ce1da823d01ca00cc84f8fc280673aac0168f011f960b5c68684311b320ffc2e5804d048200cc5229332876b00cc7e5803f0086299a11ec033076a08f47e143b5a13600ca16bc87b0066025c11ecfcb085e108c2188fcf1f8e16146cc40338066128411e8fc705ae44b47e142d79c423f2c25584b11f9e10c428b931b1b3108f67e5823d08463f0a11ed36700673db40198fcb005a3c04755823d1f86172c30f84311a1a366404b93a2847b00cc981823d1f8e17447e59193084e366211ec5d11876464c07f801313c900ce7558e2100663f2c0168f011f8a17840288f6d000208f416b8fc32606343407683f900e61ec43d2909707c24d5c7e386eb1e750b5e1f891d885ab000407689de81d7177c2dd87e90f521f9c84b85cb047a000420093c1190a227a038c2ab05ad00b603880e51d563db40168fd105aa3f0c7e580eb07fa36643d5842f08463f3c7e385850c624c5425542d580e23db49778d0d01ce23ca038c0711a1a4bbc7e182d51f9e10bc7e542d580e234349778fc305aa36641da809b1f8e108c7e543b580e2343401c87ef21a641b216ac0711a1a4bbc4724071805a3f445078c3b00ce01c40168279015e254a038ceab005a3f447b6800121ae3f1462f87eb100a095462a82a9142e0b54335863300e200b47e8840118e23f0a038ceab1eda00b44f78fd0805b293c68683b51b323db47558253005a201c2a58fc30ba2039c84f83d7000a38841888fb904d224f48df866b05520b52016c54b1f8617447b683b51b32293c68680e71d56094c3db874f1f8a013c038909b1c420574016474f8a963f0c1da8d99041e30ec7e5842713ca3f1a2a5c3b5117636621daca5f148e3db40008eab04a60ed49c580cd1f863f3c8ec84b10a9638840d989c0876b291c61d8a371f8a4b2c53190a904d23154845941722b6428c48e87d5090e0ed43a7862494c728dc7e280630bd20fb49658a471eda000461d8fb9217e4c7c53486670faa42fc43988de948f291c21b4a3787ea28da523ca4714bf3434527c26b0005291e84d8fc31f963aac7b6800104a60ffc8ec8a45885e12845e98fce946f46447e14a0f88063f2a024c5c504b6317c1fd804894031b5c40f49df87f221fa016c02d1f712766388916a920f025c04248e59f8622ee2188fca90f74c0c7e147ef91ca02145a98eab04ce3f4445d8f6d1e0221ec3f785bb27363f0c479d38b1b3123969778fcb012e3f440068fc307fa110c7b648bb91763c04468c267000522ee7b682550b8a177c7e58bed18ea0ff47e292031f8522ce14a8856915f07742fe48298f2e475a278d0db24e20a42041c4f116ea020a39dc5cf0e0a132c39d93f4838b08242c4922b03890c0e18188291c650f2e1e5899e90bb46ec28448519a624f823a3c09701fd1cee3a3873b0d122762426c3b925ee0ecc03a4847801a459c418c08500e920660348cfa8fe7214496580748f9f0f4c1ea85a110990a8627582a08f8f25ec4eb81bc8f3b277c0f844a3949e128c507477f84e2) (q (ReplayFast.packedGroup 6 0x29e33e865b168d02260e18448804f009c09b800d018615849c581e2804f003406185610c8218fc3cb8013004e196432d815f140a0c240d981a1035a46ec9c58af7037e1f92013c00d0186004c3cb856111ca0b14011c00d0112008c013937f0112009c2658023001a27a496886110b9a004c0618329186615740ac82ca804f008c0548089270a00344f4868525a2186c30885cd0cf219ec00984130a1214142c68337004e202406180c10c9613ac37081a3007218cc8ff908506c60e74615887a804f14f427788088047022430d800d0046009c1dc808d043201141b1826e808b29fc5c240278112008c266861b0b9a19e433d8027022a20248948a7a804f186c33c867b0112008c26684130c2217340068013004e16f42cf85af1012011405385050dc20d8c83640a7836e0eb2022c1130672431a013c61b0112008c2668505001a004c3088679066e30ca011c6790cf603bc01180270d121a9421b4027801a004c33d85cd0c22022401185af0b7a18c49c2872d10ea167c33c80ef004e239c1ce842b063a03c2013c1d503c210dc1bf85328047003400985cd0c2202249a68757004616f41948027008a51fc1d340458cf6186c04485cd0eae19e4077814d0046003400986110b7a0ca4318938510121cb40228ad5093e0c4418989d4808b0cbc65140279986069459a83ac8047186c04485cd001a004c9c285b3004617e401388132649009e077802301121d5c0d283790901008e04487570cf203bc33d86a50d1e186c2e6934d001a004c30893850046050436c80a727d6048c10f8045004e06c42c6850a843f4fac5a9882f1fbd029e34780130f7249c4053804516a63f7a0a0c611001a004c444861b075214143048506804717349a686a50eae222401182f50752154c8f440238d4a1a2434786d92422124c8ce851b15ae001c00b80dd27d6009c011858d028103be04493850d0a2dec30d823b001a087c5a9808d076e0eec2188c8b177630445948b7f009a03ba10fc3b9210a310a077c8cf17f503460758684811303bc00385cd212a005c007808901a2186c30886790cf6003400982a10e4e097c2de859f0b5e19443188417102244ec31886290b9a08ec29a80010a6e0a048168f55043e3c4c9358239113e141a140c001047610a47ae904907ea087c695826b1e35097e150800d00261734308832901de001c84a800f0112034430d86790cf608ec619825f22760bdc0468b7b17ce2eec6088c7f17f600dc000828085ef30cc0068013066e1a3c27f86dd11ca006a12fc017001e001c0068013012a097c3fa42a1801a004c2e68611065203bc0039095002e003c068867915ee056404a87f51866097e13f885f16f503be06886110b9a19e433d800d00260bdc194825f054216cc619830901de107c1c18af708aa1fdc66a87150a290e0e2d9841f001a030c3938383000222121c1c8eb138103be33d85cd0c220a842d9825f01a2186c33c800d002603ba150c25f001a0bdc06180130b9a184419480d10b7a167c2d7863102b21c9c4588531114627048d784c10756062a0acc15903da0a8217bc0d10c36142400680130b9a184417b85bd0c620e0c068800d00261734308832905ee0ed40f184810b5e186c8c78d468543120400680130c2217342de86310cf6056457b81e103b20a8466a43b5801a004c2e686110b7a03449c584cf076a0564245c1e103b206f21dac5cd212a002433c867b093e0c9c5558a7a85ef00342e686790cf616cc2c5841f0706149c9c5909516da001417b4383a1360e0c00d40ef81de1c5428342f7801a18442e680d10c3619e433d82f701864e2c054800d002616f428488e5109e1a1217bc0d10c36003400982f7076a070c4278508876b034430d850905ee003400986110b9a16f42c583b5153e122c2878a428a4f078c4b943b581a2186c28342f7801a004c30885cd0b7a034430d83b505ee149c24585068a4f034430d8507001a004c30885cd0b7a19e433d8a9f148603bc287c3eb0c96115633c8cb3083e2afa17bc3b5001a004c30885cd01a2186c33c867b09fe2a7c17b83a4876b18442e6867b04be192c184c00d002628141da425f81a2186c28440d18c3618442e686790cf60034009858f03b603442828337178647cc00680c301a244b400d40d18cf6163c0ed91f30c2219e4006825f01a20c2434486a511e6239422a8945127e00040bb4455a606006a184c6110b5e0eba068c25f0e4e47cc30885cd001a004c06885bd0b5e064c06186310d8d034612f872709ee19ec2c781db03aa47cc30885cd0cf2003400986890d4a15f44b480d11f0e000422a909b061111562508611047625cc80287c5171a0fc41f6900c84bf47cc00680130c3619ec2c781db11761dc412f845503aa173432586310a4e143a22ac8490cc5097e45d87710cf6163c0ed81d523e6186c30885cd0cf2003400983af0c7e16bc0ca86a51946421412f8455116a001c84a897284bf00348f980c30cf6163c0ec861b0eb6278c49f800104bd23ce27b867b0b1e07542e68679001a004c31885bd21d60bd2472d38b096225ca45dc67b0b1e076c33c82090b9a0034009861115f624548f9850e81df2bec07790ea914718442e6800d002616f42d7899a913f42fc2b691688e4f228c3888c950cf219ec00680130e4e212444f48a39f4e000400688a30006) (ReplayFast.packedGroup 6 0x1c8c2b083a310b5032e4719364816f410c13b40a1815e0d7a032c64900ca081405088790142019406b8633160e0eec12187b70b36026489840658c92019405b80a10776090c07f815f12f61c8c06580af193a0da2065c64900ca03fc4bd87230142035c05b815f057e00041dd812f0196084639a89ea825f0194319812e80cb192404b80b70142035c12186330422057c15f88d100ca17543a7938b10c203ec852831f0d8a29d2032c0b70002028400180d70486057c15f88d100ca01ec11b81cd109652244e5839f003508de00180d702be0afc4688223044e086403c807b012e00041dd8211105a32cc40f850911be0e5457086c52626429492584db014a1c8c4868386839b13ac1f4412f960e09e2065c87320c102de05080650c9202dc4bd809915e2166439180cb268e16842e68f23251e22b41598237008e0da439a89fe81970eec1218633015e09e413785cd118502de05080650fb602dc142924b13c2032c1d28f84816f03fc050835b1852192406b83bb048618cc05b85a10baa04bc3339283158649441fc8565262613ac547412f883a0a4a05bc35b042203fc35f93bd00f201ec18f8c2901ae0eec31980fb016e1b144d38a27048e0bac5b4812e816f1c8c1dd8667016e32cc2888616835f3e1c6c184351efd0286050864882ab45fc29940a1a68e1754050863d24f2006a09bc5d506a1028603280a122fe1d5c191863d24f2090c09b800302aa099c29941558006434404b83b90efe0d74197882d01220a4a09bd27901fd03ee38a8136814318cc14680170eae2fdc19140658c66080432480a124f2019414691f11a460e8c89a84cd0c9902863248be7237606bc07d873f0ac20284416804708c5028606b91bb04020acc050850081f706bc06b864917ce46ec10082430c6609743a089d7074607c44bd81550a0e011c07d809700060d7430641af8c922f9c10082430c6606bc0e6825d0e821d341d1835f006a44cc9de87c7001e19342688d5b052a20da12ec0d70c920804121863304224a541e3897b111e0afa0e6c1cd040208444bd888f07460f1c94b41cd81ae2f9c10086330422413494a86c3012e01ec03c81f10e8610fc44b84ef09f232cc1b182b30efd06be06b864917ce46ec10082430c6608443ab8561160e06bc3db807b00f223f428081f10d4223040b9823e835f19245a8875701ae2f9c12e897b017606bc0e68e61228909760018ca6848f035c31b42438ba64d1a120c63304221734011867917ce14fc16b85e90e461f24340421f8baa2f0a0f1ce3507fa38fa0d8c799105a163a082c7bf04ed03a625b827313d902de92885f3250501ce03981050b9a02dc708815f048e2e4c2c187ef01d217a4137829523ad03a645e82de80e701cc726824701d2399405b81b11c2200040398e4d199a09e40f140b78362384400080731c9a091c5c980b7000633342ba8e6503c710044f641b19bd238441298255043d02de0398e4d048e2e4c05b80af01d309ac72d40b7816e396a073c64916a2324c98c80c2816f01cc72682470862108c21786491a9239547318a79018501ce0f1807301ce04148c882471cb603fc4b8407381ce04146668de9016e17441e99095000a091c039804f1ca6179c1f684f90c3902de0738105199a1744123823b048230846f9407381ce041466691911a9203a42e89095001237a4012824700e61ec43da87fb0f76090c2c98595036209746fe808b191e0a0c05b82e306d60e4401682f31c821cf43ab8ab90a8a398a12ec0e70ba2091c9a341b1848e0a6c0d8424381ce041466682431c2103a60748e5a83c7039c2e89095000e46446a483d3048e2e4c9c284fd1cc618745f185e5238632cc33a942303c5039e07392ef1999039e70880e727163522073ce6501ce02a403382471cb603fc201867112d5091e70882a10476097c666824704c209746f98e651c6617a44ec42a19c220e4c0118e651c22000412f8ccd001a396c20194328513008c139425fa5de393400683cd0512394c02c825f13263522144cde91c9a0414732866b1c220a0601b85c5000209549df920511e109ae13581051cca110c708426b87fe0ff410fcccd1cca04166f480032606393472d823b04d638446f985bb0fce1e9484b8105241e394c1f880510bc20f849ab8e5510ee37f2082d3031c9a38441358df30b761f9c84b87fb000208ec04b80131726494401182811a9249e46fe82ab198e04147298e552186179c318821e85034c0c726825f8862396a116c44d035e1f8a10fc5cd145a190a0f1c42d1ca906fe17c802c83634d1c6fe41a38cb61af20a6d32b1866192c2cf863114d2453c20540ef829a4bbc011800d099a132c07784fd2236196c76b8cda81df132c26680ef00020d24295802700460034048867d0f3e28e456f827505960e341168a3e81df0534977802301de009c00680a7187e1c3c3cf89e700b2264c53792ef0996020c26188a9075e06c41fe855708ee15220a6c4c9004e008c79184cb02be22548c3800115be1a7c51f4113932631440298055035d03be3b7814c804f009c320802325b209cc13c9095000a1e5c00680130cfa2944a5386ab031e0cac14440278226155401380ef0cb6057c87b829282b3008c33e414d8f0219f20a0c00d00260f9209bc9050a0d048e78c82728227009c07780f182be27ea077c0232915))))) (q (q (q (ReplayFast.packedGroup 6 0x9921a6c00d15a22ad423d899f0f26160406b834d0afa019c847457d9a421ff45658a8d15210d364cf834d15222a3428044ad89f6201a253c753003215f2044c4b30111129625684a71c16129403944b382be428ca1d43ab8e6e29ea168c227075500b616884b300e60c1401644b3860e35e20b5ca3d130e28ec0b58a28894f12b425384b31f5d02869a788b080e301c4050421b80e2086a1c3c071070d164e03887aa8b1b01c42e341a380e2068a2c5c0710b95162603887ee8b0701c43ea41b180e206c22bec071109105060388140822701c4089457b80e22a12164c0710591071603881c48aef01c445744ab80e212aa2bac0710e75159603886a885af01c416b456380e21d8a057c071015d157e0388a2c8abb01c42ce455580e228622a9c0710bf90dfe038837e8a9701c4334454980e220aa1b9c07106e5151e03885768a7f01c447a447780e211da0f5c07103d514f6038883e8a6f01c4407452780e228720bcc07102f1147e038886c82c301c40b0451b80e2151a142c0710509072e03881ca8a2b01c4371451180e2253a08cc0710231143e03886208a1b01c4322450b80e218d226cc071118904fe038813e866f01c419b44cf80e232ca265c0710d81077603881dc854301c415044c380e21d221e2c0710789043e038810e892701c4469427f80e209fa246c07113310ab603882ac890f01c44fa405f80e2017a242c071138d120e03885ea890301c44f2446380e2162222ac071102d114e03888e0889b01c428f444980e220b2223c071114910fe0388896832f01c40cb443580e21e2a216c0710a7910ae038868e885301c4344441780e21e12209c0711369102e0388716880f01c4352440180e219b208dc07102350ffe038857a87f301c424343f580e212121f9c07111810fc6038848287cb01c4240411180e20442104c071041107c603881f087c301c46ac43d395ea11844b343c180e21e72108c0710f2e1c8438b40998e6a0f0403a800d18b21cd404c83930e6a3dbc506821081331cd43cb86410c7e0e4c7b78211091a02644bd927905623974391892287830f0403282571ede12344f543c1a3ae24821ded2db27e90eee17c83111c3e385c1f98e1887730c4c03943b783ce26521dac1fb23c90eb608e8ee8875747d431b438180e21b32166c07110e50b1e00a8002855f33a42fd847b0abd0aae27c8a4c850317ec428424980e2083c39b8249041100ce038803284db01c415742558476000c25b4249920a0d8211eccff08623412116c0710b9a1bfc379861311c22f5c1634221a50618f422941ed902a01ca0f1c22119964bbc71a81e31c7a10bc71d41e39bb6088466592ef1c6a078c0f680710442332c04b811283c7380c71f81e30ce238ea0f1ce3f0442332c9778e351c060a0471b81ed00e2380c1108ccb25de38fc12a8e35006e38ec0f18423047a38e42ec863118624fac116422184424e2c6a085d507a6132471e84331c75088671a807100ce380c00080191c760ffc21780ed1c7a2504255807102be003412b87df0c921edc39f8c0c83db35042188e3a83b70214791414586b24a6a084c8f90c190346496881b138102fe7bb8fab062a3822046cfa90bba3e6a038c07103da076c046938b0201023605f83bb0f0202343b78159287502361dd80bf011a086445940bf817e2dac5cf80d1182e326c1828c0081a32e7c05f831d16d502fe850807180e22dec1f083ac80e30f845f380d10bee023410c83b9017e01c4139835e80e32dec0388a5508622eea038c0bf07720d8c038810907560ed2038c08d01a2177c5bd85bb0fd21ea411087eb100a1f9c84b803700ce0edc12480010b861ddc3b7877d0dca085c3f086050cd619bc55780e50f4e01c413687cb287e1ff40a24071811a01c45fa40bf876e034404682490bee086413882cd17de2d0c5d28381055602fa1dbc349076d02fe05f8051188d0ede06885f7011a08643bf82cd81a217dc0468219077609dc03a90fd05990eb61de8b3a81a30edc1f283f1078203441d643f181a22cea1f2cb7b015210c41d68c110783023410c83bb07810ede1db8781011a086477083bb182a2ff40008b8a87c302a406843c19166008ca1d43bd886230421dacb3f16660c1c5ad43ad812e43f21d5c0d1178d0ea60068830873f13940bf4395841e231c32e86db07dd0e1e2e988c70b110e0e2728b14811f1a5c04743798e220e0c013838709920de21c1c02707060e1c2648e72870f0e0c3ca8019107a17547398795003220f42ea8379804e0de41c1c35d0f2a0e1c1c1917f145e0e46000808287071d6439283c70e460e0a1c3c79506ba04bc2b08725078e0e0e40b85710a190de627c87df26222b8a1b5c93508c228421a9cf23234a340212bc0651069086e1ae821b193903ae075825725b2331212bc0eb04760d4c7078dd521f6095c8b387111c0103ae2e88dd501d6383a1a9cdd501d708ec12d800319890056075801486a3006430f43098efa1dea180c0eb0ac50a5614a844685ef174434e42f581d616a2179c7790a950bae1ae800285c72a5c4d242df8eee101a169c3c1077901960068064858b2a7413c424b8eea092a159c99722710a862e6853e851b1df416942858bae1362141c019122d01f61a9807c84d716cc556425f871a0c0212ec5d30ca9090e5618362846f11e42308af8825f) (ReplayFast.packedGroup 6 0x6dc0ce804d03ce022c15a81e70ef2000c1af8369068e045464890db0cfe31bc372841900021cbc9b787c10946200c791843a811715e40e5404d804a06740d481f106be0cb408881b7036600949b78cf90ffe05da025c0410ed60004012802b078e3c544f484d5059e4ba41494041804a00ac009835f06d21b5c3ca8047099e1124391816100820654074907d045e2b6a020c369004a0d7c36b84cf005646ec02081a708820cfa020c36906be1b5c224879508a6133c012802b038e4a541674025804a03543a6874108163e7401280d50e8218fc16b402581aa1d34020810301d6000406a83a30056004c8dd8119004a01348f889630116199c02588dc81174ef400786330e82133c0238ee10e6e0ec41ab8136809b1d5c06a40258232010408180eb00022b9400180d501d615bc20c832100020e8c01284df020e0c7454d90db1a9e39dc669820b0bbe3a54045804d078649b208cc10301d600040838254808303ac0008103005603541d181ad03720104083c4df065615ca020c2550002137c2b990db065a1294216804109b6280a081c0eb00020d7c2b940eb81aa0e8c015801301d6475c42b815f10521d0429f84cf0f9213742f889d081d7137c06a83a321b603ac2508c610ae608c419589eb225a0952075c0d50746436c0158a3313d6074c03480eb00062a8206ac3910696040c04180030056004c8eb815f10524e2c31f864101d231641b4807501aa0262081c02b038606ec39f874b0106475c0af82950c7e190412485328203127463040d591160f82069c18510b102ee10984df009f0004466402b805630a4691804f040200ac08080d301b246ec05d85590ac2106c149815f266a112205dc20100560404069835b01fe01ec61483ff121a1c6c02780d7063e04e40cb80bb25be2f940fd40bb909e22c4466404f840200ac08080d301ae0d6c07f807b18520ffc18f8139009e41f43a183a3032e22c49d088cd109d013e2b083d48057019408180bb001a04e408d871911de041c07b80d503ce013c84f913b092200ac41a815f0232184c30c81318df20fd208cc201001a46ec28489a70ac2486c09884c31a8d03963ef85cd24b6024e19482cc805700340728f311a023e6c7c88d05041a00ac7cf8093077e08ec367404f8206035408d800d009e1f7c1f5404f820603dc09c91bb2716287c2b88fa91f363e44682804f04b63a4a027c02b0b86013c072933308720b82081c2010676040c03c80b90176003438c83f311fa00548dd8119289e1584280411984020cec08180b9001a04e438c86bf023200543a983268237080400680d90676040c38c811a8273080400691bb094e13a406c833b0206246408dc50b034206e403c80d9017202ec10086bf07e6046c551813909c1142e03c80d9017202ec1008019002a23f41f9944f15461564270d0ed09c216ac98844e9a3762782253c10101b22782249cd5f1d26324445540a38ed6028c024441980022072151c08723760a8c28140f193e600044fd40498c62196c20c80f10a2e1b2c00790f110ee003410f8f190cb6057c006804911622bdc5ed83ae809319e432d8b471696196432e800d0cd6012457b8bdb0a9e124c139827904720cac2b54493846a09541b540499d263ea47cd80491a0903c6318865b21e2087c07840a38c62003400986410eae124c0af865b118e106436580a321e21ccc003909913f5124e3208631001a004c267890502b2124c33e43b38ba6270a1d4c7670f2e2fe203ec21900f90bb6324933505da14221c2c739070d03a61c280e90ba61e6c006801327161c1488d8a510d1a29041ca83a8870b1c24074d38b01d1071e2588a8881d3129c3cd800d0b62446c306865d01d20d740e3887d04e5071e62c8a5681d3129c3cd911b02be029c32e8d6f001a18342d88445010a071c074827d86560eca074c00d18620954074853506d603341ba41c7801a129c88d80850f36057c053865d1ade16c42228c3109d2095407489f70a1609f44fe81c70709142e12a800d06d63cc2274c4a7223619740068c591ff5129e33c82cd001a004c30785cd06510e0e25f838282a7045c01f9185124a066c0d3879111de054c0f8447588ea1d4c253801911f111d663c91c308e9129e253873907e111d647c85cf24b611d42de44d79f46173c38284c580461872256c7510ba6135a23ac62f07e110ae266842b0a6e1314273851904110f2e0e1908122aa290a1aac03518160d5a1a6c64905db136440f42d58c061442157c04f05a90a9ea4f86771a9908c6176823105dd09ee8de8a1e83f711dc00d416580d607ec43188650f9a1f0c0b281d1076909960488158842b057c0c8c0652355060610487210a1501be539806f14662b4c1e5800d15a2267c0008181159e07f41578ab48303060400681c8830300041e580d7133e274c04389af0736078c1d783a5042a0604566853903221f6440082a704f615bc0668e0c830308142a881810a0a4adc27481f0842b267c4e9800d15a22b4c3c78c77159d01be0068ad1146601bc4e98087135e0e6c0f183af074a1c8c10a8acf08ea00345688acf0f261c8c4cf8265008e2a4c5484265801a2b443278606842b1e5400084ad09f62b0455a8acb082e144a037c00d00de0724567406f9466003456887930002267c55a847b27be218c3fc834d140617fc0378355042a)) (q (ReplayFast.packedGroup 6 0x104012802b013a50ec3ab88b6813b009400b818300be158442e405f8082009400b802b0026017c06e87970306008c138827900ae0274143853f012215ca04ec09d0385037602f802500560104a1d8572815b2434212405f808202b4012801701c603c43a6819d036606a43a0810304e20ab450080eb00be00ac00991bb0dc20cf40f880dd109e140a081c0f10e821d3407180ad0056004c2e6840b021e2f14267855f0daa1b44318824a81e30f1c0718025002e00ac08180f10b9a179c1bd808a81e303c4081c45708a241f401f940c81e309c413c806324c1038e0158041015a50ec8dd80e3243a49e431e906b1109038e8dd80ad00560104a1d906b16a2124a056c0170f2e02b40ac40d584e22c7c13c40ad804a005c0c191bb01220f1c051865b0c82009c9e481b301e22212020c041004a005c05687790ed6197433083c701c6035491f886904461f1c44e834081ab02b4012815f0cce197401591bb01aa42148358f7681ab193c171860d0bee41ac1538f76815b010401280d5015a1e5c0718017030600ac00991bb004e1f2411383370a05038e391849881ab010401280172482088c0f283a30f9102b60128017005646ec05683a301aa4214925906b1eee0004580816b08cd035605683a3004a005c01591bb0f2a115426787c90daa1b4c3688225236611042b392a901aa038c2ea827924c2103c46e40e38082009400b802b0c2e07840ec80e304f2264c0de40d5808200ac8dd85cd01aa038e0d983d7003502b63ef804103ca009400b802b237602b41bd8619103d02b6842883900020a944db4041802e01043cb804b8cba0562020c041214a1d5c012802b237641ac4db40418ab222448a788a0804b012c02083a3004a00ac8dd80ad0e821d343bc80e2815b012c02080ad01d7133c3a0802b0e9a2abc3ab8e2d13f50106012802b23761534056802503861d2c020801704ca020a056c04b0082009400b802b01d602b43a6810b01062b241b140eb8056012c01291bb0eae1532056c02b0096009405681e502161d6478a84530e464c6c4bd84b318e214d2056c02b009600948dd83a30e8202b4071c55501ab110419340ad8056012c0af80252376039c22087e4813f077427f409d802e009c8ef802b19261e5c0f283c71e2a4c6c696870d0a9228844ee404b802e00ac3cb8025237605640af865b15ee2372020d1bb0056005c020804b013a057c1ae8795004a0b2c19383a308a902760af80010f2a19f4152408191b63a4a025c025005646ec025844111b9012e02586fd004a00ac8dd80e90386133c051865b15ee2212025c0250eae020a020c0170056004c01186190c261bec5e283f4804b005c01591bb004a01041d181a9033a1d343a0840103e20204025808b0159012e0f8808106ba4434025827300be0ab40ab930b0daa11045578d5e8097008c30c8bc507f101060128017008202743ca835d0096114c04f827300462c1a04fc017013a010401591bb24c230d40138379025e11043808a5a813b00ac00b8041011609cc4f391bb14fe0d8c54a8bde8117008c540408180aa4982020c017004a01040158013237641ec1b1871b066208ac28f83c7032a2d44220888c8083005c015802523760d7402580410b4a190484484410ea9012e0f286d50ac206ac0cf8c35088d01063ca8f15002646ec2298647038e009c9858c350a024c7c11c818f0b5a11241e54025a14200ac0f380170602009401187970cfa057c32d808a804b079c015830103b2009404f847701c61564a1d89fa804b46ec015844103ce0c0400d81b70e7e1d2c1498aaf0eaa045417940178056009400b81e706020094850804b0102000c020802b00d208f4657408b813e0a4a040c02b23ae057c026c53b06d1012e020834b002e00940158013009601348eb885702be20a4320863f1322038c06f93a1013e41140fb80750e7e0f82026c04100560202025c01703ce00940158300802f0094015808b0056004c00b804b23ae215c0af8829052a190431f8249117a08bc1af404b802e0104012802b06be0da436b804d0096133c04e404d86be000c28f832d009902761b4800310b21c743918c91009b01a4672404b809a0f1a00bc041069600ac00b804b0082020600188188097475c8a98856802f009401580130c66005c391871b074604544bc91d702be20a432083aa802f010401293bd2266005c9b7834b0c9a15840fb4041804a01040258081074606cc0d4819d0e9a1d042678161013a07c427780d5277a3b8419e858a81ab05bc85181cb0285027604083a3009600943a68161036601040f3809d06aa05ba04ec09d277902060258041004a00ac06a808103ce0c040f382cf20fa0a5c319809d10821d2c9de82b10e36045453d832506ad03560cd817513750206012802b0102022e01f81a7096210fa040c041004a012c14b808103ae06ac0f2803506ae0c9440f888b008d02068dd81c1022207c4487873f0e9611242778c350102140a025c041004a00ac8dd862d00960f1c4f4856103560b3c15a8173033239748578b0705d9012e31687730ed61de402080250056004c1d181b3035206dc025811126de022c0b78357103e102c150408b800244cc900404b804a06740d481b30ee61dac3bc804103ce0ad4045816f068a00d2020c001004a01043bc876b0ee6012c1d181b30352) (q (ReplayFast.packedGroup 6 0x3b6211842f1c5238bc31880cd05b614ca075c0ed1c024bbc7128e311c560ff4075800d088503ee3a2820881e303ec10440eda5de38ac712809701d710bc2188e2f022634fa05ece311c56100c076826100ce2d0413c8934809f095c0274093800228fa027c04f23ae215c04980bd294d024e995804f01d6475c42b80010ae245ac4198274809f475c027815f22361854307809281d7475c0af80eb0a760da4075c00304a20e4a05ec6410482459c96d82d8809304ac0968976806b005c02480bd006a0d2494f83a7000225e201ac17501d6012401a834901e2005ca4385b1168a47ac94f800104e208ac619810b11ce16d40068951253e02cc000834904f20584977815682c300344a88013166e093c4fc41578526502429a410ba4f218f42cf85d5052503ae0249084817b012401a80170d7203ac9374049869203c401a8271001a004c0ab85b30b5a0d24078879b0b4a24ac05e8445006a4c2c3468429021603a400b92cb02c2302c11f804902d605ce2b8829282d70eec0b14161831e31ac02b8a1e82af03c40068013069222e2085c34901e200d406ac00d01a900d61a483570f3603c400b80350dae1c0c60782e881e3008c1ab802300060d2407880750bd2003400986f902c218541a48023000603c403a810b02ae0e52085c0230692003437c86150f36000c07880750bd2004c235810b01e2055c01183490df2185400180f100ea17a400b83df2692428a0b0c23307de26e496382cd08d649a20abc02300060d2403a81612366055c6c641618f36008c0b0840705ce196c8ad84f082c318543cd85e90046003400988c712021d9457d863b14b20aaa0abc34b00023402078d09b02ae03c42e88023069246449c18b6d064a00d2078c02302c203c493a4161a136055c1a491910c1e1e6c2e880231f6a4e142b68b6d06a9055e0118349210e1744011800d0026426c57e9167139245a40ef8507031a14120a1c58f0a0104e6100921b00321e440e18133050504de484863f0c8216b41c28860826b2444166412f8cc2199415487310c1a2c942e98afe8247014c02a852682373ddc1888e08816f199c50b8b09016d0466057826e822329fc162410b8566176a081c7710daa154a078c005213d03ae0138c3281571d4c05540e38aae4f9c9f782070a3a07c206ec00d12ba254c2378782818300ec930857b0269027e18883b8813b1e7c0ac409980464b7420485cf0e0a211a023c213008e16842e786ad0d660d8c83d836900be0cbc196807900f602640be820524b9026603d821301b223bc68f82e509e2141202fd07b14d9011e02381d703aa1d4c34682130e8a1ce4032811d07120cbc1958aab21b615542a38a4311f2081404e80f9013d011e3a9800d0d1a017c3a2873900ca011c0bc8aab0131027e1399120813b03fc175850681330034323405f848e035c4c4404784261dd406c837e808313ac28a403d874208d2015ca35147228f449f821d147500960068013118d005e00b87530e721d143a880250056004c02081c3210200f41af8369008e1c0c357880d17ae30d406e8ffb19324ac201ec0170ea61d4402081c30ba61ce4015801309a6163401e86a7070e0e0201ec0170ea60104012802b002600f41ab8735052e27aa020c0250006005c3a9802b0026010402f803d06ae4b0404c405f802e174c39c80e9178a118a020c025002e174c3a2835f06d21c0c0748646807b1ce43a285650a79009600b803d013e00940d3803f09a610fa012c09f00be00f4020809d002e1d4c01580130182038c94f8025004e12cc7008f6f062e3a22071c7390e8a03a411680e30dae0e02012c5d30ea6009435d40c1813e00f4020921d002e1d4c01580c1004b1a34243815f004903062e980c101d2009c35d40c18ba61d4c3a284b3004a09ac323409f807a005c3a987510056027a02fc03d002e1d4c3a8802b00be027e0f383010215017e01e8041002e1d4c3a8802b0026454c851805f11ee069c01f843e807b005c3a9875120fa027c0608779214600ac00b87510ea6070c83e803d0181038e138827900ae295a01ec6870ef2174c39c874501c6134c01e86bb186a09c43b28a5681c71a1c3bc85d30e8a004c37b86bb050a0d8c013825d159218c414940c1802e46ec06086a70eb9030600b87390e8a082422987530ea2070c04f921d193242042e9802b002616f447c85ed04e24ac497a409f802e1d4c3a881c30ba61ce43a2802b0026027a04ec0170ba61d4c39c87450ea200ac009809d03860b3c04fc633013e1a34413859f04ba178c2f686b50246066204fc633002e1d4c39c87450056004c38d8323051e027c10488f70c99027e31985d30ef21a1c168859e813b000400b85d30ea600ac00991bb0082027401f940d01c6316464983010182079c0ab80eb09e61de438a84590c7e027a071c017013a00ac01f85d30e721d1418080c101d60cd407140eb89b2009c32640e380261b5c409833d0c7e10d4138409fa0d60dd204ec041243a00040158c93002e1d4c9bd802480bf174c0858bc52145010600b85d30e721d14015801324f225ec3198a770e361a342cf855d044e1ad4437403d87e2146a012c03d04be0bfc6ea40178082009400b802b002646ec02f8561013a50ec0af87970306190431f873f013d027602f809d036e00944bc40dda43a193493b409d80be) (ReplayFast.packedGroup 6 0x3e12063c69b005213444554029826a3a4c455807f1a0a3a4c01481351f56031c7d487b301ee0c1c9df8f6914ba0454326813b014103de0638fa9026a3eac7d2807f1a0a1fb441190a1276a3e42063ce93026a3eac4658fa5026a031c2f486b10426426c14985cd0c6216f4348869507ca43a2063cfab21363e4425486b100fe031c84d8f911d261734149813d23b203dc680413d8dd622c209ac1351c122114062c87f01f61c1443f8f7702b61a340624135826a173c05d4135824a04bc7c880bf011904be2eb80bb824a3a4c47483051eee189c7b4407f80fe02ec091c8dd017f1c247498e09091e0c149278f68817702ec96e8fab00fe02fc70440bb80fe38247c880bb011901fe00a807e81f702347c8407f807601fc61a80d909a221344fd40d9899a048a046cf77011a005c01a8648811b023409783cd01f2000c9a8803b117e03ec06c85350c6205aa06cc4cd027a13d2046c12f079a03e43bf82591f523a4c01b8f7713f6036461f808d22fe133474981b7006a0cfc4e69111042d04be12c83cd1e4609e44ff40fb879a03e406c877e81f323a47bb40d9a36613ac2f993eb2596083c02c803b24c203640328a69015a21ac3b482f513f503de2f384d71f563a4c089871106263dda062c2a30d7101b654c8e93024a123c1828f690ea601b205fc3151eed02ee2048f7701760c547d540bb81320682059c73901f502c605880b3138102de2e6811280f7005c3ab875102a901e633c8134802b000c03d800d0c92005c00a879900f2052c95e8751131501e60068649002e00543cc80b7029601e205bc469010d01e60068b510c921f7c00a80b706c601e405d843680f3000c03c806500f60d443cc82050b260cbc13580f70b2206c205dc0b7002a0034324888714d502de00a800d0c92005c5a882eb09fa02ea00ac00d0fbe1924977806516a2000c03c807b016e02fc00a801906a20b3c4e5888d110e4e5400d4015817e005497780b706c630a4032800d0c92005c1d287570e9a12e41b9809113f502fe05b8c29002a04bc0068649002e4bbc0328b5105d61abc05f8757126612e205fc6af023a0b3c4e58754816f0054097800d0c92005c001807b018a03e41e280b705d613e41bb40b7801a192400b800300f603e41e288a7002b04bc250800d0c92005c3ef92ef00ca000c11d8079012e01ec13881a9016e08e400a80bf02de031404a8d1f033d05be00686490a0e1b8412240bf802a04bc001809704e206a4006864925de0194504929f13f211bc000801711620dd44b080cd0ea6351c2674015801a000c04b827100ca04bc32481a9002e1de404884d9002a282494f89f908de22c44b080be802b04bc001809704e206a40488f77001a1de426c8003025e025c13881a900ca19240489351002e272c2b9816f175a005205bc0030476025c0068223229e46ac05b9085033f1bbc570819e835300343ef864900ca000c03c809703561abc47f8238825f00343ef8065000601e404b81a904e214240d58239025e46aa0d5c6490dae136450041a98a1200345a88649002e0bac05dc0bb05de06a437b84d883530e9452940bb801a192400b808725de01945a8800300f201ec1d6872306ce1d4c3ab80c501762d8435f8a4b024218e400f942314420a4a039c30f061a01ca069c6af01a5068623a94790d4e1cf20c7c18f24b5067e4d4840c833b06740d481f0833316ac2d18112832f0b342058112831f47e431241798e22008c1b4417781fa48bc89680dd04f503f607e800d02f205dc559846112a505de239817682f303f426484bd01ba196c832845703c2063c20a90eb02f20784292877103ce003400980dd120229d20c7c0fd01ba063666a865b07c503f607e817d088103f69c584bd099203740be86ef11264f343b9865f25de03f42929451083d05f626480dd02fa4af43b593cd02db05b455d845f156505f69fb847308e2257a0bdc90b046e259422f895e82f316c4290852503c243e43e9417788b625520b6c47108b62b120b5c80b21da000c0b5807902f505ae29285230ee6026c9e68b0e823f047c4d640dda7164e1485088150baa46f49779095000a05dc0b6818d02d605e43cf894501b905ae2ea9095000a205485091bd25de05dc0b6818d02fa05ac877816b169619f20c6c74d0e82154c24684eb09ee133c32d80ff08821e0a0b6c5d5212a0014005817702da1d343a08553091a13ac26785470cb62d420bed1c30c860fb4275845282f3470c1f684f709f21e820b6c1770baa425400291bd214205e40b6817d0c924cac29083ed07d613dc298848b279d060e3199349004e191a0bec6310baa4254003841d0896002c002816d043e1d342bb4177a14220540c1817702fa2054850818302ee078c18e8db708660b2a0bbc18d02ee1f5a0c6cd6308663b9a0bbc31b1a7210cc0bb418383063b146f2831b1dd9060e55e817d862e0c64039416b82d644b20bcc4e5097a1f3a0bbcde106363b020bac939137d05ae2e885e7213e044c00284f925c1058618981be82af005c324412d8a8614ba089c4c50c4503b68d9826e81d70df414740bd9c5603b471285d5017a34fc07691931c4902f605e80eb199102f66ec80ed1c4a02f42e481ec817b380412980bd1c6202a43a3801301da389415784271c4e120471440bd81da38942fb80bd1c0103b607684311a7d)))) (q (q (ReplayFast.packedGroup 6 0x151a06bc62d1f2d00c64d1803127b101ce03982fa80e334f46c984b51b0900fe038803f036a069c06b870f0285035e05c81c90a0502e6074850480e312c426981b3003206d40cd813901720b1c242815100e100fe0d9801910fe00fc27c84b101720b1c2c1403f90fe06cc00c81b50336069c01f922d151203640a980b9058e07c405780d706da01c2098c2cb04360c9a097c4410039008601082250b7d04ae043891f03c624fc1cd8928811f4b0c34f808f131d046e184811a824b11cc11b407380e60c0a06cc1d701b1048e0b881ee8243006441e411b91ae072a08bc7710519044e0008ae481b3079c2b1406b8076000c374801724c2015c13880230b1100ee1ec840911a24984007805301b2213401d9215171a15ec00b801110fe1924857806b24864d1407d920080d749dc167801702261e9c51c857100d628fa089c0172402508c95b87a315b9040e05e8eb7063a3ff205ad311236601d2021cd7d02c2010c6b140b18162252c05a892e81ef260c2368127130a17ec4bf406da25a51cc07e806c81e736246578d911b0e364c4be85c116c642745d840eb8316070c14c89c081b70e9c00b83a4819f18cc641828a818f00340ab40c580f629aa05bd47f0672107a03fc6ef003901f610381f0808f07cc067404385fa3542005c00b009e057c0218023008e1e9c03e86190c262c040478131012501f60278043004603cc02387a7287617dc0008133138207d401d8125253e474c063807d044609bc01581cf018901f6000804f0086008c02391d301e61e9c09989c103ea00ec092836301b601f41374047809e010c10a803b007e1e9c41d800102be002c0028a2f011e011c13785e90472024c03f80b6818b13dc07b407f8dae18641fa404784d202bc383807f06c6117402392b08087013c01d8279008621fc05740438076013c139827902be002c0218363128608aca1d81950189010e01d804f04f209cc0798133008613f427c91b301d6009c07ac02b287503ae00083af01d503ce04380c9802e031600087a7147e023c2b84037812e008c042403182c2268a017c031006e00bc6de403180623b3a05fc65d0cb2196c20886ca800f001c007864d0c1502a62208cd515ed01ae3c6808f0e5e0314035847d24764ab407a80bf01e607e443280a906924a7c1a58a3113821f0c51483b50dae074406486c91446049433392a70446251c11f9375019d031639781031476003449f40bf88fa0594956408f822e1a7c1ac80c510ce000408b80c503fa02fc1ac869f0f120e3449f847d256a256456380a90ec2023c0b440c58002031451c40bf801a000451d811706b21a7c00080c5017e28e2062c11300024a7c08b87890d3e03ec08d8a3509ee28cc51d812b0bf60314a14889900ce01ac441893f042a165c5118a310ca61194339411b822e1a7c3c4800102264a7c0af814509c6226c1ed83dd0fa228c40a493cd127d045e56f8113809e057c0899187000228ea089c72f020719ac32440fb82be027402740eb83260a7a015c0eb042a013c01591d30f4e0d7406d81470f960d240008a3b0f262ffc58040eb842a000449f402b842a1f2c1a48001018e00ac049801713822c043d38127256a24fa06dc001145100ae372872f0f4208541a4802b042a013c0af83631592088ca2a86e101b60aec104863b01d500ae37287cb00021a7c49f81ff005503e63ca91b3020614a496640f7800228d2063c78f1475031634f86ec817f11ec14040a1820e0a72047c1250a5606243de408d809e0072040d43b010501fe2e7811280531a3446c401d80fe020484d801d004600a403684bb1f1a0a4c5ab863117c2005c9d54081811a01fe09180f880db007403f80811f5601b413c80230e0a173c8ee406d805202047d584bf00da1c245e4848e81030204036c06d011b0074014807f04f209cc43f808f1abd01b600e807f004601b47d587050b9e21fc8ee406da1363e4401484c11f4e01fc25780c50e2214142728d0115690076014808d0b7200a403684a1011a00740508fab1f2212d42578e091f4e02fc01f80c725b651c414940c79f2201b401484a1011a00740508fab096a38242578fa70e163ed421540bf80da3e4401484a1011a00740508fab096a485470440a18e0a135c1de949d0422189200ec029018e01b4250808d0142002400e81170242053c70480bf033229f47c891e3096a3eac3458574818f00a403684a10936141405fcf69011a1c1469340a18bce139497183e70022450c2d2869325b62d64166408d811a01b47048e9306223ddc24788ab1c1212840978ba123c5023674980bf1eee02347c880430626028205fc06d10fe3eac06380431f2212bc7d3943514b902862c38faa80db01b470480bf0142010c063d2150051028601484c1022e01fc7c88f2301f63a4c3d9887f23b2193409d8d5f0142297205fc0bf00da382484d80c59eee00a42608e93018a249a05fc07f00da382484d80290982131c3888fab017e340404380170d4502fe96d8c528177179c05b406d80fe341405d815d1eee01b409280bf00fe34147d48f9b07f61ecc7498029115612fc50940bf824a23ec01481210706237205dc1251d2622ac03f8029097e02ec2e787b3130102ee01484bf017500a601480c71f56134c74980bf0235031e34d80291d26031c54c8e09099a27ec29a831926a6) (q (ReplayFast.packedGroup 6 0xd7408e82f103d6004408840418032175432491bb009a030c020815f0eae27ea020c0190c9217342678041000e2534139404180321924267804d0ba6001c13386fd14fe0104179876c809b00642e9804c8033006403486490f321d4495e4069803201360268006803301a432491bb01861e649a380190ea2163c43f81d90111006632386310c9201a48dd80c300321f7c1948663237a0a4c9a384b30c9246ec9a380690f3200643ef83290cc6191c0f088c904d6294a034c6490c8e4d1c5e287990eae18c4535858f03b212cc3fb817b0039013600a80ae8083175402091bb0ab630940ec84b3018627ea020c007007a2d448dd810f0ab60e940c185d50dd609cc8d78a7f00820f4201ec6630e46156c1e391bb0f32001c06181210baa03041b1803d04461f2201ed43b035d001e003804f017a0214047803d2376013427e91bd00d20d4c16e4069809a02f40478007007a13f48de86cf0e1213f48dd80c3009e076c55a8071175a29c2026c08f007a46ec05e80c3000e013c046804d0ab605f44fd404d809e02f400386cf011e00f48dd80c3237a076c16e84051b2100f63248007809e31bc047879f017a490c0038255003a01a40494007811e31bc92192cb000e1e7c05e8013010a00f4026806b075d0136027866b0cae007405f83b3009a01a60bb80a6809b030c16e80f2807b023c003879f040601343b9811b034a47ca003c1790006013c003808f0f3e02f400e918d0b6219f413e803d019e02fc62c82cf00d232bc2138d02800f033405e8013011e46ec61991f309564e144c6879f189a4cac101887106d2125c05c800721de0f9c0158ab523a20932066c003011e0334047804f017a1e7c05380c305ba0e644ff408f811a02f422081790dde02f4220865b011d03363af91bc81830e3c3918192817b02f4027800300ca00341ad81292716031c637835301821dcc1c48ded072e27fa060c003009e00341ad938b06a631bc4568191000600341ad87f102521f7c2428234817b0034324835b019a4e2c05e800314d61d343a084cf018204a40278003001a046c63783530fe2007425b841320250306027800300ca076463790a3003a0ccc25b80b4817b0d6c0638003025203343b592bd074a3ed43b9804f00ca0e2c1af832b04aa007405ac175001a24da01cc01d019a137c2b980390fbe19240738015015e29ac1af8f9d024624da01cc00d01d2324c06182f305be005c0d683e518660bc4196826d0072017a04dc71f0e3a2d940c2409386d602462b8801c811f446c1b4407f8f3e01fa035c06b06c214fc1d74073804601ca03ed40101d901e601181a080e7025c009806f8b9a2f14072406b8c8218fc48284ce800f13f4035809b000d01ae287841e80cf168c2d98631127500ae0109283143e019c0488cd50cb6115c0358631142a00ac61f924322361f2c56f87dd156e28a2015c02102c6088403e802b00e501ae3d38c3e8043008461f402b904a02d2010c02b02be446c0108ae1006a00ac0af867d0f2e287c037806b00f20004049896d011e27040c383af15c5024e049815f013900ae015809180de50ec61f402b8126287c0b1802b04ce0244570408f80fa2202015c09300de287c61f8271000200843848a7f02be023c0158a83026102d62bf83fd10a501ce0b1807d00e5024e0278c3e812301bc50f830b06222b8c0208078811f11fc51d4021804230fa03cce4f123601e203ec06f10fa287a03cce4f1c860fdc7254073944a1b7c14d8854804301cc10a815f00e6287c46882bf03b23c64001872b14fe008400580792506000451d802b08fe393c03e80330126023c373407d8002005c61286f080f301cc941872b143e000c468800d0122521c41985f5215e437c53f8f190042142428381e7076e18cc01c94210912108400d4073943e000c0b1834900ce0004048807302b202743c387970a12141c1b187dd13621b9c3d387cb063a04b40b34073a87601be00a8a1e80c311e44a8405d8a12169c07184da80870004518404194fe0302016c01700821e543a08483005a0fb400283d50f2a1d04241802d00ba010a016c4fb0059010e3ca874109061d5c96687131402030c1f686d10022432c1789143003e034402140418f2a1d0424184f900820fb405a8b8d09fa110424f405d816a4c448d9826f1f3901063ca84f90e82120c4d083ec805b46f499a808700261e543a084830eae00b438984cf03464fac28085cd0cce113c2728821003e081c0f882bd064a255c083402d938a26ac01687950a5a0bdc1cf86f90b9a286c0bf85e7227601e4229854b0b7a13e427d82b7117a0aa434c8c3500f60a441bd801f07460dc4037807c805b27140168d1f161201642f784cf00821e64658845500ba4984039405d9612347c2f784cf018a0102016c02d07d62d2c2f784cf138a04d41f5402d80c2017401680bd0082035c57b849e805b034c01640d7833a2e32069d2cb00ca00343a68741082e120c27584cf2306338a05ec0bb259609dc8dd8b8d138a421c05e91bb01764b2c66781030fe603da016c9c5259602ec13b9087002201ec1e380410f3246ec53d8b8d0059010628489c50032034c3a286b30d561abc39c80d901ae0102069c07b0266141c0bf80d2826727142728133026b16b44a44133802e0fac03d8b8d01ba136a06cc7450d661aac3a987390032) (ReplayFast.packedGroup 6 0x19e40cb800300120ca200fc019003e00ac010879f001a009c061802f0cfa003416e80c30ae2007c0b9884b0146484c1e7402f8ae200640179361052500be00f818c804f00843cf801f189a009c1f1865b26c1009e006802123e60064002802713d200ca013c021131a00348dd8019003e00ac55a8027002647cc2558c330f3e31342b8802f000a00844c6800d2376006400f802b156a004c8f984ab265630cc3cf8c4d040600d408f849701960f04273827907bd00d6675809f00ed00be53f8100804f0034009802123e612ac8dd8c33131a1e7c6268019003e00ac2b8800500ea29fc022849d126100860138c33001a008400f80a900264cac9ca86ef00ce043432d845701c20f8c9418019000a07a411c85b70fb9009e010801f0dde196c00680a907c6004c03386410f2e1c840784021812200640108005003e50440178a1e80434bbc00f801d0ae200dc015401f801a001400f92cb01ba01d490787be803f008400180230cb6446c006801f10fa210c002801f0042003402c92610006009c2d385f327d64bbc01192430cb616c488d81a31e32017426d94230ad200ce01a8ad4804f00840018023001a00140824021804e008c01040278cb6009c00285cd0cf6065c05d862f027e011c8458032804f00140138c550067006403a4027803e00140e68a1707d24944276908b0686490c002924b009e00f41b7801d1e46474413180b4803f003400980050c82037400f865b004e01d403189b304fd009e00f865b0c820034009800500b2000c011802704fe04dc4d981410a09007e06e8797001a004c00292cb00ea483c02c800310fa04dc9308027022e12345a589c526b61cfc39c818109ca07dc00f834e801700ac2b84007842a010401f85710002003451d815f00164f340218465002a013c01980070062127c50389b6801700540278039002a00fc027803302be4b2c98f8229236602543708049001602b2024c03f000e15c400680150bce2fa410287cb000228ec23d804f0066127a01fc0150042013a01cc03904e500ee002818e8067001c0574019902a0062008d0a1002100be003899c802300740008033207200440178a3b0ae217ec56f402f803a00ec019804f000a0352008c03b00660074027800504f23f84008823b02be000488d803f0dca3b3c81c802b205a177410b830b05f200bc8018a071f8100fe02b800502be17cc07c864880773b3c0028fe106223912019c01d009e004476782691fc20c4c03c903a802300740af8033057e07640f380df000a3b3c00e8fe106223914005801105f23f02019c01d009e00cc011943b0073025c003811880670074027800504e10096030914a803300648de4021800a09e200cc0fd2142001424f4011822a243416482b8801f25d41ac89da800f06840bc84d70bd2001a004c5e900e9001e04c881500e900160198009002e4cac61980050092042a002c0110012005c619932b0076006400285d5004a00340098329000e008c8c38a51013a4bbc02f800e80234e2c002c04b000a002400b8c33265600ec02480070032008c006801d00721f04089841900220ff457b898d0d450016004801718664cac01d80050092001c00c8023007200441f58021258650e201cc009007e00e404140058032003462c80048097001c00c80490012005c619932b00660034074835d0076001411c828924c229fc17884de8093032400440338012005c99580490066006432e80070046013415f82b7009601fc0108570809b01240198019000e099c111865d2552008c02588ed00fd01260038ac315e6006201ec5d52692453a019c0190cba00cc1b28007004600345e694608067006498580068023006432d853b000e090c00c800d00223c64977800524c2196c29d8007004616c492180090a12141c5ea9423279e122c07781728023006400880070046196c33e853b0b62490c0028009002e0a24421932b186608e4195800e802318cc31e8841279d003e00683a9166a0b3c1ce83c9128209d444640058066003c0028019000e0a240318011268a4bb40038019004600ac0b94011801e001c00c80330512089493b822900c6016c0088009002e30cc96b80230cb6053422c85a30baa41fc05b80db073a0b3c14f4033800e00cc1ae83211342014c00c8267215e016402a800f001a008c93b803d0fba508c05488b1005628ba01ec009002e210c6198019215e49dc00380230476490c10180fb268a180c16a82d301b60e7401e862b1e5100ee00c800d002649bc2658b8680670044004801718660bc400780530032001c13390af24ee003401d802325ea00cc2d88b348067036c52440098032001c0048027237a1e5c043800d0186008c0ac865b02be2d1c00e82dd07a6012469e4009800e0064011800900660ebc0c9934103260ebc00680010ae200ac4e08e7313ce261c09381e2806726f400c40098baa001c00c92ef0c960f5c84a8c330512195c004853b25ae0ebc35b84368033006401980f5025d00ce0038015015e01e4020938b00ca031c09480330ea644dc3a8838f1ce615c45154041802a03fa01ecf811dee3d947c48f8b00a2177410586010d0617043d740198032174c324804d008201a427e803c80d300642e98649008201342e685a5000e46ec09580870cea10dc165806909f641ec09282c1010101a63cc85050b0a))) (q (ReplayFast.packedGroup 4 0x20c017c6f5001600bc0594031800a01ea014c005007d007e0018b508017002c001816c801700c400f80290016000c5a893470065002e2ea85cd0b4a00c400f8029000a127c84489c500160072019c003000a00740468033093e48fc84440298ba602ac01484fd000d007e00289b7006200dc02080170e8a000c28685d3268e2f1400d801f00790106001850d0ba63b2c2318ad8806f1a3425640318006001483380310f5a1d4c26988d4803f1d4c26980ea8023000c3ef40078012000c00280170086007c0038b050116006c0008571002228ec4e08037008215142fd807b20b5007e0028043003e09c40018007069a1b548d980190015007e001801e8087000c0278006802711e40094007800e04ba012c00700490036006809a805b001c0164041800e02c201fc00d021100f600681c48073001c53f4037800e10f201ac0070dd100ce003943a805f0034481402b800e1502013c0071e31006e00380c28027001c49a400d8026001e002801b000e00345824015802a3142011c0031415007e38c806e8037003406286488023000c00880051b4500466ae801f00220f3432484950ea2006a010c073120d007e1898dd28023007c6ae8dd300220c746a2401f902a36f2003c007003900263248003801a004c002801900421e7c00f85cd0046) (q (ReplayFast.packedGroup 3 0xd40008753005e0b0c0078003031500060068039004e46ec01a80210f320014018800b002200043bf803d0432015c009802b014208e2009d14f100e4294941866728f61ca427b84eb089900363cc80050062163c0ec800b002600bc006802d08ae007c01440138f3200c42c781d90016004c2e6803a8003002400b8001000e006400d829313f629c43ab80a5059d004e002802303de09e4027808d00260074019800500da00dc68040038006009201ec003147500ee00193b8806f000c2e680071fda01f427d803a804709e40f78022806705dc791400d800a00cc0178795001a00c43ac4033800e005c27e8087009e) (ReplayFast.packedGroup 0 0x1c00491bb000a0064018800d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37394 : (runProg 6 (evenMask 217) (s37394,get4 s37394 0) p37394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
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
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37394 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,Z7689,(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R Z5260 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1834,(R Z6350 u88 88),Z1834,Z1834⟩,⟨Z2667,(R Z7083 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z190 u100 100),Z3828,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1046,(R Z5466 u100 100),Z1046,Z1046⟩,⟨Z2050,(R Z6576 u104 104),Z2050,Z2050⟩,⟨(R u49 Z2920 49),(R Z7194 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4532 u32 32) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1294 26),(R Z5779 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6797 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u108 Z3109 108),Z7331,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4930 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,Z6136,Z1493,Z1493⟩,⟨Z2454,(R Z6947 u88 88),Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R Z7513 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R Z7717 u104 104),(R u65 Z34 65)⟩,⟨Z941,Z5307,Z941,Z941⟩,⟨Z1923,Z6408,Z1923,Z1923⟩,⟨(R Z2696 u100 100),Z7106,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1088,Z5650,Z1088,Z1088⟩,⟨Z2136,Z6692,Z2136,Z2136⟩,⟨(R u26 Z2981 26),(R Z7217 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4735 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z5980,Z1341,Z1341⟩,⟨Z2342,(R Z6841 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z7380 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,(R (R (R Z5006 u32 32) u76 76) u96 96),Z705,Z705⟩,⟨Z1520,(R Z6182 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2525 113),Z6974,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u96 96),(R Z7542 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7758,(R u65 Z68 65)⟩,⟨Z973,(R (R Z5374 u86 86) u100 100),Z973,Z973⟩,⟨Z1989,Z6452,Z1989,Z1989⟩,⟨(R u118 Z2790 118),Z7127,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4146 u32 32) u96 96),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1181,(R (R Z5725 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u108 Z2166 108),Z6730,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3018,(R (R Z7241 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z512,(R (R Z4789 u86 86) u100 100),Z512,Z512⟩,⟨Z1389,Z6052,Z1389,Z1389⟩,⟨Z2361,Z6890,Z2361,Z2361⟩,⟨(R u118 Z3212 118),(R Z7427 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z721,(R (R (R Z5077 u32 32) u86 86) u96 96),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6212 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6998,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,(R Z7590 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,Z7839,(R u65 Z129 65)⟩,⟨Z989,(R Z5410 u86 86),Z989,Z989⟩,⟨(R u38 Z2034 38),Z6500,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2847 127),Z7167,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4310 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1236 26),(R (R Z5743 u32 32) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2211 u44 44),(R Z6761 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7269 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4857 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6104 u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2393,(R Z6914 u82 82),Z2393,Z2393⟩,⟨(R u63 Z3237 63),(R Z7473 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5155 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z6272,Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R Z7645 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7696,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5264 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1844 u44 44),(R Z6358 u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2671,(R (R Z7088 u88 88) u104 104),Z2671,Z2671⟩⟩,⟨⟨Z194,Z3832,Z194,Z194⟩,⟨(R Z1070 u86 86),Z5488,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2110,Z6600,Z2110,Z2110⟩,⟨(R u113 Z2943 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4540 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1298 26),Z5847,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6803 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3113 108),Z7340,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z689,(R (R (R Z4942 u76 76) u86 86) u100 100),Z689,Z689⟩,⟨Z1497,(R Z6144 u104 104),Z1497,Z1497⟩,⟨Z2478,(R Z6951 u88 88),Z2478,Z2478⟩,⟨(R u63 Z3265 63),(R Z7519 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7731,(R u1 Z38 1)⟩,⟨Z951,(R (R (R Z5341 u32 32) u86 86) u96 96),Z951,Z951⟩,⟨(R u38 Z1929 38),Z6416,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2700,Z7110,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1129,(R (R Z5659 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2144,(R Z6714 u82 82),Z2144,Z2144⟩,⟨Z2994,(R Z7224 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z472,(R (R Z4757 u32 32) u96 96),Z472,Z472⟩,⟨Z1366,(R Z6002 u104 104),Z1366,Z1366⟩,⟨Z2347,Z6853,Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z7400 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,(R (R (R Z5010 u32 32) u76 76) u96 96),Z709,Z709⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6190 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6981,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7549 u88 88) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R Z7769 u104 104),(R u1 Z89 1)⟩,⟨Z977,(R (R Z5380 u86 86) u100 100),Z977,Z977⟩,⟨Z2002,Z6460,Z2002,Z2002⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z7133,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4254 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1188,(R (R Z5731 u32 32) u96 96),Z1188,Z1188⟩,⟨(R u108 Z2173 108),Z6736,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3025 63),(R Z7247 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4796 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,Z6064,Z1394,Z1394⟩,⟨(R u38 Z2365 38),Z6900,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3216,Z7436,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z727 15),(R Z5086 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6230 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z7010,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,(R Z7614 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,⟨Z1005,(R Z5414 u86 86),Z1005,Z1005⟩,⟨Z2038,Z6530,Z2038,Z2038⟩,⟨Z2855,(R (R Z7174 u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z366,(R (R Z4426 u32 32) u96 96),Z366,Z366⟩,⟨Z1277,(R (R Z5747 u32 32) u96 96),Z1277,Z1277⟩,⟨(R u108 Z2219 108),(R Z6772 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3086,(R Z7279 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z618,(R Z4864 u100 100),Z618,Z618⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6112,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R Z6925 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5190,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),Z6292,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),(R Z7052 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,Z7651,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7704,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5269 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R (R Z6374 u88 88) u104 104),Z1885,Z1885⟩,⟨Z2680,(R Z7094 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z212 1),Z3858,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1075,(R (R Z5601 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2119,Z6620,Z2119,Z2119⟩,⟨(R u113 Z2953 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4544 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1302 26),Z5956,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2303,Z6819,Z2303,Z2303⟩,⟨(R u108 Z3117 108),Z7354,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z693,(R (R (R Z4955 u32 32) u76 76) u96 96),Z693,Z693⟩,⟨(R u26 Z1506 26),Z6158,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2509 49),(R Z6956 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R (R Z7524 u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7740,(R u1 Z42 1)⟩,⟨Z964,(R (R (R Z5365 u32 32) u86 86) u96 96),Z964,Z964⟩,⟨(R u38 Z1937 38),Z6426,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7115,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3974 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1167,Z5688,Z1167,Z1167⟩,⟨Z2154,Z6718,Z2154,Z2154⟩,⟨Z3005,(R Z7229 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z492,(R Z4768 u86 86),Z492,Z492⟩,⟨Z1375,Z6032,Z1375,Z1375⟩,⟨Z2351,(R Z6866 u104 104),Z2351,Z2351⟩,⟨(R Z3198 u54 54),(R (R Z7404 u88 88) u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z713,(R Z5037 u76 76),Z713,Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6985 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z7563 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,Z7791,(R u1 Z104 1)⟩,⟨Z981,(R Z5395 u86 86),Z981,Z981⟩,⟨(R Z2024 u104 104),Z6470,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),Z7142,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4274 u86 86) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1195,(R (R Z5735 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u108 Z2177 108),(R Z6749 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3045 127),(R Z7251 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4836,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,(R Z6076 u104 104),Z1402,Z1402⟩,⟨Z2377,(R Z6904 u82 82),Z2377,Z2377⟩,⟨(R u118 Z3220 118),Z7443,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5140 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1736,Z6244,Z1736,Z1736⟩,⟨(R u113 Z2570 113),(R Z7019 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,Z7631,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z162,Z3773,Z162,Z162⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5456 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2042 38),(R Z6544 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2878,(R Z7180 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z377,(R (R (R Z4513 u32 32) u96 96) u100 100),Z377,Z377⟩,⟨(R Z1285 u90 90),(R (R Z5751 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2229,Z6783,Z2229,Z2229⟩,⟨(R Z3097 u44 44),(R Z7293 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4898,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1479,Z6120,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6935,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7502 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5201 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1819,Z6306,Z1819,Z1819⟩,⟨(R u113 Z2635 113),Z7062,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z7663,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,Z7711,(R u65 Z29 65)⟩,⟨Z917,(R Z5274 u100 100),Z917,Z917⟩,⟨(R Z1918 u102 102),(R Z6400 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2688,Z7098,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z226 65),Z3862,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1081,(R (R Z5606 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2131,(R Z6644 u104 104),Z2131,Z2131⟩,⟨Z2961,(R (R Z7212 u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R Z4574 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1306 26),Z5968,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2327,Z6830,Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z7361,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R Z4988 u76 76),Z697,Z697⟩,⟨Z1510,(R Z6172 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6970,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z7530 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R Z7751 u104 104),(R u65 Z62 65)⟩,⟨Z969,(R (R (R Z5369 u32 32) u86 86) u96 96),Z969,Z969⟩,⟨(R u38 Z1946 38),Z6438,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2743 113),Z7120,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,(R (R Z4060 u76 76) u86 86),Z275,Z275⟩,⟨(R Z1176 u88 88),(R (R (R Z5713 u32 32) u96 96) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2162 u44 44),Z6722,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3014 u90 90),(R Z7237 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4780,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1382,Z6042,Z1382,Z1382⟩,⟨(R u38 Z2357 38),(R Z6884 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u118 Z3208 118),Z7412,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z717,(R (R Z5062 u32 32) u96 96),Z717,Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6205 u82 82) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6992,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,Z7577,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R Z7800 u104 104),(R u65 Z118 65)⟩,⟨Z985,(R Z5402 u86 86),Z985,Z985⟩,⟨Z2029,Z6490,Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z7155 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4290 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1205,(R (R Z5739 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2182,(R Z6753 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z567,(R (R Z4853 u32 32) u96 96),Z567,Z567⟩,⟨(R u26 Z1410 26),Z6092,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2384,(R Z6908 u82 82),Z2384,Z2384⟩,⟨Z3226,(R Z7454 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5145 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u100 100),Z6256,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2594,(R Z7041 u82 82),Z2594,Z2594⟩,⟨Z3455,Z7640,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z173,Z3799,Z173,Z173⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5460 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z2046 38),Z6566,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u118 Z2886 118),(R Z7190 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z390,(R (R Z4522 u32 32) u96 96),Z390,Z390⟩,⟨(R u26 Z1290 26),(R Z5765 u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2271 108),(R Z6793 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3105 108),(R (R Z7313 u88 88) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4919 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1483,Z6128,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6942,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7508 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5215,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1825,Z6320,Z1825,Z1825⟩,⟨Z2656,(R Z7075 u104 104),Z2656,Z2656⟩,⟨Z3510,(R Z7672 u104 104),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7690 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),(R (R Z5261 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1837,(R Z6352 u88 88),Z1837,Z1837⟩,⟨Z2668,(R Z7084 u88 88),Z2668,Z2668⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3829,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1048,(R Z5471 u100 100),Z1048,Z1048⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4534 u32 32) u96 96),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1295 26),(R Z5783 u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6798 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3110,Z7333,Z3110,Z3110⟩⟩,⟨⟨Z671,(R Z4934 u76 76),Z671,Z671⟩,⟨Z1494,Z6138,Z1494,Z1494⟩,⟨(R Z2475 u44 44),(R Z6948 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3262 127),(R Z7514 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z7720,Z35⟩,⟨Z948,(R (R (R Z5316 u32 32) u86 86) u96 96),Z948,Z948⟩,⟨(R u38 Z1925 38),Z6410,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2697 u100 100),Z7107,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1090,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1090,Z1090⟩,⟨Z2141,Z6698,Z2141,Z2141⟩,⟨(R u26 Z2984 26),(R Z7218 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z455,(R (R (R Z4740 u32 32) u76 76) u96 96),Z455,Z455⟩,⟨Z1343,Z5982,Z1343,Z1343⟩,⟨Z2343,Z6845,Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R Z7382 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,(R (R (R Z5007 u32 32) u76 76) u96 96),Z706,Z706⟩,⟨Z1536,(R Z6184 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R Z6975 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7543 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z7763,(R u65 Z70 65)⟩,⟨Z974,(R (R Z5377 u86 86) u100 100),Z974,Z974⟩,⟨Z1990,Z6454,Z1990,Z1990⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7128,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4148 u32 32) u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1183,(R (R Z5728 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2168,(R Z6731 u82 82),Z2168,Z2168⟩,⟨(R u63 Z3019 63),(R Z7242 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4791 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1390,Z6054,Z1390,Z1390⟩,⟨(R u38 Z2362 38),Z6891,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3213,Z7433,Z3213,Z3213⟩⟩,⟨⟨Z722,(R (R Z5078 u86 86) u100 100),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6218 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z7002 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z7596,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7841,(R u65 Z130 65)⟩,⟨Z990,(R Z5411 u86 86),Z990,Z990⟩,⟨Z2035,Z6504,Z2035,Z2035⟩,⟨(R u127 Z2849 127),Z7169,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4312 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1241 26),(R (R Z5744 u32 32) u96 96),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2214 u44 44),(R Z6763 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,(R (R Z7274 u82 82) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4858 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6106,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2395 u102 102),(R Z6916 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3241 63),(R Z7489 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5175,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,Z6280,Z1789,Z1789⟩,⟨(R u113 Z2621 113),(R Z7047 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z7646,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7698 u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5265 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z6362 u88 88),Z1871,Z1871⟩,⟨Z2672,(R Z7089 u88 88),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),Z5489,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2112,(R Z6602 u104 104),Z2112,Z2112⟩,⟨(R u113 Z2946 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4541 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1299 26),(R Z5886 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2295,(R Z6805 u88 88),Z2295,Z2295⟩,⟨(R u108 Z3114 108),Z7342,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z690,(R (R Z4944 u76 76) u86 86),Z690,Z690⟩,⟨Z1499,Z6146,Z1499,Z1499⟩,⟨(R Z2479 u44 44),(R (R Z6952 u88 88) u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3266 63),(R Z7521 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z7733,(R u1 Z39 1)⟩,⟨Z952,(R (R Z5342 u86 86) u100 100),Z952,Z952⟩,⟨(R u38 Z1931 38),Z6418,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2719 49),(R Z7111 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z250,Z3881,Z250,Z250⟩,⟨Z1130,(R (R Z5660 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2145,Z6715,Z2145,Z2145⟩,⟨Z2997,(R Z7226 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u26 Z475 26),(R Z4758 u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1369,Z6026,Z1369,Z1369⟩,⟨Z2348,(R Z6856 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z7401 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,(R (R (R Z5011 u32 32) u76 76) u96 96),Z710,Z710⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6192 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2530 113),Z6982,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R Z7551 u88 88) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,Z7772,(R u1 Z90 1)⟩,⟨Z978,(R (R Z5381 u86 86) u100 100),Z978,Z978⟩,⟨Z2015,Z6462,Z2015,Z2015⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z7134,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4256 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1189,(R (R Z5732 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u108 Z2174 108),Z6737,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3031 63),(R Z7248 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4797 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1396 26),Z6068,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u38 Z2366 38),(R Z6901 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u118 Z3217 118),(R Z7437 u104 104),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5091 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z7012,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,(R Z7617 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,⟨Z1006,(R Z5417 u86 86),Z1006,Z1006⟩,⟨Z2039,Z6532,Z2039,Z2039⟩,⟨Z2859,(R Z7176 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z369,(R (R Z4428 u32 32) u96 96),Z369,Z369⟩,⟨Z1280,(R (R Z5748 u32 32) u96 96),Z1280,Z1280⟩,⟨(R u108 Z2223 108),Z6776,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),(R Z7282 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4865 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R Z6114 u88 88),Z1447,Z1447⟩,⟨(R Z2399 u102 102),Z6929,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3250 127),(R Z7497 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5197 u32 32) u86 86) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R Z6294 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),(R Z7054 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7653 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R Z7705 u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5270 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z6380 u88 88),Z1886,Z1886⟩,⟨Z2682,Z7095,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1077,(R (R Z5602 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2121,Z6626,Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4546 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1303 26),Z5960,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2304,(R Z6822 u104 104),Z2304,Z2304⟩,⟨Z3119,(R Z7355 u104 104),Z3119,Z3119⟩⟩,⟨⟨Z694,(R Z4958 u76 76),Z694,Z694⟩,⟨(R u26 Z1507 26),Z6166,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2510 49),(R Z6958 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z7525 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z7741 u104 104),(R u1 Z43 1)⟩,⟨Z965,(R (R (R Z5366 u32 32) u86 86) u96 96),Z965,Z965⟩,⟨(R u38 Z1939 38),Z6428,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7117,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4006 u32 32) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1168,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1168,Z1168⟩,⟨Z2155,Z6719,Z2155,Z2155⟩,⟨Z3008,(R (R Z7231 u82 82) u104 104),Z3008,Z3008⟩⟩,⟨⟨Z503,(R (R Z4773 u32 32) u96 96),Z503,Z503⟩,⟨Z1376,(R Z6034 u82 82),Z1376,Z1376⟩,⟨Z2352,(R Z6868 u104 104),Z2352,Z2352⟩,⟨Z3200,(R Z7408 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z714,(R Z5038 u76 76),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6988,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z7565 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z7795,(R u65 Z115 65)⟩,⟨Z982,(R Z5396 u86 86),Z982,Z982⟩,⟨(R Z2025 u104 104),Z6472,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),Z7144,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4276 u86 86) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1198,(R (R Z5736 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u108 Z2178 108),(R (R Z6750 u82 82) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),(R Z7253 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1404,Z6080,Z1404,Z1404⟩,⟨Z2378,(R Z6905 u82 82),Z2378,Z2378⟩,⟨(R u118 Z3221 118),Z7444,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5141 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6246,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7021 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3439,Z7633,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z164,Z164⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5457 u32 32) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2043 38),Z6556,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2880 u54 54),(R (R Z7181 u82 82) u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z378,(R (R (R Z4514 u32 32) u96 96) u100 100),Z378,Z378⟩,⟨(R Z1286 u90 90),(R (R Z5752 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2235,Z6784,Z2235,Z2235⟩,⟨Z3099,Z7296,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4905 u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1480,Z6122,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6936,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7503 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,(R Z5202 u86 86),Z758,Z758⟩,⟨Z1821,Z6310,Z1821,Z1821⟩,⟨(R u113 Z2636 113),Z7067,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R Z7667 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7712 u104 104),(R u65 Z30 65)⟩,⟨Z922,Z5288,Z922,Z922⟩,⟨(R Z1919 u102 102),Z6402,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2691,(R Z7100 u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1082,(R (R Z5607 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2133,Z6670,Z2133,Z2133⟩,⟨Z2965,(R (R Z7214 u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4578 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1307 26),(R Z5974 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2329,(R Z6832 u104 104),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z7370 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z702,Z702⟩,⟨(R u26 Z1517 26),(R Z6174 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2516 49),Z6971,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3295 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R Z7753 u104 104),(R u65 Z63 65)⟩,⟨Z970,(R (R (R Z5370 u32 32) u86 86) u96 96),Z970,Z970⟩,⟨(R (R u38 Z1948 38) u54 54),Z6446,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u113 Z2744 113),(R Z7121 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z284,(R (R (R Z4078 u32 32) u76 76) u96 96),Z284,Z284⟩,⟨(R Z1177 u88 88),(R (R (R Z5714 u32 32) u96 96) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2163 108),Z6723,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3015 u90 90),(R Z7238 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4781,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1383,(R Z6046 u88 88),Z1383,Z1383⟩,⟨Z2358,Z6886,Z2358,Z2358⟩,⟨Z3209,Z7422,Z3209,Z3209⟩⟩,⟨⟨Z718,(R Z5063 u100 100),Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6206 u82 82) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6993,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R Z7581 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7827 u104 104),(R u65 Z126 65)⟩,⟨Z986,(R Z5406 u86 86),Z986,Z986⟩,⟨(R u38 Z2031 38),Z6492,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2840 127),(R Z7157 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4292 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1207 u32 32),(R (R Z5740 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2187,(R Z6754 u82 82),Z2187,Z2187⟩,⟨(R u127 Z3057 127),(R Z7262 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z576,(R (R Z4854 u32 32) u96 96),Z576,Z576⟩,⟨Z1414,Z6098,Z1414,Z1414⟩,⟨Z2386,(R Z6909 u82 82),Z2386,Z2386⟩,⟨(R u63 Z3232 63),Z7458,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5146 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R u49 Z2596 49),(R Z7042 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z7642,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z179,Z3800,Z179,Z179⟩,⟨Z1023,(R (R Z5461 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2047,Z6568,Z2047,Z2047⟩,⟨(R u118 Z2896 118),(R Z7191 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4524 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1291 26),(R Z5769 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2274 108),(R Z6794 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3106,(R Z7317 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4921 u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1490,Z6130,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6943,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7509 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5236 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R Z6322 u104 104),Z1828,Z1828⟩,⟨Z2664,Z7078,Z2664,Z2664⟩,⟨Z3517,Z7677,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7693,(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R (R Z5262 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1840 u44 44),(R Z6354 u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2669,(R Z7085 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3830,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1063,Z5481,Z1063,Z1063⟩,⟨Z2107,Z6588,Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R Z7199 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4536 u32 32) u96 96),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1296 26),(R Z5788 u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6799 u88 88) u104 104),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3111 108),Z7334,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z677,(R Z4935 u76 76),Z677,Z677⟩,⟨Z1495,Z6140,Z1495,Z1495⟩,⟨(R Z2476 u44 44),(R Z6949 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z7727,(R u1 Z36 1)⟩,⟨Z949,(R Z5325 u86 86),Z949,Z949⟩,⟨(R u38 Z1926 38),Z6412,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2698 u100 100),Z7108,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,(R (R Z5655 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2142,Z6706,Z2142,Z2142⟩,⟨Z2986,(R (R Z7220 u82 82) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z459,(R Z4744 u76 76),Z459,Z459⟩,⟨Z1355,Z5988,Z1355,Z1355⟩,⟨Z2344,Z6847,Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z7387,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,(R (R (R Z5008 u32 32) u76 76) u96 96),Z707,Z707⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z6186 u82 82),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z6978,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z7546 u88 88) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3703,Z7765,(R Z87 u82 82)⟩,⟨Z975,(R (R Z5378 u86 86) u100 100),Z975,Z975⟩,⟨Z1999,Z6456,Z1999,Z1999⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z7130 u104 104),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4210 u32 32) u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1185,(R (R Z5729 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2169,(R Z6734 u88 88),Z2169,Z2169⟩,⟨(R u63 Z3023 63),(R Z7244 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4792 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1392,Z6056,Z1392,Z1392⟩,⟨(R u38 Z2363 38),(R Z6894 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u118 Z3214 118),Z7434,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z723,(R Z5081 u86 86),Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6220 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),Z7006,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,Z7604,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨Z996,(R Z5412 u86 86),Z996,Z996⟩,⟨Z2036,Z6512,Z2036,Z2036⟩,⟨(R u127 Z2850 127),Z7171,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,(R (R Z4326 u32 32) u96 96),Z353,Z353⟩,⟨Z1273,(R (R Z5745 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u108 Z2217 108),(R Z6765 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,(R (R Z7275 u82 82) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z590 u44 44),(R Z4860 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6108,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2396 u102 102),Z6921,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),(R Z7490 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5176,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z6284,Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R Z7049 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,Z7648,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7701,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5266 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),(R Z6368 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2673,(R Z7091 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),Z5492,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2113,(R Z6604 u104 104),Z2113,Z2113⟩,⟨(R u113 Z2947 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4542 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1300 26),Z5890,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2300,Z6817,Z2300,Z2300⟩,⟨Z3115,Z7352,Z3115,Z3115⟩⟩,⟨⟨Z691,(R (R Z4945 u76 76) u86 86),Z691,Z691⟩,⟨Z1500,Z6148,Z1500,Z1500⟩,⟨(R u108 Z2493 108),(R Z6953 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3267 63),(R Z7522 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7734 u104 104),(R u1 Z40 1)⟩,⟨Z960,(R (R (R Z5352 u32 32) u86 86) u96 96),Z960,Z960⟩,⟨(R u38 Z1933 38),Z6420,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7112,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z259,Z3882,Z259,Z259⟩,⟨Z1135,(R (R Z5661 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2146,Z6716,Z2146,Z2146⟩,⟨Z3002,(R Z7227 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u26 Z478 26),Z4761,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1370,Z6028,Z1370,Z1370⟩,⟨Z2349,Z6860,Z2349,Z2349⟩,⟨(R u127 Z3166 127),(R Z7402 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,(R (R Z5013 u76 76) u100 100),Z711,Z711⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6194 u82 82),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),Z6983,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7553 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7779 u104 104),(R u1 Z91 1)⟩,⟨Z979,(R Z5393 u86 86),Z979,Z979⟩,⟨Z2016,Z6464,Z2016,Z2016⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z7136,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4270 u32 32) u86 86) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1192,(R (R Z5733 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u108 Z2175 108),Z6747,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3036 63),(R Z7249 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4802 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1397 26),Z6072,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u38 Z2368 38),(R Z6902 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u118 Z3218 118),Z7440,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5127 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7015,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3434,Z7622,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3765,Z160,Z160⟩,⟨Z1016,(R (R Z5432 u32 32) u96 96),Z1016,Z1016⟩,⟨Z2040,Z6536,Z2040,Z2040⟩,⟨Z2865,(R Z7177 u82 82),Z2865,Z2865⟩⟩,⟨⟨Z372,(R (R Z4470 u32 32) u96 96),Z372,Z372⟩,⟨(R Z1282 u90 90),(R (R Z5749 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2224 108),(R Z6779 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3095 u44 44),(R Z7289 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4879,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R Z6116 u88 88),Z1471,Z1471⟩,⟨(R Z2400 u102 102),(R Z6932 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3251 127),(R Z7500 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5198 u86 86) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),Z6298,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),Z7056,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z7657,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7708,(R u65 Z27 65)⟩,⟨(R u26 Z875 26),(R Z5272 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1911,(R Z6390 u88 88),Z1911,Z1911⟩,⟨Z2684,Z7096,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1078,(R (R Z5604 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2125,(R Z6638 u104 104),Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4548 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1304 26),(R Z5962 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2319,Z6826,Z2319,Z2319⟩,⟨Z3124,Z7356,Z3124,Z3124⟩⟩,⟨⟨Z695,(R Z4961 u76 76),Z695,Z695⟩,⟨Z1508,Z6168,Z1508,Z1508⟩,⟨(R u49 Z2512 49),Z6959,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3291 127),(R Z7527 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7744,(R u1 Z44 1)⟩,⟨Z966,(R (R (R Z5367 u32 32) u86 86) u96 96),Z966,Z966⟩,⟨(R u38 Z1942 38),Z6434,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2738 113),Z7118,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4008 u32 32) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1171,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1171,Z1171⟩,⟨Z2156,Z6720,Z2156,Z2156⟩,⟨Z3012,(R Z7234 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4774 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1377,(R Z6036 u82 82),Z1377,Z1377⟩,⟨(R u38 Z2353 38),Z6878,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3201 u54 54),(R Z7410 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z715,(R Z5052 u76 76),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6989,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,Z7567,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7797 u104 104),(R u65 Z116 65)⟩,⟨Z983,(R Z5398 u86 86),Z983,Z983⟩,⟨(R Z2027 u104 104),Z6480,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2826 63),Z7151,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4282 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1201,(R (R Z5737 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2180,(R Z6751 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R Z7254 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4851 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1408 26),Z6086,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2380,(R Z6906 u82 82),Z2380,Z2380⟩,⟨Z3222,(R Z7446 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5143 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6248,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z7039 u82 82) u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3451,Z7634,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z165,Z3793,Z165,Z165⟩,⟨(R Z1020 u82 82),(R (R Z5458 u32 32) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u38 Z2044 38),Z6558,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2883 u54 54),(R Z7185 u82 82),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z379,(R (R (R Z4515 u32 32) u96 96) u100 100),Z379,Z379⟩,⟨Z1287,(R Z5761 u100 100),Z1287,Z1287⟩,⟨Z2241,(R Z6786 u104 104),Z2241,Z2241⟩,⟨(R u108 Z3100 108),(R Z7308 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,Z6124,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6937,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7504 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5211 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,Z6314,Z1822,Z1822⟩,⟨Z2645,(R Z7068 u88 88),Z2645,Z2645⟩,⟨Z3501,(R Z7669 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7714 u104 104),(R u65 Z31 65)⟩,⟨Z939,Z5289,Z939,Z939⟩,⟨(R Z1920 u102 102),Z6404,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2694 u100 100),Z7101,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1084,(R Z5611 u100 100),Z1084,Z1084⟩,⟨Z2134,Z6672,Z2134,Z2134⟩,⟨Z2977,(R Z7215 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),Z4710,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1308 26),(R Z5976 u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2330,Z6836,Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z7374,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z703,(R (R (R Z5004 u32 32) u76 76) u96 96),Z703,Z703⟩,⟨(R u26 Z1518 26),(R Z6176 u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2517 49),Z6972,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3296 127),(R Z7536 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z7755,(R u65 Z65 65)⟩,⟨Z971,(R (R (R Z5371 u32 32) u86 86) u96 96),Z971,Z971⟩,⟨(R (R u38 Z1950 38) u54 54),Z6448,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u113 Z2745 113),Z7124,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),(R (R (R Z5715 u32 32) u96 96) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2164 108),Z6727,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3016 u90 90),(R Z7239 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4786 u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1387,(R Z6048 u88 88),Z1387,Z1387⟩,⟨(R u38 Z2359 38),(R Z6887 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3210,Z7423,Z3210,Z3210⟩⟩,⟨⟨Z719,Z5070,Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6208 u82 82) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6994 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7584,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7829 u104 104),(R u65 Z127 65)⟩,⟨Z987,(R Z5407 u86 86),Z987,Z987⟩,⟨(R u38 Z2032 38),Z6494,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2841 127),Z7159,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4298 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1208 u32 32),(R (R Z5741 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,(R Z6755 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z7264 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R (R Z4855 u32 32) u96 96),Z579,Z579⟩,⟨Z1429,Z6100,Z1429,Z1429⟩,⟨Z2387,(R (R Z6910 u82 82) u104 104),Z2387,Z2387⟩,⟨(R u63 Z3233 63),(R Z7461 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5147 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1770,Z6264,Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R Z7043 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7643,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3823,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1025,(R (R Z5462 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2048,Z6572,Z2048,Z2048⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7192 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4528 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1292 26),(R Z5772 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2280 108),(R Z6795 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3107 108),(R Z7319 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1491,Z6132,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6945,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7511 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5248 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1830,Z6338,Z1830,Z1830⟩,⟨Z2665,Z7081,Z2665,Z2665⟩,⟨Z3519,Z7686,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7694,(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5263 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1843 u44 44),(R Z6356 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2670,(R Z7086 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3831,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1064,Z5486,Z1064,Z1064⟩,⟨Z2108,Z6598,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,(R (R Z4538 u32 32) u96 96),Z406,Z406⟩,⟨(R u26 Z1297 26),Z5844,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6802 u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3112,(R Z7336 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z688,(R (R (R (R Z4941 u32 32) u76 76) u86 86) u96 96),Z688,Z688⟩,⟨Z1496,(R Z6142 u104 104),Z1496,Z1496⟩,⟨(R Z2477 u44 44),(R Z6950 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3264,(R Z7518 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7729,(R u1 Z37 1)⟩,⟨Z950,(R Z5326 u86 86),Z950,Z950⟩,⟨(R u38 Z1928 38),Z6414,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2699 u100 100),Z7109,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨(R Z1100 u54 54),(R (R Z5656 u32 32) u96 96),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2143,Z6713,Z2143,Z2143⟩,⟨Z2992,(R Z7223 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u26 Z471 26),(R Z4749 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1364,Z5996,Z1364,Z1364⟩,⟨Z2345,(R Z6849 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z7399 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R (R (R Z5009 u32 32) u76 76) u96 96),Z708,Z708⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z6188 u82 82),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6979,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,(R (R Z7548 u88 88) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z7767,Z88⟩,⟨Z976,(R (R Z5379 u86 86) u100 100),Z976,Z976⟩,⟨Z2001,Z6458,Z2001,Z2001⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z7131,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4212 u32 32) u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1186,(R (R Z5730 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2172,Z6735,Z2172,Z2172⟩,⟨(R u63 Z3024 63),(R Z7245 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4795 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,Z6060,Z1393,Z1393⟩,⟨Z2364,Z6897,Z2364,Z2364⟩,⟨Z3215,Z7435,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z726 15),(R Z5084 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6222 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R Z7009 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,Z7611,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1004,(R Z5413 u86 86),Z1004,Z1004⟩,⟨Z2037,Z6520,Z2037,Z2037⟩,⟨(R u127 Z2852 127),(R Z7173 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z365,(R (R Z4328 u32 32) u96 96),Z365,Z365⟩,⟨Z1274,(R (R Z5746 u32 32) u96 96),Z1274,Z1274⟩,⟨(R u108 Z2218 108),Z6767,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3075,(R (R Z7277 u82 82) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R Z591 u44 44),(R Z4861 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6110,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2397,Z6922,Z2397,Z2397⟩,⟨(R u127 Z3248 127),(R Z7491 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5186,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),Z6290,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),(R Z7050 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,Z7649,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7702,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5267 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1874 38),(R Z6372 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2678,(R Z7092 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5598 u32 32) u96 96) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2115,Z6616,Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4543 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1301 26),Z5918,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2302,Z6818,Z2302,Z2302⟩,⟨(R u108 Z3116 108),Z7353,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z692,(R (R Z4950 u76 76) u86 86),Z692,Z692⟩,⟨(R u26 Z1505 26),Z6156,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2504 u104 104),(R Z6955 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3269 63),(R Z7523 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7738,(R u1 Z41 1)⟩,⟨Z961,(R (R (R (R Z5363 u32 32) u86 86) u96 96) u100 100),Z961,Z961⟩,⟨(R u38 Z1935 38),(R Z6422 u104 104),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7114,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨Z1136,(R (R Z5662 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2153,(R Z6717 u88 88),Z2153,Z2153⟩,⟨Z3003,(R Z7228 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z481,Z4766,Z481,Z481⟩,⟨Z1371,Z6030,Z1371,Z1371⟩,⟨(R u38 Z2350 38),(R Z6865 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3177,(R Z7403 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z712,(R Z5029 u76 76),Z712,Z712⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z6196 u82 82),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6984,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z7556 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7781 u104 104),(R u1 Z92 1)⟩,⟨Z980,(R Z5394 u86 86),Z980,Z980⟩,⟨Z2022,(R Z6466 u104 104),Z2022,Z2022⟩,⟨Z2806,(R Z7138 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4272 u32 32) u86 86) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1194,(R (R Z5734 u32 32) u96 96),Z1194,Z1194⟩,⟨(R u108 Z2176 108),(R Z6748 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3037 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4827 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1398 26),(R Z6074 u104 104),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2375,(R (R Z6903 u82 82) u88 88),Z2375,Z2375⟩,⟨Z3219,Z7441,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1723 38),Z6242,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2569 113),(R Z7018 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3436,Z7629,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z161,Z3767,Z161,Z161⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5454 u32 32) u96 96) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z2041 38),Z6540,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2877,(R Z7178 u82 82),Z2877,Z2877⟩⟩,⟨⟨Z375,(R (R Z4472 u32 32) u96 96),Z375,Z375⟩,⟨(R Z1283 u90 90),(R (R Z5750 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2225 108),Z6782,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3096 u44 44),(R Z7291 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4880,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,Z6118,Z1478,Z1478⟩,⟨Z2401,Z6934,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z7501 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5200 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z6302,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z7058,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7660 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,Z7709,(R u65 Z28 65)⟩,⟨Z887,(R Z5273 u100 100),Z887,Z887⟩,⟨Z1913,(R Z6398 u88 88),Z1913,Z1913⟩,⟨Z2686,Z7097,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1079,(R (R Z5605 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2130,(R Z6640 u104 104),Z2130,Z2130⟩,⟨(R u113 Z2958 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4552 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1305 26),(R Z5964 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2326,Z6829,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7359,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R (R (R Z4980 u32 32) u76 76) u96 96),Z696,Z696⟩,⟨Z1509,(R Z6170 u82 82),Z1509,Z1509⟩,⟨(R u49 Z2514 49),Z6960,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7528 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7750 u104 104),(R u1 Z45 1)⟩,⟨Z967,(R (R (R Z5368 u32 32) u86 86) u96 96),Z967,Z967⟩,⟨(R (R u38 Z1945 38) u54 54),Z6436,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u113 Z2739 113),Z7119,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z268,(R (R Z4058 u76 76) u86 86),Z268,Z268⟩,⟨Z1174,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1174,Z1174⟩,⟨(R Z2159 u44 44),Z6721,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3013 u90 90),(R Z7235 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z507 u76 76),Z4776,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1381,Z6040,Z1381,Z1381⟩,⟨(R u38 Z2356 38),Z6882,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3203 u54 54),Z7411,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z716,(R Z5054 u76 76),Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z6991,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z7571 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7799 u104 104),(R u65 Z117 65)⟩,⟨Z984,(R Z5401 u86 86),Z984,Z984⟩,⟨(R Z2028 u104 104),Z6482,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2834 127),(R Z7154 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4284 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1203 u32 32),(R (R Z5738 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2181,(R Z6752 u82 82),Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R Z7256 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4852 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1409 26),Z6088,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2381,(R Z6907 u82 82),Z2381,Z2381⟩,⟨(R u118 Z3223 118),Z7450,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5144 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6252,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),(R Z7040 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7636 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z167,Z3794,Z167,Z167⟩,⟨(R Z1021 u88 88),(R (R Z5459 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2045 38),Z6560,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2884,(R (R Z7188 u82 82) u88 88),Z2884,Z2884⟩⟩,⟨⟨Z380,(R (R (R Z4516 u32 32) u96 96) u100 100),Z380,Z380⟩,⟨(R u26 Z1289 26),(R Z5764 u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2269 108),Z6790,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3101,(R Z7309 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4911 u76 76) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1482,Z6126,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6939 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5212 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1824,Z6316,Z1824,Z1824⟩,⟨Z2647,Z7071,Z2647,Z2647⟩,⟨Z3506,(R Z7670 u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7715 u104 104),(R u65 Z32 65)⟩,⟨Z940,Z5304,Z940,Z940⟩,⟨(R Z1922 u102 102),Z6406,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2695,Z7104,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1087,Z5640,Z1087,Z1087⟩,⟨Z2135,Z6690,Z2135,Z2135⟩,⟨(R u26 Z2978 26),(R Z7216 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4733 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1314 26),Z5978,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2338,Z6839,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z7379 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,(R (R (R Z5005 u32 32) u76 76) u96 96),Z704,Z704⟩,⟨(R u26 Z1519 26),(R (R Z6178 u82 82) u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2524 49),Z6973,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z7756,(R u65 Z66 65)⟩,⟨Z972,(R (R (R Z5372 u32 32) u86 86) u96 96),Z972,Z972⟩,⟨Z1978,Z6450,Z1978,Z1978⟩,⟨(R u118 Z2781 118),Z7125,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4126 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1180 u88 88),(R (R (R Z5716 u32 32) u96 96) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2165 108),Z6728,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3017 u90 90),(R Z7240 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4788 u32 32) u86 86) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1388,Z6050,Z1388,Z1388⟩,⟨Z2360,Z6889,Z2360,Z2360⟩,⟨(R u118 Z3211 118),Z7424,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z720,Z5071,Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6210 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6997,Z2541,Z2541⟩,⟨Z3393,Z7587,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7831 u104 104),(R u65 Z128 65)⟩,⟨Z988,(R Z5408 u86 86),Z988,Z988⟩,⟨(R u38 Z2033 38),Z6496,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2846 127),Z7162,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4300 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R (R Z5742 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2203,(R (R Z6757 u82 82) u104 104),Z2203,Z2203⟩,⟨(R u127 Z3062 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4856 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6102 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2390,(R Z6913 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3234 63),(R Z7471 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5154 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1772,(R Z6268 u104 104),Z1772,Z1772⟩,⟨(R u49 Z2598 49),(R Z7044 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7644,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3826,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1039,(R (R Z5463 u32 32) u96 96),Z1039,Z1039⟩,⟨Z2049,(R Z6574 u104 104),Z2049,Z2049⟩,⟨Z2912,(R Z7193 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4530 u32 32) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1293 26),(R Z5773 u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6796 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3108,Z7320,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4927 u76 76) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,Z6134,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6946 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7512 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1831,Z6346,Z1831,Z1831⟩,⟨Z2666,(R Z7082 u88 88),Z2666,Z2666⟩,⟨Z3530,Z7688,Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37394 ok37394)
