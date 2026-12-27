import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 1008885487811330064) (lf 1400995) (lf 1400995)) (node (lf 1071970524325265550) (lf 129752305074196) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7584211023)) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 499763) (lf 136349911810076) (lf 499763) (lf 499763)) (node (lf 66526963769431) (lf 134152364916786) (lf 66526963769431) (lf 66526963769431)) (lf 8121147447)) (node (node (lf 3422724115) (lf 13691543628) (lf 3422724115) (lf 3422724115)) (node (lf 140750441906336) (lf 136353267253326) (lf 140750441906336) (lf 140750441906336)) (node (lf 123709890977949) (lf 7969903274725300846660) (lf 123709890977949) (lf 123709890977949)) (lf 1007727)) (node (node (lf 14698111115) (lf 981896882039767116) (lf 14698111115) (lf 14698111115)) (node (lf 119310502109321) (lf 7231754255613330292744) (lf 119310502109321) (lf 119310502109321)) (lf 16577798375) (lf 3490077))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 16643981336) (lf 1400875) (lf 1400875)) (node (lf 51133264076883) (lf 134150351650836) (lf 51133264076883) (lf 51133264076883)) (lf 62129856946281)) (node (node (lf 42332338626571) (lf 981891930814890000) (lf 42332338626571) (lf 42332338626571)) (node (lf 135801968418983) (lf 112161863598126) (lf 135801968418983) (lf 135801968418983)) (node (lf 136904298930391) (lf 120959433146436) (lf 136904298930391) (lf 136904298930391)) (lf 66528306077785)) (node (node (lf 1946361877) (lf 16644333688) (lf 1946361877) (lf 1946361877)) (node (lf 97926681079912863791333380) (lf 136354475212896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589652184) (lf 9003074065242245660740) (lf 140752589652184) (lf 140752589652184)) (lf 8658034785)) (node (node (lf 121508719730843) (lf 119857706909780) (lf 121508719730843) (lf 121508719730843)) (node (lf 120410416439435) (lf 108860778528776) (lf 120410416439435) (lf 120410416439435)) (lf 13282160193960349040712) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 963880277192015896) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045637) (lf 9003001991155533185062) (lf 64327672045637) (lf 64327672045637)) (lf 7986896947)) (node (node (lf 918820095555379332) (lf 117658683621400) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 138001394393259) (lf 105565599039546) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 129756465823826) (lf 138003542139091) (lf 138003542139091)) (lf 1153058410315284696)) (node (node (lf 5838675991) (lf 107214598209590) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821732469624815622) (lf 9150503904843137646664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 7969939306820854759498) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 270363) (lf 1117012567442522202) (lf 270363) (lf 270363)) (node (lf 59929625468941) (lf 127552744914956) (lf 59929625468941) (lf 59929625468941)) (lf 9150666052579048063176) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 16174669969) (lf 1080987063388209176) (lf 16174669969) (lf 16174669969)) (node (lf 135804250415303) (lf 9003001993354556440618) (lf 135804250415303) (lf 135804250415303)) (lf 8389599349)) (node (node (lf 1187857) (lf 107212853379100) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 113263120072776) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605909) (lf 108864268189756) (lf 68725718605909) (lf 68725718605909)) (lf 68727732084845)) (node (node (lf 10330573015638421454856) (lf 105564055699520) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 40136939708425) (lf 8265123241897275113548) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 134155183489116) (lf 7852564549) (lf 7852564549)) (lf 3408145)) (node (node (lf 4362346525) (lf 85771570872336) (lf 4362346525) (lf 4362346525)) (node (lf 1062970472097415308) (lf 127552744914956) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 68727060930661) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 900805692213133336) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222141603906) (lf 107762072190996) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7449731119)) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 499733) (lf 8043699236229295472668) (lf 499733) (lf 499733)) (node (lf 66526426882073) (lf 108864268189756) (lf 66526426882073) (lf 66526426882073)) (lf 7986667575)) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (node (lf 614467) (lf 15033172052) (lf 614467) (lf 614467)) (node (lf 123160135155868) (lf 120959433146436) (lf 123160135155868) (lf 123160135155868)) (lf 2105591)) (node (node (lf 33537050976269) (lf 112163273277516) (lf 33537050976269) (lf 33537050976269)) (node (lf 1044945627757707400) (lf 81372987424776) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040911015) (lf 3473695))) (node (node (node (lf 73733) (lf 3375457) (lf 73733) (lf 73733)) (node (lf 1342130966965346314) (lf 864791188308672536) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51132995625029) (lf 9002983966861419020308) (lf 51132995625029) (lf 51132995625029)) (lf 1657395039200723052)) (node (node (lf 9887797112474035109892) (lf 107212048400400) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135252212596902) (lf 119858445107246) (lf 135252212596902) (lf 135252212596902)) (node (lf 136354476007638) (lf 1622086) (lf 136354476007638) (lf 136354476007638)) (lf 13872496543863466164312)) (node (node (lf 5704491029) (lf 918841538044854318) (lf 5704491029) (lf 5704491029)) (node (lf 112713432342661) (lf 16644014200) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589619360) (lf 120959567364166) (lf 140752589619360) (lf 140752589619360)) (lf 8657838145)) (node (node (lf 103914654638221) (lf 131954482479188) (lf 103914654638221) (lf 103914654638221)) (node (lf 8634058123378647646346) (lf 120955406614536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 136905372803303) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 112155823800344) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 1392682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662547)) (node (node (lf 3154239495) (lf 131954482479128) (lf 3154239495) (lf 3154239495)) (node (lf 1126003273486450842) (lf 12483264570) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003407855819) (lf 134154915053656) (lf 138003407855819) (lf 138003407855819)) (lf 2056315)) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 14429642899) (lf 14429642899)) (node (lf 127008023060679) (lf 8265105225299742343240) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 9003002010946742485066) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 188431) (lf 1117015865977405536) (lf 188431) (lf 188431)) (node (lf 130306960629963) (lf 103363488743436) (lf 130306960629963) (lf 130306960629963)) (lf 7181262891) (lf 3473723))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (node (lf 131954281660560) (lf 95667980976156) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116066455) (lf 1458226) (lf 135804116066455) (lf 135804116066455)) (lf 8389566549)) (node (node (lf 1224996691971784716) (lf 1116999920441557020) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 105565801365660) (lf 131954818023496) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555767885) (lf 127555966140476) (lf 53332555767885) (lf 53332555767885)) (lf 68727329366109)) (node (node (lf 3959660571) (lf 105564056027200) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745221) (lf 1008919572671791182) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 8117540285406610391122) (lf 16443580645) (lf 16443580645)) (lf 3522833)) (node (node (lf 6509830169) (lf 109960827043856) (lf 6509830169) (lf 6509830169)) (node (lf 1504262753983479878) (lf 9002983962463372509196) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 13429788193594314408012) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 12885426200) (lf 15503581351) (lf 15503581351)) (node (lf 133605361377491) (lf 9002893894868871446548) (lf 133605361377491) (lf 133605361377491)) (lf 16175194287)) (node (node (lf 11476787339) (lf 107212047581200) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 8265123215508996046876) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 118759872987196) (lf 66526426865737) (lf 66526426865737)) (lf 16712130743)) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 123159664394326) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 7969939303522319876164) (lf 1843297) (lf 1843297)) (lf 2023663)) (node (node (lf 85837127663781805736280084) (lf 981897979403911246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081294923) (lf 1114120) (lf 50033081294923) (lf 50033081294923)) (lf 9076870068535266164902) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 105558753935384) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 97867675353126) (lf 46734814781461) (lf 46734814781461)) (lf 16175194349)) (node (node (lf 112709673787525) (lf 1597464) (lf 112709673787525) (lf 112709673787525)) (node (lf 1531963) (lf 11677958190) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1720402) (lf 1794139) (lf 1794139)) (lf 136905775554777)) (node (node (lf 10470203538) (lf 1008913530592428078) (lf 10470203538) (lf 10470203538)) (node (lf 918844288368394372) (lf 1008911876090396736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942187) (lf 9002956972751445442630) (lf 942187) (lf 942187)) (lf 17248952545)) (node (node (lf 121508719730837) (lf 981902379597906006) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928551710789) (lf 7231790286609372577804) (lf 59928551710789) (lf 59928551710789)) (lf 136905372803301) (lf 3440943))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 113255335444504) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 108863060230186) (lf 48934106587207) (lf 48934106587207)) (lf 16846315731)) (node (node (lf 11745239183) (lf 10469531676) (lf 11745239183) (lf 11745239183)) (node (lf 4362575931) (lf 12885590080) (lf 4362575931) (lf 4362575931)) (node (lf 1126020867820175514) (lf 134155988795496) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8255332411)) (node (node (lf 963870385950048390) (lf 927843788759089210) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466157489772093634) (lf 9150666034429723279432) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8929278100447367282850) (lf 127557442535506) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293449)) (node (node (lf 1319055) (lf 131954482577520) (lf 1319055) (lf 1319055)) (node (lf 121509793800333) (lf 8117450174931155845132) (lf 121509793800333) (lf 121509793800333)) (lf 15906726059) (lf 3375425))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102816619585683) (lf 109961632350236) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108004270018969750) (lf 129754318340146) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16645005554)) (node (node (lf 9731956873) (lf 11677491246) (lf 9731956873) (lf 9731956873)) (node (lf 1581121) (lf 117661435084876) (lf 1581121) (lf 1581121)) (node (lf 53332555702301) (lf 8117540273311982485564) (lf 53332555702301) (lf 53332555702301)) (lf 114852675792889672658419804)) (node (node (lf 6107389979) (lf 963880284506996808) (lf 6107389979) (lf 6107389979)) (node (lf 12101532535098123534344) (lf 1117010363385823316) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443547845) (lf 9003074078436385194076) (lf 16443547845) (lf 16443547845)) (lf 3408153)) (node (node (lf 10805813393) (lf 117657408552976) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 7969795161945964691476) (lf 131405532717255) (lf 131405532717255)) (lf 132507057823949) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 1368201) (lf 14362001432) (lf 1368201) (lf 1368201)) (node (lf 981902380672499858) (lf 118757188632596) (lf 981902380672499858) (lf 981902380672499858)) (lf 16040911023)) (node (node (lf 13624500363) (lf 864780748316999696) (lf 13624500363) (lf 13624500363)) (node (lf 1396180759362289702) (lf 100067235512366) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332287234073) (lf 134153036005436) (lf 53332287234073) (lf 53332287234073)) (lf 16577781943)) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (node (lf 55531042054213) (lf 131956025983066) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585337444088905760) (lf 8707836088069808390212) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 8658067569)) (node (node (lf 86322065875085) (lf 1117005970372755534) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 7969840191345168711688) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 66528037642341) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 1116998268757737496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076821) (lf 8117414160427787976742) (lf 51133264076821) (lf 51133264076821)) (lf 17248952553)) (node (node (lf 7526974222789667537028) (lf 112161125400600) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916399648939) (lf 12214501430) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374922) (lf 1933420) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 136905641238745)) (node (node (lf 1237015) (lf 900827140072210486) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 7600977402648716738632) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 120959835799626) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 117660831416406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59928551710733) (lf 107761535320076) (lf 59928551710733) (lf 59928551710733)) (lf 136905372803273) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 1433745) (lf 136347495596056) (lf 1433745) (lf 1433745)) (node (lf 12618104419557713690646) (lf 120957688315946) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 68727597867123)) (node (node (lf 11745222791) (lf 878304192388087836) (lf 11745222791) (lf 11745222791)) (node (lf 68723570860061) (lf 131954281152576) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817037) (lf 8117450201319434911804) (lf 53332555817037) (lf 53332555817037)) (lf 16846250203)) (node (node (lf 10330320810210796666888) (lf 1080971125435793466) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486466157489704943750) (lf 1008918473160163404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 860261) (lf 129756868477016) (lf 860261) (lf 860261)) (lf 3244301)) (node (node (lf 87971266216078) (lf 900799095143333904) (lf 87971266216078) (lf 87971266216078)) (node (lf 990904631520952460) (lf 9002920912068589207564) (lf 990904631520952460) (lf 990904631520952460)) (lf 16846250155) (lf 3506497))) (node (node (node (lf 9731907717) (lf 3473789) (lf 9731907717) (lf 9731907717)) (node (lf 1089973376620322978) (lf 117658213859356) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106603593) (lf 9002902918560800620594) (lf 48934106603593) (lf 48934106603593)) (lf 2023543)) (node (node (lf 10805715081) (lf 12886237248) (lf 10805715081) (lf 10805715081)) (node (lf 1441222253865304096) (lf 13825114190) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 68725718556701) (lf 8707854098070271393852) (lf 68725718556701) (lf 68725718556701)) (lf 1056891)) (node (node (lf 14698127515) (lf 109964250021960) (lf 14698127515) (lf 14698127515)) (node (lf 110514274869385) (lf 123153624596564) (lf 110514274869385) (lf 110514274869385)) (lf 7047274535) (lf 3522841)) (node (node (lf 15100813457) (lf 9664692240) (lf 15100813457) (lf 15100813457)) (node (lf 130855776895174) (lf 115458653700116) (lf 130855776895174) (lf 130855776895174)) (lf 131957302051020) (lf 3195211))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 1116971880478834704) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 134150351650836) (lf 1728595) (lf 1728595)) (lf 7584210991)) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 417813) (lf 10469998620) (lf 417813) (lf 417813)) (node (lf 53332287348761) (lf 9002983983354093436978) (lf 53332287348761) (lf 53332287348761)) (lf 7986896983)) (node (node (lf 5570207763) (lf 13690830915) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 13825441870) (lf 1597507) (lf 1597507)) (node (lf 121510733389981) (lf 9002920942854914785348) (lf 121510733389981) (lf 121510733389981)) (lf 974959)) (node (node (lf 14698373275) (lf 1008918479804039244) (lf 14698373275) (lf 14698373275)) (node (lf 128106595131529) (lf 76974940848136) (lf 128106595131529) (lf 128106595131529)) (lf 15638257863) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1015832) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972369477) (lf 7969939277134040809492) (lf 48933972369477) (lf 48933972369477)) (lf 70926084186217)) (node (node (lf 15944059559941) (lf 1008895936393117712) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968418967) (lf 113261375242286) (lf 135801968418967) (lf 135801968418967)) (node (lf 136903762043081) (lf 127556503011396) (lf 136903762043081) (lf 136903762043081)) (lf 113643749955258445950943320)) (node (node (lf 46731190542357) (lf 16644595832) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681115941660810297348) (lf 15033401440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709823844512) (lf 111063962566726) (lf 123709823844512) (lf 123709823844512)) (lf 8658034753)) (node (node (lf 88521223348365) (lf 119859854393428) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509461643) (lf 111059801817096) (lf 129206509461643) (lf 129206509461643)) (lf 13282196222757368004680) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 1008916274136809496) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 97867943788586) (lf 51132995510293) (lf 51132995510293)) (lf 7718199347)) (node (node (lf 1171471) (lf 117660831105048) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 113262180548666) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 134154512400466) (lf 121510733439131) (lf 121510733439131)) (lf 1121531563521933528)) (node (node (lf 3691175955) (lf 963870386754863158) (lf 3691175955) (lf 3691175955)) (node (lf 118211393167559) (lf 963880277192114248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 9002956974950468698186) (lf 1892547) (lf 1892547)) (lf 3293443)) (node (node (lf 270359) (lf 119857707188314) (lf 270359) (lf 270359)) (node (lf 121509793849541) (lf 129751768203276) (lf 121509793849541) (lf 121509793849541)) (lf 1925227) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 1581201) (lf 1117015860944044056) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 103366038880306) (lf 119311441649815) (lf 119311441649815)) (lf 66528306045013)) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115557187741) (lf 13422461000) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398294557) (lf 9002902924058358759484) (lf 51133398294557) (lf 51133398294557)) (lf 68727732019293)) (node (node (lf 10330573015638421438472) (lf 981890282822516800) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 57730333745223) (lf 9150593979034708475980) (lf 57730333745223) (lf 57730333745223)) (node (lf 958565) (lf 129757942218856) (lf 958565) (lf 958565)) (lf 3440913)) (node (node (lf 6509830173) (lf 95667175669776) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 129751768203276) (lf 1695823) (lf 1695823)) (lf 68727060930637) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 1138821) (lf 1138821)) (node (lf 1324114368627269638) (lf 11677319192) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 102157552558725185994768402) (lf 7748515297854340235284) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16175194347)) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 958525) (lf 8265060165114212745244) (lf 958525) (lf 958525)) (node (lf 53332287332425) (lf 111063291478076) (lf 53332287332425) (lf 53332287332425)) (lf 16712130803)) (node (node (lf 10403094675) (lf 1335380) (lf 10403094675) (lf 10403094675)) (node (lf 680003) (lf 16107044948) (lf 680003) (lf 680003)) (node (lf 1008927827197264028) (lf 127556503011396) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 2105583)) (node (node (lf 51129237020685) (lf 113260637093966) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044953874296258696) (lf 93467615510536) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16577781959) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 100063880069144) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 9003001981259928535060) (lf 64327672045651) (lf 64327672045651)) (lf 1657395039200723048)) (node (node (lf 9887797112474236461060) (lf 107212852920344) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135252212596886) (lf 123156980039726) (lf 135252212596886) (lf 135252212596886)) (node (lf 136354006221000) (lf 134153707094086) (lf 136354006221000) (lf 136354006221000)) (lf 13872528070710259417176)) (node (node (lf 83418980732527781374738436) (lf 927848737299611694) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907571875973) (lf 1116988373421981742) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 127556637229126) (lf 843877) (lf 843877)) (lf 17249018097)) (node (node (lf 121508719763613) (lf 136352529055828) (lf 121508719763613) (lf 121508719763613)) (node (lf 8634058124478159274122) (lf 127552476479496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175145191) (lf 3309867))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 16040452239) (lf 963882476215304216) (lf 16040452239) (lf 16040452239)) (node (lf 102762974726248130400632852) (lf 134151828045866) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662515)) (node (node (lf 5301985295) (lf 136352529055768) (lf 5301985295) (lf 5301985295)) (node (lf 1126003273486385306) (lf 109964048269376) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1126020867820241098) (lf 129757136912476) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8389615707)) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 12282159239) (lf 12282159239)) (node (lf 118210990497927) (lf 9150548940839411433544) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 9003074068540780544074) (lf 1925283) (lf 1925283)) (lf 3178761)) (node (node (lf 1288047087359016974) (lf 123156242071648) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 121509793849485) (lf 8117414146134136815628) (lf 121509793849485) (lf 121509793849485)) (lf 16040960235) (lf 3506491))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959873587) (lf 100066027552796) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068102) (lf 115460666966066) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 112434676557187077582389332)) (node (node (lf 1224996691971784712) (lf 89620667662364) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 105565801365660) (lf 136352864600136) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725987057749) (lf 129754989428796) (lf 68725987057749) (lf 68725987057749)) (lf 68727329366077)) (node (node (lf 6107144219) (lf 918844286085726280) (lf 6107144219) (lf 6107144219)) (node (lf 48933166948361) (lf 1117005965339295822) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 9002984000946279481426) (lf 15638241477) (lf 15638241477)) (lf 3293461)) (node (node (lf 4362346513) (lf 112159850332176) (lf 4362346513) (lf 4362346513)) (node (lf 1504245711217672206) (lf 9003074034455920082956) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 13429788191944845590604) (lf 3227975)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 13422362648) (lf 12282290311) (lf 12282290311)) (node (lf 120410953375891) (lf 108861583835156) (lf 120410953375891) (lf 120410953375891)) (lf 16040943823)) (node (node (lf 13624270987) (lf 878287698908119056) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 981870488995971100) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972287513) (lf 120958896275516) (lf 48933972287513) (lf 48933972287513)) (lf 16577880279)) (node (node (lf 14161207443) (lf 14631067738) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 131955757547606) (lf 1728707) (lf 1728707)) (node (lf 1585337444088905816) (lf 8117513256112264724548) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 140754267586798)) (node (node (lf 85837127663781805736280076) (lf 981897981551394894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979639883) (lf 134149546344456) (lf 58829979639883) (lf 58829979639883)) (lf 1908841) (lf 3227941))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 1053944579064422562) (lf 963875879145439256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158293) (lf 107763280150566) (lf 64327135158293) (lf 64327135158293)) (lf 16175194345)) (node (node (lf 112710479126669) (lf 107214597963800) (lf 112710479126669) (lf 112710479126669)) (node (lf 33539064487979) (lf 105565330604086) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 1769560) (lf 51133398278219) (lf 51133398278219)) (lf 136905775456473)) (node (node (lf 10000416900) (lf 1080971124630487086) (lf 10000416900) (lf 10000416900)) (node (lf 8412634141899923931268) (lf 1116998268757901376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13060808272824844976194) (lf 9003002008747719229510) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 17248952513)) (node (node (lf 121508719730829) (lf 1008923977362178134) (lf 121508719730829) (lf 121508719730829)) (node (lf 42336231399437) (lf 81373255860236) (lf 42336231399437) (lf 42336231399437)) (lf 16175145189) (lf 3506479))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 113258019799064) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 9002902914162754109482) (lf 65426915254343) (lf 65426915254343)) (lf 16846315699)) (node (node (lf 13892722831) (lf 13087506460) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 117660629778496) (lf 35738222026781) (lf 35738222026781)) (node (lf 1126020317460381850) (lf 134156257230956) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8255135803)) (node (node (lf 13745439023113) (lf 927848738104918074) (lf 13745439023113) (lf 13745439023113)) (node (lf 7896134315035445444742) (lf 1117002667073142856) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 134154512400466) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 1269911) (lf 136352529088632) (lf 1269911) (lf 1269911)) (node (lf 130305886822541) (lf 9002893890470824935436) (lf 130305886822541) (lf 130305886822541)) (lf 16040943819) (lf 3408193))) (node (node (node (lf 9740205143287027277828) (lf 3391869) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 133603213631667) (lf 112160655638556) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108003719927611542) (lf 134152364916786) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136355885498596)) (node (node (lf 88520417976457) (lf 12215148598) (lf 88520417976457) (lf 88520417976457)) (node (lf 175926223011872) (lf 123158993305676) (lf 175926223011872) (lf 175926223011872)) (node (lf 68725987057693) (lf 8560262131081817030716) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792889672658419772)) (node (node (lf 10537361555) (lf 1008916280780783688) (lf 10537361555) (lf 10537361555)) (node (lf 12101532535098123517960) (lf 1008926169741606996) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 7449944167) (lf 3424537)) (node (node (lf 12953329821) (lf 123154966773776) (lf 12953329821) (lf 12953329821)) (node (lf 113813078204559) (lf 103364025614356) (lf 113813078204559) (lf 113813078204559)) (lf 1080994218402152652) (lf 3424585)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1908903) (lf 14630469656) (lf 1908903) (lf 1908903)) (node (lf 1089988771729391762) (lf 120956211920916) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16040714415)) (node (node (lf 7453250302387237781643) (lf 89619862028304) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1396180759362289686) (lf 102266258800686) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66526963769369) (lf 1605700) (lf 66526963769369) (lf 66526963769369)) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042086981) (lf 136354072559706) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585337444088872992) (lf 9002983993249698086980) (lf 1585337444088872992) (lf 1585337444088872992)) (lf 8658067553)) (node (node (lf 103914386186389) (lf 113260637421646) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416455883) (lf 8560136001704948105224) (lf 120410416455883) (lf 120410416455883)) (lf 62129454227529) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 105561438289944) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 107763280150566) (lf 64327403610181) (lf 64327403610181)) (lf 1153054011731837160)) (node (node (lf 918813498284261508) (lf 112163272884248) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399648923) (lf 117659958689846) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191374874) (lf 1998964) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 141303956185305)) (node (node (lf 1677910035) (lf 918841538581725238) (lf 1677910035) (lf 1677910035)) (node (lf 47834058006599) (lf 918844280784126024) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 127556905664586) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 1008926174237950042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 59929625468997) (lf 1146892) (lf 59929625468997) (lf 59929625468997)) (lf 16712081641) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 1974447) (lf 8322187288) (lf 1974447) (lf 1974447)) (node (lf 119311441748167) (lf 127554758180906) (lf 119311441748167) (lf 119311441748167)) (lf 8389566579)) (node (node (lf 13892706439) (lf 864780749122306076) (lf 13892706439) (lf 13892706439)) (node (lf 4362575901) (lf 136352327729216) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057755) (lf 8560172059089269456956) (lf 68725987057755) (lf 68725987057755)) (lf 16846250171)) (node (node (lf 84628054144109948558278664) (lf 102265521143866) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1646665) (lf 1117004865827668044) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 134154915053656) (lf 7852630117) (lf 7852630117)) (lf 3293453)) (node (node (lf 1318945) (lf 79170474541072) (lf 1318945) (lf 1318945)) (node (lf 1062962225558880396) (lf 115458116829196) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15772246187) (lf 3522881))) (node (node (node (lf 13490004101) (lf 3506557) (lf 13490004101) (lf 13490004101)) (node (lf 1089971177395601554) (lf 119857237147676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882133) (lf 9002920932959310135346) (lf 66526426882133) (lf 66526426882133)) (lf 8121147507)) (node (node (lf 720655664502898824) (lf 13087801408) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 175930450911264) (lf 117661569302606) (lf 175930450911264) (lf 175930450911264)) (node (lf 68725718491165) (lf 9003002003250161090620) (lf 68725718491165) (lf 68725718491165)) (lf 1056887)) (node (node (lf 12550627475) (lf 927853686511222860) (lf 12550627475) (lf 12550627475)) (node (lf 128107668906183) (lf 9150593984532266614870) (lf 128107668906183) (lf 128107668906183)) (lf 7986798631) (lf 3375389)) (node (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 113813011087502) (lf 118757188632596) (lf 113813011087502) (lf 113813011087502)) (lf 130307833233612) (lf 3244363))))) (node (node (node (node (node (lf 155655) (lf 3490127) (lf 155655) (lf 155655)) (node (lf 19596607492) (lf 963849493416689680) (lf 19596607492) (lf 19596607492)) (node (lf 50033618231379) (lf 103364025614356) (lf 50033618231379) (lf 50033618231379)) (lf 7449960527)) (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 958515) (lf 900805693018800156) (lf 958515) (lf 958515)) (node (lf 66526426882121) (lf 9003001997752602951730) (lf 66526426882121) (lf 66526426882121)) (lf 7986896951)) (node (node (lf 5570256915) (lf 13691805772) (lf 5570256915) (lf 5570256915)) (node (lf 565315) (lf 14362001492) (lf 565315) (lf 565315)) (node (lf 123709890863261) (lf 115461874925636) (lf 123709890863261) (lf 123709890863261)) (lf 1720445434587955310)) (node (node (lf 1286173) (lf 1080976073842098252) (lf 1286173) (lf 1286173)) (node (lf 1044953874296258756) (lf 81372987424776) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15638257831) (lf 3359007))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 1342104577880973322) (lf 927837185984806936) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 64327403610195) (lf 8117513229723985657876) (lf 64327403610195) (lf 64327403610195)) (lf 13577380161132323242088)) (node (node (lf 42333143965709) (lf 1116982327450206224) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968320663) (lf 11677630510) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930377) (lf 129755526299716) (lf 136904298930377) (lf 136904298930377)) (lf 13872528070710259515496)) (node (node (lf 46730922074117) (lf 1335420) (lf 46730922074117) (lf 46730922074117)) (node (lf 97926681115943859833552900) (lf 136355548954736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214430691488) (lf 115462009143366) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 8657969249)) (node (node (lf 103914654638229) (lf 123156241842260) (lf 103914654638229) (lf 103914654638229)) (node (lf 8634058124478226456770) (lf 115457848393736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 13282196226605860044872) (lf 3162411))) (node (node (node (lf 882786900221427845) (lf 3178861) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16040452267) (lf 1117002666804314136) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045589) (lf 107763548586026) (lf 64327672045589) (lf 64327672045589)) (lf 16577896691)) (node (node (lf 3154255887) (lf 119859854393368) (lf 3154255887) (lf 3154255887)) (node (lf 846779546229620890) (lf 12482936890) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 138003542139083) (lf 120960775323736) (lf 138003542139083) (lf 138003542139083)) (lf 1153058410315186392)) (node (node (lf 5838921751) (lf 981891933365026870) (lf 5838921751) (lf 5838921751)) (node (lf 127007486189767) (lf 1117002666804412488) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 8707836091368343273546) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 270351) (lf 119859854671962) (lf 270351) (lf 270351)) (node (lf 130305886871749) (lf 134149814779916) (lf 130305886871749) (lf 130305886871749)) (lf 7315742795) (lf 3391803))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 1974465) (lf 123153624596504) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 107764085456946) (lf 135804116164807) (lf 135804116164807)) (lf 8121131093)) (node (node (lf 10035172900632860393480) (lf 981891931620196380) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 105565801365660) (lf 117661166649416) (lf 105565801365660) (lf 105565801365660)) (node (lf 51133398229021) (lf 111063291478076) (lf 51133398229021) (lf 51133398229021)) (lf 68727732019261)) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 1008918475039309900) (lf 48933166964745) (lf 48933166964745)) (node (lf 827461) (lf 134155988795496) (lf 827461) (lf 827461)) (lf 3457297)) (node (node (lf 2214797329) (lf 102264245534736) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 134149814779916) (lf 61028197556295) (lf 61028197556295)) (lf 13429788193594314408036) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 1204357) (lf 1204357)) (node (lf 1324114369164140550) (lf 12214255640) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 102158438002440724053245970) (lf 7969876226739257507860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16175194343)) (node (node (lf 11476770955) (lf 1335363) (lf 11476770955) (lf 11476770955)) (node (lf 958485) (lf 9150503880653881835548) (lf 958485) (lf 958485)) (node (lf 66526963769429) (lf 1540156) (lf 66526963769429) (lf 66526963769429)) (lf 16712130791)) (node (node (lf 12013707411) (lf 1597524) (lf 12013707411) (lf 12013707411)) (node (lf 1614019) (lf 16643981396) (lf 1614019) (lf 1614019)) (node (lf 121510666272924) (lf 129755526299716) (lf 121510666272924) (lf 121510666272924)) (lf 2056439)) (node (node (lf 51131384569877) (lf 113262784577614) (lf 51131384569877) (lf 51131384569877)) (node (lf 1044953874296242312) (lf 97865662087176) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16577781927) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 900825483422728216) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 9003074038853966594068) (lf 51132995624981) (lf 51132995624981)) (lf 1657395039200706664)) (node (node (lf 112709673787531) (lf 1335320) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252212498582) (lf 131953073193006) (lf 135252212498582) (lf 135252212498582)) (node (lf 1117015867454570696) (lf 1654858) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 13872528070710125199448)) (node (node (lf 85771907383428) (lf 107214061338670) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311429) (lf 7527172407557188288576) (lf 125907840311429) (lf 125907840311429)) (node (lf 876645) (lf 129755660517446) (lf 876645) (lf 876645)) (lf 17249018081)) (node (node (lf 103914386137229) (lf 10939760724) (lf 103914386137229) (lf 103914386137229)) (node (lf 1679437) (lf 134149546344456) (lf 1679437) (lf 1679437)) (lf 16712016103) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 1008918473160097816) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400518164) (lf 103365502009386) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577880275)) (node (node (lf 9731956875) (lf 13087244312) (lf 9731956875) (lf 9731956875)) (node (lf 1126002723126591642) (lf 112163071557696) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 990912328639266970) (lf 134155183489116) (lf 990912328639266970) (lf 990912328639266970)) (lf 8389615675)) (node (node (lf 14429642887) (lf 864793393975787578) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 9150593976835685220424) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 118761349382226) (lf 1990851) (lf 1990851)) (lf 3211529)) (node (node (lf 1319067) (lf 123158389555296) (lf 1319067) (lf 1319067)) (node (lf 130305886871693) (lf 8707709956493916209164) (lf 130305886871693) (lf 130305886871693)) (lf 16846266603) (lf 3522875))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32439284424723) (lf 102265050841116) (lf 32439284424723) (lf 32439284424723)) (node (lf 972895731106496662) (lf 120958225186866) (lf 972895731106496662) (lf 972895731106496662)) (lf 136355885498596)) (node (node (lf 1224996691971768328) (lf 107212853706780) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12685099164) (lf 13422788680) (lf 12685099164) (lf 12685099164)) (node (lf 53332555767837) (lf 134153036005436) (lf 53332555767837) (lf 53332555767837)) (lf 68727329235005)) (node (node (lf 3959644179) (lf 918844288233209928) (lf 3959644179) (lf 3959644179)) (node (lf 57729259970569) (lf 963883578277150798) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 9003002015344788996178) (lf 16443613413) (lf 16443613413)) (lf 3326229)) (node (node (lf 6509830161) (lf 113259361976336) (lf 6509830161) (lf 6509830161)) (node (lf 1504262753983479822) (lf 93468420816916) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 13429788193594314358860) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 13690830872) (lf 15503646887) (lf 15503646887)) (node (lf 133605092909203) (lf 111060607123476) (lf 133605092909203) (lf 133605092909203)) (lf 16040943791)) (node (node (lf 11476885643) (lf 10939924496) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258007) (lf 9150593952646429409308) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426865689) (lf 127555966140476) (lf 66526426865689) (lf 66526426865689)) (lf 16577880247)) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098144) (lf 9002956971651933814852) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 2105473)) (node (node (lf 85837127663780156267462668) (lf 1008919579315667022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 50033081278475) (lf 7231970428395444469768) (lf 50033081278475) (lf 50033081278475)) (lf 66528037642343) (lf 3260709))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 1008911876090232856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076869) (lf 1359910) (lf 51133264076869) (lf 51133264076869)) (lf 16175177961)) (node (node (lf 112710479093893) (lf 107214866432024) (lf 112710479093893) (lf 112710479093893)) (node (lf 11585104750433446281242) (lf 109963377180726) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 67626206978123) (lf 1802332) (lf 67626206978123) (lf 67626206978123)) (lf 141303956283625)) (node (node (lf 85771907383428) (lf 1116999921649516590) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026930679425286276) (lf 8265105220901695832128) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 115462277578826) (lf 1892581) (lf 1892581)) (lf 17248821441)) (node (node (lf 6936696433977169445004) (lf 1080981571400237142) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 59929625469003) (lf 91268860657676) (lf 59929625469003) (lf 59929625469003)) (lf 16712016101) (lf 3522863))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 117653516222488) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 111062083518506) (lf 48934106488855) (lf 48934106488855)) (lf 16309182643)) (node (node (lf 11745222795) (lf 878301993364799516) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 119859653066816) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 107764756545596) (lf 1810525) (lf 1810525)) (lf 16846315739)) (node (node (lf 48929945346069) (lf 107214866645050) (lf 48929945346069) (lf 48929945346069)) (node (lf 8486430125394151096454) (lf 963882476215369804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 120960775323736) (lf 7315726437) (lf 7315726437)) (lf 3178765)) (node (node (lf 1269903) (lf 9663873040) (lf 1269903) (lf 1269903)) (node (lf 130306960629901) (lf 108861046964236) (lf 130306960629901) (lf 130306960629901)) (lf 16040943787) (lf 3440961))) (node (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (node (lf 133603213598867) (lf 113260167282716) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 107764085456946) (lf 1777753) (lf 1777753)) (lf 16443654372)) (node (node (lf 9731940489) (lf 13087719478) (lf 9731940489) (lf 9731940489)) (node (lf 175930450911292) (lf 131955086458956) (lf 175930450911292) (lf 175930450911292)) (node (lf 68725718556749) (lf 9002983988851651575868) (lf 68725718556749) (lf 68725718556749)) (lf 114852675792889672658288700)) (node (node (lf 10537361547) (lf 1080973874818842696) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125765) (lf 1117012562409111636) (lf 119310502125765) (lf 119310502125765)) (lf 7986815079) (lf 3473689)) (node (node (lf 15100813469) (lf 131951059927056) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717199) (lf 107762072190996) (lf 131405532717199) (lf 131405532717199)) (lf 131957302051044) (lf 3457353)))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1908873) (lf 15033171992) (lf 1908873) (lf 1908873)) (node (lf 1089990970752647314) (lf 127553281785876) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8855513644349823500462)) (node (node (lf 1155085) (lf 107212048072720) (lf 1155085) (lf 1155085)) (node (lf 1396180759362191382) (lf 105564793733166) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 66526426767385) (lf 115461874925636) (lf 66526426767385) (lf 66526426767385)) (lf 9150697582724241866934)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 46734412128261) (lf 14630748250) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345474265) (lf 9003002007648207601732) (lf 141302345474265) (lf 141302345474265)) (lf 8658067521)) (node (node (lf 121506572230805) (lf 113262784905294) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509478091) (lf 7305793433487435923464) (lf 129206509478091) (lf 129206509478091)) (lf 66528037642313) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 1360147563759878158) (lf 918844280247222296) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 48933972254741) (lf 118758396592166) (lf 48933972254741) (lf 48933972254741)) (lf 1990771)) (node (node (lf 918820095555379338) (lf 113262784528408) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 138001394393267) (lf 123157516910646) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696388745191309338) (lf 118761349382226) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9445854497302812360920)) (node (node (lf 1677910023) (lf 927848737836482614) (lf 1677910023) (lf 1677910023)) (node (lf 56630687948871) (lf 7896125307828606435400) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 129755928952906) (lf 1876131) (lf 1876131)) (lf 3195139)) (node (node (lf 8117414155484147122316) (lf 1008926176385433690) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51132458639373) (lf 115458116829196) (lf 51132458639373) (lf 51132458639373)) (lf 16175145161) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 12953444497) (lf 1008923970718318616) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415315) (lf 129753781469226) (lf 135804250415315) (lf 135804250415315)) (lf 68727597867109)) (node (node (lf 13892968591) (lf 900827138327379996) (lf 13892968591) (lf 13892968591)) (node (lf 8389140541) (lf 12885917760) (lf 8389140541) (lf 8389140541)) (node (lf 53332555816989) (lf 8707746011679214305340) (lf 53332555816989) (lf 53332555816989)) (lf 16846119099)) (node (node (lf 10330573015638421454868) (lf 107214866972730) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 48933166964805) (lf 8265105227498765598796) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 127558113624156) (lf 7315693637) (lf 7315693637)) (lf 3326221)) (node (node (lf 2214830105) (lf 1008885487810838544) (lf 2214830105) (lf 2214830105)) (node (lf 1062970472097464460) (lf 118756651761676) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1941613) (lf 3547567))) (node (node (node (lf 13490069641) (lf 3539325) (lf 13490069641) (lf 13490069641)) (node (lf 1089973376418857106) (lf 123155772080156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106603545) (lf 118759201898546) (lf 48934106603545) (lf 48934106603545)) (lf 8121147495)) (node (node (lf 1543675923) (lf 13423108168) (lf 1543675923) (lf 1543675923)) (node (lf 12953559201) (lf 123159127523406) (lf 12953559201) (lf 12953559201)) (node (lf 105181121517887267174711324) (lf 108864805060676) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 1056879)) (node (node (lf 14698111123) (lf 112163272949836) (lf 14698111123) (lf 14698111123)) (node (lf 119310502125705) (lf 1080981566635507798) (lf 119310502125705) (lf 119310502125705)) (lf 6912794663) (lf 3391773)) (node (node (lf 1008911880453062800) (lf 7527172381168909221904) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 130855776895118) (lf 120956211920916) (lf 130855776895118) (lf 130855776895118)) (lf 131957302001868) (lf 3293515))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3539279) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1368103) (lf 10469212184) (lf 1368103) (lf 1368103)) (node (lf 63227757748243) (lf 9002857866071852417044) (lf 63227757748243) (lf 63227757748243)) (lf 7449927759)) (node (node (lf 5033517067) (lf 3473791) (lf 5033517067) (lf 5033517067)) (node (lf 7852154901) (lf 918820091528314908) (lf 7852154901) (lf 7852154901)) (node (lf 48934106505241) (lf 107764756545596) (lf 48934106505241) (lf 48934106505241)) (lf 7986798679)) (node (node (lf 5570453523) (lf 13825761358) (lf 5570453523) (lf 5570453523)) (node (lf 581699) (lf 14630469716) (lf 581699) (lf 581699)) (node (lf 123160135155916) (lf 118760409858116) (lf 123160135155916) (lf 123160135155916)) (lf 2105595)) (node (node (lf 51129237069837) (lf 1117004870861127756) (lf 51129237069837) (lf 51129237069837)) (node (lf 972888033719779464) (lf 7231790284410349322248) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040911047) (lf 3440927))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 1342130966160039946) (lf 95665833492504) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 48933972369429) (lf 9002956945263654748180) (lf 48933972369429) (lf 48933972369429)) (lf 1657386792662171752)) (node (node (lf 9887797105876965343236) (lf 89619862355984) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100617260679318) (lf 117659421818926) (lf 100617260679318) (lf 100617260679318)) (node (lf 123159866687688) (lf 134153572876356) (lf 123159866687688) (lf 123159866687688)) (lf 13872528070710259515480)) (node (node (lf 5704458261) (lf 1597564) (lf 5704458261) (lf 5704458261)) (node (lf 125907840344261) (lf 16107143280) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589652128) (lf 118760544075846) (lf 140752589652128) (lf 140752589652128)) (lf 8657969217)) (node (node (lf 121506840682645) (lf 123158389325908) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634004080183119200394) (lf 118756383326216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13282196226605860028488) (lf 3195179))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 109959484866584) (lf 11745419407) (lf 11745419407)) (node (lf 64327135043605) (lf 111062083518506) (lf 64327135043605) (lf 64327135043605)) (lf 16846332147)) (node (node (lf 5301739535) (lf 123158389325848) (lf 5301739535) (lf 5301739535)) (node (lf 1126003273486450858) (lf 131953878499386) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510733373595) (lf 129756868477016) (lf 121510733373595) (lf 121510733373595)) (lf 1153058410180968664)) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 12282159251) (lf 12282159251)) (node (lf 113812943986823) (lf 109959484964936) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 9002983996548232970314) (lf 1990891) (lf 1990891)) (lf 3326211)) (node (node (lf 221207) (lf 1080987068958376032) (lf 221207) (lf 221207)) (node (lf 112713566560397) (lf 7231970430594467725324) (lf 112713566560397) (lf 112713566560397)) (lf 7315742763) (lf 3440955))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (node (lf 1974417) (lf 131949717749784) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 108863597101106) (lf 118211661586583) (lf 118211661586583)) (lf 8389566565)) (node (node (lf 1224988445433233416) (lf 1080971123422527516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12886450362) (lf 123158724870216) (lf 12886450362) (lf 12886450362)) (node (lf 68725718605853) (lf 120958896275516) (lf 68725718605853) (lf 68725718605853)) (lf 70926889492541)) (node (node (lf 1946378259) (lf 1116998271643877440) (lf 1946378259) (lf 1946378259)) (node (lf 57729259986953) (lf 1117004866096398412) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 134156257230956) (lf 15906709733) (lf 15906709733)) (lf 3490065)) (node (node (lf 4362346521) (lf 105562780467216) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556239) (lf 8707836057283482812428) (lf 61028197556239) (lf 61028197556239)) (lf 13429734148749317144652) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 12482723864) (lf 12282355879) (lf 12282355879)) (node (lf 102158438020455122562727954) (lf 8117450179329202356244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16175194319)) (node (node (lf 13624254603) (lf 89619861536784) (lf 13624254603) (lf 13624254603)) (node (lf 1387172460931465236) (lf 1008892084881096732) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 53332287332377) (lf 115461338054716) (lf 53332287332377) (lf 53332287332377)) (lf 16712130775)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (node (lf 1630403) (lf 1015892) (lf 1630403) (lf 1630403)) (node (lf 123160135041180) (lf 134153572876356) (lf 123160135041180) (lf 123160135041180)) (lf 2056431)) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 103363220307976) (lf 1663051) (lf 1663051)) (lf 15503777959) (lf 3178789))) (node (node (node (lf 106501) (lf 3473761) (lf 106501) (lf 106501)) (node (lf 129205167022219) (lf 927847081589604376) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158341) (lf 93469628776486) (lf 64327135158341) (lf 64327135158341)) (lf 132507192107241)) (node (node (lf 112710479093899) (lf 548888) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107986125593821334) (lf 136351119769646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354476007624) (lf 134153975529546) (lf 136354476007624) (lf 136354476007624)) (lf 136905775554793)) (node (node (lf 85771907383428) (lf 963877534318641198) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026932878649893058) (lf 963875879145603136) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 876647) (lf 134153707094086) (lf 876647) (lf 876647)) (lf 17249018049)) (node (node (lf 121506572181645) (lf 13087244372) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458688581) (lf 81373255860236) (lf 51132458688581) (lf 51132458688581)) (lf 15638257865) (lf 3408175))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 1117004865827602456) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 107763548586026) (lf 1761367) (lf 1761367)) (lf 16577880243)) (node (node (lf 9731956871) (lf 10940022812) (lf 9731956871) (lf 9731956871)) (node (lf 1548349) (lf 113262583201856) (lf 1548349) (lf 1548349)) (node (lf 1126020867820241050) (lf 129757942218856) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8255332443)) (node (node (lf 14429905047) (lf 918841538850160698) (lf 14429905047) (lf 14429905047)) (node (lf 127007486173319) (lf 1008916276016054344) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990819) (lf 120960372670546) (lf 1990819) (lf 1990819)) (lf 3227913)) (node (node (lf 1319063) (lf 1117024662070427760) (lf 1319063) (lf 1319063)) (node (lf 130306960629957) (lf 107761535320076) (lf 130306960629957) (lf 130306960629957)) (lf 15906726091) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225878437907) (lf 105563585773596) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108004270019068054) (lf 127555295051826) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 136355885498596)) (node (node (lf 9731956877) (lf 11678277678) (lf 9731956877) (lf 9731956877)) (node (lf 12886450332) (lf 13690896460) (lf 12886450332) (lf 12886450332)) (node (lf 68725987057741) (lf 9002956967253887303740) (lf 68725987057741) (lf 68725987057741)) (lf 68726792364093)) (node (node (lf 6107127827) (lf 109964249694280) (lf 6107127827) (lf 6107127827)) (node (lf 57730333745161) (lf 1008923970718318676) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 9003002018643323879512) (lf 15906676933) (lf 15906676933)) (lf 3375385)) (node (node (lf 6510092321) (lf 9664364560) (lf 6510092321) (lf 6510092321)) (node (lf 1504262753983447054) (lf 97866467393556) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 132507057873101) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 688152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 115458653700116) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16040911055)) (node (node (lf 13624369291) (lf 837759150552727568) (lf 13624369291) (lf 13624369291)) (node (lf 65424633159703) (lf 1116978477817331740) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 129754989428796) (lf 66526963769417) (lf 66526963769417)) (lf 16577781975)) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (node (lf 46734412161093) (lf 123159932829786) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976316444704) (lf 8117540277710028996676) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 8658067577)) (node (node (lf 85837127663781805736230924) (lf 1080977173353726030) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291179273090748661770) (lf 103363220307976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129454243913) (lf 3309861))) (node (node (node (lf 565253) (lf 3162467) (lf 565253) (lf 565253)) (node (lf 1053944578863022218) (lf 1080969471201902616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672078421) (lf 134151559610406) (lf 64327672078421) (lf 64327672078421)) (lf 17248952557)) (node (node (lf 702640716170477700) (lf 109964249595928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11585104750433446215706) (lf 112162400469046) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 51133398212635) (lf 1900648) (lf 51133398212635) (lf 51133398212635)) (lf 141303956283609)) (node (node (lf 10470203524) (lf 107214061666350) (lf 10470203524) (lf 10470203524)) (node (lf 1026932878448541828) (lf 9150593972437638709312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 118760812511306) (lf 1925349) (lf 1925349)) (lf 1157561459784024256)) (node (node (lf 8117288054694580748428) (lf 1117010368419266646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688525) (lf 97865930522636) (lf 51132458688525) (lf 51132458688525)) (lf 15638241481) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 1581231) (lf 123151745450008) (lf 1581231) (lf 1581231)) (node (lf 12618104419557713788950) (lf 118758665027626) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2007157)) (node (node (lf 13892706443) (lf 837759151358033948) (lf 13892706443) (lf 13892706443)) (node (lf 8389107771) (lf 123158187999296) (lf 8389107771) (lf 8389107771)) (node (lf 53332555817045) (lf 7969876248729490063420) (lf 53332555817045) (lf 53332555817045)) (lf 16846315707)) (node (node (lf 48929945329673) (lf 1008913531397734458) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466154191170060422) (lf 981896874993287244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 127557845188696) (lf 7047258181) (lf 7047258181)) (lf 3195149)) (node (node (lf 1237135) (lf 864770297587499024) (lf 1237135) (lf 1237135)) (node (lf 1062970472097464516) (lf 111060070252556) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16846250187) (lf 3473729))) (node (node (node (lf 13490004103) (lf 3441021) (lf 13490004103) (lf 13490004103)) (node (lf 837769598262853778) (lf 10469670940) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 7969876243231931924530) (lf 53332287348821) (lf 53332287348821)) (lf 16645005540)) (node (node (lf 10805715085) (lf 12483584058) (lf 10805715085) (lf 10805715085)) (node (lf 1441222253865304096) (lf 136353133035596) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 51132995575837) (lf 8560280145480326545468) (lf 51132995575837) (lf 51132995575837)) (lf 114852675792889672121417788)) (node (node (lf 12550643867) (lf 1117002671837872200) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147973) (lf 1117015860944044116) (lf 128106595147973) (lf 128106595147973)) (lf 7047274567) (lf 3490073)) (node (node (lf 12953329809) (lf 136349106503696) (lf 12953329809) (lf 12953329809)) (node (lf 131405532684431) (lf 1212436) (lf 131405532684431) (lf 131405532684431)) (lf 1080994218402152652) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 15570616456) (lf 16107044888) (lf 15570616456) (lf 15570616456)) (node (lf 8929206034056095482002) (lf 129752305074196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1974385)) (node (node (lf 15944059559947) (lf 981874338628845584) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617327796375) (lf 109962840309806) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 118760409858116) (lf 123709622509769) (lf 123709622509769)) (lf 2039929)) (node (node (lf 46730922074131) (lf 16107724912) (lf 46730922074131) (lf 46730922074131)) (node (lf 97926681115943860034904130) (lf 131956428636256) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709890961569) (lf 8707908145663846449220) (lf 123709890961569) (lf 123709890961569)) (lf 8658034801)) (node (node (lf 103914386186381) (lf 117660831105108) (lf 103914386186381) (lf 103914386186381)) (node (lf 113813212455051) (lf 107761266884616) (lf 113813212455051) (lf 113813212455051)) (lf 13282196226605860044900) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 1360147563759845390) (lf 109956800512024) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 64327403610133) (lf 129753513033766) (lf 64327403610133) (lf 64327403610133)) (lf 7852679251)) (node (node (lf 918820095354028164) (lf 13086916632) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916399583387) (lf 131953610063926) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 120960372670546) (lf 121510733439179) (lf 121510733439179)) (lf 1153058410315284712)) (node (node (lf 3691192343) (lf 100066497560630) (lf 3691192343) (lf 3691192343)) (node (lf 98531217785703672605851654) (lf 8265060189303468556360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 134153975529546) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 8117414157133615890572) (lf 1080983770423492698) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928551661581) (lf 118756651761676) (lf 59928551661581) (lf 59928551661581)) (lf 16712016073) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 16174817455) (lf 1117010363385823256) (lf 16174817455) (lf 16174817455)) (node (lf 119311441748119) (lf 134151828045866) (lf 119311441748119) (lf 119311441748119)) (lf 68727597867093)) (node (node (lf 7600842263877932630150) (lf 927848736091652124) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311901) (lf 112163608428616) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294605) (lf 9002893916859104002108) (lf 51133398294605) (lf 51133398294605)) (lf 1130536563082215610)) (node (node (lf 10330573011789929414664) (lf 918841539252813888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259987013) (lf 9150548943038434689100) (lf 57729259987013) (lf 57729259987013)) (node (lf 893029) (lf 129757136912476) (lf 893029) (lf 893029)) (lf 3375377)) (node (node (lf 2214830097) (lf 79173158895632) (lf 2214830097) (lf 2214830097)) (node (lf 8707854107422429315212) (lf 120955675049996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727060930667) (lf 3178821))) (node (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 131951865233436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 120958225186866) (lf 53332287348809) (lf 53332287348809)) (lf 8121147479)) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (node (lf 17248559293) (lf 131955220676686) (lf 17248559293) (lf 17248559293)) (node (lf 123709890977997) (lf 111063828348996) (lf 123709890977997) (lf 123709890977997)) (lf 1007735)) (node (node (lf 12550627467) (lf 963882483530252364) (lf 12550627467) (lf 12550627467)) (node (lf 128107668906181) (lf 1117015861212676192) (lf 128107668906181) (lf 128107668906181)) (lf 16040927463) (lf 3473693)) (node (node (lf 1368227) (lf 900799095949033488) (lf 1368227) (lf 1368227)) (node (lf 130855776862350) (lf 127553281785876) (lf 130855776862350) (lf 130855776862350)) (lf 1957999) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p24137 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1241dc8850e0920de43f87048a6720dc299478d907a14ca3c5c83b0a65072e3c581ca8f131e240e547878f1a072a3c2c78703951d1e3c281ca800f1d1c00347438e86001a39ec73d000d1ce639c80069cc70f841d44e6180861f9a1ccc3090731103e185840e9ae710f46b94e538402394a6d6c30d1b5939360f78e4c866b0c3419a4337861a0cda718c3131c61397e0f68e169bef1ca46fb4035860a00d26e8c2031ba138061888e009bdb0c1c6f64dcb861a372a6dec56b1b7908c61008230846b080411a4233840208ca199c30d06650cbe186832e87570c441d543a586220e9220bc313082d085e0ff8216846f080411b4277840609da13dc20304f5107e189841e88330c4c20c4357861e0d5a13fc20304fd09e6101827884fb080c13e4239840208e21acc30f06b10d56187835486a30c3c1a84353861e0d4a1d3c311074d0ea618883a8883b0c4c20e4e4f861e393a716c2011c5937be1018dee9cbb010c6d14e5b836204c272cc15d1caf20b43b9c8670ee539562a0866e903320cc40c47bd90ce1ef2729c243012208d2728c58d0b0a1afa6d6c56f1b59094e389825303b1393e031858f06b1035606c80d500450c8e18283229c9b1ca428b4c239846109421f843b1815308e6118433085e3032611cc23088e344220dc3130835392e2198d129c931c8472284051036207444088751052205441c81c308ad391e0f1883503221e0e3ee87829c6b07bc71a4e4582e21b4c721c40509750cd601e83349c831254246847b14b938fe306860b0aa138f6416886590ce219271dc1e309da145a5ecc3b1077e2f6271ccc111a36109c68a4e37985634742188d6c8837195420d4cef8d2e0d242384c07980e33bc2188cde8837046420d4e358e52145c6fc82f89c6700fc6e2433780820cda718c10f083936d62c685890e251eb6189810f08351d46189841a8e93209c3a846419b6a1eb22bdc0c5047d0a4e2bd8641052614cc1068749107938be0bb81ba9c5b176c04c82369c571c5c33086f4844b020411246198c3218542a84e29810208a25dfc7310a512d2624e8b48969b1224241848716992ebe5df8157175d389e38687070d89389638c86f49c47157419247e5904e1f923b5c8270ed538862b6866e8edb1f3c3b64e1f8a7e150436f4e1d8a6e14e436f4839891a145a3d4c0d307f91d9639a81fb0601088639a852682cb07b43928603018a0ac4414882f1102215c3c287ad10fe1d9442a8e1b047e03a407586290c5608842bc804d0102009c2e3855504521eac3d4882710be1d0c41c879f000e14cc10681430d0a072c38281650d920b2a70dc603018a08f2429c87310ea214a70cc71d05ed385e39285189c2b0c842f185a09c1f1cd47074e1382ae2fd2708caf30bc62c8a707c1fb0a51383606980fa8ac3383468685611acd38362ad855d1a1d382e23b84831491382601583209c0f0c3c02e80dd06b1381668383bf17b9380e44087ac8efb21d43be40c18ba6187205ec0bd00160302700c08f074d2f8e5f18d0d1c0233fa5f1ce0307660ec45f14e039a7a0efc5eb4e0187720ec45e74d8d81ba36326ffcdff1a1a0ef45f14dff87760f045e74dfd97be357c1df8d089bf7173c2fb4df98fb220c641988309bef07bc17d4df5807e36c40114df38db6182c3894df18dba1c4a6f7c655023209ea0dfc6450aa21a3433941bd837a07340df4de18a6637842f54ded8afa01441a04deb840a37a6037886f8f221d36437874c8d8f00fc0d6812c8d871b1c38486c29bcf21243c94de58e761f7a6f1c5331bc3211443688369bbf17142f34ddd807203d405d4ddb8b8e179a6ecc0b71baf06640d181d89093217c42440f3835203cc05b47458fca1d146eac7970409374e34d814f055500d62b08035088e0c9219bc3d1066d374632986dd04f9373e34d814f08dd1fde05487f710da1d526e6c6af0d6a1c4a6e5c041066502ae0c583c1015537260b08dc78d5604de3bb883310d104c609b800d0261371604680b69b7f1acc35d87128bdb0c446df45e98bda14b42f44dc39b6204b26e0c5c5076a17aa6dfc5db01320e9a6dec30d06fe0cd26ddc08d048208d26dcc12d003236c407b80b69b63042c08481d888d311a434e479b8b4636c43cd4d8d8c360ff2198c30d06611e8e1018d8c8e931d243d147ef904e1fba6dbc7050c5621fc6dac88110a136ce43687f68fcf0c3419b473b8e761f9a6d8c86d107d368e1868da28f4b21b43d2480b8fd21fe23a0c741101536be2bb833e9b5b0f3c19b48418b461cfe39f88408fd31cfc3f44dab861a0cd26d4c5eb1b4f1fdc43688449b4b1c64315479d90de1e726d1c571066d368608681348ffb1d143fe47a78f3a21bc3d34d9f90da1e6a6cec85f0f51366e08781349b3320bc6cbc8570ec917f60a4814d004517e62fe85370bf136560a581470045364e06280ea8cef01d403c80228ce319dc29c86709b23123c246847714bd363e6c78421086a32726c7cc9f085232f26c6c10d0c9609ea6c5c1cf03a606ea6c4ca4f16c6120c5af4d8783a207540dd4d858516333267cc4410852330a5e6cd85179a0ef467c4d85877e0eec5e54d8383fe150413982169b032604202897e9aff1c1c0bb82c89afb35f4145828118e535f66318285193135ee6348d79850232326bbc05b00be07626bac03f026935ce21184351849) (q (ReplayFast.packedGroup 6 0x13c1a04f7b8ae20cd27bcc45b0f593dde2c183569eeb190c083840c9ee700ec7b8c10f02653dbe2b8884f87020cd23cac84f0f290e0e1c1856b06693db630186288f3312243cc4f6b85ba38627b4c6cd106d3a7639381eb1d393d9e20a84728c9f194c3274f658d9a1bda7b1cbf71ec30a3465d4193814a077c0c94f5f8e623a2a7aec6030c553b5e0658ed69e3707b40638f1b0a353d6e05981f103753d660c186dd099d3c5638d8f14909b1cb436040cf83d201ac42640cd819a033c0114f578e5a3d3a742ce8505f53d560b486cd05693d4e0fd82209ea31c6c26d85189e9f07d42924f4d83f214a27a5c7291e913bbe0f68eee9e9307b428d4799828219fc22b478d8f321e32708c565064537d6300862896df02341008df4969b384458f429d827e1a0414e4b49891212545b74a5d9692298c521848514b92d265a68b4916f53cfe5908ae7093a287279dcf3b14b2122c5224a5f94be3cfa7a3cf47163a13745414f4789b613cc53d4a5f8932297a7a2c14f08e53d0e3658e669e8307a40b04f3f9e7e2d2c24d8a409e7f12042418a4494bf125c23f8a5e9a8b19fc3534d19827e050455d411789363622089c117022607625f3cd4517ce0ecc68c4a938bc62ca226cc4ef09e213645494f3d8932123c5a24f3b892e123451f4f39807604ba75ac72103d2126c75a4e258d9613847124f3782ee076279ac5010a4d3bde06d860f1ded3cce0bb82ca9dcf01ac7734ee189d6123c71a4d839b063b82798c20f04a93bfe11a86131dfd3cbe30d80dd07fd3cb60d28db09e573c646be4f29808604ca793c08d1e4b174411a4e8383de3a0a339c64b0ce5394e0ea8e5305953b7641b8edc9e4736640744edf9dbe03a20aac1ed01d61d7c6cb8747105e055428d4f21807202da78fc04d04192d8e0358160952b176411b4a8d951a2a5427d8b62951b13cc2778a8c9e3b00ec03f4f1b87da200e401882e9e33043413b4f17829e11c278ac5171ccb399437a4e678e36399a789c31306221332772c6010ebe1d9c40088591dc93c461cd87070e1613440ea83fc9e1f18047594f0d807e02da785c1d509a11ff61f783ed0aee1ff41cc4f0982da0ad2783c229009a1d0c3d547e18e7e1f82782c1f51d853c0e01e83309e031dcc3ea82fa9dff176c1fe4efd807604ca77dc5370a8e19ca77cc2670bf13bde1a383fe9deb0d0c1c24ef383ea14147614ef185f2064c3c087d89ddf031c0744eed8b2619de032838882eb204c414851a82e705cc0ba86769dd719043144ee982e605d40114ee7827e0582772c3ef06c618aa771c6490f593b8614f827a9dbf365c3c44edd90a218a2426c51b1cae058a3aec75d10993b6e34987129db30e4476bc60907d93b5636b82c90c9f193c3894ed38c1208f2768c1f31c5d3b3e2d18ecd8e7e1e42765c7d91062146a3fec7fd0f153b2636d82ca9b7703143018dba9d8f0b7c70c4ec589e61c6c28c4ec38e62149a760c31719fd3afe38e8ebd85f21bdc75dc85d0fa51fd63fa882e9d7301ac07547578e7e1d5a740c1ef1d0139e673c86289d6f07b403584991d6b146c72b81609d670e3c1f64eb19b32146a757ce030ebd3ab6369839109793aae17b8e7702c13aa66ca82ac9d4f032c1f74ea58dba134a751c50f09a139fe3008e7e9d43031c1f783670c553a7e0628e9d85f23a140744e9b90b618a23c1c78310f93a6613882a69ccf399c28c4e978282058274ac1f50a0a149a749c17909a134162198d049d23163c1ab4e8f83aa03ea746c6cb09793a2e0fc85269d132164315477987361bf60c186dd09a118b60ad87791045189e31686fd0c4d3a1e39382f89d0b1d9c3ec4e838e520be2740c72905f237e428c4e7f818e0fb273ecd9701d539ee42a862a90b71f6c42d4e799ce2146a73bc7770fb139d60b586cb1c8539ce28c8e7190622162737cdb901d539b6304823e9cd703ac6dc862a8eff365c3bf47e38e821f8a734c6cb0975399e37b8e6590ba20aa724ce5f1c7336640754e23816606da70ac7e50f15382641b88289bff024404c83fc9bfb014c02a81d89bd71d0c3c54dd9839620f26ddc0e90c5236e63b4885a9b5f183c31d488b868611c2444c0c701d5221e08c865504f922160048015026922062aa8e1490eb00fc6dc4873807e3762436c67f1c91219e0148dea9073308c71c40ab8e4220e2016c02d0155217e6ff8dfc90af0c147114833860a3822413c3071b5d03ce01c80f2904308046dd47dd83d6364a1a0c30706810e5e184839686430c14190431f860a0c7a192c30506491036185840c867f0c1c19f440986161022205c30b08151e1e3ee87868fb71f743ed47cd8fba1f323e0c7dd0f811ed63ee87b48ef31f743bc47698fba1da20e5c83303951e064198780900b20cc40247cf906620823b3c8330ecd1dde4198776800f1f3c00347998f9e1e623aec7cf0eb91d4e3e787528e87209c3a1475b904e1d6a406c8271019215642b88549007215c40147f590ae1fd2408c8671021205e43388168fe7219c3f9485d90ea21ca40ec8751039203e43a880e8f8b21d43e24837910220da3a3c8810e8d206e440881a902722044094801910220023e1c8810f851ee644087b8909f213c42e47fb90be1fea3acc85f0eb114ce43685328e7321b439c480990da2022382c8870e09220e445870490ff220c382483d9112) (ReplayFast.packedGroup 6 0x3b6624d8f3c9d5b032c76c4e7582e23ab246dc4e31ce9084e2b288da8297052c1094ec780520caa5c0c03717013b163498f6692b70b647aa494d83ea3cd2475c1e11d8d08860f18ec483ef07dc11048db806e0c8246bc8db11ae256c16988ea91af0b5416f88d691b725344b482d911b54136101820120970b9c824c2ef02ee0b32823c0810b8e089a822c4bf07510d2e2a7854d0bfa008c1a58470a0870e7c06b83fa9e2f1a6c78b4dcb8ad6372a747c48d1d1d4106340829aa07f140478248038a32200c1f7503d82f2133a81dc1f50a45104636a8410a07301841a9441182f2104428184ce969f172c2b3855094cb161c1aa49ff80ba0762109c213055927664ec848b0932276a4ecc9d9091e27fa52dca47169e2de42498a64948f296c5a3848f148d296e245849914b52e765ce903920760d9c6855039a0722e7a5ced03d20722e7281ed03b19f9320681e8283051a320281ec79d184140ee1b683611a5540e65d5835f174101b6437806c9b23193c13e4b7b81a60762461c1e702b9230646088c30aa1298e6c88a631b2211f45bd428f84d60a3a750c601018e1f643eb8767100a215475080eaa06f184c2a8503589fe0e6c7888527039a0744268870f07f940ce0628f231cbd40c6063860107dd14960fd87350a49131e04b84c7075140be0468236a05b07c40598e0ca05707cc18050298c023f920bac72103d205d43cc5027835a38ca191c745064540962b69008a04715b471085470be9408615c82eca03f06b4786501d835a04c280dc03f026540660468234904f10a41d78826a02f01046d550158032002c097466b8dd219aa809c04d10cd40462bc85a0a01f174411b500d8c963f22726c1ef0e520bec6fc8e4c8fdb1fb43cc500b818e07b4758ceb101d52dd62598b74a01317442fa5007805e0812802c64b2007043413e483b8d46219441d433f80a215f419f4f91808215bc7c850019c7a1aaa5a4c49b16913ffe0a081e909061c6c7fece590a2d1fde3fb83989f5f14d47d74ffb879e3fe62b78e609fef0ecc1924ff5801a10627f9c54104f53fc600980b69fdf0ae41734fcd806e3f327f6c10d02653fae32586749da7032c7694fe99ce214627f3c7270c0207ac73dce7b05f53f963928e5f1ce339c43154fe38e4e0bd273dce7b0fad01ce43780729fc3043c20f4fdf821e10627eec5cf07493f6e02c83529fb317d42e783d89faf19fc0a0872305f61f543b9881710ca058422c83670d553b3636e818305953af638e86cb1d793a460318e909d1f13ac32f80ab1bab38f43534ce38e561b123f0c7e10b41044e0898750995f07347474c7b8e5a3a2a63cc05104151f163e282b498a709f42a3823698271d6c6ea4b858e2218ea413c4b316ad20262e885fa865b0904792432b8ab20812037c5cf074d00967668204800b010401e80430ae215bc196832b0ad60014004800b004a01bc2198cba8b2f147c287440981060ee4053406f983a2e242a98bb300de308429b85530a6a102460a45318a0e05e428744b18a0e143c0bc84d288130ea41d382050f1e1cec1f18531085610942048c12881f12bc34784a688130d5c1f98c1b1832131c23181d90a3e143c0d5828b180901be60f83b90b8a020c102878f0f2e1e4c6d9875b10920e6405485eb096213840c2850d18350016012800b00123f5c0378b851766307c29b85530a6a3084102879310921e3c185863f000a30542e283b90a66179c2cb8b3a800b18fc102878f10121cec1d483a709620f8c2078409000a113c1ab882718251e761428bee80df0a3403745318aee0d9c027833e881715e478f406f80de2f921cbc57706ce168a037c06f1acd02863ce873c80df2eb429c85370aa614d4081802500160024102878f0f2e36cc404874905060a240378003009e32ac1aa835707c6113c206840b0a6212c41d48caf07720e5a037c8090e760094006800b00120c2c39c8081010631e413e806f06ce02841ab844f081612c41d48cae8143314c15c8ce280df2cec050806e98f3002c0048c7b07520e9c25883e30816113c1ab8c79104f0d9c4134fd7983a0a346b24f458d363d127eac35106b201641c64da9810617141dc8da9072d2e06017802917013ee601f8fb902693f4e32484bf1c613f4639182f710d61a9a778c1e11de13f3e2b2803704093f363a283249f973e6c41e4fc98ada19d27e3c5cf0bf521ae3ed886a9f8b1c8c17d4fc385be2b227e0cd9f04153efe006801901753ef601c807f1f77004c05d4fb9803202fa7d4c5391f51379e6f385e69f6f0d9c7d34fb58aee16823aec0a90eba37027d9c7ab0eb63e127d8c6490ea13ebe29f85fa9f5b1ef43c2459f8e7e167a7d5c1411a8a04de09b815c8c833db4320857a9c03173c7004fa98a8e17ea7d3c04f00e13e96004801502653e8e34f86709f4309e413b8541002a085a7cfc081014d362639f85a08fdb206441e41178fda2d7408b8a4a8fdb113c6c48481091229323a0c7410fd93e7610d838a90df21bc1024f9b8196072a7ccc58f00c6085a7cbc05906ad3e5604385c907310cde2b883369f270b6456047bf8f7e1ddc0ae4f9187a61f9a7c7c37f1f1b15ac1974f8b8232195413f4333807a0cca6dec0431b79179642485e49f131ed44414f878c9609e27c2c08101513e0e2e38e289f0306bc6ba4f7f811a08c27bec3670aee))) (q (ReplayFast.packedGroup 6 0x39e63928e78a09f07bc5f9c729209e146a5b8c15717e529665b8848314b1295e42d8e8694ab295452b511b839e075c07d51198e4e18a288bc17d1d4544562b686729bab0ecc65647cd8e4237523ddc7bb20811f06340826b11061f043e69113a0823dae0e382b49e2b197c24684eb1e29390624e8e408f8b014410647bb8f8a1eea677ccef0aa1322e1a184729087321c64b83b119151db63b688429a8b198438b81eb1ed621ae4358d44a2230a24610510f996e1a8465d510d97e60a0c631507790ba1bc23bfd0770a3103963bf80e4a217178c66951098232107283ad0750a51441e01c807e90071c6c401510583ea14a2437c86f00e1440e1af8fb4a20312bc65947f58fea0dc217bc72305ed43fe2f18d70a1fb116c1c4506b8b0e0d62733c3430951349e2f18e6699e7192c13d4cdb81a60fea5cdc72320d52e665d38d2706ce355a5cacb9906d20dbc5ca4b9999b60dac5cd4b4399e6335c1b68b98948b12542448b42948328fc520847b148943ee5d38d0706c2349a87ccba71a0e0db46ab4a5f8a6a43e252eca5f14b92d46391872716a1209e69b8d071a9a209c6aa50f98a6e187287bc5d3074d43d6045808903b143ce02080b6a1e3002400580dea1df045415d8276a1db175411a4095812a076252ac48114a943ae24d8495166143a638b849b09de145a873c139055d206640c87d8a193050433f84952191439638b81dd092a048c871c65f21813f567ea8384a1c3123c2458a129ffb1c6c7fe50a9900a1f6243fc4eb21511e062a085470c391b4e73a86d310fd057609181e705be13e470c87d50fb21dcc3c0815ca18304fc3408136a0b7073c2374dc98cde35f23bec71b024213cc3be4785a0b61e120c8c4f903211ab63568a211b922c82356c6ad21822c2286fc4a51e993ff60f4848f024e13ac7fe50dd83d23a3a86dc5cb0be943660ff82030551435e2ea9018a0df38f4354477d83ba145c416882b0ee61df40aed06f02b9435624a87990896203c40a48db91b61b2c43fc81d10fd40de30b9036a1a729fc16f8b26a1a31c5c32f86a6a19f004400e80be9d17141474550cd85c229ba865d0cb15d628842498b0ca197432c24e849515c5432e5098491142d43260938665026d0536237846b029a0d52863c313061e11aa862c203062619542a850c38b7e1b12860c6ad1b92285a72cc8ad11621542491c9211246154248cc9171232154271dc48f03d2048c72c8e3a962b2c54242847916192c565828491162942fe24c8b0882c7049c3328162a17b385450b8129140d1ab624a848d14391aa635686fb0d5142ee0048216a1671c6c85950b985aa1b3485bc65f0de942d606f81d8a16713bc28950b1857232025a9c09104692d1e3a884d28a2b2d4c3328b4689d307a427484470a2942be6ab8d0706be349a856c1e9027e14523c1c6cb02d6064637a8783032142ae0a08eaa985b19a4616477189ea0c5c09386690ee20572854c2dd1c69429e65b8ca906be326a3b8c44d101e1dc2846d08d0d4d04de09b86a6a14b0ae411950a38e42146a850c0a514e1427e24f8bbe8a2b396428a4c4f98b60db4627509d829e0aba0a2c14508ad38560908e149c8f391c28c509b8e161c4435f50998e3613ac28b5097880a115a84ac49f1e2d424624e814121211d3609f90408e7b1d3439e50939cee230a848c33b211f19fc22c508d90ba218a845c7250a3542263928512a10f393c1c450859b620542841c6810d552aee3408aba9b93123c24d8b0c80e700a403946ef81a61bba5bdc681027e3722377c08b011e2dec83283fa8dd71bbc3758ccc8dc31b8441b4de980523b1c1b3804f1bd142060a782aca0ff12843624fc19f821e3a83ec01500fd41ee24c8f488e8b00dc3a245e58bca1e4a83cc1ed092e146c83bcd9901c931e62be8c78a0eb073c2385073839e14a2838cc9b17220d846544f9f86ca34aa79dc1151e751d163a28212832f00bc6098f9e82b304840ac4195832a07040cb4777806608120b1c6ad10d21ddc0afc1630386057a837c1c70321416e3de90409fef1c8c755c1e71d552cde045905a96671c847fb4175880a05d251cca39166e123c599506d83060b326e3c6811b8e3902835c2f710d61aaa6eac6611baa146a834c6611a89419e0c1817905d94196030846306ad3cee15d827c9db33b6479d506383d2126c340813f0e42146c41687730f7a2194820815d050e1a9a830c7170cc21a9a82fc681027e376282ec72103d2126c28d4ff180123fc23d5c7490f55416e0cf80b68f4f0ec4419420b8f4e082a3f7c7a10fde37b21f6c3b907d9352e0058d4a8feb1fd428d50598e760d0282bce590a35415619d8458a0a7043413d5051836602f2827cdf91d0540ce58786611619400600c80b69fef125c800851a9c2b049c53b479f8eb21e7a564ce1500692b0641788550c490b4656082dd05a22b22560cac105ae2b727ebc08d0175352e009807e9a4319a43328b2897d734846a583b317d53eae01c80ba9e8701641aa47e18fc20c82036c02900d9398e2448faa8cd7174c731434b8d260d2a2adc55b0cd53b9e2428fd69d1f1c5c7474e9f89b63d0a067c499019d190630186409b07017c6c14e4183ca3b9a5a7c1eb1d3d21b6240886c8aff15fc5a74a639c82298a7b3c1ed20653d5607a8f2082eb12040ba4f3d8ada17d279ac0311fed) (q (ReplayFast.packedGroup 6 0x438e68783bf1acd421668583bf1ac53f062e783a88b6b16b42da855092bf257c4c3897d131224ec45d81e70e2e438a722d08503b138662a5853d0bf5379e38684729bab2eec6ea8c9a997b0f648b183e096bf07d489b807d14c3432c65949dd993e32f42188bfa8f8f356469b83b917b91f063e087c716be11f452747c788f6125452547c194922d542448b5a8f73152429d85f28f6f08048ad476d8d220aaa3b5cee903691d162af8de721bd1a966d88efc8a5b079c0f589dc8537171c2f5429981021ce2147c5670c6a17d2105c56f1bf507062b2836b0e8905b60b6852d0a56082c113416d840a05b43c7852f0f4a089a0b6cfc1040904ae13586810d9a1c5c33087b90f6e2184438828f20c21a9437a86f3087215540e087c712b60ad40b687c10c4215cc01982050f2e1e443b5873f025612742d041c18cc21b3438b826b0f7221c437986f509aa1a0443086a50aaa1edc1479061087211d4019829b038238643de82990e9a41042bc81430f8218843b68e45166209945304e458a4a464451b476d887213cc24b812b0eda16820e0c26b03811ee63dc87c3222537e67a48df9224120760bc81f50a0206e240ac4e11c89060640e881482fb06040be487d90fa1bca8dec4af09520d0c8de51d783f2148a17bc6f51d760bda8eac375239146f68de83fea3a7219486851d18c8e192481e51cf8fce2f8a43ec87d0fb60be28d7c385235e0e2a8e6c56d0ad218ea8e5c53d0a9e19b28e4c571065d46b6188856d2359222e3858709111505f60be8022a38f07541f984d2a0b744dc347905aa38b0d1430b83fea38701f488d51c18b7612ba8dfc3f907f61c448dec1d708e53c2e1fc83fb0e1e3c2a752c1831d491b6636a86d90aa146ee30783fca373034c1ff51b7808636aa8dac5bb0c7546ce007801f025d16062c086930aa146c622d84bf208a151c20b51af807a1f9a8d6c5cf0aa146ae3188712a3531cac31d51a78d1e1af28d2c08f1bb9468e1be8f1ca343023c8cfc03f0175467604780baa337127c7075199835e3c328cbc0150ea14656044808f07f9464e087802299df0c341938ceea3231cc4290518f8e6236ba89cc7a5010a08a40b68738873317141cc4dff8c1e37fc7924785819644e2080c0ff01fa04043c2518d8d221c4a6e3c49d1b8d461603191848b6316c42d48550a3171a3c35f51898e62183c29381d107fd461e007801b017535de6bb8216a30b163c1aa4b458d2e11c254ac2c11529145628a86690cc22d12326c6510c9a1c4a8c1c6930e26194423951818c8e1914389517f83d621ae391886b05f545f636584e10de1399638d84eb0cd21b3473285129cdb032c7364ecb8e523b2a8bdc5670b8145e63938ecb83de3b2a8bbc68d0d1615427aec7270fba36e47ae517585f607243ea877316c545ce20786bea05f17448174e8583d63a128b8ccbd199210bc64f4e6b83d6031c39386011cd5222e1a1888b03ae0ffa742ce8501d51e660a0867f0e460bec3ea8773102e2194461879908661a9a847c1410912423a8acc26901ba186c8ac4b6383ca2d8a8b7ce7722413d263928f48a2db0d0c797516b8e0618aa8b4c68f08e1459e39684a50a4145962b58daaa2c7173c1d551618b161c4a8afc3dd07b245762b78daaa2b707fc12a51599b1a38b412a51578a6a36aa8aac5051de63d4c134515383d60be28a8c1eb0e4e3a8417c4a458e3e291289cc6091dae44e411f514f89c210146b6514d8c123e267c4823ea2970c4418685490a7617d41eb51498c92105a8a3c65f15b94516282903aa2872b2c16e8aeca283180474344858cfe121482a4e9d818e3a7289fc8fd11fe008a89ec5350a7e17d27b5c04306611eee2eb83a4838717342fa41c1838607043dd429b8faa1f443de87c31ed60a6a5a5c71f169544ee7698ed7227320143d951378e5a14a274dc7271d360bd2892cc9b06d232da6c1c1111b0521b626b886c9d4f182475350df8abe401a840c72d21bd3ee634d90809d8b05247624881860a22025bbd12521152d2665c8bbb077e326a531c3bd177529660d78fb894ab298c52a8a5916ed29565a48a54a17f285c85f8ae2a26b285c5848483160944ce23b848f143126d64da89bf080a26a2695cd2b19fa0d8c6854d2b86d20d7469551319a0e0ef45ee4a6580b229926abcbdd18ae3cfc6ab512f86863c5a896c839184610f42118c269b5b00f46d64bd79cee0bca1f8c58707e23d0a5b9c3af17ad139627284f116e535466a88d2506ce2e9288cc123180939ce3928e730c51311e88c912095831c945608518972b17142e38c4696872e545a14e87a2323a1a773c1e71dcd446642d91189bd701446f5512b97ea300c2178bf89a3f15642af85651a3d34166828447225310c46614d059a0a329a893c051010e37aa884c4050246305a036c04d00d93fa63928fe8989f326c5c8836d196d2ebe6278b8a970f2e5c674836d19a92e0e5d78b82849f093c87640c187e203025a0c65522112cee0198b86962b2cec51e84951681290658a8a40a24b1c947384b5789ba2d5a5f3ce0517cd43ae57b849b142928e60f39120946328e48758a309697422c2ce8e70948b16743154a41948229145a2847d1695448e612842f181d3cfe2ac81969db33b6479f51218e4e0bea88fc5650e8928c65188a349d973b2c6fb511d83fe087a518c48d1461) (ReplayFast.packedGroup 6 0x1534460840100420c340088313133e04bc0918d73181e10846054401a4c611e42004497861e0c4c23681cf218e1c241868529092e0e1410e8386892f125c23a923b12ee22da200c783080223ec23a8e0e88032724200926d133d10064dc84010f0726ac4d9440191c60b7c38e89c90a92150c29d854d1182079c20084d508ea008400e830d00220c4c4cf812f0246308c249878312e226c484084ff017127262a485430a76153446089b7936e12544cf49c1a40a10ec2118cc2935714442a6853b0a92150c935899f091e23024a0c71d1d0924d619d8ea6926326f4752895691d31c9c31548cb8c02180c4ca8d6f1261100623c840091670c4488944799166232c45b8479117d232e23e848712dd22ce45989ab08ea4972459c47b091222fa200c47524de48ec83984011166498447448b39166232c93288c69197125491348b39392499c4654401861e11d4863871106220c4c23681d70802074c38684d3116619e491d84d5030a497c24b850b158225dc9389243128227244e089d3139e24d4365883d106247da4a0c1dd061e0c44200849b137a26544e389cd02d61804365905f106e032c3e88941126125de4b9849b12ed49c6187830d06220e1431a83da95830c341878311118e22f445b81e3070a0f6c2c985dd158218d44644ac18c022b02913d227134d41ce93783ad20e611d4187831308da074c18890c70e1a134c283507388ea41cc937449788ea48ec24b8499093a272224bc4752476231c24b88caa4db153429d85490a8649b4460526f933e11d42a6853b0a92150c4608495092626dc92e8970a4db11d4247920b136549ae93589a7090622fa935c47708fa231a4c3c54d0a7615242a1891891d323a428289869357232c23e89aaa4d3030c1fd525d861a0c3c92e5263a4c611d491d830f062611b486388cb039e1c2493385291391499e2479226a4c7498c24d9265891a22fa931d25f118e12544d3526188ea431c38492611157008400b801d002222ac28288b8a4c312544be8e9511c1497e23a9073a18e1c24187831320e611b24a5c603132d25067e2923e916711d4187831324763d14459894b092a250292ec5bf0709496e34886c0a4b31b2c38e86f4a4af1a44154419582ee0b12072c19503be03922f9d2490be53f362b28fcc93330c3418889991a3549562a6853b0cea00840088133185224326a0c5c50762179a5f4c1ad016d1e9e2ae87a693332fa41d98d469253180c30089291ade25ea49ac6030c0226646b789349a030c3418883131a0210bc6a047c58afa1f12614c30d0626308c68d8909985210c46b5451b83da1ca428d882f1b2e4954032925724922424186830f06223bbc04e9259173a18d41ed8be3120949660108017003a004489f525783da0c3c18685bd0712019492ac7dd2492096c444892aa4a7099447d5251861e0c4466d512d88ea44b2927c1ed01d1493639585bb0d7d3c8e0f68f230a31492e2fd8be2a457141491550cfa19e2f8a924c30f062248ba923c07d0711103e253840f08e523160f68e72916b231475288b4a48b251c7a289b291433d1449d4893913a13b426b88931e262282921d24313921c944e752438e3e1c844e35241876234e291fc25711f548f646a8f4511c548ee34790c6a47314ec2a485fb0c7548de0948669032148d62808f129697125c5a552338d1e12848634d6f8c360c3c18880dd080135a66b48d17085e35ba789c1791e2548c627a84df138948be30783f8a45b3bbc7578ed2a4573bcc8a552278936120c91389ab0d1e267a914c30f062604fc0a09224a44f11d424190c7133d48964a08f45133d08d612d8234a447178c739522185aa3c5290fc6b70e6d132638984c923d948761e483fc8feb1c942ce84970fe9486e6838d5b088e306290ccd0f225344a46104f6585aa3d9290bc097075548562c5868f1f2d29963078a64a42707e489b52118b96173438950b5a1ea42d2191c56506452fc6614828517e133566738cd5077a2f22875d0eb15e5483e08c8dcea41b0ec4656520b8e5a44128fec14923f94826388870b0d890e8e06b83a2864700dc1914d898f2214bc6c452078e5e476a902cc9d084a329a901cc11086e303a900c1b1026947fe8428be0a3fb1a3c2374e01a22e142a1e6c3cd1c01029e04180a6882b0c3c1a4814908de10542a851fb8aae15e43f043a387460ff26fdc3c91bf547e64438dd2a0d7183c83540058662001419751f783c6137428c51f58e5a12847a650a383da428a84ec69b21393ece7d98f82a3e71b6c1664407809e0c2c39d8739080e3df2850c58f1ba6085a4f4d0a113d147c62eb84c5075147be04c85db046947b6326841ca3d7150429c85c0a3d315c433a51e78c923eb625f841c8e9b04fc7d6874c9d6714dc2a386749beb1f644028601018e3acc06387d90fae1d9c42a80e91bea02742ee83dca3cb09ac63151939b6204ca0e2c03b232503b61bc8f7a81cf039c0e280eca2d71c7c3ea87d710ca21548b586aaa3c704fc3c3444d8a2e1134407882aa3c3129470751df8a6a150433a412b85ae04aa8eec72f2055025611880910129476e34886c4a3b3126428d4e718c061c947388f48a257130420b4c01980210c46524d059a0a44aa871d0e317c9458e5a08f4491770e0478148b9917622e4011515b82be3c060f38f00a2270eb418687b917c5)))) (q (q (ReplayFast.packedGroup 6 0x10041878313128a3d1445c4433937a0e444ca431ba0c635ca0c0c90d017e35cc18883130302256475289bf0636490c4e38433136a137c200830d061e0c4418991bf132e0e4467f85131c7a0c3c1898f4512921a0420088c9027e13a435344339ae624340c084790a9a14ec336843288f3197c4e844338626354a18dc313062202fc0c089591d4a24346b9854d0a760c6c4da866d13a2197c6a9431b830210cc18d8996886706041898311017e256475289bf121a10042a6853b072210cc4da84791a0219b46a3447987220c34188849f1d8225d2219c313062234d218dc30f06220c4c8df43178766343a11cc30d062626da0c0c90d075a35cc2a6853b0cda1ee40c0865f221506062a6853b0cda060448683ad017e0074008830f06220c4c4ae8ea50a1a271445981af0472267466d80ba84730c4418983911a7e30542198d34830324341d68d730a9a14ec33687b9047206044934239875a13ec27a907711d9060632f90fe817f02fc48641458e0e40aa083c4ef076211e485940bf828a249c2a6853b0cda0ac46b98021002e00742a48303061a150c18783110626197c27a80bf04fe0c6c0c0923f0472085c24b8106830306044b88316892f0c6c0a283ad0a1e249c6b9865f0a9a14ec33686f0863b2fac5ec8d0307722f4a18dcd73124e051405f893d246a0ac4010854d04fe13d432f853b0cda005c00e854906060c342a1830f06220c4c24b85f3247e08e410b86f1020f35246b68d1d1a6632146308c410c86041c18d831d0afa172489346f1875a14ec2a4830d0622492c010830d062606cc7c082d7180d125e32f830d0cfe1a0424b45f389ea0c5e38b840121720ace8e98876817f051449384f51ae6197c2a6853b0cda0084186801106260acc05f8f13025e38da05fc5f30566051449384f51ae6197c1d687170d9a41cc2a6853b0cda100400e8011102a48d43788837062e02fc4cc43178bfe0eb4186851d17b6239c687831711ba16f491c4815861e0c4c7a28145124e35cc32f83ad0a9a14ec336850f095210044cc81af185117ce159830f06263d146b990730802230491a88b885670a440a289271ae6197c2a6853b0cda0c34159867f092f125c68783111a7e0eb429d854907220ec447185f31acd0ace0a2892709ea35cc32f83ad0a9a14ec3368549061a0c441598d491a3a0ec42fd8d7085670c3c1898f45124e35cc32f8145075a153429d866d08020c342868507056622cc0d981af1852301c28e82d5205623ea159d24905662452378c65f0e2e1b3443890b90dea23ec369c2cf0ec90ace27a865f0e2e0acc4c78e750da6182440d892f10e242e491f42b389ea1b3418683110626101440a8d151a86206c1d888710de105166b989270e2e1b342a6853b0cda10041878313028a0acc91a886d12fa260432f84e110c63d144bf867f229e101440a8d6b103e206c3e7851d10ca21c482f883d0d461bc44c285ff0b26177431d486390da25f44938145056635cc2009235130224ec34084e10e2e1b34868886110c620dc42e89292172494c4c2486d828a48ac1594145828a0ace83988d2828b261c0a28905121a3c4c6b989270a9a14ec33682b1004200742a4830d06220c4c32f84eb030238dc465923f04fe08e46428c61056633ec0d683d8828b249c6b9830f062605144be898312563d147b4886c9257100445cc4a924a921b60108017003a004486e88b8828b13546b989270e2e1b342008e3509aa140c0a288cb1ae6249c4c3886d0d0223d2436c4d510da1c5c36684011c1220f2436c181247e0c3c188831310da46fc499894b125521b692981818d9a07bc91041459196249c6b98401218e21b44d98971137a251c0a28181102921b643690c79ae6249c38b86cd080238d2465cd73124e1c5c3668401119638d682b89a71a622634704883d0c1224b491f82d51c69382641885129a6310046b79251249224b444e89a91e92180c70448cb861e0c4c7a28d73124e1c5c366854d0a7619b4188865f218e26cc4b889bd102a10143e78d431a6220f41f288cb132a49244e350c7861e0c4c7a2886d922235cc4368914a0ef13547899230a0e741cc4934dd9861e0c441fc85ff1bb141ce48682d91ae641cc0c2854d0a7619b41588021061a0044189865f025e301c175853b003a15241868011062209942fa8263016e0f6a27dd07709f613dc4d75077931213e44be5073920a061449e473d8e7a01c26e3c71f0b3a371a82bcd73061e0c4c82b4bdb861e0c442ff860107f2237a4dbcbcf136e2f6a82fc71f061e0c4c494883d0cfe1a04450c8a112fd05162028144a0af19fc34092249f970c3418792469ed31a0449d49338c0218244994497861e0c4c33f8681092d14c6188831309a614c42654d738a9a14ec2a485431245303e0978123139e2b0660489d3885e30824e7c313182d27260978c20936f10bc5f2448583d2415a1f5c829100220b440b8485067607241f549b185ba3a0a498c311062620dc7b486cb126126ae0f490e892ef07b471c4971861e0c4c33f8681248922d61888313116924f61d6853b0a920c3418885fb219d238e1878313127a3d144c748c1861e0c4c33f868124791e0e3048fca892f26c47a2894488f341dc415440188ea125c20084750a9a14ec2a48543135611e446089b30f063d5c4db478388f2238c2a485430a76) (q (ReplayFast.packedGroup 6 0x1c9418f431186260c447898ea50a9a14ec33a8011004204d413e8c80864b0c9447f43e5880a3092192c0110042100492a802b0266129419289b3137a231c1f289a6864b00743928401122224344588141063f049c242401d8056247c2dd831f0042005c00e830d00220c3c853913e863f100492a802b0a9a14ec2a48543094a246448f9253064a100472684d5063e224a1f2c127080a273a1afc30f19510c9601585bb1f950c7e200851a8637153429d85490a86396218bc1ed08020c3c18887251e9220bc1818d97117a49a40754303818e3ac2159c7dd1d5e15ea130cd990fb9060639684a52185041e33a86be820b1a4415640e58e36145a05fc2e3205502e6225880f0f5d00ae05f80b911da00ac2a6853b0cda00841868011181e233205cc181017e273405c922b131102fe01580bf063e039427c82b3020a098418f80e5005613e491588e4820b0c0c0158d730cbe1c5c082854d0a7619b405c830f06261b2c8be8107062e21c41f288370cfe1a044508d730a9a14ec336802b0cbe13846b08d730a9a14ec336802b0cbe0c7c010830d00220c4c18d431f860600ac6b9865f0e2e0604082854d0a7619b405f830f06220c4c4ab89711d4a26f48be8d2f10e224c41f28d3e86070c4418680e509aa177401584e107ae0982159c31106263a9491a88d881cb00ac6b9865f06060acc07286cb04c200ac2a6853b0cda0084186801106260c7a072c54d0a7619b40158d730cbe0acc0838105062e0f9438b80b900420c34008830f06261bd443888370d0203947a2893b063f358418dcd0f1aa61414218812f13a50c5e1878d2e856700ac6b9865f0e2e060405f840106220c4c4ab89711d4a26f436582b30de90c0e0158d730cbe1c5c0c081050a9a14ec3368401061e0c44181897121a2218469f8d2f07ca24c2181c2cf06061d9447d430386060b7c1788d730056197c38b854d0a7619b405c8401061a0c4c6b08d0f1aa622ac21881e712be430428288d486070c0c18783131e8a0392181c30f06263d140158d730cbe06042a6853b0cda02fc188895713663a9418d89bc830314440c0830f06263d144954181880235cc015892709d60604416886511ea1a048684261817202fc1888313129e3a944c04175880a115c0e38e68820b0414015854d0a7619b405f8d7308020c34188831304c205d46878d531ab610a42188d6115820c0c38b831712a6265475281811326142441581af10ba0f6c2ee917c862f0c3c1888313237e12a2181c30f06220c4c4ae899d1d4a46fc4e28405137105d6082802b017e35cc18783110626197c331817512ba26744e68ea51ade494492483f9138a24dc45489d10bfe135c7b381ed1b5239ca130c02b0a9a14ec33680b9017e35cc1888313129e26244c18ea50cbe13ac2838d60820b00ac05c8d73061e0c4418980e5237e11e44bd8ef30a0a125a072c02b017202fc6b9802100220c4418980e50cbe25744c489b9119a3a9491589c5025e442447640e58056153429d866d0172008418680110626343c6a9843108522b046b0812f062e14146c0402b817202fc6b98311062625f482b8955135e3a9438b89a30d9600ac4c68d6f249234c449689a9134e180c6db859d01c900ae4d780b912fa041401580e592de13a427d402b863e0c44187802b1a460d841af8ba3043a34ea015c31f1ae626bc38b8313062202fc4aa8ea513461b2c0829057017225f42a6853b0cda0c0c187839307d6197432c85f31a4a12cc694850511c2181430086070c120f9c4d485330a6224b413087df247e22741928f3505be00ac072460586260c4405f89551d4a268c3658d730e2e415c41e8837100a1f44753892d11d648fa2f9d0571ae610041f2835f106e218435543eb88020c3c69783e506be20ea18fc54d0a7619b41868d0f135e19846b9410586220c342f98cff0be610046b989af06260c4405f89551d4a268c4d384db030220a440d8e8d0d9612e4082871720ae20dc303860501720c0c321865d0cb214cc3c587df101a0c7c1f5840c8c87153429d866d020d17ce4d384011ae626bc1898311017e255475289a309b6060438b88290d96415c41b8609125a181c302854d0a7619b418783e507ce17cc6978d730e2e02e4181865d0cb214cc3ef831f064a3cd4015907904b222722f9c30d061e33f2298c65d0cb22b2227dd22b11c113a61898311017e255475289a302d61b2c6b9871720ae1004186830f117e48a40ee84e9131a1e0c496923f05be2e6c7768ff689d30774914830f06220fec0618dd8892f02e48a5897a862f02e405f831106260c5a23cc30f06220c4c22791bf11c6267446f90e511790c5e2818ea5129d08e634090dc83031c8428940b9817224342a6853b062205d43368d3e82eb0c34188831319fe10bc69a4107862234fa05cc90d017e35cc2a680210a760c3400883110626041c05c8ea5246a19b44ae865f1a1e354c21889c88173041c0c09249121a0eb46b9854d0a7619b40ba865f0472007400883171ebe3c1405c4317861a0c4c28681af243108e61868317047105d64e283911339041e6b980bf06260c440ba8ea512ae1c84200890d075a153429d830d0cda14c44ae86c90cbe041c68744338d021a9a18dc4051aa505d60c080bf249205d445e8391116905d66b98181249210cc486831b08f20e440ba88e288f3) (ReplayFast.packedGroup 6 0x1e0038265123505be2a7853d0a96151433f86891246181447940079182100416780071146226474085f3114d001e3f489691396266c24b8401059e1ca45a78e830fb21d9c3ee80270fa2380c4028e81209e182476b8ea71da639b41db8083000e12d43a9400786ca013c1848401059e3a0c3ed872903da125c062888308a637b43f887eb000e1fec7ca816f09ae196415b893e8fff16f410f47e9922e125c20082cf0e3623e48278e831d022d3c3ec87d109de13ac26d8767100a380c3ee802713161d4e76b8ea71da639b41b28f950ffe1fe43a987e91f4e120c6f6412b924a04ac47948c192362304463c26505de1002460c8c10a96006c18ec3a7230e14f40078e1908ae240449287e7063a19a448548c1892e08ec8aa48bf8e6a3a52459c50302f222ca45ec5690ce922e62b385f4916f44d48998a1d08fa2c42030c06113fd22d638c86610de63aec7f148b383e2388a458d0a9147122ae41a87db1bed22a606d8022914307b478a489d83da392244dc46b1e2e1a4c13d4897824e11f40a0909305e5224e27792228fdf07940358e6f1489169e0218f708b4b1fbc3e2452b8b4e14ac2d248918b0e45820e2c21b04a9004600881c48b6b00442da46d980221b622c0c0110b0105f6008817c8ed700443b5487180223ba2436c01122ed218e0088ea882e700440b9483b802240da2bfc0110afd033600880cc907300445b7461980221862415c0111c7d06fe00881be903f00446ca45fd802217f2011c0110045154600885508c4b189438186a283ef13fc0fb48158cd213ac37a45b98b721a3c2518ce2901f12a41c54163892a058a406c1eb05f513a638e84e8861f10dc18747b98c0623a23dbc0d324391ebe0f491d88f3b018c850478b83de37e23c1d04d08011946328912a8a5b07bc296477f8942416a105c3c504151df61ea90508ee3023454a43a38c260e8a06ac0110476125c06a46f189261dc20f1c1e31c8d1aae0f6877e8cef0b843be46638c92044a272c4f709c9196610181ff0e523a0c3ec87d10396196441b465d892e153611d82688a93180c3928eeb1c350ade3e88e030fb203140f5857b052e072a15ac1f50a0a1522149c2b505260ada2a4c72d0a4d10062a488f9124a153433188cf11d61f4c42e820303fe35f432e865724ae1004479891323ca00ac47b46638cc623dc2a489250a9a080c0ff865d23ca495c4794663840608040ca454d91f2080c100854d05be0b140bb88ce8cbb153c101853d1b9115362a688f88cb319e4873464389ae26b2018c3b300623e12302c20303fe495a095c921025623da2a4c54f0406007c29e8201001e35f4337872f20560c0409681cd058a152488645f789fe3d4a149c2230525152649282d711ed12ce42a8d9703fe1804444862b00ca164c10f449791de125c12c8894892f125c477825711f1125e25988ef0c0a15240f68729092e3a047418bf308ea17dc4834615854e23ca2a4c54905aa2492303c01f001e04ca2a4c8ef09661524302c25b1235152639481ed092e15247408e8317e611d42fb89510056264426d899a8bef1f5c42a87d9100a1d9c26a86011d3a45448a08df5111240c431583c100ca0ce42c9838b12d51526167854911ed12ce25989168be713ac44d44fb9eca3af427d45b1891a42622bec0c71d09153616a88f6896723bc12c84b2803b07ac393801c8a8707ac89044b38a9a150c10081ff11de1c2c12a81d503a212cc00f800f0afa141409981b88afb15f400d800f016d15f62a682030a861c1c10081ff11de1c2c12a81d5059a1cb439a84b30afa235c8e589251242242c32f8cec8afb14146c3454d8406150c383820103fe23bc385825503aa0b3439a82e68a8723bc2598e9504ae150c17785498406080416282c703aa1c3c3db4543a366235c175890b119e4464456453b8702087a298c4ff075512ce477890104b612ca28dc1eb228112ce12c8497096513ee44f802b112d13a616a91528967152c29e85f7230e006c1d3800f239d125e06e861b0f6d11e624c917888af153c29e86748803139c92c418384061e72015c18300550fae30a825486770cec400881307de1c0c82a426184c23d2a1b0c45b1d210b2616482c506bf176480c414582ee0514165435d8d621adc3894325888610c465f431f8af215642d14313984620e48968908862343ec189831106ba2e8218dc0110dae1b6c2d843178afa37aa189cb9f06230d941b58cfc861f10ec2128d12861b10dc21a84211a29062e5e48ce703163012015c20304021b7416640218e4e39ea00ecea12241005e0f3916f1185004618d802b06b6100400e801700220c345c8807f04c623ec393802124523aac16e89ae804300440108133063d0c36186835f06c2326a015c02100220c4c099830f00560c7c4cf402b861e0044200925500560c4c188832507d6008409984a502820c5c4d3831f824e2fda18bc30f08020c4426a801d08ae395c844430f88024954015831306220c941f584a5003a0c3418788c7063e0e2403283171f96224222bc40124aa0c4c188832507d60c341878f41063e19da1f5c4a7003a187c2a680210a76004427f8133116e25bc4bc86750f7225b409385e318590c96189832487cf101460b431f8b7e00aa188c31306220c92189c40124aa0074015830f06263d142519233127225bc4b988b7027e))) (q (ReplayFast.packedGroup 6 0x301232dcd5b051a3062321c64f04f5190636c84d086370c6c389462997e20a341418c828c2b2fdc1418c6882ff05fc0bdc17b00451816360868b04f517ce04b83a881f734ac85740cd819a03ea163d049058d17ae455905c81ab035412a45a5848247ba028c63f00a1153607c81d88a933ee420d45178a2e1524613844118151526214842b1821145e8918c2a89fb183c1fe8d8d16a513ee34886be82b307840ac44dd95d22b7c2f18aec89b315b47e48eb30c8a191c0c185f489af1a3c25186c4896f1c5c85b4477946a11dc519426b89b209aa25ac72d0942469a259c1b31ea912063c8873f1f690f461e88dca88e30efc88f4457884611561b5832288a7108c19140318eaa00c2206c10d2401101e2c18358873311441cc87411ee90e662288dec872b012c39e4393801600640994365961e136c583434189d6135c58e431d905e365c927430984ca0b9a179ce0b1496123c5aa42ed82821212157c26b16ca2d842738a8a84d709ac2768b5684d72a2426b8a86844700247dd42098a0a3d5a0c3c71b1d6d05d643d87cf10ee205c0ba41838c6e46aa0b7c5ef0be215420a4c1e70e462dea028c10308621032015c89b029211b2007c3cb20a1001e00780070e660142003c00f04ca05bc22b8007005632e465a8cbb0dd22492015c4010362080c6404007800e05bc0078401059e177470c878305ce3bcc38686c90056060c4b289cb137607ac75f84e11349060e00786350bba115c20082cf03da060c4b189690e36136c37b887b1062145c23a86bd12ce22844b0418383da100416782f30fa621743948183138620544d0418383da100416782f30fb220c420082cf1ea2190c740400782de003c132800700a31c1c3c140079132061c003800f0c1e1004453878305ce1b240158051113d05be463800e803f2f141428bb6801f007c22b84010cba0bfc0b780bf05da0824007828d0305082629e854b0bea115c157801f092e080c0ff88f311ee2234492826b0446196c3338bb7186231c4104878d21bd0bb61018c7311e609ac47b416f88020bb4158816e86071c642f18f6c856f1d547c2401f803e153c29e854b0a8a1814491416f892e225420082cf047609a448d88f7056e0b8c467892503be05ac38c85f282571a3c360400f8802006c0078be8803f007c332890a803f115c44a84970476080c6398283180609a400f800f025a1a7c10181ff0256249484e82a7115a243c0b78717027207942448136855f080c1008c43050a312a14bc489215504ae20082e302550a56062889c8527178c623418783ce223a028c05109aa136c78288a280a3226438e8401059e0be43e9885d09f638ac2ee91b51149001e24b8007052a014418e818703da03143928603100e20043da87691052214470d823f01d603a47a485191eda18ac02680270782171c2aa836f0bd6211442587a51b3e1d243ad8f83081601c47c2816923c5061e0038051063a266c14a81ed092e1c943018e7f2062061c75682931ce639e425a84b7055d0a4e24b839907260e5418480c50526397c44e8f67205220a4013804f0aaa15dc40d85eb1bc221143679139080e12ea149c497073207b426e84b5096e0a4c77783651b2e20bc8454293861207b424b80c50e4a180c20082cf052e39c484583030aaa20a4013804f1c061f0c41b8fb3052608fa14bc3390e4a125c301820303fe11d41a0862b1b6e2164428867908a63e6c7018139052e08fa1a0c5550aee0d8c6e088451096211c39d875b0e7e3e142d1800109020d021ccc39503da031439286031c3648b43d98e0310621d9c428851923ee03ac7b6862b004e15543ae42af88ea0ce424b8603040607fc32086291dba216433c84531f3604e414bc297055e11c44a1436583da125c06287250c063bbc76f875f1dca11547018837047e0a5c2d24187863a001c028899b1cfe0a5424b87250c06061c3d988591c363db4315855506ca0ed41dc8f6686cb0a6c6d38f94830f125c4cd81ed018a1d9c07480eb0e4a20c428c8f491cfe40c404183b706ca12cc22a84770396061c27e88251b660e647ca85488967031430184b310a2380c70d823f1f2a202c6f644b38c063db4315839910163df218ec8a700a3225414a81ed000e1c9424b80511b760314301862910b21d9c075802710a2380c4028401059e3a7c73c8893092e1d4c4834051920e01440f68725044212cc4174051892e180c0f68893018a1c94483831d1d12125c062860303da224c18e87b3047e386c2ef85e10e4a0144403876901d603a4026888d0a99014624b80c50c0607b4449831d0f6608fc70d85df0bc21c9473f90310612021c028861506ce15347778f670ebe136c37188370ffa1a1434185a48c2b125c3d98e1b1cfe021c1849031018a180c11f85790bbe17840f688930e4a0c0c44e836309b61b8c7ca87fd107a1fe433d88408a9b1f2c20082cf092e009c7d98f850d9a1d5441e913905250c762ef81ed10621d9c4028f5101d603a40138e7f01061fda14ac54d122e0a5400d854b119e22fc18e454d892e001c30f854c852b0a5444a4609891219fc8304295800e182448389250e3223dc366816903be125c0628603040607fc25987c90f121c144ad8139052a185232cc13f02821692304c925000e1c641588401059e22540ef82b702d617ce365923712150ade47b802b1225) (q (ReplayFast.packedGroup 6 0x1b8e6ba9015021604243718f0c933b010c8b2499b8516323243ac0ef10e926664ac8fc8932f02344cac24521d9264e1428cba932320ec3d4498d8d6a26324c7c68f19c526368c088bc9317180c73c498999220a2c66447cb822209f218bc7cb062d23b64768c9a926f20ec1fc47cb86b624da21cc7cb087125662a38958930326041ab49878e36402a4bfc28b2221251e31d8daf21ed0ede4a3897f076d2616254838488ef008423b44e589ca2a3a447cd0f050a31d2179c88f05e62d7423e8a4c85bf2c3c56882df14ed260e392871916f1260670f889092ff0ef45b9439d868a0e742a841ab9b1a393a0d0c1ab034207620bec17d09a5067e0d4819f03b125f68b184a8911b119c22f8384910705bc28bc60d0b2111164418517088a22324bdc72d0ce125e639691da92eb2ffc1418c6e92e71564767820492e3174c1d2496fa08a151c7d6496d99e6044608a811103b11e0627f8c7a867f28fc0908a8484270cfc10945d78cea1e048c045d38ba6175a4b5c4bf08310ede5e783b719fd25a688f8d0e863f0c7c012c55900490ece5ea83b31a45258e68589631a750c5e18b8b3e92cf447c683495f92be47ba4aec03712b925963808ebe92432484565418999ce2f7c0c48c1a92c70ecc5f04961a3e21c4a49bc317126e29324afcf2f0bd9257601780331761256e50f8b1308fa2c2a35ec70d0e0e1af219fcde5067d14c629883e0885310a46b549598a7217d24abd1ad07b1255641d83fe91b719fc46d42978e460a5a18dc72b063508be100822e85db120c176417589c205d23b5c4010ed51e660f3879888d3162c23449538abe0a6a219c7230865071630d81c4925b194c4964147828e3a624a8c0371c2105be0b78267000d0ea625f83c30a6e0ea400c85390839253e03d807700fa001c011479988f61e620a2c2e302890b5e16b8e64929738146ac4949a41a32e23e5c4350f9510e64a484392405252668b8d1b088a303246ec8dd17ea109c64e45318a620f6a3e5c43b0f952376211843d17f1207e15590d9103d0a9e46e81ff054d251e69c8bdf07663422446c42d111a34524a2c32319350bde38b82f692871eb42694863a1b2218a49fccb919360eec65a493d8c9a11ba49dc72b0d7d24e68988d54926f121c5ae46cf8c9a1b3a499c5fd08dd122e2458a16910738dc4418e4b0a2d11fe5d48d0906da357218bc31708fe12645254317862e28f2425c84b0e2524964928a109263247c8668adc925f2b9c7658aca925b0af413c49278ace17ea491c923142122b60bc88ac9237245c48d8927143924ae85f90e1143a124c57342d385a63f0a494cecb1641249e48d84871621249651182d5141d248e51182df140d22b638981771159248657682df14e11dbe19d876e923f0b7416d8a829237245c23f849914310bd639182f492332bcc8278acc922f284c573848315c924560938ad092272d0416649119596413c573490f9eb2106c460490d898a141a485c3c51f8d225e0f388969213138458b49078e0e1c3c31d490582fa1332480cef3095123fe0e9809b103d23ee0be85f28197032c8a6489b816632bc44d42c1995e383416048f982f23872451c8a305d523de6ff8f2511eb004c1ac48f38d2e1642477c551108b1a5c42248ed94c632d2475c56f066523a63848b8491cf00dc8fd48e58d7e3dbc362475d8a6a395218bc48316790c1e183831680c301843ae81d891c717342fd48e1a1ea407a46fc5cf07f9237634a82aa8f7f06c41ec429d827e1efc14e48d98086457220ac5cd0dbd0d2e1a584151d8920e62b387f88daf0b3436b883891af15a4337d1810cdd0c4e1898a168f9710e4615417b82f61f2a46ad13d22f5234e388870b0d811b6e36b86db0b6923369078dd29197160c5a248518e261f8e6f98850857f2e441b58c9a812b0afc04a405190da1af201acbf7196232ec64d80350fc60142464c56d0ff1231e72886bf0d22085a119c5d90465230636e906c915b484436f415183520542455c72f09ad152e8c08e208a7b152c29e85f4858301841ac4233858208ca453c64d0ea10e7e1cf83fc914b47e46e748a391661b7a450c72f09f5227e00c80de913b3fcc1aa489b83e206da44ccdb51aed225638682bd0555223e1798b58805737bc015488d8886145a441c517088e38da43dc5cd10a31b5c2a8484b9db61a5c2a84847a2e612ba23bc477142e2cbc2418b30908b0d242c8447788ee123c23e8b34908307a44eb48398db61542412c8250886111465348259942111c666481588822ff2405ca030936280221cc43d087e10e468e4699972232dc1b38ca88d2b1a6434a855089a305f426847fd88c2393a0a8cfbf0176054487a45d78bae1c4a3fdc49521a11e3679681a503361e3215fc2bf03b11fe690885f48fef024406f47f1993232543508c908fd748442fd4231811a0b2411847e9971e2dc464847e18c9e0a8490885508f97076440f8d768f931c3438386be8f6b37c4283405f811a3c3404688730346017c41c478d82a207623c4c56d0bf51d4e2bb87528cbb1974676478380820f4c05d475d88c60d4a3a9c5570fc11d0687a80ba8e0b338c361856d10d91bde08680228dc703dc07781d8845f09c41178022899f05f426746cf8db2132a053c02f1826029a342c5fd08d9029e01780a68d071a3c0a646679ab60a1463e465d851a) (ReplayFast.packedGroup 6 0x14b6296884093f714b451a81e513f5046e0eb811b115128d62968841146900ae78b802a9623383c2fc8a97a28a0bba420c1ed10810a1e60d8c7f050e35824e9c0bd007e274a546c19b0259037e04480de885b10b464e44f1951a13c45b34a6399260a0463647f79b6a085a355c0c70d551b667c58215218913c65468a9709e22dfa2c8c7130b221b62099c1331ee22e7a126c24d0fed28f6436893a880f101c1c349438e5a129436247058c6a1c1245aca4d0c9e35f243dc5bf0d851eee795897e8bdb17b43dd45d58c2e298a2d5c72d0b55071606e81c484a3175412846f784061bda21cc43924351f8636c8942869714e41a544e784061f82208c2dd11690e7e5918b1709ce29f20c5c5f903160ca44b34347868e0e7a0c5c5f903162c4405a8966831717e40c5887b08220f642e78b1103e6361c0de8db107260a3c4a7838c882310444b3803f12fd1046134818b10f617e451e898914aa259c4bf8d7d22da2dcc0058131197a10448294b698936281a528ca5116d217ac5b54ac1958214e43d6496796f625fa43dc87b031617e41e78e0f075a0d6c4b34bb192fe36846be49678d5a259a43dca3d04d221ec588c13112fd21ee2fc83c91b1a0f3c0c5913d12b221ec2b38fd516e629364bf90531af921ee89e80072012262443d8a5512fe2934795487b90f63cca1a3c347162117f60e981d70bf923fe34a88fe8317062c51ec5f912b225fc09881f50a0a28f401f8b7b96f604ca51eca3d1af92eb67948b7b821a35f24bec9950e25062e4bf818b026106762e788b8831717e44bf8d7d12b2414c0c59003021a067439b84a91dfa1a6c41c8b7a833b095c0a28f271da1062e0868131095204cc0ce81a70a062dcc0a781d912fa43c20c4c18b03112e7e0848472973704241534277821a09da329ccf9194d09de829865304ed23fe47f82aa957b02944f7429d957a0a745c2ca111d96287255ecab31d962af25bdc21f1383083c134425184a22d4a2f9c5f313823f025bcc03f1f7e04ca5b9c20f1f712dc610c821b210d273e4e78cba92fb12a41a1897c96df443c659499b933632ea5b2cd8519252d862db856f07192d7643d82ca96b342ec10f4b5784363ee2526ca4d1ba52d561c48f99043d2d3e3808e9a831f0fe41fd870b031d2d167038e4f04a924b61a2861707f11b3e2a086ce913324b48778898967b20ec1fe4b359e7606da0c6c033005e2eca0c5c18d03152b067ef817915812cc68c28d8d055d1a160878684965f35546ad842b1a992c860d2819b1bf92c76006907c962322a41ff4b07a02a366c499439f804622a41cf4ae78b0e3e5a352c6a503692b260e885289587302460e836d1711063e0e885268123024402ec05d01bd06360c6818f17652586886828905022fba18ec31d0a25227e39086a6826b22146e1889f02690ef61de911e80a31cb4028451d8a3a25820d5c1ab0711137e5278884855f3a446e78f9884d709ac26f82ae95831eb47ef85410c812ade22d8e4e8f3f1e7c7c24a9183aa07440da406f812601ba547d0f9151e0da41b78b9e951f342c1b58baa9153035c4544a8b80b60ffa544cd651a1e0db45d64a8792fe400c6be4a8587fe035c7e04a63869a23ca527c1a7033a0762526ca331b9d17f604d85fc89ef34ec1b68ba2886b10d427b46538ca63cca500c45b082d20668b58a3889cb19343d6430f9032423a186c30d061d10a66e8903c861b0c342148441140110a618684291a350abe13584e5055d10d65268435086e337a526ccf50882335a501c7091405292e6e78a54861f35a41878d1d084635b227bccf119f610ec66c44df855e137c27b8a90947f05e42664a3394662d0251ec1bd1c5e400a519cecd110d280e3868711109517ce2e785f2940310ac688497f92fe19724ffc06f076d27a65818acf05aa2b0a4e9c1a30e81274654e8ea7159d273e64d842f196126ee4dd8c9293473ec426949719daa268a47ac00d200121860868d908fff27a456f45ab8d1e41fa0b6cf5912e1021e043816c87470e8c47a4149843e18d40a4449180d62e420a4c5bb02910afe2498491149d052613287ff029216ac2d983ad0e62099c319825b1692252449f80bd001e47bc646886105a105264e782650b26099c2de82bf196612ac7dc8adf159a27ac50a8af7156e01ac0a442bf857e2c524e7c7ff1de609944e6c2ef139724c464644c988ba13224e4c1a10a1d05461a2834d094d02ee05e80bb002605424e3c3fd126e036c1ab49c59c721eba376cadd1d962c8a375c6eb19a61bb4665487d8e3a21f23ffc21f0b761ffa072c1ed01c920967dc84a685170a2c6534815904a2fd440a8c02927b279c76589f291cf32dc4738c348fff1ffc49e91009387240417748ff83ae23fa4e0c09303b10d261a4887b10951eee7998ecd0f7526fe5e68bc719ba0f0466c486184ce001c428870d1e651a8e43086a2937b3004660493d843e16ec2de8ed8919727048b84581919615442c0893c882f193420b49bb990e0eec64b45e58bca08124a4c949193526e688f8c86936f2e440abc15717ed26d60d780bc934f46144d349b387aa02f24d7c323190d264e4c98c68935b171c3a249a98d2a0ab24d3cfb906a240e42c582ac934b186c06e825493473b242a842a98d2a0aa24d0c5690d5e1ad43fc45d98baa17646e645498a923e2a4cfc1b12029))))) (q (q (q (ReplayFast.packedGroup 6 0x219454187fb14ed09760928a6f14721f6440281e7023e29c424f869b212a44bc0a78dcf067229d481889e123ae2a0c12e8a7309fe2d04155425d8c020a4a092c11f233629c208fc11f024a27840728a6f181a180c6054125893a099c53f859d0c0629a440c825d14dd047e09289e104ce29fc2ce811e824b01ac0f280e514de04945358dc71c8229fc3ba825f1b2e050e6c98a68824b050c0728a6f024a0314605412581ca29bc0f2806b0fde03ac53f875f04be380c18e40e583ca01ac24e872322ea3a12018c5ff01ca29c40188a81024a29fc133860f0c22278453a8a69140e01ac0f288890ec61d7c3b988171c063904848857b14d629e40a1c2071f710496503812513c200c454085ff01ca29c452288590ece01ac0f287ef11120314612412580622a040728a710b3a17fc08f8a06806300c450383e50b26050c53f85ff023f098c53781e7004100c6503803114fa0f9c2508a79028211d40728a7113c201ac0f2811f14ea031e063888906761d7a08fca0713c207940728a7100d600c453e83e7094229e40a08a7707ca11d42c9814314fe17fc467861b0c2629a406280eb0ec61d7c3b387730fe6380c3a3885902b60dcc1b8823f047a021431385b5023e049418c85c70c7a0c1a1f3c3e50b26281c0a18a7f006229f40728a7107ce2784035844d0c3629a47ae83ec889b278453f8a751cd60fb67078a6e87cf00c453e870b1e990f9638587110d8a0f9c503803114fa03945388475094229e453b814121362a0c70a813107ca306c27a8a730f0240d44f08a7500d60794063876f02b50f9653b8a7914f613e48a483e487cf050c0188a7d07da128484d8a7714f2281c53f8a831c2a04c44cc8c1f0bc629cc27f8a7b22920f9a1f6ca0701ca29c470a813114ee124c60c4143806229f40728a710bfe099c307861113c229d453480c7140e01ac0f288890ebe200449a83ef14f20ce42509169039e44da018c5110062281a072c70b140e00c40a18a7701ca27847a6849f05ef13b453c426d8cfe1b2c17b40e584da29fc503803101ca29d42ff80c707da29e424f8c111c1e0ce453788b107dd0fb6503814304da113453f42f1818e079451c8c470fb21d9c40283ed01d109b653b8267140e00c430581430e22125413685c914e602f41788a830cbe18ac53c849f213e356c0e7878908de12fc3e3462b8f32304a2e4ca07006209b427f82f194f6281c018826d09aa050c2ff8a830e2e197c36582f114de07ec84f8a790cfe0bde20287ec85e32a0c13389e103ca0bc449882f684db050c50380310e163d4c2908a6f093e1e6453c4143950216fc5408711140e250c01840e5841a09b2041c1431ed900c653e808300622a02041ca7d0106307453f408389361e1c4f08f49105e03946cb80831ddd09b61f1826d14fa172407289e10f0e281a2e4ca81140e00c60188a7684db281c3078a7f14f209b4540844d13c229dc276c7990ead11360f2810084db183c30d8c0e841b0d0c60841018e3e432453b40e5940e079453a861b14d203143078a7f0bfe23442f5849b20ba29bc73c8e71105220bc2ca8e031b2e386c2bd924f01d6146404085c7004e01340548fb30eaa367c39c9139041a09b43a6408396d207b40728889004e031c39085ff11a2428c78d88290106380c40083ef009e281c2f58a6f0a3202a43aa8d9f0e7204ec2268101090911362ff87c504ae0c762bd8a6881cb365c417905d140d00c634f848f006229c43c389e10c5601ac53f860f14ea261c541403186b6123c0f485110bfe23446148a7f04ce183c30889e114ea29a454184ed018e1c6c0728803063a402c78d8829009e009c701857b1da6308c32c85c90cae1d1c70a913900621132614c48f0d3e18ac4f087878f0e309e2478a768f0f098c51a475784c629ba315c1e90e4a17fc4688f491cf220a441788351c0620046cb88550c5615540a18a690c3629d48058f1b20623bbc03483b901060e5c3ab80a8828715540f480c50af6386c92780eb009a15e42e38027010201ac2d1883f1b3e1ce489c8f1f02861e1a612ca690c3629d2611c711249930762f58c1384ca29ba608c70b0e22127c83a4c0fa102478413445198a3230361328a7e8a33098c54189e109de1c6c0f68519105e21541818c0b84ae29a2203c40707192a568758cb294af12fc7ef497d952a25f2114c5c704511ee652b87b890b71ee442d8e82876b343467f83b51a11301e1dd92409807363c6508cbf08463312600c5011e9d2ffe1fc83ff03ae17ca437c02910dd2ff60d8903a95173e6454582168237075408d4bf9942a12645794bf581661b8a5f9c59d12512d6e585859d161929265ad849d14912cce3818b3297e3180c7434bef8cf21162285c50b04d6339a5f5d13d20122d725f4c355093e0d625f0c4b70b0f1bfc86840c18b0e030227cc4e109f229ea494c92915b52f7e8698ad888bf12a487e84ae8227117c0894bdb9f262b724eec579041910de21084371aa5237646e89dc97b322441ab4bd386a60d440049156979b2fdc64d843119612dfe8b18dd289db2dfc27684eb15052f1e031837b043d2e7e6478c99085e321a5bfcb2309f229f25bdc571236d2d762008b5c96d7151c8014b6799420c945fe4b17940611ca188cf77062128d67658a6e91931c3438388c8908316748b5439f9e8e0e7a370c6210dc1) (q (ReplayFast.packedGroup 6 0x41e30b83f9069e1ea44969107125a14d430b87a907f217241998be30b0606d41a6858b0a822c7408383170c2e0fe41a6858307fa15040a887511c4e471c2588826820f1cb408341b59b1a179430b83fd01ae0fe41a6834f0f5224b429f853504c206d488385c98a6a0cd41ed41b58a7e14d42fa8535125a0cd430b83f9125a1ea41a7858b030618dc883861707f2163c6c6892d0f520d3c1a683fd03aa07440eb80d70bca099429a853f0a8215142c589a904c20f642e48a410cda18442818981036a06c415e8628836b3c740da46118a1237c417587ba84c3019419c83331bba17ec5f1861104ca29744f58acd15420984579461193d62bdc56f8af315ea07b43fa460b9f9a326a2f2c6170f520ff46c681d10b922efc70782688b93185c1fc834d125a12aa2cfc039233906260c4801c8afb374c2738fb88a9b1cac463442b8856194c666442b885632fc2178ca0885733e42158c9c8a3714548a18c98837f1c243868711037d146627584ef1f9913e60d789b289db1bac64c8c930dd2325a1a0c34112122c8a274c79b081509be368826f1e1112e62b3913d0972170225dc70b0e2218bc41c42c58056106a13bc17704ee0b12128c3f904a20fea120c241043d12e635d86b3107102560e98094893b042c546449397260a145c6448180fa0e32226c40102fe3b521f6c5c71bc6376a0f0c1dd03c228421f3d02112fd0c7e017831e87cb1cbc92d438f8282077427180a1024618b21b9c3d506e31e247d485cb1c420d9e2b688e306b90cee07d8f43151d0c767488f2f15150c6e5428fdc8407280c23540cd821a080c06681a51b4108ae00c800b0456035218cc571202d0c1e3ce8e9080ff00f402c837900fd0bde2b7884e85e3156476383670901013e2ac8367009e21ba14dc77d07aa3be2149c3cf0bf10976078854c841b437c3a287910a5e167a054c0811b3a1d644248f8301520b6414d41bf8e260d7477d81be8397417424d906e838f180c5bb418794aa12a465941718abe17920adc1551f7e09f20aacb350379050e1348125848e087a089c11303b1047e30082f082032af457740ff8ea20c32074c51b14a1033e106825c814305ac72140858c22436a041c21b02910076503801d14fa07a4541871b010a29fc06789e10142422c041883504ae1f6c537893122a5020e00e8a7d03d2021453f80cf13c2422c41788551b2e20a4701883501d22a0c38d88d114d2180c0418e7081d3007453e808514fe2a0c38d849b20ba20b4414882f106a219442a87db147229bc0748a6b0d02420c35382570dc23db453440e9803a29f40428a7f019e278482e88350fb628e45378519105e365c4148e03093607a4148825714d2050c3018e1b0af60314738806908161e7c07440cf84c629bc541801d14fa29dc4988ee0814300746138a7c80431c6c0c38021019d02160428a8101fe29e400e826713c229f4541871b03d216e453887af00d620bc6cb82670142278207fc01d14fa120c1328a348143096c0a1408584ca29bc00e85eb14f900c641781c91cf900860e481c702a9007600e89e104c6021200ec085181a00c4538806b003a29e424380850eca0b3c0b88a69018a07940108657028203ac3af87610ece0cec42e885914ea2a0c1818a73206a29dc7128a7a806302140f28021003a29e401891e10142040454040a18e6a473433740858042195c0b88a69003a29e40a08a6f05262a040ad89e1024a0214538806b16c61dd46cb87dc810b29bc00e8a790042195c1498a8102b62784042880d0e3a2a0a042c01d14f2008432b8a6f05262a042528125010a079c0a087d50ee6205c74b845900ca0ce42df838a810b05c4534801d14f2008432b82931502056c4f080c503ce050446886fb0e061a1c344880d0faa1f643e887730396380c2bd823d010a047c0f3814111863a5c07f806700d2028478f429383ce1224435415b84ce29fc00e8a79210229c4243801d14f2050470a80168043056c4f081e5003a29e40108a8114ee1e6453782650203040453f415b80422a0453b801d05ed00860ad89e1004200741338a7f14f229dc23e826314de079c51c8e771d2d00860ad89e1210229c41318a6f03ce05c4534826714fe180c396801d14f229dc23e814114721f5440b80210b260d9c5f786be82b7056c252887a84bf1afc31d868b0d1a05ba0adca7702e229a400e8a7914e201ac06281e508fa050407587630ee638540ad4181818a180c3f74171803a29e412b8a6f02e21e6453b417182e22a04252801d14f229dc70a813108fa2fea0b8c01d14f229c4243825913c2095c537814116c61dcc3ea854304b629fa092c01d14f2047e23e8a76803b047c540801d14e21a3c0c0401d823e2a0400e91f513c100760928a7f023e2a04250868f0e5a00c489b8e0f0a421dfc0e88a6f09aa100c389801d0d92130453a8a7b07fa0e3c25c88230fb628e2092c11f1502233c018826713c21284347872d1c1e14843bf8a6f09aa100c38986c9098229ec0928a6d02e212ec4118a830fb613a2092c31b1c4d047e0928a7f0e62047c538849f1e9a27840f2803104ba29d47078a6f0e460bec3ec8805024a29fc12f83391d4e096c534425f823e29c424f8e0f14de049453f87230062097453a857d00ca16f41c5425d893e0d0c4458ac907fd049612e8a6b0d0204945378a390faa) (ReplayFast.packedGroup 6 0x2c222e0c0830b81109621b8d4f084a3582334c08304d10f1e02083c6833f1b5c0cf44c38db636fa06ac8f51b8a03521d4c7af173a1ea4198832f0752130c0068539168d191e5d98c09077e307a31cc35b064518ce31886370a9518a60f987dc8b7b04c461045bb8cd230822d9c6af0ba61fea2c0c127025228222becfb9042a15f20f5c1eb03ca284226fc141212d1246041821e818f05040f2806b018d0f4636d8e2684a7106c7dc8dee80ab15043238253042d014e029805509bd0c6e58f904f15b10b6e05a80af05b5037e8c687f7043d016e02d80de85b71bec01142bf9a9606dc78e805310e508d6683921b1f99020e31485b30b7a0c6c2dd8267000e08d476c8a41057e1cc42948521039e074427f80830c6636ac1e18581001200341fe8547083a0b6a15fcb15057e292211ac491010616f41e886290b660c6c31a832f1b560f0c00586390b8608d45ca8cc68c73187c6ac874517b9124610e82650b7a0c6c1339191092118a61d6862886370c6c041458b80522cea18dc31b0c6618e41328dbd0b761f8474a88d70b151f862de91c0892324f4497849117091d5e133800705ce1d5c82546c992623ccc16840f39a9600e48838b3701e637f21dac6c907691eee1df8fcc8f131f847f04751811a3c8234ec47514951a2e23a912f1db118a618d80828c3336647a4459784ce001c41544c9a3721eea24bc23b092e1862263c92b0ea222da1d2c03d1b450c6e2de8f8c86131bdc40f41b780aa3c720b6c6651251044e56f8bf91231024e666828518d901be23a86c31db100460b6826704c2173c4938011098e46443c4859f0d8623b454a401394aa32ca008c4c704ce05b42cf8631000e0df418d809302f2004c77b83a107fe07440db80111eb20c22009c5cf04ce249c31883a702da167c1be831b0126131c03780190026002c0898789000e18dc2cb81cf0c5213241d246298032004c00584c91bce133a2cbc179232606da1d2c4cf0f9212a2089c95f0e624624089409384ce05b41be895f098e173c318800704ca024c0e881fd07fe1cc4089c68b0749024e03b85cf00f623ec175837d12be3ea431488c11eb204640498112898f131c2a6c26505dd131e0d885cf0f123d8a152ce0f05dd05b613085cf0bf6249c7d78fa90f120e241c6814900c615340b684c7054a060c2628e1d057a14340d88c80854b052423087fd0d3a0fcc15281d90342165a2a6c25b0a9905b6132816d10073c14177416d8b9e0984493838d08be09842e78927071218dc132838d09520d0c230816d05cd1a2e7a9903f0a42127c48782ea8c532ffc7ee441f929e3e5a19dc0a5003902ee31a80bb0ada099c003880319c6389c38292090d161a3434785cf0bde02f47df880d083e20647c8833b232a18a46ee838c8677482c7ea833b122e209a40cc80319c61a3c3458267000e1c142f78fbf0176389c2e780bd101a107c90584b0901b05e44d14803817615b433a80bb0d62088e3238182833f067c17540bb8c6218d43958267044602ec12f864f1f7e1afc348827a8447096c3958267118e097c11140bb8c6a1f2431a86310e56099c0c1868b0d1a05bc347918d043e00e405d8d7c8ff715a48c085508feb2bb44fc806b14451fce31a85f88fdf436c3f6c35d204516e6280817903ea06da260c05500a6375a22ec64d09ca38c422e84c10e2504ae250872d02550a96152814885e70bcc2dc90ea8eeb1dd461d47e38e5a3a2a3e5cf370f951f760bb82e303711eee79782688f5f2e743d48ff506611ea65ce80051aa117ce42f85f3076d1e7e2a190a92061058603581e5105a20bc3b98d9702c207243ac479b8222008a3c3c49f1e99092612482688eff38b41ee4121824230123bec1071f2e48ba3bacbb5077e30fa3b7c36f1f3d080610082411d6640623b3c9b71965080610086710bb21ad42da9181048a40623b1cc8719222e3c22b8c8e8d67110c35947619442167450f475f96b62b8a3acc1e51d710b4e00e82d317b51d5e38687e28eab2d2c2ce8b3286cf338c1b3893a8ea316fc26b474d8ce2308239ccf1d17251bee0068271103d0e761ce8b3c8dd710ec21e8c208da33e646e78e4e8d93301c69e83af1abd094679791ef04a10f1e1e3919c8d67110461043979efa3edc24483968d4f07948b78b628aff15fc84d410182020072274c57909d11a1e78088c28c5b0f0c31646818d02227a329c1e717e118be22d862e8c7b0ee46ef462f92d600648d845778c0608fa000c5770b4625cc41f800120b1168e2bb83630b4518b61d487e7001600344b74093812622a41d3455da3fa373c13d434b8a8e0d2a04ac1d50129155e2ae8d4089c7155c88140a189c60282041c21d010518ae4fd852d8a2214b2126c05b04990d3e133834e8c5320ec4e34627a3662c1a264c4c9114d187620089708697153c1a54617a23e2ee2308c39b0f510b5e24782d68bcb269c78b403180623ad21a6d02f1c5a0d3480745cba02a25fa1a7c34f204a098c2e4c1310b170bbc4bf4545940621b4256434f84b20d3c0058f24869f07c481285d1069e42945a9919319010d3e8128966869b002c8af43178b96187216dc46f08da162c1aa415983ce0b6c5eb815884c315bc4854033805200cc5c441b586de2e8a083c1070a7e14d42fa81b50c2e0fe42c185450a8214fc29a8675147905462ac85651a15))) (q (ReplayFast.packedGroup 6 0x81c1cd42098412098c56c420981a22c7c0af85eb1649057e0688209163e2ba40af8b26841316fc58580d1163e123c26b872f164e2b6416e831a81a30344104868f128608242df80d08413034424f8b0b164a125465940d181a20824250820b16162c9c592865f15d203840358671024e30847d287388413383c068cad9164e2c2c16e84b5164e1c740f382f90faa1f4c432885d01a208241f68b250e5a300458c92590cae04aa1f6c4b7092a161a104c0d1164e1c740f382f90fa621743ea886508ea12845f08b2481a312d4593871d03ce0be43e88e030faa21940fa891d09c213d458c8af502f240d41048aff164a125432f90d10d5210cc37f867b0cfa2afc43e814f0aaa07641f68ed3155a03444fa9145093e0394574439b8af62ab2105c26313e9063e19d8af48237011408d4097831e173c797820b117217e41c4904307360f2403b807b1ec61bdc1348f53012d063e10583f90c2615fc45c85f921360e140c78e5b1ec5063e1fc871107f6075c0e88f0b031e0f6447084a908e62d04640420b8ade082c86d83f88aff001c4ac857f0315214e43686c48eff15ec783823c8143028437f847c874714fc1d146cf8b7e2672212c425165d1a1600c868484bf426c12f434d869a1dfa283cac1147d137e382899887430e8428342d595362ac416a8a9c83032bd44f58adf1542060457b4487856a04c223ec47d09bd031e24380c68d27157c6ed454f8a9e1b3a1a5c693069502161bc80848b1700dc2c54095839a025228dc6710a35133683384cc8dc3188c370438f88fa0e3a428c059178d1b3e29c86ce907f42c44bf483b8c860a841c3464585fe02fc6c8827d0c6214e486d42238c8a088a41cd181235906ee7cb8e91029106e60dd81b9232a467a415c5e309ea259474346a789de349a0e4c06b12820724353415ba006056a411c4a500a1206612b8216901b1f9c3f9ce5d0fd715c47f586148fcf3d8c02187e19fda264a3eec49f00a116362b788e30306099412d858d0ade238c40487e70012085c150904a8ef317e431b86310ade099412d8ff90fce0024005803d1e4a12442fd8fa91f5e173410b84e7231a19b4825897e8ee72b3457b8af115de1e6450a4189837a06223acc08d21e51c8e191843d996610f45fb44c180721d4481384c103311bd619c903114a505960b28e5e8d83180c46d468da3023f2227dc72d09f50aae386889510c20aaa0fdc73503f6149e72d8526826b43c409a45a9806e00bc5e745178d1a16a428b44cfa07a221426743fd806e00bc5e840978682024a011c8a90046025c1fe4677826207c48c9425f8e56097a2cbc5710c96165a26dc72b0ce1126605d84ae85db1ac435b87f8812f025c0ec41c78e26389c4c686c082c31a44431415f8e3607a424c851102be19dc0b0801d04c6095c13281c713ea16744fb872f017e279416b89ee82bf1c6c0b081e90932144437a9179127a057c56685e31316096454e415f893207a48458829100220b43b991790cee007438d835b0e462b5426d891502be0bb4856806515a62acc81689a716fd1c8e0bc850311663d6c08e82e7090a1de437e81c91e1e2b3a37ac6f515b2099c4f346f590fe1bd20b0c49902c241ea37ac9ef04ce2c2a2ded0bd0b791af65868b091572418c50b464d8e461c7c56c46418e2e423437a44218d9a214c37942439a4240ca118cbc919d23cfc626420d8abe08320ccc4011c6602340cc81a30dee008c11882431b610e6621083988b5f451435645838b0617022c4c9a120450c5e2c4831684570064115827c83570e240d58f988a53180c54e433f97ee160419f4523948232ca286d125196512d685e842d82622fda192cb67064a10b2104c4a1041111be29f85370b810f566dc8758838f278c4f981c713e90e1e38982bd1b210a4e0d7897e81b306a43a0409ba3aa0dd4002832f0a6a0cc4004835708b63dac60b828d1aa5021619985351f2d0146028809b177e0e1c03d81f50c621cc4042800701b217c42f787050cde2ec206cc05101362efc0fd807b03ea07340428bb11f5e15b44048b5d01ab0b4c646409b80a20e1c0428765043201dc03d826901b20a4c1c280d50bf244f41e48d8d06b216ac04d40d5870e001c290916720761c2c0c580d50bf244f44ac895685270e1c02880851b5a459c04dd0230315021604280511b5a03640428e0f013617e45df81f505d600440e891bb0c621cc47d783851faa143475284651be1026e7078a96810b4644588405181b20e2c5b0838d00a246441e78bbf03a21cc43f5825b04c246ec326849080a3383c1c38269010a0e1c1058e0f04d2363400383d500a20a4c290852320763e443848707039a07442fc9009227a0bac320809b06522d141668b4112650f561c3820b1c1e09a46c680d9201244f481185ab168901461c3820b1b1a001c06c818b0e5a014425a86bd112217445a2438781b201f41c691d7079e3be206cc6350fe6383c8a280d900fa3d348eb908103f21c241e783d509fe0e1c88d85af0582408c2378b41080f0bbc6be40d98fe6451470786350ace40242fa81c30b9e1f741e784ff04d21bec6c680d90b7e08740ea81d103ae101c811852903161c24175891308dd1f7631a85670bea402470785230f5f074437dc26904360faa326ce4f08ca1b4220bc845140621421b2c4170c9a23ba1a0c34106ca) (q (ReplayFast.packedGroup 6 0xe4c33a864903de05348ee8e5b203a474433583df098e209a0a6c34b0b2619a40e381c5029907be1a5920a838f18ac23b8cb28167021c00385d90b6a19241a586b50d5e071c12285bf04d22654075800b0726459446e408781660874036825904c6060435a834b0ad2175c0438f4d205a2d3465c40b380da07a4288825904c61ad42c980b30802131c0f78b770bfe180c6e686db05a902ce0f885ad04c61abc35a85691fd602cc1c9860703360b9c4be86d6816701b410e80b283df14440f741f1843a01b4131834b010d07be2638b77209e14a2059c34b0ecd021e177893102621fa2036c593045a021c1318259014201b44918a1110b6282a036c34b0b7e08b404382630b26087412c80a101c2086c0c080b3147628b4245806c816707bc0598a270c06291c5bb40b383de02cc7f48603141502ce0f781f109aa13bc50a902d01660d441678e2f1249021e00385ad0b7e060435786b5010e174c2d985b50c9635ec30a8b7b1cb64074098839323a219aa043c22d143e086c10e85bf0d5e1ad41a5859305ca22f4043864b1af618541c9897c85cb08b450f82e5043608742df818106962764036cba7187a35642f0806c810f14444958e71174e30f462b8d37009a00a404342e5845a14442df834b14b632ca116c2e5143a16b41a585692426383c9059137000e073411682e91fd61b5a116c6b504590d4638e82f90fae21543dc8da50c022892172ca1d05ca03843b2834b06a217643d7913686a310042da864b1af50b961a5921313a908b6003866905ca091411687fa864b0c945fb434b8d7219c2109cc9b1952084c61a40ff81fe0c340878438863713a42bd40eb896a27bc187831b069602848ee82e30e4a0d6c50b81e50e5e1a7c12b82e1154a180c06284c7131639c47a48555161e2b145828829105e1b3470188371b2e15ec34484e901d50d2e1878b0886370c3c58480a1061e260c50b81e504ae2a9457180c500d62712187cb0f061e1cbc74a89ef01422bbc8f08a1715c6095c55280c507aa0c0a187ca171c2a10b2179c4a719650b862df88aa858f27dc4ea879913e1050622d814085831bac90d42b580a212940c542ad80b22f62090c2e1024108e62b583770b0508c6406808308ea3bd4406808308ea0e341c2807720d60bcc3e088232351082e15e82e68413090c2de41f78e5e214a0cec6d90a91064e07a87508303020c2c4417b823a16e20b5c1e7061e3f12052c16b014a064c778877b0df2206c25e405380a63c720aac5370a8e173c49b40ef875a27fa066c1811429030658e8f1d16423ce2058c72f231502b613180cd00fa3be413380c11f220e2424080ad016214f489e8155043e214412c80ef01ee05ea0aacef904ce055481180c101660bac1698bf50cb90306104826702aa408c4ac913d1df2033403e91c304c6096410581f709020e241ec819d0b9e0304254873708c21c4c5aa8a870556228a0fbc20b1df2082413380cd069e15bc0e1832904c60eb403e80e103ee0b44118420b80fa3be41318caf0412099c1a7820b0ade0ca40e181f717d5082e03e8ef904b2098c8e1820904ce0554811913d019a12041c483d9033a0304254845f0e6e0d0c2308f590e2632f45aa800b112a259a104c26702aa408c77c83ad06b60f3c121896883bb2e7c4d7419d80fa1f740fc82c082ab208c77c80cd00fa098c0ce909b02aa07742b7821f16e240b43db8611073e0bbc5b241dd80fa067406687c904c63be41a781dd07120f3c194896703ef0bbc8258fed11350776133853d12b217d42e7899100fa067406681551c9e087a0cec2671331063e194834b19dd055625186c2819b0774066826305cd03360ee826700fa12ec2b381c31172063c0ce89590bf20d3c13182ef058e07c405981f7079e0ca4066815483ef02cc1ec81b11ec5077625d826700fa159c0e188b9031e0d3c0ee8beb1e6632bc1318875126219720eec4bb04ce22e40c78959150d063e2e685471b9a38820a0c35106a615048cb40d18f2a437a063c10d1e5102860688b13143e031c0c28b0b01422b6448f88968143031c50f8b0b02460614050813104c627d405e818f1765031e5938a1f03ee2b6458580a115ea03445898141018e2ba437881e50415031e0ee8a1f018e2c94585812701a22c4c7ff8b1f12b6129465941dd8142077457a41f7943e03445898141164e1c74585895b024e1a1a063c0d11626287c0fb8b2701422bd406381dd89ea2c2a063c01d018e2c7c59380d11626287c244867f0eca0b3c1718ac70cc21b3432040c7964e1c8450f80d1162612240508af5135620b443290688143028458f8b2701a22c4c50f81411ffa2c2a050c0c715d22c9c0ee8b25056a47848b3801d17be2b6427f80a1163107765938a1f01a22c4c0ee8ad90e6a3d4c74a84d509fe2c2c00e8b190246101432f90d483bb034458981dd143d07de56c81dd8f322c2a063c0c7143e034458982b5164a3b9c45f8ad8818f2c9c50f80d1162600740fb8ad917be3b9c59280a1163240d43c080c681431c7450f81dd05f21f643e787d5102e034458980a1161507de0fb8b1904122c2a0fbca1f01a22c4c0fb9035018f27d40638afe8413287c0688b130d960e3c035820a82bf0e744aa40d1943e034458f815f164a41744148e03041227d40f48b27161608e47478abf0cf21c0c0a782ad16e6) (ReplayFast.packedGroup 6 0x193c0b7884501aa042434a89a910c6074c0e781d70b9602bc35241098be217bc31a86310c6e099c00383910a9601dc32780eba0a63d8a06ac2ef05ce3bcc15e8891130901de02b80ad029201ec03b85ef0be2099c0038635072218dc318854b04ca0aa407583850212154406a82ef05ce105c48040d5889a0352084c5ef0be2099c0038635072202b415486370c62152c45a863101d618d405688f300ae0e142f785f104ce001c1c88265138503ae2f785f104ce001c31a8391015a0aa402b81490c620df40288cb301d6211452a40eb80f601dc2f785f104ce001c31a83910c6e18c42a5826504b6154406a844d069223dc3ab40d585ce22d2056c5ef0be2099c0038635072218dc318854b00ae099412d821907122d541d5858f11ee139c3ab8d7c80af18d405685ef04ce001c382882300ae0f4c1e78109031102b60758057033a0e0406a83cf015a32320cec05707a60f3c13085ef04ce001c02881bd0dfa32344bf826505a63a4c6c585070daa33ba02bc635073a097c02b838101aa09941e7880280af0ca41e782610bde17c4133800700a21c140de86fd00ae0e6403b819d120906f631a85ef0be2099c318863701aa0e041bc800704320d94101801281ab015c13281bc80af0f3c13086fd04ca015c17580d480af0f3c13086fd00ae0dd431886370a9e18d42f88a3f101e15f4209827f073106f61dc80eb04b618dc318805706ea0ca41e983cf04c2020c2f785f104ce001c407884b037a08cc2fe8b1723062d047188c80837b06f46c58b17230638c21dcc3cf073e0bbc4988ce680af020c13083290be2099c00383d30bde015c10f43ab84b63e6431886370af90e9e5f48ec303a246ea1cec56f1fd60e6202bc6370c62015c1c5858f04b6154410b864f1ba623dc47f4399873a32041cc8998873b0e644cc8d7d062a00aa1ccc6310c6e1a344c9439189b228f21c7c267227a17e43db8f4286ef32dc6548363196504ee09d813d0e8502ce1d6806506de0ddc04d80b30c5a1ea21bbc3ad0f8e18b40028d4c869b0c54853911e864f326c15acb49223d0a960708bbb014e32b2126c88f06d6124a111c009093907fe52e84ad1965077e20882dd169d06fe157846b1b9e11b434b81d31aed0646393864d15b5063e5ab84aa831714d45ac417d8ac201b468f413392f21a44036884c825f0b8c13b410f89b2266a056c0ad056a3d4c782893082130dd42b78e6109b202b420080430212062c2f784a9140604ca084c2611ff61f242d384cb0211042e0158c9b018e35ea084c341196903ae2b7866d0446408a068c26301d5015601580551935029607a84c080ab2dec4cd402b993600ac05280c7132607fc02185711fd606fc33886b702623ca424e83931f4a0694084881f00aa19d2052cc9b00560294659405780ae018c1c540a5814a1a7c33880a508ea086c5b740a5814a042c1ad8b7b08ea0342085c0a506b6042c5bd847503fe010c198806f148204bc5fe810f0d0a189c598870907861482097c475025e2ff4037410b8ad616142e040d184361b0a052c0d104320644052847514aa2ff415240a583fe11d402180a5236e39847ce8377068605f46d0812f1b364054084810b0da2063c12091f3071d05f673084750b5d02960ff867108ea010c2b580a507161a14198806f228a04ba052c56b03fe11d4167804300c61ab45fe8da11b3640543138dd30e121c341268aeb0a421354707853700860c9c1a183a702fa2c6c57b801d13ee2b6c58083910149064623a81ff03222dec036838b1c4e169c72e80430262396c7598f29099e0e4c0d683dd1e5a0fcc1d5419188ea1b3c36140d188ea07fc02187e103de19c2015cc9b03220e6401586a1073a077c23a85a713260d34212901d196232d45dd8cb90c7e0342015c1df08ea00ac5b7899307720d346b043b983be00ac2d3843708ea1b0c586439d83be11d40158ffb0d862dbc13085a7084a13346588cb516ea32b21ccc02b196d0d36021840c83bf169c5bd835b00863fb423a802b1cb60e641bc821e8323326c1ce802b07722dec6b2901d16f646dc2a98f6b075a23646b38537059e04745f2819118be077c15c899283bf0d344cf82368323437c3c988490f2e1d6c3c787a5005e171c0cb80811f06089c7c289530d260384366823b03be05a430f862304d20644075875e877332cc015853a81a303442ad439d9936031c32b8992873330d46598cb1196a31a41cc8ca88473414c4c9402b873a01b472d8dbd0d9e08e40158a551c1e40ec177402b8056264a1cecdbd19650bd617a87d510ca10ca1cdd09b231613921c7c25705d50d4e056818a86a3099c05042e9925224bc3aa8ad72242210449442e5969223b42b386351bf63752162c8c90ada1fba147c46f051d0b062b7884f172105061ba8140849b087c12c8f98848b32cc5fb8427087e330a116c1270b7507c62e88705201107be75984de838f071c5d6897e838f071c13181ef0eca04c40f981f11afa262434e82c50caa106c51982530d16119c12687ca83e3232c6f78d7c83df067c36141c7a4360b04687843f1811067e0cf806d12fd067e8ee8130829b176c1f540b397aa34b41dc8d228037006c046808b0112067a036c06d0ce1021e4a4808f169101b604180a100da08741a58767010e26342ff80b30b5a16fc0c086af0d6a0d2c2b48b7b0262)))) (q (q (ReplayFast.packedGroup 6 0xec37b899280a70044042922f0c1e099c00386371ec620e428b854a802302141338007002218d4029856d00ae1c142f791af00ae02ec008863504ce001c029856d010a037c34f898f0e0a17bc2e78077066616a464d8ae115be2b941d98963067a25ca02bc63300a7004431a808500a60e1400886350d86037c5b78aea80a7004431a86c316de037c3bc805715d5004603b82f704ce004405b80d900a618c431b805706e211745dd89cf020206c44cd40d980ee18dc31882191ec6020c0428371230238843588882816f0044133837309f23d8a008c07701060bdc64d80df010a187c00883cd196e32a465a8cad006e0ebc3a94011816e01dc13380df1e0a099406c80ef05ee326c041861f0432239c1db801119aa17b416840ef85ee11d40328d4b01de2cfc59c89fd165a1ca480540d99e0a01dc17b8083010a099c00385f10bde015c31b8631043203646a585450b2232f206cc057093102de03b826701b202f401c80b700ae352a06cc26501b201dc132821901f60bdc2d4808302a2326c06f80651f8e0edc190801d0fbe367c50a8acd02b204fc09e8cb713ba30d207dc07705ee326c0418085075a0d3206fc077010a037c04182f7214d037e31a808501f615bc1ad833500ef01dc04280830d3102be3b78ba106c62eaa03bc10908ea02bc06f805704ca18dc18a805507a60f3c0c482cf00ee2442084c0af01be015c18a805501a9037e3bc80ae81ab1d9c50940af829218dc31884d9015b3d8c4c9899b021a20ea042c085015a15bc1ba884f021102b604184d9015e021406f814900b20df4318863704ca0d5406a8faf108e3a5405689ca81bf136405780850b1e018c3fe91851c9e2adc5f4805708c63ea412d86310c6e09940c18f990f3a037c4bf826713a6400c1c987b501de10ac5774109815e46144d3814922ba0024006889d073102be0578219010a02bc041837d0c1e18dc06a8109022e021402c837d06ae15047e441178f9212aa084c6371f720424042860f015e0354041826700b2468c38681170d1a1afa08bc54b0c863202084c085015e099c1be8b1c81ab0df43898461055902be041821f010a02bc74884610b1e41941b080830c1e096c31b82650756060c7cc92110a7217c42b7856d06ce035417788950dbe25348de40d592fe163c83283610c1e0aac06a8c4f228503565c381dc815f18dc13280af01aa015c47180d98ada172206ac267010a183c02b8375068605241bd826504b63e64057870d06ce238c2b68fa9115a03548dd81d103ae036406fc89505cd03660dc897f136a37543b940d580ae02bc471856d0022266a057c08506ea052412d8f990c1e37fc13280571f521c4c15080af0ada03540088d7c81ab46ec0ea82cd20962a1a057c08506ea052412d8f990c1e1c4c150837b1bfe015c2fd85cf2376075416683431dee037c1328267000e19bc05784a9080e3ea44a68a0101aa0a6c14940d5823606c454340af810a015c2fd85cf06860d1477b83a70951021608480af01aa099c02b8631033a06ec07f8faf000e18dc0428a91237620e44cd40858376042406a826700ae18c40ce80ff1f523ebc06c8051000e06f429b856d0e0a021207fd1951f5502160428117040603fc52a816e84070fcc0d38db10742107a0dec10901aa067477b8267000e06ec01d887100ae3ea47d780d900a202bc2fd88e30b9e0e8c8dd87891bba12c46c341bb81aa067408480d900ae02bc31a826716c20e342fd8261074646ec3c18a911ff6361a0cec0d500ae3ebc06c819c8213036406a80571f5e04240cece4f06b20164248410981aa015c7d7863100a202bc31a863702122d841c682651012238c13091bb03aa187475182d30a15042606a80571f52099c05e80d900a202bc31a8085033a389c471856d037a04220cec0d500ae03640428fa900a202bc1338007033a14dc2b68705037606f628780ff04ca0b7a0ddc05704ce02f4028863502131fc4278850f0211067606a805701b2021431b8faf04ce02f4318805106b602bc31a861f101217ec2e783a3237607540e881d70432187418082d3129e445c700826b0be630e41fe8cd923f633da084c43502022f2a06cc0af01aa015c7d48635131e38844cd40d5815e099c00386310c6e0354084819d0bde1c1406c419d81aa3a4431a819d11d6087a0cec0d51f5e06ea0b7c93915dd042629a856f0375035605780d51f72042429c856d149904263188637015e18d44c780d98cde266a06ac25b015e461415783071bfe28ca057c0af01aa01ec1bc80570c6a099c00380111f5204240b7898f1f720364234888d033a17f412d8233030506767d48267017a0a6c51f8183082a388415e899281b302bc06a807b00ae099c0ce80d90179067631a816f131e035402b8011015e0de40288dd5152905be06a80571f5e0044057807b06f201641338359237607440eb87411baa08c465941179baa045c6594109843202ba06ac6370a9a441405780d50c6a263c31b8a650a9601ba06ac6350c6e02bc02c8bd91fb63e5c713877d1f5e0f2429081fe815f096c06a8635043e3a4405782ae81ab18d41c6849100ae1632057c4650c6e4614307826504b61c4c1058306815b1c1c03b863500ae097c037c4af00de32ca03bce9505dd015e2f785f104ce001c31a83910c6e18c42a5805704ca02b40a4807b00ee) (q (ReplayFast.packedGroup 6 0x87465b403f80fa08741a88cb704c63b645f9403d807e03d401e403f80fa2b2c08e807d04ce2d4401f915b142500fe03e90ca807b01f401e8bf704ce00fc57488fd15962bac0c8817300fa284c0f382f90faa1ef414b8ae5043209747dc8139156a0a0c820403f80fa0cfa01ec07501f20b3c01e807d007d00b601b8315172200f403e805501f203d403a8263005a323401fc76b124100b61678b9100fa00dc1318259062a015407a818d177608741a880e1196e2fdc01f832b0f2e1d6c204802d195a32d41e183a51ec500fe5098a9f0ca62b2a01bcb9101ea2eec64d8471006e01e43f08f62806f086413380f51776087465b8c351972408c34f831e806708bc40f402f82c23bea012c03f0331006e04c8efe801f44a42178447182d00160418cb704b6003c042810b001e021464d80db001e2eec077801b07820eb430f8559010a401c3c988490c7a1e4439f878f0f4a326c0178077006605c401b8f83208e1b340128ba3175218b45d2830b02060a64064800506b640442d0852b0ae615d438b8f88804b187c178802506de0d6c007801b075a021464d805b013632a202dc3ad2392196a012c00f004900de1d6800f010a326c02d80770c3e2e2c1788c510136315c1b780248067003c5dd80ef0782021400885930ab2016c80387910e7e326c03b861f0a5e171c2d08b8b18b20d6c17880b28037003c5dd80850ab2016c80387910e7e1e4c4248c9b00ee03bc30f8745041a376c2f481010a5e1a7c5c585a105e20dbc6288c5701360f0c62c86e90ce2317a007c0910036326c7e782670b2600dc019861f01de1e4c424855700b6023c1dd80d71936164c27b847f06da003c1448b96811f3f3c3c98849223e1a4c5d74033806e006c64d805b01de099c30f8fcf0f262124052870b011e03fc1d68fcd0d2600cc2218c58811f02943988715013a019400d8c9b0c3e3f3c3c8873f01de1e4c424855704ce02dc0478aab1562278c28c86aa811f03bc2ac82670c3e023a05bcaa313da2bf458180c50a323c8a052c59300ca006c64d861f1f9e1e4439f826500221564133863b1b5e17fc0528aa3159e27b4159901106b6299485340a58b26004431d85ff0036326c30f8fcf0f221cfc27180ef0f2621242ab8065013a156413383e9100e1da407389e3011f44ec3c2869320220eb41ad8fbc806f006c64d805b01de164c133861f1f9e1e4c4248037011e447c349835b175e0afc5f6408f9936004413383ad07760ed48d08c1a806f006c64d861f01de3f3c3c988490aae1e4439f87970fca00dc048805b0022164c2ac88e9120e099c01983ad017a3efc82889b51e6630145f68c150b8e023c2cf91e702e2251c5618b89182e1b9c372870b0e621cac39990111102115c16a85751832032c8de89e88067326c7e78793109203bc2c9855904ce187c88f81010d262ebc1e5859e8037099c0088593120e01041e38091066e02dc2b8861f014a0994019873123223c14761863b06320dd487981cf0c1a165c00d8931017502de00384d11d263fc2019c0a5062a024419b8267078e010407785590c3e042c01982050f26212405b41019bbe1a4c62a40b79b460d041d68ddf1a7102960488593002223a405b86708123266c80e8f6280bf0c5407d405b8b2602440088f7f2032265c8d4805b00be3bec41f405f814a087a02dc593012200440468f7f11d240644cb91a90a6e47bc13380070212045c3ac811b04a2016c02f81008237018c16d8f98822f004413383d723320402084d0190a6e3f5c01f81019ec602be3398614812303bc2ac861f177601dc04290070f26212431e8091021647bc60a8025174502468f78090812b02bc5cc4091810a0d6c02a861f0022164c2ac80ef1776401c3c988490c7a326c03b8907182a2e8c04a82f11a4602441448ce4812b06d469b4091812a0044133861f01360eb41ee87450b8613f45e981410122118c26980610342147c28440fb80aa3d8a077c0111971037e18a810a81b70c540858bf6804b2eec01380250c3e14ac34f811d01b319c47b140bb99c233a41788b96810b020c0428565062a01dc008861f1776052405d84711ac6359c80380d78f221cfc7d1852a817700441ad8a89214e461426d8dae810b195c18a8011010623a403b8bbb029224ec042835b151e429c8c2918f095d0216008807f88e232e203bc08300ee0d6c0428055193601fc1bb8f6f1ec502de39588e480ff099c03f8c9a810b01dc1ad801104ce0c54853805914ca18ec8d487311692143430591a3179a116c0ff40778022187c5dd8077010a0c542b290851f9e1e4439f901104321dd2042c077075a187c5dd8c9b007a32dc017832b0f22368c45d873f16de14aa03bc25b17760214008861f00ee358c3a285c5015b47bc69d40778ab200bc19587930f22212439f90110b4214bc2f38076810b004430f8bbb005e021462e8c5b0ab20cac6c48744810b02144d68d62810b156480387930f22212439f8ddb202201de10c8c3e80af00ec78e80f10ced014e2fc80118c6a18dc0298011010a183c1ff81d71e5e099c003815500ae17c403b8a8b0a823f240564077854e0854273405780220214307863700a6099c00381550bf615b40564053810a004491783e300a60eb41e290a70425014e00880850c1e0ffc06d80d704ce001c0aa922f00a617ec130856d0292) (ReplayFast.packedGroup 6 0x4e0378013020a01ec0068019021a058406c41178ece0c4a082c01104360a8410c920716c244543fc82ff06a501ee0378011002604142b68b6107ca0d4c03d8645025a3d8a082c02f0026004413e80eb020a44548048145041103ae0089009227a074c1518b5d05fe1fe2017c01112b1004e03780130022026c07c856d0c9600b424b807b045600bc79e40138022014407c8fb910f6004a037c05300de03ac4bc811702b603ac4bc85230bca23344528dcf1e2209cc20e415b81d625e4290811789fe2d046e7852281d704cc147406f800e00f42b6806d0ce6481c0ad4007802201bc3618567043617d400380eb020a0f940eb811681d700444ac80ea80df004446a806e820700444ac8278807b00444ac8fc90432035c01e8011043a2564361899304f63ee40ff403d82de00f40608f62807b05bc00889591ec605bc10c8103007a29320b7c4af002215b4176415f92ee3d220adc21f002203e20a8c0110589025e04b81511e79056600885f521b6237a047c159011d00965fb82891925000e0018024800f001c0f841598006202a0aac00703dd0546003815480bb000c02e41498006468a0a1c003061d050600381f6827b000c16340c18006030209cc0070d09025e0018096819b000c0664135800604d2095c00707a1046e00384c2822f000c37d4113800619a2085c003057d03ce00180f28213000c3fa4103800606da080c003049103fe003815e81f7001c0bf40f98006270207bc003028503d6001815a81e3000c31540ef800614b2073c00316f10386003834681b7001c15440d780062c72069c0071151033e00187fe8197000c47a40c9800624f205ec0031fe102ee0018fd6816f000c85a40b380063efa056c00322b1029e0019050814b000c6a5409d800602f204dc00304d1024600181fc811f000c4ed4085800627ba041c00313f101f600189d480f3000c4f34077800627da03ac0070aa101ce00189e280c7000c4ef405f8006275a02dc00313d5012e0018a04800f000c0034049875219443d4404785c635fc05f404192360bca019c033025500fe2528670807b3ee408284ac8077334c1428c70806300c482e40378cbe19fc23d8fd0806b0014050403380da16aa016c06d043d008e0f0801c803736c4794400380462e44016800306b609640198cb7043e4474627869906de0c1c2c78063230a32cc069801b01ee0104377879a803700b4001802300661a646278b91196e0dbc659809b075a087c1ad918501a609640708bbb1e7e029c624801b195900ce016800300462e44070806d197600cc18a836b20e232cc01a8bbb05ca3d8c7e680a70882273c6568cb508b6295a01ac06d012100ce016800306b601b407d402d8ab2157c2b18cb71972060465d4003805a30d410d802d000632da016c023172203848094003986a00b4131869f00462e4413380a101c237a4014832b0ab2219c65489730f1e1e5c0398003008e0124025852f0ae615d43d2875b0fca09647cc869100663124113823f0f621ecc7018817100a1f441f78a39159e2b2c1a1908115a62b5c24184588067008c5c880e1069e169465c8cad0f4e102464d8bbb008220847bf808d006500b613180231722164c13380a101c209646f4855910ce01cc024802d14721f447018577155e2a7c2f5816b15562a9c24f878712f62dba016cadb153a2b2c301823f0f621ecc40b8831100a423c82e89d115a6033c56b402380fa08740328267006a01e403a802d01e203e401d803721361b0c16090a7227a14f48328f43007a008a01bc03b00fa01e48ae803b0ada019401680f5006e087413390a71fb200ec03e826721b60e3a01dc07d006e03d401f805b00ca00b410e805f214e0fc401a921507c209648f780f901e20eb4131803b04ce03844958d57243e0d7425385d32302131436f850908c63cda02fc07d1ef600fa02dcf7b07b500fe03e80f504b200dc01f91ef00be0f6a01fc21d006e0eb407a8bbb01c232e465b8c490aaa065a01ecdb10222320201bc03700fa0874032802d1e06429a01bc037007a266a01bc0f504ce087401a807d0bf200fc131803b06a22eec01b805b07e2020c64d885f23fe0efc03b83691ab1020e50a8acd08f22bca02dc0f504ce087401a807d0bf200fc0be8be3054900f613385f901ea00f403e821d006a00fc01d885f01e2016c2538463139101de486835c80b708748ff82190eea15e442f80350d3e252c72d818d12e60da464d403f81360ccc2b886c2807b0b3c03e803b04c6044a01dc037043a00d42d5872d00fa00ec85392151f2e477c35f403b806a098c03e8f030fc6273201bc065005900d603280351df200b407a803d1692016a01ac07d01ea00fc01e821d00ca099c01a8b5f0a0a0f8489e853d02e600dc12e9065214d00d6032802d00fa03c401f81f9007a0874853805900ee0d5c01a803b1b8500d6338844f043a00f485383ad0a1a116c01a407780ee087401e90a700fa163c2ea84ab0a1901de10e803d214e00fc1d6807d01ea03c40fc82671e8614fc89e875d07c20f6c29884ff242e405403090cb0469016e13380a1007a087407a80e104c6096403b8bc1194615940cb80a7015a312201fc03d00ca00fc01b403d81ea0d4402d806504c600f403bc59d0b36096413380e10ec22b6c55781e70c062eec6238a93054a065c8f78c4880b7))) (q (q (ReplayFast.packedGroup 6 0x2b6288811d0d6602ac2818d608157025450a8d611ace12fc05640638cca123403e805f105a21943408dd31419003e34f867100ba047424687210a2219940078a0d0d0221a4418805f00c613ac289405f891a07b47a485b10181003e7a28dcf095e01d41ba837b001d01762468665019e017407780ab105a20a441a881110ca20043ed844b0d02100c07f80db00c626c402f40db8a221a7c07289b11452036c34d814f1e8a373c19c84af2062322c51740e58182039451541038f1628ea07fc69f091a144425486650ce2356a02ec07d0cca123406781ed015620b44328681141a033c332848d03da02ac41688110896100c34f867118420e4c09885111ac2356c25784a90d36053c7a28a4f1916095c02e40e59b9e1a6c0a78f45095e322c37a40cf89d6288a066c6650d3e061409481310e9902ee33f847b21a102c67d2805681030f94036920680933d4c0248505096901263b281fb1c1e012409680330102106c09a40499c1e478412b80a500921fcc45d8331065e22840c540a583f61d92024d1e11c1e3d4c0198049014a429c08880b0814b029490a8ae71f2e3f6c28e810681633d4c3b280a700a6478485380b1019e2f0a058d1e10092035c7a98053025a00cc2808419137901260298f5323c200cc10f8e910092044465c40af86d6328a02dca1500b6033456f8af704ae0394566408b960a05ac50b408780ca00ac18a8c8d010e24fc2598b488113320441f8c5280ff01fc0328639005501fe0328075015200ac6598423062a02c41ad8f731982300c7b98065005604c40d78471177901d603f83ad07020d6c03a407f80a60e0464d808917760d6c03f40898702326c029835b013a469404481b3076a447a044c0af007202ec6ee80890432026c12a870f0702022c8d28c9b00a60d6c165911f05a2210a057c0af0702014c0438ddc815f0e0464d830508ea02bc12b8066815f1d940538f5280df03c414e8928800b00f4002809500a6040c07f8151117e0822002c09b007a01440378005005e02ba06fc0df0fd61f9a057c2391ec5026604c85768097079c7e28799009602bc6fa8b6c826b0d2c6404075a23e326a002c00500e904b60028142819b00140664117800a1322080c00502010456002876081f3001407c40f7800a03da089c00523d5044600284dc81db001452f40db800a28da060c00514cd02be0028b7c81431b843e84067800a02845798aa100b6019c50a400f9936117c00740ad876234fa054c43d005501566518ccf08e22f02028c151016100ae64d8001972201440548cb3070632dc2aa80ad005601541bc8ca9015e0004227845113363b8c65840af8d3e2dbc2b886731af502b665980af17ee3d845fb8383196e15540568776815f0e0c34f8b6f0ae202ba056c7910e7e0e0c65b85a301da32a2054c0a90702015404b40a99ede32ea04bc28d17ed01465c88051197102060368f8f1a0901a638b867f08fa03040ba917d1026188435140678c0603140f6908b02be262c7388097105220d403380691c06386c2bd85c7010202b489c80a9056d02b68f18747081604ec3d040a9818a02a204cc04d013102a60b481670efd02662e38081004e01c439e874b0e9e1e9429980a904de08a203ac61b01ba083c7988d8d238a02b40a68099028e253c03a85b7048101d603a827301b5026e002809a821f0cec1d6809d1775034613280d0820b187c0c8401180220d4a006c00d0271016602c81488207383c04a40ff90460252028c56f012a0bdc028833480930d6c024400186c60002075c3e71901030638b826c804301ac01040b180a2025600880b121b6070c04a800700221fb2058c56d0129025e30c924e812b3d8c01e800700de00442fc809706ea0df41a1837b0162266410f80c103560f24008803d000e01bc04b837d06f602c410f8375133203044ac905307260cb43e48f790129030645080f88163001c01e801100de399c04b403d800e00441628053018200f42438f62807b004400384b9007a087c0378011000e12e4060913d01d60374058856f02b102c600880c1000e12e4037913d01d63cbc74880b1007a11d4627892e81d700f484d801101362284058831d043d03a617f83868183004400384b901d23d8c4c9899b018e030462740e98a2a32ea06ac8150f5a10aa048c2fd034a0242037c0d500de40347b1853920a604342b38efd00de043c8068f63021a004410f80f90542083c17f8317070d0356037810f201a00442fa90db00a625642e78f3b01d20bfc17e8f6310c2414c06a80eb03b2095c09a40e980de043c80680110bea173c02982ef1ec6035606381ad0f7d02560088d7d08560344825408f8cca32ea037c4d91325006610b82231aed00561268666800f136400389928027481c33840078022004c003895904f5001e0088959002609e400a806f048e044412b8115021a004400381f505de2fac2b6897e800f004c037821b021a014c00c80d71bde023c748855d1c42001a047c09501a90056009806f002a00440474019802a004400c808fa27a085a00cc2190436084412b8247020604340288b6100320cb408a8def04ea2d7407f82cf020a157488a80110bba32cc12280a1146203a404741059c9e0e2a03dc1c5022501be037800d22ba004c6f7810d00de035c10f806d022d01be037815510f501be88a810d1ec5) (ReplayFast.packedGroup 6 0x1984007849b03961f3401885990b2a1c0c33d8e790bbe23c4299878f1d8d003e0078aa4805f2624002897e804707b40f4807c804301b43f34017941e0b645114005804201d41ad802f1f4a04c4011809b000a025400b8cbb1d6600b407b8241040e040407c87a30066128c35b835d0f1a46040ca91e90dbe0b440bc8e45034e068c4df89b88067008404d800508ea047403740178042008c04d800508ea005c2548b7302da1af200bc0210046026c0028075005e11d408e84a3006e00d45c28d190172005c3928ad68047008c12186711975008e09880391f4a0e4c01084a523ba396c01986910612095c0218022806704c48ee8e5b0042129403a802f02621cbc05f8f191f4a00cc3e4839b012640f41a04021805e00fc7d2813100ae0084024872f017e129c42390051ba600ce8ef88190059008601f81311f4a015c017809b006600b435886b7048203dc10781010e26460433a8021094207d43c68e4504ee23e2010c475004100ce01f802f08ea011c02580330041012e84d81311f4a129c39684fb0f1a22d2023c09b1f4a015c0178124804300d40648b85125e1bb40e4802115ad00fe0178475007e011c02581311e5207d406b80f71b61012e338803d009601645c8810900b613b480e805080b7012c02c803f005e396c627851a809711d401f8671005e04748538035020a450c5658aeb1426145434382f51956196455a80f9186d00fe2578671007a00e47a981310a0a3dac02d824321c500be017803f014a026a01fcdbd005e001401e803f0096407472d805191da0f8402d404b822601b40c78a4c807f01b44cd802f026207d435d8526805f01b46de821d08ea00bc04d803f008e266c167809112220bbc173819b0236092c30d806120e1011e01a80f105d100fe23a835b0b7e24a40478944805f01b44cd8dbd0072396c12b8023812a11d41f0885f0023240c03340058022008c1bf835b000a0c9a011c035094a127c23a802f00462c345828a17161e021457c867f03ca180412b8ad10a863f9c62380a122fd008e017803f0022129424f807508ea00d412b810500461414023804b142201e456e8ad303d6197c0348e6302f62b52025c047006a041409e854303d61f546fa8865160602ec57d4047806a041403b8adb160207ac6fa82fa8047095c00e802314422ca40ae8ada8047095c011803781f2087a011c023006a041401b867f157500de00e80471246284451180371431011e01a81231a3204dc00b9146805f127c252803f1e5e0ce46c68257008e0dd40258051005e0f2406a404b80223cbc1ba835b064d011e568808b161900fe0238035094a127c12b87730096186c01f404b894a127c12b877300a60044025811706ea2d22025c4a5093e095c3b98047006a00fe01f85e300a632e201fc03501062b7408f8b02802300fc12b80ad01be129424f801100be07d40578e950a0a02d438a80b3102a13b405b8a2315ba012c59440b389da2c3a057c4a504ae127c23a80c300be02b406f849f0166039c40e80ae80bf129402f40ad84ae0bbc06580df093e01d40fa81ad036602b41a580f70cc60c92056c49f0366032c06f81ad088a106c05640cb894a127c23a80c3961a2c145688b0f1a8a0212060c689107901a632f8068817b038c3a3815301fa0e5205cc687090a2b5a05bc0dd0c3636c407040af88323412056cc9b0d660a1a055cb91015e32ca00dc1a50035025e04b8cd2811b012433840898a6a14fc2c281410eb902060018fa080c706a44b6404780ba285201cd01d0dc6477480d810d0ce235f2001c00305c6032c05e80470e5e35d4031812b00720224166808119e61812044c193040203aa01cc72f03a603ec15d82570eda00e43fb802d1901018e00182e3019635d4023872f017a023403181d305860aec12b876d0fee04d410f4063800602341718047019635d40318049011202ac2df821b104a000c17180cb008e35d4031808d011202ac09a80df1bde341406840ab8e5e22843e4909b0c860b32046c07501e5022600180df05c6032c6ba804701121c3c36e872f009203448f6850906490226001834b05fa095c01682070cae0b8c02380cb1aea018c06f84750092025405e809d059a0d746c180b703b2030c1fb83f501a20e241eb90a7081e160426a8035153e100c05c857680c71dc40c9808d01d600b4127835c808f000c06c82e301961b1a001c06304ae05dc05f870705964064384804723ba02ac046814b04e23bec00180888157018c0bb80bf0e0e0b2c12b90190a8e011c829806304ae05dc05f8707059640648ee8efb12fd018e37182570eca032c4bf806d01561cbc18081cd059233cc903806321ae0d7c1ae40639d9a142403140ab8ce225fa031c39f0049017e338820880bb00d403e810f00ba01f450e8a2300be28840248a1103d6285c16e882a80bf0eb402e8a1d00a6288c2f1805f0eca288c50882dd19d5017e51185e30cc2017c0ef8a1080bf0b3c51185e30e32095c1718a0b141e1084181405d80ba01f40f68a2311261c04353825714460b74508405d80fa07b450586031126288a007c69f0a22061c066801d001e018c5a0888700fa017c416881108061a7c338805d023a12342888665015a18a426a850301561122056c69f0cca123402e8671001e01f402f882d00c62d044088403015a112427581030069)) (q (ReplayFast.packedGroup 6 0x14003800b0072095c00080df002a01b4016801f00a9000e0058257000600042c9821f00121d944b0801d000a004c659801b1e5222dc7cc800c801300042c9821f0016095c17e8011002e001c0048039002a023404480191966006e90386ac80230bf40018017001200442b880891e5200647598b9a80130074659836f02ae002200bc003000a1852005c0030016005c6be806d0035005e005800f000a001c00b8001203a005403680ab00a9003e0018c8100da25d2005c0170006164c0078961000a001c00e800b1966000c6be89610002008414089b90ec626ec7e9884280430074001896118ca31c40e0847107760eb45db8a5914c5004e65980031afa25840008593043e15640148ec70f1e1e5c3c8873b0e921cfc1cb8013050232243b1879d1dc5004e01480010b26087c763878f0e761e5c3a485590f221cfc1cb80031afa25840018c6718ca1e7422b8ee318d5003e00085930ab2005c0078005000e026c11d8241203a2e041958e5b0f1e1e5c3d287e5196623b40098617004220cc5c84021988a411c652401f800600041ad8307173900560018001003e00ec00a8471111d00760008b90803733a41408c6e802f00040108017013609046bc800312c200146be80210ce2389c3648c62802f0004010800f01ee006c17740118006264a007c0030c29002e001800116860db41b7828118ed000e005864b23d2000a005c003018e3d8a001c00b00da000c000821b004600bc00b8b9108aa094c465400b801e000c000821f041e002c6f7811d000a1e8c4c4801d002e114c191843b1985003e00880030002026c81591dd03e61c1c0078005004a00b480287a31df60a7c7298f36804b1d940178017038e18e476c402388ea0d2c017401182620042009c0131721005e1458c868023000c007c97f00da002e0008b9117ee0a246438ce906da26bc4dc8723024e10c422183ad00a6013c6478025108618bc6444009801e284a001c0030012008c10d901d1fda002c013801705fe095c0088f19025e04c2008c0031fda002c1298005000e04347dc81311cb60b8c21485251b2229541f0866b17ce004200bc0031fda002c0138001203a2e04011821b04a601b4002811d013601ec11d80070ac200041028035172200c4465878f002e11546cf8c791865009e15c8b6b046d008e001800500020e340018009000a298200ec001172200c4009c36f015500260018005021a004c03685bf11a600746f7864305fe002417781b1061a2b8a004c003021a0014009806d11a6007432182ff1e320ae46f785ad0b7e002403d86828013000c00980051fda00242df8001062100762df821b1f7204cc020401380060014000821f0d861e8c90380f88007000c7b1800100da007410f802704ae004c040401d803a0bfc17e8001008a3d8c03680030c963cec01682571132481c14f82a10ce607640158119071a008a015c0e901a603b2011c1bf0a4500767b18001000601b41c68f63201a3fbc00182cf0ce200040368a8f0046284c0008b83077a0072011c0010b1601b468f82050f2e1f943c787a5151e008c4bc8f8705621c8c6228ca51f062ee2011c001004600744a8911f024e191a011ca2d1d02290a001cf630696192c64d802b0046447c01383ad05fa000c05380f5013900ae7b18c9b201a008c15a4027800200b417780f701f2018a011cf6306960004627401d9722384c64f400180fe0004085802301e60006058806500020074338821d007a019404b8bf700560a345e28cd108e21eec0938114803b0074011cbf70512323200ec027004600cc024821d0432007406b84a71f7233cc30a4033843a086400e895d007a347c102878f1b3e1e9406b809b05ce00cc7f7861480670ac411d89a50c2a2eec67982250522269c61787c518a100764ae803d1a3e08143cb87e50039000618a8000804f00f43238289010d008e032802b01523f3200ec95d007a2d240328c81012e094c0158d0510ad005e0428ad10f3e2be2007c03306b6003c03e805d006a005c50e8a23115e28840218603118a00dc7b34017801e00cc1708017059e1a7c01a807d06b6286450e8a23115e008c013801d05c6283c366803f008713ac50b403f8e4a180c46282951cbe3fa42f088291062380c060831a804f1c9406284f30442009c14a803f1e45005e3978035001e01f4062803306b60c0481581db003a287451188af0e4a13cc0b28e17004e0a547918017007f20a40b480a3013e02f40f140278c06031446282951ece397c2ef80271052380c2bb823d009a38a43d58070806f03143018e5f1fca0a5441485550b2a380c3e180991c3500ce02e800f142a1cd40248e0f0bee3a5424f8a17006a288c50d8a21003a286438f86c0801f282c007809b00922a9433881271c1e00141168c210cca2caa007c09b141600cc00782e3154a049c216400f95562ac4007803701361a4439791dd033e1b140028a0b0242007201bcaab1562026c552800f23ba007438d8a0b153204fc71d403394162ac454d803315560b5c5524033806a012455787190066178c5508aa5006e00fc8cd8a9e807f01cc2ce806b02c500de5528495154e01a42fb8aa880672a9454d86d30d9a383c24a865f0e321bcc43b886500662a7c24f8609154d00ce43c885510ee21942ce8624806332cc0028bf6801f01cc55781ed006a) (ReplayFast.packedGroup 0 0x3001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24137 : (runProg 6 (evenMask 217) (s24137,get4 s24137 0) p24137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h28 h40 h76 h82 h84 h86 h88 h92 h104 h106 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have u18 := (R (R (R (R (R Z7231 u28 28) u40 40) u82 82) u92 92) u104 104)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s24137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4885 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2029 u111 111),(R (R Z7116 u28 28) u92 92),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z2814 63)⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5086 u22 22) u86 86),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2248,(R (R Z7617 u40 40) u104 104),Z2248,Z2248⟩,(R u63 Z3025 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z4278 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z5395 u22 22) u86 86),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨Z2378,Z7743,Z2378,Z2378⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z659 79),Z4604,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1859,Z6721,Z1859,Z1859⟩,(R u113 Z2622 113),Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1023,Z1023⟩,⟨Z2137,(R (R Z7157 u40 40) u104 104),Z2137,Z2137⟩,Z2860⟩,⟨⟨Z251,Z4032,Z251,Z251⟩,⟨Z1382,(R (R Z5318 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2274,(R (R Z7648 u28 28) u92 92),Z2274,Z2274⟩,Z3085⟩,⟨⟨(R u26 Z471 26),(R (R Z4306 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1735,(R (R Z5413 u22 22) u86 86),Z1735,Z1735⟩,⟨(R (R Z2501 u104 104) u111 111),Z7768,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,(R u63 Z3270 63)⟩,⟨⟨Z707,(R Z4654 u106 106),Z707,Z707⟩,⟨Z1912,(R (R Z6849 u40 40) u104 104),Z1912,Z1912⟩,(R Z2670 u20 20),Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),(R Z5015 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2153,Z7394,Z2153,Z2153⟩,(R u49 Z2927 49)⟩,⟨⟨(R Z299 u86 86),(R Z4098 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1482,(R (R Z5352 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2327,(R (R Z7676 u28 28) u92 92),Z2327,Z2327⟩,(R Z3120 u92 92)⟩,⟨⟨(R u15 Z519 15),(R Z4444 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1789,Z5759,Z1789,Z1789⟩,⟨(R u113 Z2531 113),Z7803,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨(R u15 Z726 15),Z4704,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1944,(R (R Z6979 u28 28) u92 92),Z1944,Z1944⟩,Z2694,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R Z5051 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2223,Z7485,Z2223,Z2223⟩,(R u26 Z2978 26)⟩,⟨⟨Z353,(R Z4164 u106 106),Z353,Z353⟩,⟨(R u26 Z1519 26),(R (R Z5374 u22 22) u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2354,(R (R Z7698 u40 40) u104 104),Z2354,Z2354⟩,Z3182⟩,⟨⟨(R Z590 u28 28),(R Z4526 u106 106),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1822,Z5807,Z1822,Z1822⟩,⟨(R u49 Z2549 49),(R (R Z7829 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3393⟩,⟨⟨(R u15 Z761 15),(R (R Z4752 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1976 u104 104),(R (R Z7019 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2764,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R Z4911 u76 76),Z935,Z935⟩,⟨Z2104,(R (R Z7130 u40 40) u104 104),Z2104,Z2104⟩,(R u63 Z2826 63)⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5160,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2252,(R (R Z7634 u28 28) u92 92),Z2252,Z2252⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z4284 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z7750 u40 40) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,(R u127 Z3249 127)⟩,⟨⟨Z688,(R Z4620 u126 126),Z688,Z688⟩,⟨(R Z1867 u104 104),(R (R Z6741 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2633 113),Z3464⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3758,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4980 u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2141,Z7166,Z2141,Z2141⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨(R Z272 u22 22),(R Z4048 u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5322 u22 22) u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R Z3095 u28 28)⟩,⟨⟨(R u26 Z478 26),Z4336,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1751,(R (R (R Z5417 u22 22) u86 86) u126 126),Z1751,Z1751⟩,⟨(R (R Z2505 u104 104) u111 111),(R (R Z7778 u40 40) u104 104),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,(R u63 Z3274 63)⟩,⟨⟨Z711,(R Z4664 u106 106),Z711,Z711⟩,⟨Z1922,(R (R Z6865 u40 40) u104 104),Z1922,Z1922⟩,Z2678,Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1162 88),(R (R Z5022 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2157,(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),Z2157,Z2157⟩,(R u113 Z2946 113)⟩,⟨⟨(R u15 Z317 15),(R Z4112 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1496 u95 95),(R (R (R Z5362 u22 22) u86 86) u126 126),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2338,(R (R Z7681 u28 28) u92 92),Z2338,Z2338⟩,Z3124⟩,⟨⟨(R u79 Z551 79),Z4460,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1799,Z5775,Z1799,Z1799⟩,⟨(R u113 Z2535 113),Z7814,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3328⟩,⟨⟨(R u15 Z735 15),Z4716,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1958,(R (R Z6985 u40 40) u104 104),Z1958,Z1958⟩,(R u49 Z2719 49),Z3594⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5073 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2235,(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),Z2235,Z2235⟩,(R u26 Z2984 26)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4184,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5379 u22 22) u86 86),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2359,(R (R Z7715 u40 40) u104 104),Z2359,Z2359⟩,Z3194⟩,⟨⟨(R u15 Z621 15),(R Z4550 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1832,(R Z5819 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2569 113),Z7833,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3399⟩,⟨⟨(R u15 Z765 15),(R (R Z4789 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1998 u40 40) u47 47),Z7030,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R Z2777 u22 22),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2121,Z7136,Z2121,Z2121⟩,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z232 65),(R Z3976 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z5183,Z1341,Z1341⟩,⟨Z2256,(R (R Z7638 u28 28) u92 92),Z2256,Z2256⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4292 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5404 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,Z7754,Z2454,Z2454⟩,(R u127 Z3257 127)⟩,⟨⟨Z694,Z4630,Z694,Z694⟩,⟨Z1873,(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),Z1873,Z1873⟩,Z2645,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R (R Z5005 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2145,(R (R Z7320 u28 28) u92 92),Z2145,Z2145⟩,(R u88 Z2889 88)⟩,⟨⟨Z286,(R (R (R Z4060 u22 22) u76 76) u86 86),Z286,Z286⟩,⟨Z1447,(R (R (R Z5326 u22 22) u86 86) u126 126),Z1447,Z1447⟩,⟨Z2295,(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),Z2295,Z2295⟩,Z3100⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4356,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1760 u106 106),(R Z5734 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2518 49),Z7786,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z716,Z4676,Z716,Z716⟩,⟨Z1930,Z6891,Z1930,Z1930⟩,Z2684,Z3539⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,(R (R Z5029 u76 76) u106 106),Z1171,Z1171⟩,⟨Z2191,(R (R Z7454 u40 40) u104 104),Z2191,Z2191⟩,(R u113 Z2955 113)⟩,⟨⟨(R u79 Z334 79),(R (R Z4127 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1501 26),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2345 u111 111),(R (R Z7686 u28 28) u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3137 63)⟩,⟨⟨(R Z562 u76 76),Z4482,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1812,Z5786,Z1812,Z1812⟩,⟨(R u113 Z2540 113),(R (R Z7820 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3357⟩,⟨⟨(R u79 Z744 79),(R Z4728 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1968,Z6997,Z1968,Z1968⟩,(R u113 Z2733 113),Z3614⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1273,(R (R Z5078 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2240 u111 111),(R (R Z7576 u28 28) u92 92),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,⟨⟨(R u88 Z385 88),(R (R Z4255 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1606,(R (R Z5384 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2363,Z7723,Z2363,Z2363⟩,Z3198⟩,⟨⟨(R u15 Z634 15),Z4568,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1843 u40 40),(R Z5841 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2575 113),Z7851,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3433⟩,⟨⟨(R u79 Z786 79),(R (R Z4793 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,Z7102,Z2015,Z2015⟩,Z2791,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z7153 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5314 u22 22) u86 86),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2260,(R (R Z7642 u28 28) u92 92),Z2260,Z2260⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4300 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1726,(R (R Z5409 u22 22) u86 86),Z1726,Z1726⟩,⟨(R (R Z2478 u40 40) u47 47),Z7761,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,(R u63 Z3266 63)⟩,⟨⟨Z702,Z4644,Z702,Z702⟩,⟨Z1896,Z6834,Z1896,Z1896⟩,Z2658,Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5010 u76 76),Z1075,Z1075⟩,⟨Z2149,Z7349,Z2149,Z2149⟩,(R u88 Z2903 88)⟩,⟨⟨Z295,(R Z4086 u76 76),Z295,Z295⟩,⟨Z1478,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1478,Z1478⟩,⟨(R Z2316 u47 47),(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3111⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨Z1765,Z5753,Z1765,Z1765⟩,⟨(R u113 Z2527 113),(R (R Z7799 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3317⟩,⟨⟨Z720,(R Z4692 u126 126),Z720,Z720⟩,⟨Z1934,(R (R Z6972 u28 28) u92 92),Z1934,Z1934⟩,Z2690,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5040 u76 76) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2214 u47 47),(R (R Z7470 u40 40) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z2966⟩,⟨⟨(R u79 Z343 79),Z4144,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1510,(R (R Z5370 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2350,Z7693,Z2350,Z2350⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z586 u28 28),Z4504,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1817,(R Z5798 u106 106),Z1817,Z1817⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7825 u40 40) u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3375⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4741 u76 76),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1972 u104 104),Z7015,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2744 113),Z3618⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3877,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1283 u90 90),(R (R Z5082 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2244,Z7604,Z2244,Z2244⟩,Z3018⟩,⟨⟨(R u88 Z396 88),(R (R Z4270 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R (R Z5390 u22 22) u86 86) u106 106),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2367,Z7728,Z2367,Z2367⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z648 79),(R Z4588 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1848,(R (R Z5849 u106 106) u126 126),Z1848,Z1848⟩,(R u49 Z2598 49),Z3439⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4798 u22 22) u86 86) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7112 u28 28) u92 92),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R (R Z2803 u86 86) u126 126),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R (R Z7117 u28 28) u92 92),Z2083,Z2083⟩,(R u63 Z2815 63)⟩,⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R (R Z5087 u22 22) u86 86) u126 126),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2249,Z7626,Z2249,Z2249⟩,(R u63 Z3030 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4279 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1659,(R (R (R Z5396 u22 22) u86 86) u126 126),Z1659,Z1659⟩,⟨Z2383,Z7747,Z2383,Z2383⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z660 79),Z4608,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1860,(R (R Z6724 u40 40) u104 104),Z1860,Z1860⟩,(R u113 Z2623 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),Z1038,Z1038⟩,⟨Z2138,Z7158,Z2138,Z2138⟩,Z2870⟩,⟨⟨Z258,Z4034,Z258,Z258⟩,⟨Z1383,(R (R Z5319 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2276,(R (R Z7649 u28 28) u92 92),Z2276,Z2276⟩,Z3092⟩,⟨⟨Z472,(R (R Z4308 u22 22) u86 86),Z472,Z472⟩,⟨Z1736,(R (R (R Z5414 u22 22) u86 86) u126 126),Z1736,Z1736⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z7769 u40 40) u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,(R u63 Z3271 63)⟩,⟨⟨Z708,(R Z4656 u106 106),Z708,Z708⟩,⟨Z1913,(R (R Z6856 u40 40) u104 104),Z1913,Z1913⟩,(R Z2671 u20 20),Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),(R Z5017 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,(R (R Z7411 u28 28) u92 92),Z2154,Z2154⟩,(R u49 Z2932 49)⟩,⟨⟨Z300,(R Z4100 u76 76),Z300,Z300⟩,⟨Z1483,(R (R Z5355 u22 22) u86 86),Z1483,Z1483⟩,⟨Z2328,(R (R Z7677 u28 28) u92 92),Z2328,Z2328⟩,(R Z3121 u92 92)⟩,⟨⟨(R u15 Z524 15),Z4446,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1796,(R Z5768 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2532 113),Z7807,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3325⟩,⟨⟨(R u15 Z727 15),(R Z4706 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1955,(R (R Z6980 u28 28) u92 92),Z1955,Z1955⟩,Z2700,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5052 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2224,(R (R Z7567 u28 28) u92 92),Z2224,Z2224⟩,Z2979⟩,⟨⟨Z354,Z4168,Z354,Z354⟩,⟨Z1529,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1529,Z1529⟩,⟨Z2355,Z7704,Z2355,Z2355⟩,Z3185⟩,⟨⟨(R Z591 u28 28),Z4534,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1826,Z5812,Z1826,Z1826⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7830 u40 40) u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3394⟩,⟨⟨(R u15 Z762 15),(R (R Z4784 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R (R Z7020 u40 40) u104 104),Z1977,Z1977⟩,Z2767,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R (R Z4937 u22 22) u76 76) u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2105,Z7131,Z2105,Z2105⟩,(R u127 Z2834 127)⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5161,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2253,(R (R Z7635 u28 28) u92 92),Z2253,Z2253⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u126 126),(R (R Z7751 u40 40) u104 104),(R Z2398 u126 126),(R Z2398 u126 126)⟩,(R u127 Z3250 127)⟩,⟨⟨Z689,(R Z4622 u106 106),Z689,Z689⟩,⟨(R Z1869 u104 104),(R (R Z6786 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2634 113),Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R (R Z4990 u76 76) u126 126),Z1063,Z1063⟩,⟨Z2142,Z7169,Z2142,Z2142⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨(R Z273 u22 22),(R Z4052 u76 76),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5323 u22 22) u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7659 u28 28) u92 92),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R Z3096 u28 28)⟩,⟨⟨Z481,Z4340,Z481,Z481⟩,⟨Z1754,(R Z5508 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2509 49),(R (R Z7779 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z713,(R Z4668 u106 106),Z713,Z713⟩,⟨Z1923,(R (R Z6866 u40 40) u104 104),Z1923,Z1923⟩,(R u84 Z2680 84),Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1165 88),(R Z5023 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2159,(R (R Z7433 u28 28) u92 92),Z2159,Z2159⟩,(R u113 Z2947 113)⟩,⟨⟨(R u15 Z320 15),(R Z4116 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1497 u95 95),(R (R Z5363 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2342 u111 111),(R (R Z7683 u28 28) u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z555 79),Z4464,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1800,Z5777,Z1800,Z1800⟩,⟨(R u113 Z2536 113),Z7817,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3351⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4718 u126 126),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1959,Z6988,Z1959,Z1959⟩,(R u113 Z2727 113),Z3595⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R u26 Z1236 26),(R (R Z5075 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2236 u111 111),(R (R Z7572 u28 28) u92 92),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z2986⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4186 u126 126),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5380 u22 22) u86 86),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2360,(R (R Z7716 u40 40) u104 104),Z2360,Z2360⟩,Z3195⟩,⟨⟨(R u15 Z622 15),Z4554,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1833,(R Z5821 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2570 113),Z7836,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3418⟩,⟨⟨(R u15 Z766 15),(R (R Z4790 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1999 u40 40) u47 47),Z7036,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,(R Z2778 u22 22),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z951 84),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2122,(R (R Z7138 u40 40) u104 104),Z2122,Z2122⟩,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z233 65),Z3980,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R Z5186 u126 126),Z1356,Z1356⟩,⟨Z2257,(R (R Z7639 u28 28) u92 92),Z2257,Z2257⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4294 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5405 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2475 u40 40) u47 47),Z7755,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z695,Z4632,Z695,Z695⟩,⟨Z1885,(R (R Z6828 u28 28) u92 92),Z1885,Z1885⟩,Z2647,Z3491⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3763,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1071 u86 86),(R Z5006 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2146,(R (R Z7333 u28 28) u92 92),Z2146,Z2146⟩,(R u88 Z2892 88)⟩,⟨⟨Z288,(R Z4072 u76 76),Z288,Z288⟩,⟨Z1452,(R (R Z5341 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2300,(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),Z2300,Z2300⟩,Z3105⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4360,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1761,(R Z5736 u106 106),Z1761,Z1761⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7793,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z717,Z4680,Z717,Z717⟩,⟨Z1931,(R (R Z6894 u40 40) u104 104),Z1931,Z1931⟩,(R u84 Z2686 84),Z3542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,(R (R Z5035 u76 76) u126 126),Z1174,Z1174⟩,⟨Z2197,Z7460,Z2197,Z2197⟩,(R u113 Z2956 113)⟩,⟨⟨(R u79 Z335 79),(R (R Z4128 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,(R (R Z5367 u22 22) u86 86),Z1503,Z1503⟩,⟨(R Z2347 u111 111),(R (R Z7687 u28 28) u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨Z567,Z4484,Z567,Z567⟩,⟨Z1813,(R Z5788 u126 126),Z1813,Z1813⟩,⟨Z2541,(R (R Z7822 u40 40) u104 104),Z2541,Z2541⟩,Z3359⟩,⟨⟨(R u79 Z747 79),(R Z4732 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1969,Z7000,Z1969,Z1969⟩,(R u113 Z2738 113),Z3615⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3874,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1274,(R (R Z5079 u22 22) u86 86),Z1274,Z1274⟩,⟨(R Z2241 u111 111),(R (R Z7577 u28 28) u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨Z390,(R (R Z4262 u22 22) u86 86),Z390,Z390⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R Z5386 u22 22) u86 86),(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨Z2364,Z7724,Z2364,Z2364⟩,Z3199⟩,⟨⟨(R u79 Z645 79),Z4576,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1844 u40 40),(R Z5843 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u49 Z2595 49),Z3434⟩,⟨⟨(R u79 Z787 79),(R (R Z4795 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2016,(R (R Z7107 u28 28) u92 92),Z2016,Z2016⟩,(R Z2800 u126 126),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z7154 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z2852 127)⟩,⟨⟨Z244,(R Z4022 u106 106),Z244,Z244⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5315 u22 22) u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2261,(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),Z2261,Z2261⟩,(R u127 Z3063 127)⟩,⟨⟨Z455,(R (R Z4302 u22 22) u86 86),Z455,Z455⟩,⟨Z1729,(R (R Z5410 u22 22) u86 86),Z1729,Z1729⟩,⟨(R (R Z2479 u40 40) u47 47),Z7762,(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,(R u63 Z3267 63)⟩,⟨⟨Z703,(R Z4646 u126 126),Z703,Z703⟩,⟨Z1899,Z6836,Z1899,Z1899⟩,Z2659,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z5011 u76 76) u126 126),Z1129,Z1129⟩,⟨Z2150,(R (R Z7355 u40 40) u104 104),Z2150,Z2150⟩,(R Z2906 u104 104)⟩,⟨⟨(R Z296 u86 86),(R Z4088 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1479,(R (R Z5346 u22 22) u86 86),Z1479,Z1479⟩,⟨(R Z2318 u47 47),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3114⟩,⟨⟨(R u15 Z513 15),Z4436,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1770,(R Z5754 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2528 113),(R (R Z7800 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3318⟩,⟨⟨Z721,Z4694,Z721,Z721⟩,⟨Z1941,(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),Z1941,Z1941⟩,(R u84 Z2691 84),Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5041 u76 76) u106 106) u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2217,(R (R Z7471 u40 40) u104 104),Z2217,Z2217⟩,(R u26 Z2972 26)⟩,⟨⟨(R u79 Z344 79),Z4146,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1512 26),(R (R Z5371 u22 22) u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2351,Z7694,Z2351,Z2351⟩,(R u127 Z3165 127)⟩,⟨⟨Z587,(R Z4510 u126 126),Z587,Z587⟩,⟨Z1818,(R Z5800 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2546 49),(R (R Z7826 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3378⟩,⟨⟨Z758,(R (R Z4744 u76 76) u106 106),Z758,Z758⟩,⟨(R Z1973 u104 104),(R (R Z7016 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2745 113),Z3619⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3878,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1285 u90 90),(R (R Z5083 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2245,Z7611,Z2245,Z2245⟩,(R u63 Z3019 63)⟩,⟨⟨(R Z401 u104 104),(R (R Z4272 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R Z5391 u22 22) u86 86),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨Z2368,Z7729,Z2368,Z2368⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z656 79),Z4592,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1852,Z5858,Z1852,Z1852⟩,(R u49 Z2609 49),Z3451⟩,⟨⟨(R u79 Z794 79),Z4855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7113 u28 28) u92 92),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R (R Z2804 u86 86) u126 126),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4893 u126 126),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2084,(R (R Z7121 u40 40) u104 104),Z2084,Z2084⟩,(R u63 Z2820 63)⟩,⟨⟨(R u1 Z211 1),Z3883,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5150 u106 106),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2250,Z7629,Z2250,Z2250⟩,(R u63 Z3031 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z4280 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2389,(R (R Z7748 u40 40) u104 104),Z2389,Z2389⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨(R Z1865 u104 104),(R (R Z6736 u28 28) u92 92),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2624 113),Z3460⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z4958 u76 76),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2139,Z7159,Z2139,Z2139⟩,(R Z2880 u40 40)⟩,⟨⟨Z262,Z4042,Z262,Z262⟩,⟨Z1387,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1387,Z1387⟩,⟨Z2285,(R (R Z7650 u28 28) u92 92),Z2285,Z2285⟩,(R Z3093 u28 28)⟩,⟨⟨Z474,(R (R (R Z4310 u22 22) u86 86) u126 126),Z474,Z474⟩,⟨Z1737,(R (R Z5415 u22 22) u86 86),Z1737,Z1737⟩,⟨(R Z2503 u111 111),(R (R Z7776 u40 40) u104 104),(R Z2503 u111 111),(R Z2503 u111 111)⟩,(R u63 Z3272 63)⟩,⟨⟨Z709,(R Z4658 u106 106),Z709,Z709⟩,⟨Z1918,(R (R Z6863 u40 40) u104 104),Z1918,Z1918⟩,(R Z2672 u20 20),Z3517⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3810,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1159 88),(R Z5019 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2155,(R (R Z7424 u28 28) u92 92),Z2155,Z2155⟩,(R u113 Z2940 113)⟩,⟨⟨(R u15 Z308 15),(R Z4104 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1494 u95 95),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2329,(R (R Z7678 u28 28) u92 92),Z2329,Z2329⟩,(R Z3122 u92 92)⟩,⟨⟨(R u15 Z531 15),Z4452,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1797,(R Z5772 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2533 113),Z7810,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3326⟩,⟨⟨(R u15 Z728 15),(R Z4708 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1956,(R (R Z6981 u28 28) u92 92),Z1956,Z1956⟩,(R u49 Z2706 49),Z3591⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5053 u76 76) u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,(R (R Z7568 u28 28) u92 92),Z2229,Z2229⟩,(R u26 Z2981 26)⟩,⟨⟨(R Z375 u40 40),Z4172,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5376 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2357,(R (R Z7705 u40 40) u104 104),Z2357,Z2357⟩,Z3186⟩,⟨⟨Z618,Z4538,Z618,Z618⟩,⟨Z1827,(R Z5813 u126 126),Z1827,Z1827⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z7831 u40 40) u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3395⟩,⟨⟨(R u15 Z763 15),(R (R Z4787 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,(R (R Z7021 u40 40) u104 104),Z1989,Z1989⟩,(R Z2775 u22 22),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2107,Z7132,Z2107,Z2107⟩,(R u127 Z2837 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z3911 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5163,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2254,(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),Z2254,Z2254⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R Z7752 u40 40) u104 104),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,(R u127 Z3253 127)⟩,⟨⟨Z690,(R Z4624 u106 106),Z690,Z690⟩,⟨(R Z1870 u104 104),(R (R Z6806 u28 28) u92 92),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u113 Z2635 113),Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,(R Z5002 u76 76),Z1064,Z1064⟩,⟨Z2143,Z7172,Z2143,Z2143⟩,(R (R Z2885 u24 24) u40 40)⟩,⟨⟨Z277,(R (R (R Z4058 u22 22) u76 76) u86 86),Z277,Z277⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5324 u22 22) u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2293 u76 76),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R Z3097 u28 28)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4344 u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1757,Z5708,Z1757,Z1757⟩,⟨(R u49 Z2510 49),(R (R Z7780 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z714,(R (R Z4670 u106 106) u126 126),Z714,Z714⟩,⟨Z1924,(R (R Z6868 u40 40) u104 104),Z1924,Z1924⟩,(R u84 Z2682 84),Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R Z5025 u76 76),Z1167,Z1167⟩,⟨Z2162,(R (R Z7437 u40 40) u104 104),Z2162,Z2162⟩,(R u113 Z2952 113)⟩,⟨⟨(R u79 Z328 79),(R (R Z4120 u76 76) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1499 u95 95),(R (R Z5364 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2343 u111 111),(R (R Z7684 u28 28) u92 92),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z556 79),Z4470,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,Z5784,Z1808,Z1808⟩,⟨(R u113 Z2537 113),(R (R Z7818 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3352⟩,⟨⟨(R u79 Z742 79),(R Z4720 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1960,Z6990,Z1960,Z1960⟩,(R u113 Z2731 113),Z3596⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1247,(R (R Z5076 u22 22) u86 86),Z1247,Z1247⟩,⟨(R Z2237 u111 111),(R (R Z7574 u28 28) u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3012 u106 106) u126 126)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4188 u126 126),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z5381 u22 22) u86 86) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨Z2361,(R (R Z7717 u40 40) u104 104),Z2361,Z2361⟩,Z3196⟩,⟨⟨(R u15 Z630 15),Z4556,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1834,(R Z5827 u126 126),Z1834,Z1834⟩,⟨(R u113 Z2572 113),Z7839,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3420⟩,⟨⟨(R u15 Z767 15),(R (R Z4791 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7075 u40 40) u104 104),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R Z2779 u22 22),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2125,(R (R Z7145 u40 40) u104 104),Z2125,Z2125⟩,(R u127 Z2847 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z3986 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1357,Z5188,Z1357,Z1357⟩,⟨Z2258,(R (R Z7640 u28 28) u92 92),Z2258,Z2258⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4296 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1712,(R (R Z5406 u22 22) u86 86),Z1712,Z1712⟩,⟨(R (R Z2476 u40 40) u47 47),Z7758,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,Z3264⟩,⟨⟨Z696,Z4636,Z696,Z696⟩,⟨Z1886,Z6829,Z1886,Z1886⟩,Z2652,Z3493⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R Z5008 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2147,(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),Z2147,Z2147⟩,(R u88 Z2898 88)⟩,⟨⟨Z291,(R Z4076 u76 76),Z291,Z291⟩,⟨(R Z1470 u31 31),(R (R Z5342 u22 22) u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2303,(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),Z2303,Z2303⟩,Z3108⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4364,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1762 u106 106),Z5739,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2525 113),(R (R Z7797 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z718,Z4684,Z718,Z718⟩,⟨Z1932,(R (R Z6925 u40 40) u104 104),Z1932,Z1932⟩,(R u84 Z2688 84),Z3543⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1181 u95 95),(R (R Z5036 u76 76) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2198,(R (R Z7461 u40 40) u104 104),Z2198,Z2198⟩,(R u113 Z2958 113)⟩,⟨⟨(R u79 Z340 79),Z4140,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,(R (R Z5368 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2348,(R (R Z7690 u40 40) u104 104),Z2348,Z2348⟩,(R u127 Z3162 127)⟩,⟨⟨Z569,(R Z4488 u106 106),Z569,Z569⟩,⟨Z1814,(R Z5796 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2542 49),(R (R Z7823 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3372⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1970,(R (R Z7002 u40 40) u104 104),Z1970,Z1970⟩,(R u113 Z2739 113),Z3616⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3875,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1280,(R (R Z5080 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2242,(R (R Z7590 u40 40) u104 104),Z2242,Z2242⟩,(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,⟨⟨(R u88 Z391 88),(R (R Z4264 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R Z5387 u22 22) u86 86),(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨Z2365,Z7726,Z2365,Z2365⟩,Z3200⟩,⟨⟨(R u79 Z646 79),Z4580,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1846,(R Z5845 u106 106),Z1846,Z1846⟩,(R u49 Z2596 49),Z3436⟩,⟨⟨(R u79 Z788 79),(R (R Z4796 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2019,(R (R Z7108 u28 28) u92 92),Z2019,Z2019⟩,(R (R Z2801 u86 86) u126 126),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2134 u106 106),(R (R Z7155 u40 40) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z2855⟩,⟨⟨Z247,(R Z4024 u106 106),Z247,Z247⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5316 u22 22) u86 86),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2262,(R (R Z7646 u28 28) u92 92),Z2262,Z2262⟩,Z3068⟩,⟨⟨Z459,(R (R Z4303 u22 22) u86 86),Z459,Z459⟩,⟨Z1730,(R (R (R Z5411 u22 22) u86 86) u126 126),Z1730,Z1730⟩,⟨Z2492,Z7765,Z2492,Z2492⟩,(R u63 Z3268 63)⟩,⟨⟨Z704,(R Z4648 u126 126),Z704,Z704⟩,⟨Z1900,Z6839,Z1900,Z1900⟩,Z2664,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5012 u76 76),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2151,(R (R Z7378 u40 40) u104 104),Z2151,Z2151⟩,Z2912⟩,⟨⟨(R Z297 u86 86),(R Z4092 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1480,(R (R Z5348 u22 22) u86 86),Z1480,Z1480⟩,⟨(R Z2319 u47 47),(R (R Z7673 u28 28) u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3118⟩,⟨⟨(R u15 Z517 15),Z4440,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1782,Z5755,Z1782,Z1782⟩,⟨(R u113 Z2529 113),(R (R Z7801 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3319⟩,⟨⟨Z722,Z4696,Z722,Z722⟩,⟨Z1942,(R (R Z6976 u28 28) u92 92),Z1942,Z1942⟩,(R u84 Z2692 84),Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1216 88),(R Z5043 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2218,(R (R Z7472 u40 40) u104 104),Z2218,Z2218⟩,Z2976⟩,⟨⟨(R u79 Z346 79),Z4152,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1513 26),(R (R (R Z5372 u22 22) u86 86) u126 126),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2352,Z7695,Z2352,Z2352⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z588 u28 28),(R Z4512 u126 126),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1820,Z5803,Z1820,Z1820⟩,⟨(R u49 Z2547 49),(R (R Z7827 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3380⟩,⟨⟨(R u15 Z759 15),(R Z4747 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1974 u104 104),(R (R Z7017 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2753,Z3620⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3879,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1286 u90 90),(R (R Z5084 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2246,(R (R Z7613 u40 40) u104 104),Z2246,Z2246⟩,(R u63 Z3023 63)⟩,⟨⟨(R u1 Z408 1),(R (R Z4274 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1646 88),(R (R Z5393 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2373,(R (R Z7734 u40 40) u104 104),Z2373,Z2373⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z657 79),(R Z4596 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1853,(R Z5861 u126 126),Z1853,Z1853⟩,(R u49 Z2610 49),Z3452⟩,⟨⟨(R Z810 u76 76),Z4859,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7114 u28 28) u92 92),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R (R Z2805 u86 86) u126 126),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3688,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z917,(R (R (R Z4905 u22 22) u76 76) u86 86),Z917,Z917⟩,⟨Z2099,Z7127,Z2099,Z2099⟩,(R u63 Z2823 63)⟩,⟨⟨(R u1 Z213 1),Z3884,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1298 26),(R Z5158 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2251,(R (R Z7633 u28 28) u92 92),Z2251,Z2251⟩,(R u63 Z3035 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z4282 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z7749 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,(R u127 Z3248 127)⟩,⟨⟨Z680,Z4616,Z680,Z680⟩,⟨(R Z1866 u104 104),Z6738,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2632 113),Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4965 u76 76) u126 126),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2140,Z7162,Z2140,Z2140⟩,(R (R Z2882 u24 24) u40 40)⟩,⟨⟨(R Z270 u22 22),(R Z4046 u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5321 u22 22) u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7651 u28 28) u92 92),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R Z3094 u28 28)⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4312 u22 22) u86 86) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1750,(R (R (R Z5416 u22 22) u86 86) u126 126),Z1750,Z1750⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7777 u40 40) u104 104),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,(R u63 Z3273 63)⟩,⟨⟨Z710,(R Z4660 u106 106),Z710,Z710⟩,⟨Z1920,(R (R Z6864 u40 40) u104 104),Z1920,Z1920⟩,(R Z2673 u20 20),Z3519⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u88 Z1161 88),(R (R Z5020 u76 76) u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2156,(R (R Z7426 u28 28) u92 92),Z2156,Z2156⟩,(R u113 Z2943 113)⟩,⟨⟨(R u15 Z309 15),(R Z4108 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1495 u95 95),(R (R Z5360 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2330,(R (R Z7680 u28 28) u92 92),Z2330,Z2330⟩,(R Z3123 u92 92)⟩,⟨⟨(R u79 Z550 79),Z4456,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1798,(R (R Z5773 u106 106) u126 126),Z1798,Z1798⟩,⟨(R u113 Z2534 113),Z7811,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3327⟩,⟨⟨(R u15 Z731 15),Z4712,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1957,Z6982,Z1957,Z1957⟩,(R u49 Z2707 49),Z3593⟩⟩,⟨⟨⟨Z146,Z3861,Z146,Z146⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5055 u76 76) u126 126),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,(R (R Z7569 u28 28) u92 92),Z2230,Z2230⟩,(R u26 Z2983 26)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4180,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R Z5378 u22 22) u86 86),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨Z2358,(R (R Z7714 u40 40) u104 104),Z2358,Z2358⟩,Z3192⟩,⟨⟨(R u15 Z619 15),Z4546,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1828,(R Z5816 u126 126),Z1828,Z1828⟩,⟨(R u113 Z2568 113),(R (R Z7832 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3397⟩,⟨⟨(R u15 Z764 15),(R (R Z4788 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1993,Z7029,Z1993,Z1993⟩,(R Z2776 u22 22),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2108,Z7133,Z2108,Z2108⟩,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z227 65),(R Z3974 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5174 u106 106),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2255,(R (R Z7637 u28 28) u92 92),Z2255,Z2255⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4290 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R Z7753 u40 40) u104 104),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,(R u127 Z3254 127)⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨Z1871,(R (R Z6818 u28 28) u92 92),Z1871,Z1871⟩,(R u113 Z2636 113),Z3488⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3761,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1069,(R Z5004 u76 76),Z1069,Z1069⟩,⟨Z2144,(R (R Z7300 u40 40) u104 104),Z2144,Z2144⟩,Z2886⟩,⟨⟨Z282,(R (R (R Z4059 u22 22) u76 76) u86 86),Z282,Z282⟩,⟨(R Z1393 u95 95),(R (R Z5325 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7666 u28 28) u92 92),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3099⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4348,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1759 u106 106),(R Z5732 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2514 49),(R (R Z7781 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z715,(R (R Z4672 u106 106) u126 126),Z715,Z715⟩,⟨Z1929,(R (R Z6889 u28 28) u92 92),Z1929,Z1929⟩,(R u84 Z2683 84),Z3538⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,(R Z5027 u76 76),Z1168,Z1168⟩,⟨Z2189,(R (R Z7446 u40 40) u104 104),Z2189,Z2189⟩,(R u113 Z2953 113)⟩,⟨⟨(R u79 Z331 79),(R (R Z4126 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1500,(R (R Z5365 u22 22) u86 86),Z1500,Z1500⟩,⟨(R Z2344 u111 111),(R (R Z7685 u28 28) u92 92),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3136 63)⟩,⟨⟨(R u79 Z557 79),Z4480,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1810,(R Z5785 u126 126),Z1810,Z1810⟩,⟨(R u113 Z2538 113),(R (R Z7819 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3353⟩,⟨⟨(R u79 Z743 79),Z4724,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1967,(R (R Z6994 u40 40) u104 104),Z1967,Z1967⟩,(R u113 Z2732 113),Z3613⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1254,(R (R Z5077 u22 22) u86 86),Z1254,Z1254⟩,⟨(R Z2238 u111 111),(R (R Z7575 u28 28) u92 92),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3013 u90 90) u126 126)⟩,⟨⟨(R u88 Z382 88),(R (R Z4254 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z5383 u22 22) u86 86) u106 106),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨Z2362,Z7722,Z2362,Z2362⟩,Z3197⟩,⟨⟨(R u15 Z631 15),(R Z4564 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1838,(R Z5839 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2573 113),Z7845,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3432⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7100 u40 40) u104 104),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z2782,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z969,Z969⟩,⟨(R Z2130 u106 106),(R (R Z7152 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z2849 127)⟩,⟨⟨(R u65 Z238 65),Z4002,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1361,(R Z5192 u126 126),Z1361,Z1361⟩,⟨Z2259,(R (R Z7641 u28 28) u92 92),Z2259,Z2259⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4298 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1723,(R (R Z5408 u22 22) u86 86),Z1723,Z1723⟩,⟨(R Z2477 u47 47),Z7759,(R Z2477 u47 47),(R Z2477 u47 47)⟩,(R u63 Z3265 63)⟩,⟨⟨Z697,Z4640,Z697,Z697⟩,⟨Z1894,(R (R Z6832 u40 40) u104 104),Z1894,Z1894⟩,Z2653,Z3495⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3765,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1074 u86 86),(R Z5009 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2148,(R (R Z7342 u28 28) u92 92),Z2148,Z2148⟩,(R u88 Z2900 88)⟩,⟨⟨(R Z294 u86 86),(R Z4084 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1471 u31 31),(R (R Z5343 u22 22) u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2304,(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),Z2304,Z2304⟩,Z3109⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4368 u126 126),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1763 u106 106),Z5748,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2526 113),(R (R Z7798 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R Z3316 u126 126)⟩,⟨⟨Z719,Z4688,Z719,Z719⟩,⟨Z1933,(R (R Z6959 u28 28) u92 92),Z1933,Z1933⟩,(R u84 Z2689 84),Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5038 u76 76) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2212 u47 47),(R (R Z7469 u40 40) u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z2965⟩,⟨⟨(R u79 Z341 79),Z4142,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1507 26),(R (R Z5369 u22 22) u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2349,Z7692,Z2349,Z2349⟩,(R u127 Z3163 127)⟩,⟨⟨Z580,Z4500,Z580,Z580⟩,⟨Z1815,(R Z5797 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2544 49),(R (R Z7824 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3373⟩,⟨⟨(R u79 Z751 79),(R Z4740 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1971 u104 104),(R (R Z7009 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2743 113),Z3617⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3876,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1282 u90 90),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,Z7592,Z2243,Z2243⟩,(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,⟨⟨(R u88 Z393 88),(R (R Z4266 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1629 u28 28) u31 31),(R (R Z5388 u22 22) u86 86),(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨Z2366,Z7727,Z2366,Z2366⟩,Z3201⟩,⟨⟨(R u79 Z647 79),Z4584,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1847,(R Z5848 u106 106),Z1847,Z1847⟩,(R u49 Z2597 49),Z3437⟩,⟨⟨(R u79 Z792 79),(R (R Z4797 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2022,(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),Z2022,Z2022⟩,(R Z2802 u86 86),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2135,(R (R Z7156 u40 40) u104 104),Z2135,Z2135⟩,Z2859⟩,⟨⟨Z249,Z4030,Z249,Z249⟩,⟨Z1381,(R (R Z5317 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2273,(R (R Z7647 u28 28) u92 92),Z2273,Z2273⟩,Z3071⟩,⟨⟨Z463,(R (R Z4304 u22 22) u86 86),Z463,Z463⟩,⟨Z1733,(R (R Z5412 u22 22) u86 86),Z1733,Z1733⟩,⟨Z2493,Z7766,Z2493,Z2493⟩,(R u63 Z3269 63)⟩,⟨⟨Z705,(R Z4652 u106 106),Z705,Z705⟩,⟨Z1901,(R (R Z6841 u40 40) u104 104),Z1901,Z1901⟩,(R Z2669 u20 20),Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5014 u76 76) u106 106),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2152,(R (R Z7381 u40 40) u104 104),Z2152,Z2152⟩,(R u49 Z2920 49)⟩,⟨⟨(R Z298 u86 86),(R (R Z4096 u76 76) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1481,(R (R Z5349 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2326,(R (R Z7674 u28 28) u92 92),Z2326,Z2326⟩,(R Z3119 u92 92)⟩,⟨⟨(R u15 Z518 15),(R Z4442 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1788,Z5757,Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R (R Z7802 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3320⟩,⟨⟨Z723,Z4700,Z723,Z723⟩,⟨Z1943,(R (R Z6977 u28 28) u92 92),Z1943,Z1943⟩,(R u84 Z2693 84),Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1217 88),(R Z5045 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2219,(R (R Z7473 u40 40) u104 104),Z2219,Z2219⟩,Z2977⟩,⟨⟨Z349,Z4160,Z349,Z349⟩,⟨Z1516,(R (R Z5373 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2353,Z7696,Z2353,Z2353⟩,(R Z3175 u126 126)⟩,⟨⟨(R Z589 u28 28),Z4520,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1821,Z5805,Z1821,Z1821⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7828 u40 40) u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3392⟩,⟨⟨(R u15 Z760 15),(R (R Z4750 u76 76) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1975,(R (R Z7018 u40 40) u104 104),Z1975,Z1975⟩,Z2755,Z3632⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3880,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1287,(R (R Z5085 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2247,(R (R Z7614 u40 40) u104 104),Z2247,Z2247⟩,(R u63 Z3024 63)⟩,⟨⟨(R u1 Z411 1),(R (R Z4276 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 Z1647 88),(R (R Z5394 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2376,(R (R Z7741 u40 40) u104 104),Z2376,Z2376⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z658 79),Z4600,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1858,(R Z5871 u126 126),Z1858,Z1858⟩,(R u113 Z2621 113),Z3455⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4861 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7115 u28 28) u92 92),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z2806,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24137 ok24137)
