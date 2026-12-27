import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37213 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359035) (lf 12818645072) (lf 155653)) (node (lf 88859811120685952419553314) (lf 1117010368419266646) (lf 8117333094534983532580) (lf 88859811120685952419553314)) (node (lf 125358017388738) (lf 98961684070444) (lf 125358017388738) (lf 125358017388738)) (node (lf 7047274567) (lf 945830694914506760) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3408241) (lf 6936741458422261956616) (lf 10403029131)) (node (lf 16174817425) (lf 123154966675472) (lf 7969840207837843128358) (lf 16174817425)) (node (lf 44535388872717) (lf 963865983540953134) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679219) (lf 115461539381268) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 89620667662364) (lf 7231871351402665394188) (lf 1812111379)) (node (lf 31339772796951) (lf 7896044218846057807900) (lf 9002893914660080746552) (lf 31339772796951)) (node (lf 64327135158293) (lf 1008919578711539770) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284696) (lf 1098983323579875366) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663781805736230924) (lf 878307492667850806) (lf 1098969576328445972) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 98961684070440) (lf 945864778902536262) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 117656066375764) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 105015977574460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3260741) (lf 118754235899992) (lf 1335443)) (node (lf 31338833158153) (lf 702640709660016656) (lf 828752498369429540) (lf 31338833158153)) (node (lf 7047012421) (lf 1116994970222805036) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 860278797688422412) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 7305757404690416893960) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 819740897712603164) (lf 6936804527508742930474) (lf 133602945179827)) (node (lf 14832738445) (lf 864790090139303988) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867061) (lf 1004400584444756004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645553156100) (lf 15033983016) (lf 6936804511016068513804) (lf 10182981059645553156100)) (node (lf 9076653869361651826838) (lf 918820094212669468) (lf 882808886426894396) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 981890277923520576) (lf 119311441748167) (lf 119311441748167)) (node (lf 1130536563082215610) (lf 1098983323848310826) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 778267) (lf 107214866645050) (lf 103361072824340) (lf 778267)) (node (lf 35738221912093) (lf 100063880069160) (lf 1098993765584617552) (lf 35738221912093)) (node (lf 778331) (lf 1117015867252473942) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 1004413780731969604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 6936606350433440595976) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 79173159026704) (lf 891802891542118436) (lf 90068884532266470469812234)) (node (lf 7047094281) (lf 117653516222508) (lf 7047094281) (lf 7047094281)) (node (lf 16108044516) (lf 122604942393356) (lf 16108044516) (lf 16108044516))) (node (node (lf 1171471) (lf 3539327) (lf 9002902895471056437256) (lf 1171471)) (node (lf 29140480991253) (lf 918820090991181852) (lf 990885382684540970) (lf 29140480991253)) (node (lf 1071978770998018190) (lf 1008926175378751540) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 972882533879054372) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139145) (lf 119857706909740) (lf 9002893890470824935436) (lf 14564139145)) (node (lf 11511308765289750364200) (lf 1080987066341130268) (lf 990895279094595644) (lf 11511308765289750364200)) (node (lf 8120901719) (lf 1008919579919499340) (lf 8120901719) (lf 8120901719)) (node (lf 974943) (lf 990896933328093234) (lf 974943) (lf 974943))) (node (node (lf 4362346525) (lf 123158390112320) (lf 115454224498708) (lf 4362346525)) (node (lf 105565801316508) (lf 112158508154920) (lf 105565801316508) (lf 105565801316508)) (node (lf 942183) (lf 105015977697340) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 122608700686404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 7231862342004387381256) (lf 11208417415)) (node (lf 61026049810471) (lf 819734302656217104) (lf 6567806593440074252326) (lf 61026049810471)) (node (lf 120410282221707) (lf 136347764326444) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943791) (lf 122607492284436) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 107212048400400) (lf 1098955282677137420) (lf 7600842263877932630150)) (node (lf 134702591025331) (lf 7527082315773431414812) (lf 972875381953134642) (lf 134702591025331)) (node (lf 102158438020455122562727954) (lf 9150503894947532996662) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305946681) (lf 1004410480183771174) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 981880387217866798) (lf 747687700647411732) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 131948911886376) (lf 990899676335702084) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1080977167783460942) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958079) (lf 101161445752888) (lf 1958079) (lf 1958079))) (node (node (lf 88255274378863047984037892) (lf 981897981551394894) (lf 6789149506826970382372) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 1117012562409111592) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 860288693024784392) (lf 1990819) (lf 1990819)) (node (lf 3408175) (lf 111057050402890) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 134148203995216) (lf 1106053)) (node (lf 127005338427527) (lf 1080983770423492698) (lf 6936777502612443775012) (lf 127005338427527)) (node (lf 1630279) (lf 98964368425004) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1004421473286946824) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3506545) (lf 7231925392399170682888) (lf 13624270987)) (node (lf 131954281660560) (lf 1008923973939544080) (lf 7969876236634862157862) (lf 131954281660560)) (node (lf 12249052440094493458444) (lf 1116988373153251374) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16443662547) (lf 120959097602068) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 95668450738216) (lf 9002758782482003574796) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 864776895999770652) (lf 945857082321141816) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 8043744288718243676218) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410180837560) (lf 882810541734133802) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 121508719730829) (lf 123157517459510) (lf 97861903990804) (lf 121508719730829)) (node (lf 35738222026797) (lf 1080962874132037672) (lf 1098987168514834502) (lf 35738222026797)) (node (lf 68725718491165) (lf 119855089664084) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293443) (lf 972882535489667132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3490121) (lf 120959097700444) (lf 872488965)) (node (lf 10920724715757726105608) (lf 1008892088101863440) (lf 846766895268331556) (lf 10920724715757726105608)) (node (lf 5436399625) (lf 963875879145439276) (lf 5436399625) (lf 5436399625)) (node (lf 1958123) (lf 860288693293219852) (lf 1958123) (lf 1958123))) (node (node (lf 112709673787531) (lf 3375485) (lf 7305793433487435923464) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 927827290380107804) (lf 9002839863767970807850) (lf 6863008549520194945170)) (node (lf 61028331806795) (lf 9150503893848021368884) (lf 61028331806795) (lf 61028331806795)) (node (lf 112434528969722038816768052) (lf 1004406082002976804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237139) (lf 95668450738220) (lf 7231970430594467725324) (lf 1237139)) (node (lf 31339772813353) (lf 1008919576698273820) (lf 891816085681651772) (lf 31339772813353)) (node (lf 119311441649815) (lf 105561438453824) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 1004406082942500914) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 123158390063162) (lf 107757508788244) (lf 86441664369572614215221262)) (node (lf 68723570810925) (lf 1080966172666970152) (lf 1098999263142838352) (lf 68723570810925)) (node (lf 1827035) (lf 1080987070501879898) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 122608700489796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882795696314450053) (lf 3227987) (lf 630578721601978376) (lf 882795696314450053)) (node (lf 129204361715851) (lf 864770297587662864) (lf 945846087204864036) (lf 129204361715851)) (node (lf 1663051) (lf 136347495596076) (lf 1663051) (lf 1663051)) (node (lf 16107995340) (lf 990896930777956364) (lf 16107995340) (lf 16107995340))) (node (node (lf 5301723147) (lf 89619861667856) (lf 74773770665992) (lf 5301723147)) (node (lf 33538930286613) (lf 981870486713892892) (lf 1098971775352242218) (lf 33538930286613)) (node (lf 44535523155985) (lf 123157382922292) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130775) (lf 105014367158308) (lf 16712130775) (lf 16712130775))) (node (node (lf 118759605059720) (lf 10939760684) (lf 909804095912099852) (lf 118759605059720)) (node (lf 136901614297269) (lf 1116978477817331740) (lf 7748524331441874059332) (lf 136901614297269)) (node (lf 16711885015) (lf 1080976068271833164) (lf 16711885015) (lf 16711885015)) (node (lf 2105591) (lf 122607492726834) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 1116999922857476160) (lf 134148203872276) (lf 352291)) (node (lf 516151) (lf 119852807913512) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 630578720997998600) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 1004413780866187334) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3244381) (lf 8117306057544056471560) (lf 1122313)) (node (lf 11745452199) (lf 864770298930003984) (lf 765703203097755686) (lf 11745452199)) (node (lf 8043708269824413548682) (lf 810743596075876398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 103360468844564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907356971112272592904) (lf 810737553593761820) (lf 6789140486433576091660) (lf 82209907356971112272592904)) (node (lf 103916265447589) (lf 1008905283046899740) (lf 1098976173398753330) (lf 103916265447589)) (node (lf 981902380672499858) (lf 1080963973643927606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943288) (lf 105014501179430) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 1116988376039227438) (lf 882795691481792532) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 819750793317302312) (lf 8117513256112264724548) (lf 103916399648923)) (node (lf 138003407855771) (lf 8855401038958056620110) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067569) (lf 1004421476508172344) (lf 8658067569) (lf 8658067569))) (node (node (lf 125356406513826) (lf 113262784905294) (lf 747687703466000420) (lf 125356406513826)) (node (lf 1597507) (lf 1117024657037197352) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 882810539452432392) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 1004421477716131914) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1004423677276291154) (lf 1597573)) (node (lf 1035927981061849222) (lf 131956429316208) (lf 801730900605157412) (lf 1035927981061849222)) (node (lf 127007486173319) (lf 100061195714604) (lf 127007486173319) (lf 127007486173319)) (node (lf 1108016365720617126) (lf 74773770788872) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 6936804508817045258248) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 9150566924451595370512) (lf 972868784883367974) (lf 32439284441139)) (node (lf 13758980293) (lf 6863008549512073887796) (lf 13758980293) (lf 13758980293)) (node (lf 16846315731) (lf 6980100116) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 107214597963816) (lf 7231889365801174908940) (lf 14161436819)) (node (lf 101717107859607) (lf 864776898684125212) (lf 1098979471933440056) (lf 101717107859607)) (node (lf 51132995510293) (lf 1117015865373425722) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332411) (lf 105014769614890) (lf 8255332411) (lf 8255332411))) (node (node (lf 990895282651873420) (lf 107214598537270) (lf 846777889042399252) (lf 990895282651873420)) (node (lf 33539064504349) (lf 864791188308672552) (lf 990900776652734534) (lf 33539064504349)) (node (lf 121510733389981) (lf 1117024657037197396) (lf 121510733389981) (lf 121510733389981)) (node (lf 3244301) (lf 122608163815484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 134153237332072) (lf 1409392645)) (node (lf 32438747504683) (lf 810727101253877776) (lf 9002857874867945439268) (lf 32438747504683)) (node (lf 5973352517) (lf 105561438289964) (lf 5973352517) (lf 5973352517)) (node (lf 16040943819) (lf 882782499154460684) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479126669) (lf 3473789) (lf 8117450172732132589576) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 1080949679992406044) (lf 8117414162626811232298) (lf 8929061901273685835922)) (node (lf 100949364644900102929432590) (lf 9150512901047276126260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355885498596) (lf 1004411579561197604) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12282159251) (lf 100066497314860) (lf 846753702739410956) (lf 12282159251)) (node (lf 66524279136297) (lf 1080949679992766492) (lf 972880879511273532) (lf 66524279136297)) (node (lf 9076798002144061571270) (lf 1008926176184057920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056891) (lf 1004411580500721714) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 927847087293972544) (lf 107759119400980) (lf 1826971)) (node (lf 106115557187741) (lf 105558753935400) (lf 9003002015344788996178) (lf 106115557187741)) (node (lf 1153045214564942040) (lf 1117024664016584816) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 972885284470063172) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 74772159561736) (lf 2617368583)) (node (lf 1053944578863022218) (lf 1080943082922672144) (lf 1098968476817162276) (lf 1053944578863022218)) (node (lf 99739700883462732043010058) (lf 117656066375724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 122604942589964) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 972852293282758664) (lf 9731956871)) (node (lf 64325255864341) (lf 85770228826140) (lf 828760194950823986) (lf 64325255864341)) (node (lf 7583965261) (lf 837769591886659638) (lf 7583965261) (lf 7583965261)) (node (lf 16577781975) (lf 860280998456541222) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 819750800632234030) (lf 972854491232206860) (lf 6107144219)) (node (lf 12953526453) (lf 102258474057768) (lf 9002902928456405270596) (lf 12953526453)) (node (lf 51133398278219) (lf 9150548943038434689100) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 1004406083345154104) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 963882483530252364) (lf 1098993765584617492) (lf 1400995)) (node (lf 1564855) (lf 8322187304) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 122604673466376) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 972886377539240006) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9731907717) (lf 3162467) (lf 6789149491433807593480) (lf 9731907717)) (node (lf 16040452263) (lf 1008918476381323280) (lf 6936804525309719674918) (lf 16040452263)) (node (lf 1679437) (lf 837765193840148526) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138960) (lf 122608700391444) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10035389081661512712200) (lf 878307490923020316) (lf 738667310071709708) (lf 10035389081661512712200)) (node (lf 846777897163571364) (lf 6863008536317934354460) (lf 7969840217733447778360) (lf 846777897163571364)) (node (lf 48933972369477) (lf 1008923976489680950) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 1004418176765280294) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537050976269) (lf 837768497676632116) (lf 990882084149297172) (lf 33537050976269)) (node (lf 138001394393243) (lf 123156979630120) (lf 972885278631592004) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 8855419053356566134862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 101162049855544) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368103) (lf 15033983060) (lf 747687705076613156) (lf 1368103)) (node (lf 680003) (lf 819750793317302316) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 891787499385962504) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 1098989372571549770) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1099000918718709842) (lf 1597575)) (node (lf 57727112241189) (lf 15033983100) (lf 7305739405685070168100) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 864793387331960876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 1099000913752653832) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957921293) (lf 3408249) (lf 7969822176946659196936) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 9150666003643397701648) (lf 972868785957175334) (lf 92487031301390908245950482)) (node (lf 13758980237) (lf 7084387492795500675124) (lf 13758980237) (lf 13758980237)) (node (lf 2007157) (lf 860278799299035172) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 10939433000) (lf 765688909446594572) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 8043699236229295472668) (lf 9002983986652628320312) (lf 135801968418967)) (node (lf 48934106587207) (lf 927847081992372288) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 990896932791222314) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 918841538850160698) (lf 101162049536020) (lf 270351)) (node (lf 68723570860061) (lf 963870381587218472) (lf 111057654382666) (lf 68723570860061)) (node (lf 123160135155868) (lf 8855419057754612645974) (lf 123160135155868) (lf 123160135155868)) (node (lf 3375377) (lf 891820484734795844) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 6051162634893771505672) (lf 4630683653)) (node (lf 58827831894059) (lf 79170474672144) (lf 7748515306650433257508) (lf 58827831894059)) (node (lf 5973254153) (lf 1117004865827602476) (lf 5973254153) (lf 5973254153)) (node (lf 15772246187) (lf 909832137485139980) (lf 15772246187) (lf 15772246187))) (node (node (lf 918813498284261508) (lf 3383707) (lf 7748524298456525225992) (lf 918813498284261508)) (node (lf 64325255864371) (lf 810733698323677212) (lf 7969876238833885413418) (lf 64325255864371)) (node (lf 131405532684431) (lf 1116991671688134708) (lf 131405532684431) (lf 131405532684431)) (node (lf 134706416615604) (lf 90166329475108) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429905047) (lf 105564055535660) (lf 7748515293456293724172) (lf 14429905047)) (node (lf 66524816023593) (lf 1008923974744850460) (lf 945859282820808764) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 9150666030031676768320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 945860937054306354) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 981890282822516800) (lf 108858631045140) (lf 1564815)) (node (lf 105565801365684) (lf 105561438289960) (lf 105565801365684) (lf 105565801365684)) (node (lf 843877) (lf 12818571284) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 990899676537126980) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 6125057697579801018376) (lf 11208302727)) (node (lf 33538124898317) (lf 810727103401459728) (lf 9002983975657512042532) (lf 33538124898317)) (node (lf 120410416455883) (lf 136354475212844) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 105014500835348) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 963877532305375248) (lf 747674506507747340) (lf 13892706443)) (node (lf 64324987297813) (lf 783712102706954268) (lf 9002857882564526833714) (lf 64324987297813)) (node (lf 50033618231379) (lf 864791189650931766) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 1004403883113906214) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 918841538044854318) (lf 945832894541742092) (lf 10537361547)) (node (lf 1116998273120780468) (lf 5637505064) (lf 909834883848290372) (lf 1116998273120780468)) (node (lf 121510733439179) (lf 1117015866581385292) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 1004411580903374904) (lf 2023663) (lf 2023663))) (node (node (lf 24741763391493) (lf 1117004870861127756) (lf 1098999263142838292) (lf 24741763391493)) (node (lf 11806492703664705601592) (lf 1117010363385823272) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 1004393985495842824) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 108858631249990) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033271307) (lf 3211625) (lf 8117315064743311228936) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 1008919575892967440) (lf 8117396146029278461990) (lf 8781505959233624260750)) (node (lf 51132458688581) (lf 9150449847353957941294) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 122609103093780) (lf 1974511) (lf 1974511))) (node (node (lf 9731940489) (lf 981891931620196380) (lf 6272640659568023879692) (lf 9731940489)) (node (lf 1098981675319574692) (lf 7896026204447548293148) (lf 882806687403638840) (lf 1098981675319574692)) (node (lf 64327672045651) (lf 864793388674187322) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283609) (lf 1004423674323501094) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85835946946058649289785356) (lf 98966986260532) (lf 828753594659684372) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 837768490630152232) (lf 1098986069003403332) (lf 138001260044443)) (node (lf 51133398294605) (lf 9150666037728258162766) (lf 51133398294605) (lf 51133398294605)) (node (lf 17248952545) (lf 882810542942093372) (lf 17248952545) (lf 17248952545))) (node (node (lf 56628540153895) (lf 981902379597906006) (lf 7231889378995314442276) (lf 56628540153895)) (node (lf 1728707) (lf 123156979630124) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 105012487913480) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 118760074313808) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 6980100176) (lf 155655)) (node (lf 88859811084653856798556166) (lf 117660831416406) (lf 765702103586127908) (lf 88859811084653856798556166)) (node (lf 112163408068740) (lf 123157382332460) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274535) (lf 1004418174752014344) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3441009) (lf 7231889363602151653384) (lf 11476770955)) (node (lf 12886327440) (lf 1080943082922999824) (lf 846767996390572070) (lf 12886327440)) (node (lf 51132727140365) (lf 981880382318870574) (lf 51132727140365) (lf 51132727140365)) (node (lf 7718199347) (lf 122609640030228) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 107212853706780) (lf 747674509326467084) (lf 3422724115)) (node (lf 65424767508519) (lf 9150422815860589019164) (lf 891813886658396216) (lf 65424767508519)) (node (lf 51133264076869) (lf 981886979388637242) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284664) (lf 1099000915765919782) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 918841538581725238) (lf 828760191729549332) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 963869282075574312) (lf 972886377069412422) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 123159932780628) (lf 68725718556749) (lf 68725718556749)) (node (lf 3219847) (lf 103360469008444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3293509) (lf 122610042863704) (lf 1597587)) (node (lf 57728185999397) (lf 7084252365015470014480) (lf 9002839860469435924516) (lf 57728185999397)) (node (lf 4765294601) (lf 102262903357484) (lf 4765294601) (lf 4765294601)) (node (lf 7449960491) (lf 1004393985764278284) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 846751502105542664) (lf 81000834017446539126980612)) (node (lf 102816485367955) (lf 837755296490520604) (lf 7231952432688632627242) (lf 102816485367955)) (node (lf 990904631520952460) (lf 9150449850652492824628) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528305913909) (lf 860288694903832612) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 131954482479144) (lf 828739302619283468) (lf 1237015)) (node (lf 9076653868811560468630) (lf 927827290783072284) (lf 7969876248729490063420) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 123158187900992) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329235005) (lf 860288695843356722) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 188431) (lf 981886984287633466) (lf 1098981670956531732) (lf 188431)) (node (lf 68723839311917) (lf 918836583665713192) (lf 118754235842640) (lf 68723839311917)) (node (lf 778327) (lf 123159664623702) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 107757508788287) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 7231754255613330292744) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 810727101253910544) (lf 7969885242734605287460) (lf 90068884532267569981440010)) (node (lf 7047159817) (lf 119852807913516) (lf 7047159817) (lf 7047159817)) (node (lf 131957100675276) (lf 945860934504169484) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 3154255887) (lf 95668450910254) (lf 945830694042075144) (lf 3154255887)) (node (lf 64324987412517) (lf 927827290380140572) (lf 93465468338218) (lf 64324987412517)) (node (lf 8781650092016033906830) (lf 9150566944242804670516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 1004421475165995044) (lf 7986667575) (lf 7986667575))) (node (node (lf 12349259912) (lf 15033720876) (lf 891789697402585100) (lf 12349259912)) (node (lf 11511308769138242388008) (lf 1117015863360159772) (lf 9003002003250161090620) (lf 11511308769138242388008)) (node (lf 8120901717) (lf 963882476215369804) (lf 8120901717) (lf 8120901717)) (node (lf 909407) (lf 1004423675128807474) (lf 909407) (lf 909407))) (node (node (lf 4362346513) (lf 1080969474624847936) (lf 118753162035220) (lf 4362346513)) (node (lf 1564735) (lf 113255335444520) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 107764958093380) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 1098986074036666436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 7305649318299359805448) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 1008906381753237520) (lf 6789167522324991524902) (lf 11142112669538808283150)) (node (lf 129207314800843) (lf 6715425586424339398702) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 105015708942356) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 89620666974236) (lf 6125057699778824273932) (lf 1187857)) (node (lf 103915996995749) (lf 810733700471226396) (lf 97863514849330) (lf 103915996995749)) (node (lf 102158438020456222074355730) (lf 7896134305132256542774) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621024313) (lf 891817740720455718) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12550627467) (lf 123156980588590) (lf 801730896981164052) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 136347495268392) (lf 107759119499332) (lf 94905178124558541550600218)) (node (lf 138003542139035) (lf 1117005965339295822) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445859000902036996286) (lf 1004418177973239864) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88255274414891845003001860) (lf 123159128072270) (lf 6936723459416915230756) (lf 88255274414891845003001860)) (node (lf 17248559293) (lf 131956428636200) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 1004403881100640264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440943) (lf 122609103142986) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 972892981051457618) (lf 1138821)) (node (lf 819750800901554310) (lf 1117012567442522202) (lf 7231925407792333471780) (lf 819750800901554310)) (node (lf 5839118407) (lf 837769590141796396) (lf 5839118407) (lf 5839118407)) (node (lf 16577781959) (lf 990866691188293640) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3539313) (lf 801715505831755784) (lf 11476885643)) (node (lf 131954281660560) (lf 9150548910053085855760) (lf 882796793409601574) (lf 131954281660560)) (node (lf 12249052438445024641036) (lf 95665833803822) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662515) (lf 120952655151124) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 98966985670696) (lf 6567806579146423091212) (lf 14161207443)) (node (lf 101717107957927) (lf 7896071240443822080028) (lf 972878680488017976) (lf 101717107957927)) (node (lf 48933972254741) (lf 1008923976758116410) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 882798991828877354) (lf 2056315) (lf 2056315))) (node (node (lf 103364630364300) (lf 123158390030390) (lf 972875381952888852) (lf 103364630364300)) (node (lf 35738222026781) (lf 1116991671687872552) (lf 945864780378947654) (lf 35738222026781)) (node (lf 12839352759550854397980) (lf 131956428636244) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3318163) (lf 990895278490615868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 120953259155548) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 702640715028725776) (lf 7969840206738331500580) (lf 10920940896786378440712)) (node (lf 7047159879) (lf 123158187737132) (lf 7047159879) (lf 7047159879)) (node (lf 2056427) (lf 860290892316508172) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093899) (lf 3391869) (lf 882780299124572168) (lf 112710479093899)) (node (lf 8929061901273753084066) (lf 85767544438812) (lf 7231970447087142141994) (lf 8929061901273753084066)) (node (lf 61028197556295) (lf 927840484922605620) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676543674628493180980) (lf 882810541331480612) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237127) (lf 95662008287276) (lf 846753701128798220) (lf 1237127)) (node (lf 66524279136309) (lf 963856087936303132) (lf 7969885255928744820796) (lf 66524279136309)) (node (lf 135804116164807) (lf 8043744292016778559552) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227422780) (lf 882810542271004722) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1269911) (lf 102265521143866) (lf 945863679390810132) (lf 1269911)) (node (lf 68723570810909) (lf 1116994970222805032) (lf 134148204068944) (lf 68723570810909)) (node (lf 1827031) (lf 1117015867520909402) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 945863686705791044) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3277139) (lf 738665108095533064) (lf 1105927)) (node (lf 837765199679471754) (lf 927820693310373904) (lf 972867685371740196) (lf 837765199679471754)) (node (lf 50033081294923) (lf 8322187308) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1004423672578670604) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 89619861700624) (lf 1098953083654373384) (lf 5301723143)) (node (lf 64325524332597) (lf 123155771654172) (lf 6936804531906789441586) (lf 64325524332597)) (node (lf 7583965263) (lf 9150666023434607001652) (lf 7583965263) (lf 7583965263)) (node (lf 16712130743) (lf 122606553202724) (lf 16712130743) (lf 16712130743))) (node (node (lf 14497022088) (lf 13087244332) (lf 8117477196528920117260) (lf 14497022088)) (node (lf 12953526455) (lf 95660598984744) (lf 7969885260326791331908) (lf 12953526455)) (node (lf 16711950553) (lf 1117004865827668044) (lf 16711950553) (lf 16711950553)) (node (lf 2105583) (lf 1098983324385181746) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 105564056027200) (lf 972892974139195412) (lf 417827)) (node (lf 516143) (lf 15033073704) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1004379691844468744) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 108858027147334) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2751602697) (lf 3277149) (lf 738665112659066888) (lf 2751602697)) (node (lf 11745452175) (lf 1008911879311458320) (lf 9002776811174164250662) (lf 11745452175)) (node (lf 8634004080183119200394) (lf 9150395804158429397038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 122608163454996) (lf 1974385) (lf 1974385))) (node (node (lf 10035389073414974177288) (lf 819744752848519196) (lf 6936714439023520940044) (lf 10035389073414974177288)) (node (lf 134702859493557) (lf 8855247889082935050268) (lf 7231970454783723536440) (lf 134702859493557)) (node (lf 1089988771729391762) (lf 1116992771199762486) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950812216) (lf 91265841102886) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 95668451377198) (lf 90165322481684) (lf 1286173)) (node (lf 138001394393267) (lf 837765192095219752) (lf 945863680867319876) (lf 138001394393267)) (node (lf 138003407790235) (lf 9150548944137946316878) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067521) (lf 990896933730746424) (lf 8658067521) (lf 8658067521))) (node (node (lf 125355399856260) (lf 117660831105108) (lf 7748380198661611896868) (lf 125355399856260)) (node (lf 565315) (lf 131949717749800) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 882780300131205128) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 1004423676739420234) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 115455701016658) (lf 1138823)) (node (lf 8486322024707295297670) (lf 136354475565176) (lf 9002812838871671652388) (lf 8486322024707295297670)) (node (lf 1035945575865442498) (lf 123157516566572) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274537) (lf 122604674154504) (lf 7047274537) (lf 7047274537))) (node (node (lf 1155085) (lf 3342709) (lf 7231952413996934955016) (lf 1155085)) (node (lf 32439284424723) (lf 1080987065535823888) (lf 91266445082662) (lf 32439284424723)) (node (lf 112713566560397) (lf 7084369478396991160372) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315699) (lf 14966128660) (lf 16846315699) (lf 16846315699))) (node (node (lf 945853788618670227) (lf 102265520603176) (lf 765688907835981836) (lf 945853788618670227)) (node (lf 135802102669479) (lf 7600977378459460927516) (lf 945857083797553208) (lf 135802102669479)) (node (lf 64327672045589) (lf 918839882737614912) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255266875) (lf 93464864358442) (lf 8255266875) (lf 8255266875))) (node (node (lf 120958896808076) (lf 864793393975787578) (lf 882806686598234132) (lf 120958896808076)) (node (lf 68723570860085) (lf 918834384642424872) (lf 1098987168515031110) (lf 68723570860085)) (node (lf 123709890863261) (lf 131949717749844) (lf 123709890863261) (lf 123709890863261)) (node (lf 3260685) (lf 1098983325056270396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 134148204068959) (lf 2483134469)) (node (lf 32438613270539) (lf 819734300642836496) (lf 7305793448880598712356) (lf 32438613270539)) (node (lf 7047094341) (lf 112155823800364) (lf 7047094341) (lf 7047094341)) (node (lf 16040943787) (lf 1004410478438940684) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 3506557) (lf 882780300735184904) (lf 112710479093893)) (node (lf 1482805) (lf 1116978477548240924) (lf 846770195413827626) (lf 1482805)) (node (lf 131405532717255) (lf 981883680853753908) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117027414004498612) (lf 909832139095752740) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642899) (lf 100060054863916) (lf 7305793435686459179020) (lf 14429642899)) (node (lf 35737953542185) (lf 1116978477548601372) (lf 990895278289190972) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 1080987068757049408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056887) (lf 909832140035276850) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 927848738507571264) (lf 1098986069003108372) (lf 1237135)) (node (lf 103916399665309) (lf 123158187737128) (lf 1098993765584797778) (lf 103916399665309)) (node (lf 123709958095064) (lf 131956428734576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473693) (lf 972885278027612228) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 945830694041583624) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1116971880478507024) (lf 945846088681275428) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 123159932780588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927759) (lf 1098983321835044876) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745239183) (lf 864780748316999696) (lf 990866691792273416) (lf 11745239183)) (node (lf 33538661720085) (lf 6641611578635998052380) (lf 7969840214434912895026) (lf 33538661720085)) (node (lf 5436448785) (lf 1008908583326662710) (lf 5436448785) (lf 5436448785)) (node (lf 16577781943) (lf 860285396503117862) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644171) (lf 837765199141748782) (lf 990868890010124300) (lf 3959644171)) (node (lf 136902151184565) (lf 105557411594280) (lf 909834882237677636) (lf 136902151184565)) (node (lf 104576584825608357357961290) (lf 963882478765523020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056431) (lf 882810542673657912) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 981896882039767116) (lf 990910671452045332) (lf 1466531)) (node (lf 1564847) (lf 981902372551442472) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 860277697908342792) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 1004421477447696454) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79174032212100) (lf 3309923) (lf 6936723444023752441864) (lf 79174032212100)) (node (lf 16040452239) (lf 927820693713305616) (lf 7231952430489609371686) (lf 16040452239)) (node (lf 44535388921925) (lf 1008908582789791790) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200723024) (lf 108864469516308) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 79724190736521) (lf 927831143905607708) (lf 7969732107153134878732) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 7084369465202851627036) (lf 846777891995222072) (lf 9002857885867424759972)) (node (lf 64327403610195) (lf 963870384137617462) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 972882534013272102) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129237020685) (lf 107214463991860) (lf 90166933094420) (lf 51129237020685)) (node (lf 102816351084699) (lf 1116988373152940072) (lf 9002983993249698086980) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 1080987069696573518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018097) (lf 122607895380024) (lf 17249018097) (lf 17249018097))) (node (node (lf 30239724216359) (lf 131954482479188) (lf 9002758795676143108132) (lf 30239724216359)) (node (lf 1614019) (lf 837765192095219756) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 1004411577682149384) (lf 2007269) (lf 2007269)) (node (lf 3408183) (lf 1099000918181838922) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 990910678095855704) (lf 1204363)) (node (lf 31338833174537) (lf 131954482577520) (lf 828752496758816804) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 102260219002924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161833) (lf 105012755857420) (lf 7584161833) (lf 7584161833))) (node (node (lf 42333143965709) (lf 3424633) (lf 8117396129536604045320) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 85764860084252) (lf 990883184466690086) (lf 92487031319405306755432466)) (node (lf 14832738501) (lf 837768492375031860) (lf 14832738501) (lf 14832738501)) (node (lf 68727597867123) (lf 1004393987374891044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981059645553156114) (lf 117660831105064) (lf 6789203536828359393292) (lf 10182981059645553156114)) (node (lf 7010591510958326464662) (lf 1008918477186629660) (lf 990893080071340088) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 7896134310629814681664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250203) (lf 1004423674591936554) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 927843788759089210) (lf 1098979471933243412) (lf 778273)) (node (lf 35738221977645) (lf 123157516566568) (lf 9002956974950468698186) (lf 35738221977645)) (node (lf 121510666272924) (lf 9150566962934502342742) (lf 121510666272924) (lf 121510666272924)) (node (lf 3408145) (lf 1004411581708681284) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 6124949611188743929864) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 123154966315024) (lf 7969876235535350530084) (lf 90067113590792198824411146)) (node (lf 7046995977) (lf 113255335444524) (lf 7046995977) (lf 7046995977)) (node (lf 16175161549) (lf 1004413776973873164) (lf 16175161549) (lf 16175161549))) (node (node (lf 918820095555379338) (lf 3408255) (lf 7969885227341442498568) (lf 918820095555379338)) (node (lf 33538661834789) (lf 819740897712635932) (lf 882798992432857130) (lf 33538661834789)) (node (lf 1071978770998051014) (lf 98964368687156) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136355885383860) (lf 122606553006116) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 12416376969) (lf 107215269134380) (lf 7969876222341210996748) (lf 12416376969)) (node (lf 11511056563710617616424) (lf 8855401011470265925660) (lf 9002956967253887303740) (lf 11511056563710617616424)) (node (lf 1777753) (lf 1116998269026631744) (lf 1777753) (lf 1777753)) (node (lf 1007727) (lf 1004418177570586674) (lf 1007727) (lf 1007727))) (node (node (lf 1826959) (lf 981891934036115520) (lf 1098987168514752532) (lf 1826959)) (node (lf 864795044787683484) (lf 112155823800360) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 876645) (lf 105014769737770) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 1004423676336767044) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 6272631650169745866760) (lf 13355786375)) (node (lf 33538124849165) (lf 1008905282241593360) (lf 990882084955062308) (lf 33538124849165)) (node (lf 129206509478091) (lf 15033401388) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194319) (lf 122606686879764) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 981891930814890000) (lf 882782497342128140) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 6715425576528734748700) (lf 882803388868755506) (lf 93091568025198314593337364)) (node (lf 102158438020456222141603906) (lf 1008911881861595190) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 860290894061338662) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550643867) (lf 95668451049518) (lf 9002956940865608237068) (lf 12550643867)) (node (lf 1531963) (lf 117653515894824) (lf 9002920942854914785348) (lf 1531963)) (node (lf 138003542139091) (lf 123158993535052) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023647) (lf 909832140437930040) (lf 2023647) (lf 2023647))) (node (node (lf 55528357437477) (lf 112163273277516) (lf 134148204068884) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 117656066375720) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 1004396184519131144) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 122608834904134) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033517067) (lf 3342697) (lf 747672311913824264) (lf 5033517067)) (node (lf 12953444497) (lf 9150512881256066826256) (lf 828753597881057318) (lf 12953444497)) (node (lf 42336231399437) (lf 864786794288775214) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 12818448404) (lf 2105585) (lf 2105585))) (node (node (lf 79724123619464) (lf 123156242333724) (lf 6567788564747913576460) (lf 79724123619464)) (node (lf 1098981675520925860) (lf 9150404801462079504412) (lf 7748515317645549535288) (lf 1098981675520925860)) (node (lf 51132995624981) (lf 1008911882130030650) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283577) (lf 105014501376038) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280084) (lf 107214464319540) (lf 882796790993436692) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 864790088797028392) (lf 909835981749305414) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 981902372551442516) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248952513) (lf 1004410481660166204) (lf 17248952513) (lf 17248952513))) (node (node (lf 30239724199943) (lf 123159664943190) (lf 765702101975515172) (lf 30239724199943)) (node (lf 1613893) (lf 819754091852234796) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 74773166686216) (lf 16443547813) (lf 16443547813)) (node (lf 3211577) (lf 118753631862864) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 286739) (lf 3440955) (lf 14966128720) (lf 286739)) (node (lf 88859811120682653817520134) (lf 123159933378650) (lf 9002776810074652622884) (lf 88859811120682653817520134)) (node (lf 125357547602052) (lf 1080962874132037676) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 972882532000006152) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3457393) (lf 765686708812726280) (lf 13624254603)) (node (lf 16107700398) (lf 1116971880478834704) (lf 882796791798988838) (lf 16107700398)) (node (lf 51132458639373) (lf 123156979941422) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 118760074313748) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 10939105320) (lf 7969741114352389636108) (lf 5570207763)) (node (lf 30239992635415) (lf 837755300919853084) (lf 7969885253729721565240) (lf 30239992635415)) (node (lf 64327672078421) (lf 123157785247802) (lf 64327672078421) (lf 64327672078421)) (node (lf 1121531563521802424) (lf 860290894329774122) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572230797) (lf 107214598209590) (lf 846774590507466772) (lf 121506572230797)) (node (lf 1548349) (lf 981883680853491752) (lf 990900775847329862) (lf 1548349)) (node (lf 51132995575837) (lf 1080983764853276756) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227907) (lf 945860937725395004) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1098997069152944216) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 7526974222785304559632) (lf 7231970443788607258660) (lf 57727112224777)) (node (lf 5973352519) (lf 927847081589604396) (lf 5973352519) (lf 5973352519)) (node (lf 8255266859) (lf 860280996711710732) (lf 8255266859) (lf 8255266859))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 7969840191345168711688) (lf 81000834017453136196747268)) (node (lf 133603213615283) (lf 864776894657396764) (lf 828755795293700138) (lf 133603213615283)) (node (lf 1695823) (lf 864790092823658548) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 1004403882979688484) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691175955) (lf 136350381572136) (lf 828739304229896204) (lf 3691175955)) (node (lf 1515577) (lf 7896134290838605381660) (lf 882808888037507132) (lf 1515577)) (node (lf 119311441748119) (lf 1080969471202066496) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619420) (lf 1004403883919212594) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 778263) (lf 981891933633462330) (lf 891820483057057812) (lf 778263)) (node (lf 68723839311901) (lf 102260219002920) (lf 1098997064119550032) (lf 68723839311901)) (node (lf 778319) (lf 9150666042126304673878) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 107764957970500) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 7305541231908302716936) (lf 13221601413)) (node (lf 102816082649227) (lf 819734300642869264) (lf 891802893152731172) (lf 102816082649227)) (node (lf 12101532535098593296392) (lf 15033073708) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16108044492) (lf 972882532268441612) (lf 16108044492) (lf 16108044492))) (node (node (lf 5301739535) (lf 13086916643) (lf 972852292208951304) (lf 5301739535)) (node (lf 64324987412501) (lf 85767544471580) (lf 1098971775352045610) (lf 64324987412501)) (node (lf 5436465229) (lf 1080987067951743028) (lf 5436465229) (lf 5436465229)) (node (lf 16712130803) (lf 990896932388569124) (lf 16712130803) (lf 16712130803))) (node (node (lf 14496743560) (lf 15033983020) (lf 7969885229540465754124) (lf 14496743560)) (node (lf 106115288719541) (lf 123155772309532) (lf 1098981670956892220) (lf 106115288719541)) (node (lf 136904298930391) (lf 981896874993287244) (lf 136904298930391) (lf 136904298930391)) (node (lf 115457138689183988937637950) (lf 105015306682418) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 303139) (lf 1080971125838446656) (lf 120952453726228) (lf 303139)) (node (lf 532543) (lf 123159127375912) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 115461539487826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 1098986069003329604) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 738665111048454152) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 837748701165731856) (lf 6936741474914936373286) (lf 11142328850567594852366)) (node (lf 120410416439435) (lf 6862999539014284247086) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 122607894986772) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 89620667007004) (lf 6272631652368769122316) (lf 44531361882121)) (node (lf 134702859460787) (lf 7896017197248293535772) (lf 1098976173398556722) (lf 134702859460787)) (node (lf 133605361377491) (lf 1008919578443104310) (lf 133605361377491) (lf 133605361377491)) (node (lf 66527500640313) (lf 1004411579695415334) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 123158389964846) (lf 828752495148040212) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 8321859624) (lf 1098986069003206724) (lf 94905178124557991190806554)) (node (lf 138003407855819) (lf 8043744299713359953998) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 972882535221231672) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044026257412) (lf 123159128334414) (lf 7231871364596804927524) (lf 88255274414894044026257412)) (node (lf 17248559289) (lf 136354475212840) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 860290892048072712) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 1004418179181199434) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1004421478253002834) (lf 1204357)) (node (lf 1035927981531652258) (lf 119859854671962) (lf 801730898994544676) (lf 1035927981531652258)) (node (lf 127008023109831) (lf 864791188308672556) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1004423672310235144) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3178869) (lf 801715507442368520) (lf 13624369291)) (node (lf 16107700368) (lf 963849493416689680) (lf 9002893904764476096550) (lf 16107700368)) (node (lf 12249052440094493409292) (lf 1008923975952810030) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577880275) (lf 122610311200788) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 107214463729704) (lf 6789167508031340363788) (lf 12013756563)) (node (lf 101717107957911) (lf 1008911880116764700) (lf 990893079265935416) (lf 101717107957911)) (node (lf 64327403610133) (lf 963872583160873018) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615707) (lf 891817740988891178) (lf 8389615707) (lf 8389615707))) (node (node (lf 120956816408716) (lf 1116992774085738550) (lf 97863514603540) (lf 120956816408716)) (node (lf 68723839311931) (lf 98964368425000) (lf 9002956972751445442630) (lf 68723839311931)) (node (lf 123709890977997) (lf 136354475212884) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293449) (lf 1004423675799896124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 122610311299164) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 79167790317584) (lf 8117414159328276348964) (lf 10920940896786378424328)) (node (lf 5973270537) (lf 1080969471201902636) (lf 5973270537) (lf 5973270537)) (node (lf 1925323) (lf 1004406080392364044) (lf 1925323) (lf 1925323))) (node (node (lf 86321394720901) (lf 3416479) (lf 7748515291257270468616) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 963856087935942684) (lf 846770193803214890) (lf 8929043885775664726162)) (node (lf 61028197556239) (lf 1008919578308886580) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641320629) (lf 882795693293994020) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1499287) (lf 98966985670700) (lf 7969840193544191967244) (lf 1499287)) (node (lf 35737953558569) (lf 981870486714220572) (lf 891816087292264508) (lf 35737953558569)) (node (lf 118211661586583) (lf 1008923977160769600) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675216444) (lf 882803389875388466) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269903) (lf 107214866972730) (lf 972885277557686292) (lf 1269903)) (node (lf 68723570745373) (lf 102262903357480) (lf 8117540285406610391122) (lf 68723570745373)) (node (lf 1827023) (lf 123159933059162) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 945863680263340100) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 828737101985120264) (lf 2617319431)) (node (lf 1053944579064422562) (lf 79170474704912) (lf 990882084149657636) (lf 1053944579064422562)) (node (lf 58829040082955) (lf 123159664312364) (lf 58829040082955) (lf 58829040082955)) (node (lf 7584211023) (lf 105012756545548) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 783715955024183312) (lf 945830695518486536) (lf 5301985295)) (node (lf 31339638464533) (lf 1080949679992438812) (lf 828760193340211250) (lf 31339638464533)) (node (lf 5436465169) (lf 1116991671956865076) (lf 5436465169) (lf 5436465169)) (node (lf 16577880279) (lf 1098983323445657636) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 810743601377476654) (lf 909804097522712588) (lf 1269787)) (node (lf 136902151184567) (lf 98959536521256) (lf 8117459212916736180292) (lf 136902151184567)) (node (lf 136354476007638) (lf 8043744298613848326220) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105567) (lf 1099000916571226162) (lf 2105567) (lf 2105567))) (node (node (lf 1351843) (lf 107215269625920) (lf 990907372917112852) (lf 1351843)) (node (lf 1581247) (lf 131948912214056) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 105012487421960) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 122608834707526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 9002749773083725561864) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 864770301614358544) (lf 6789203551122010554406) (lf 16040452267)) (node (lf 8634058123378647646346) (lf 819750795330633774) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323209296) (lf 107764957872148) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728588) (lf 837759151358033948) (lf 7231862344203410636812) (lf 10035389081661512728588)) (node (lf 134702591025317) (lf 9150395794262824747036) (lf 846777890384609336) (lf 134702591025317)) (node (lf 1089990970752647314) (lf 100063880314934) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643491687329514818043960) (lf 122606687223846) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537051025429) (lf 107214061666350) (lf 945846087204503572) (lf 33537051025429)) (node (lf 103916399583387) (lf 864786790262095912) (lf 9002956971651933814852) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 963883578277150798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 1004423675531460664) (lf 8658034801) (lf 8658034801))) (node (node (lf 1026919682161262724) (lf 119859854393428) (lf 7969741127546529169444) (lf 1026919682161262724)) (node (lf 581699) (lf 136347764326440) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1004410478170505224) (lf 7852564549) (lf 7852564549)) (node (lf 3326259) (lf 111057654505546) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 122609640210514) (lf 1204359)) (node (lf 31338833174565) (lf 136354475827320) (lf 6936804524210208047140) (lf 31338833174565)) (node (lf 963883583311200390) (lf 1080963973643681836) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032805) (lf 1098983321566609416) (lf 8121032805) (lf 8121032805))) (node (node (lf 24740152582155) (lf 3252619) (lf 7305739390291907379208) (lf 24740152582155)) (node (lf 63225878470707) (lf 1117015862554853392) (lf 945847188192903206) (lf 63225878470707)) (node (lf 14832738507) (lf 819754093865517108) (lf 14832738507) (lf 14832738507)) (node (lf 16309182643) (lf 134153237331988) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 105564055535656) (lf 7969759128750899150860) (lf 46732801187861)) (node (lf 100617327796375) (lf 918820091528314908) (lf 9002956965054864048184) (lf 100617327796375)) (node (lf 64327135043605) (lf 1008918479602548800) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 945860936517435434) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 878307492936286266) (lf 101160438923284) (lf 270363)) (node (lf 33539064438813) (lf 927841584031383592) (lf 945866977925791818) (lf 33539064438813)) (node (lf 123160135155916) (lf 136347764326484) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293453) (lf 1099000917242314812) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 134155384815720) (lf 4630618117)) (node (lf 58827831877675) (lf 837748699420753936) (lf 7453367401470543560740) (lf 58827831877675)) (node (lf 5436383241) (lf 123158993141804) (lf 5436383241) (lf 5436383241)) (node (lf 16846250187) (lf 891817738975625228) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3539325) (lf 9002893888271801679880) (lf 702640716170477700)) (node (lf 31339638579237) (lf 85770228793372) (lf 7305793452179133595690) (lf 31339638579237)) (node (lf 113813078204559) (lf 123157382594612) (lf 113813078204559) (lf 113813078204559)) (node (lf 136355885498548) (lf 1004413778584485924) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 12282159239) (lf 102265520603180) (lf 7453367388276404027404) (lf 12282159239)) (node (lf 66524816023605) (lf 85770229153820) (lf 103361072988220) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 1117015865776078912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056879) (lf 1004413779524010034) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 107215269298240) (lf 108857020432404) (lf 1564823)) (node (lf 106115557138589) (lf 1080969471201902632) (lf 9003002018643323879512) (lf 106115557138589)) (node (lf 140752589668572) (lf 136354475245688) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 1004421477313478724) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 74773770174472) (lf 9597689991)) (node (lf 33538124898341) (lf 783705505637187600) (lf 9002956954059747770404) (lf 33538124898341)) (node (lf 99740291233316286277107722) (lf 1080983764853276716) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 105014366601236) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 878307490117713936) (lf 1098953083654569992) (lf 13892722831)) (node (lf 64325524299813) (lf 6862972507520915324956) (lf 8117414167024857743410) (lf 64325524299813)) (node (lf 7583965201) (lf 837769594571014198) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 1004400584578973734) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 864786796906020910) (lf 76972793921548) (lf 6107389979)) (node (lf 16711622837) (lf 112155286667304) (lf 7748542345840383574084) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 1008926176989364300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056415) (lf 882806688410271800) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 123158993854540) (lf 1098997064119549972) (lf 1351717)) (node (lf 1581121) (lf 123159664312360) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1004392885984198664) (lf 1892547) (lf 1892547)) (node (lf 3506473) (lf 1004423676470984774) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1138699) (lf 3342691) (lf 747672310303211528) (lf 1138699)) (node (lf 96218744414351) (lf 7896134284241535614992) (lf 828753596270444582) (lf 96218744414351)) (node (lf 51132727140427) (lf 864786791604420654) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323209296) (lf 122608834625556) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956877) (lf 107212853379100) (lf 8117306059743079727116) (lf 9731956877)) (node (lf 1098981675520925874) (lf 7527091322972686172188) (lf 9002857885863061717048) (lf 1098981675520925874)) (node (lf 48933972369429) (lf 1008926175512969270) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554745) (lf 1004421475300212774) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569877) (lf 123157383241780) (lf 1098968476816801812) (lf 51131384569877)) (node (lf 138001260109995) (lf 95665833492520) (lf 990899677141106756) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 1117015866715603022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018081) (lf 1098983324787834936) (lf 17249018081) (lf 17249018081))) (node (node (lf 25841275035655) (lf 136352529055828) (lf 6789167521225479897124) (lf 25841275035655)) (node (lf 1630403) (lf 864786790262095916) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 909801897895477256) (lf 1876165) (lf 1876165)) (node (lf 3424567) (lf 115461539381328) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 1004423677678944344) (lf 1335435)) (node (lf 57728185999399) (lf 136352529088632) (lf 7969822192339821985828) (lf 57728185999399)) (node (lf 5436399685) (lf 123157785034796) (lf 5436399685) (lf 5436399685)) (node (lf 8121032745) (lf 860277698176778252) (lf 8121032745) (lf 8121032745))) (node (node (lf 42334217707533) (lf 3449251) (lf 828737105206640648) (lf 42334217707533)) (node (lf 102816619602099) (lf 783712100156768284) (lf 1098969576328986662) (lf 102816619602099)) (node (lf 121509793800333) (lf 9150422829054728552500) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867109) (lf 860280998322323492) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981059645083369476) (lf 119857706909736) (lf 801717704855011340) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 8855355975473992138780) (lf 1098979471933636664) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1008919579114192960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 105014769811498) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 927848738104918074) (lf 103359462211604) (lf 221207)) (node (lf 35738221977629) (lf 1080963973643681832) (lf 990907372917112912) (lf 35738221977629)) (node (lf 123160135041180) (lf 981902374833176662) (lf 123160135041180) (lf 123160135041180)) (node (lf 3440913) (lf 909834889686761540) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 6272523563778688778248) (lf 9463472261)) (node (lf 90068884532267570048622626) (lf 1080943082922639376) (lf 882795693897973796) (lf 90068884532267570048622626)) (node (lf 7047159889) (lf 123159127375916) (lf 7047159889) (lf 7047159889)) (node (lf 16175112397) (lf 105012756348940) (lf 16175112397) (lf 16175112397))) (node (node (lf 918820095354028164) (lf 3441023) (lf 8117459179931387346952) (lf 918820095354028164)) (node (lf 33538661834773) (lf 837755296490553372) (lf 891806191687614506) (lf 33538661834773)) (node (lf 999912930287337614) (lf 1008923976355463220) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 945860936114782244) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 112163272884268) (lf 8117450174931155845132) (lf 14563860617)) (node (lf 94300641436780481776877608) (lf 963856090486456348) (lf 972880880585080892) (lf 94300641436780481776877608)) (node (lf 5973401685) (lf 927853679062138956) (lf 5973401685) (lf 5973401685)) (node (lf 1007711) (lf 972882534818578482) (lf 1007711) (lf 1007711))) (node (node (lf 999903581216882830) (lf 123158188548160) (lf 111056043720724) (lf 999903581216882830)) (node (lf 105565801365660) (lf 123158993141800) (lf 105565801365660) (lf 105565801365660)) (node (lf 942181) (lf 105015306608690) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 107764958167108) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 6789140484234552836104) (lf 11208351879)) (node (lf 1351112876580175884) (lf 8855247882485865283600) (lf 9003001990056021557284) (lf 1351112876580175884)) (node (lf 113813212455051) (lf 1117024657037197356) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194287) (lf 105014769303572) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 123156242235408) (lf 76971182817292) (lf 13892706439)) (node (lf 103916265447603) (lf 6862999529118679597084) (lf 882803390479368242) (lf 103916265447603)) (node (lf 102157552558725185994768402) (lf 9150449851752004452406) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077785) (lf 882810541465698342) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 95663149309998) (lf 990868890815528972) (lf 14698127515)) (node (lf 33539064487979) (lf 119852807585832) (lf 945863679390908484) (lf 33539064487979)) (node (lf 121510733439131) (lf 963883575726997582) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 1004413779926663224) (lf 2023615) (lf 2023615))) (node (node (lf 88253503491431971867082756) (lf 113262784577614) (lf 6272640672762163413028) (lf 88253503491431971867082756)) (node (lf 11806492703664705601568) (lf 123159932780584) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 860285394489851912) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 1099000917913403462) (lf 3391789) (lf 3391789)))) (node (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 9002758780282980319240) (lf 80396297311661228071944203)) (node (lf 16174817455) (lf 963849490866536464) (lf 9002839861568947552294) (lf 16174817455)) (node (lf 51132458688525) (lf 918829987132964910) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 6375997460) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 123158389817372) (lf 6789149493632830849036) (lf 1204243)) (node (lf 1499191) (lf 7084387479601361141788) (lf 7969876246530466807864) (lf 1499191)) (node (lf 64327135158341) (lf 9150449853951027707962) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641107641) (lf 91266445205542) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 945847186716147732) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 918833285130780712) (lf 7748542346939895201862) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 123159664312404) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248821441) (lf 1004411581171810364) (lf 17248821441) (lf 17248821441))) (node (node (lf 56628540203047) (lf 123159665205334) (lf 7748398213060121411620) (lf 56628540203047)) (node (lf 5704884293) (lf 837768490630152236) (lf 5704884293) (lf 5704884293)) (node (lf 15369543845) (lf 122604673957896) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 120952655151184) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 134153237332048) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 123159933640794) (lf 6789203550022498926628) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 1116991671687872556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 972852292678778888) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3482023) (lf 765686710423339016) (lf 11476787339)) (node (lf 16107552912) (lf 79173159387152) (lf 7748515307749944885286) (lf 16107552912)) (node (lf 12249052440094493458500) (lf 1080959575597416494) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846332147) (lf 122610042732564) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 4496654376) (lf 747674510937079820) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 7527136358968959959068) (lf 891813888269008952) (lf 93696104730989123407855638)) (node (lf 51133264076821) (lf 1080966172667183162) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315055288) (lf 1004406082405629994) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121508719730843) (lf 981884785264377910) (lf 882803388063301652) (lf 121508719730843)) (node (lf 35738222026805) (lf 123157382332456) (lf 108858631127110) (lf 35738222026805)) (node (lf 68725718556701) (lf 1117012562409111636) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 1004418178241675324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3424585) (lf 1099000919121363032) (lf 1089541)) (node (lf 57728185999369) (lf 702640712344371216) (lf 7305757420083579682852) (lf 57728185999369)) (node (lf 7047094343) (lf 105558753935404) (lf 7047094343) (lf 7047094343)) (node (lf 7181262891) (lf 860285394758287372) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3219847) (lf 846751503716155400) (lf 86321394720907)) (node (lf 133603213598867) (lf 918820090991149084) (lf 828755796904312874) (lf 133603213598867)) (node (lf 44535523139655) (lf 918833285667848244) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676557187077582389300) (lf 860290893927120932) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838921751) (lf 10939760680) (lf 9002839847275296391180) (lf 5838921751)) (node (lf 35737953558581) (lf 8043708243428550230044) (lf 9002893916859104002108) (lf 35737953558581)) (node (lf 135804250415303) (lf 1116998268757901376) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227619388) (lf 860290894866645042) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 778255) (lf 123157785894970) (lf 909834881834975252) (lf 778255)) (node (lf 33538661785629) (lf 123157785034792) (lf 120953259130960) (lf 33538661785629)) (node (lf 1843423) (lf 1080981566635507798) (lf 1843423) (lf 1843423)) (node (lf 3227925) (lf 107758515519556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 630578719991365640) (lf 13221798021)) (node (lf 129205167055019) (lf 837748699420786704) (lf 909817290051633188) (lf 129205167055019)) (node (lf 12101532535098593280008) (lf 131948912214060) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 15705342156) (lf 1004421473555382284) (lf 15705342156) (lf 15705342156))) (node (node (lf 3154239499) (lf 734172510832263184) (lf 990866690986868744) (lf 3154239499)) (node (lf 33538930286629) (lf 963856087935975452) (lf 945849387216158762) (lf 33538930286629)) (node (lf 62127843434573) (lf 1117015864970772532) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130791) (lf 1004423674189283364) (lf 16712130791) (lf 16712130791))) (node (node (lf 14497022102) (lf 136350381572140) (lf 891789699013197836) (lf 14497022102)) (node (lf 12416639157) (lf 9150666010240467468316) (lf 891820483728162884) (lf 12416639157)) (node (lf 15101272279) (lf 123158993207372) (lf 15101272279) (lf 15101272279)) (node (lf 2105595) (lf 97863514972210) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 1116998271643877440) (lf 6979977236) (lf 319523)) (node (lf 516155) (lf 117653516222504) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 120959097626716) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 1099000917779185732) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 7969732104954111623176) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 1008908580776525840) (lf 7969759143044550311974) (lf 11142328850567594819598)) (node (lf 8634058124478226456770) (lf 7084360467899201519662) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 105015977410580) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 783715955829489692) (lf 6567779557548658819084) (lf 10035172900632860393480)) (node (lf 134702322573477) (lf 8043591149838238384156) (lf 9002983983354093436978) (lf 134702322573477)) (node (lf 1089990970954113218) (lf 123157516812342) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950943320) (lf 909832139229970470) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 846766893925957652) (lf 14698373275)) (node (lf 103916399648939) (lf 810743593928343592) (lf 7969939303522319876164) (lf 103916399648939)) (node (lf 120410684874907) (lf 1008923978100293710) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067577) (lf 972878680957845560) (lf 8658067577) (lf 8658067577))) (node (node (lf 98967120789636) (lf 1117005970372755534) (lf 7305658340891777351716) (lf 98967120789636)) (node (lf 1153027620231151800) (lf 15033401384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1004406080123928584) (lf 7852597349) (lf 7852597349)) (node (lf 3522863) (lf 972888583004946506) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 990907373118521426) (lf 1335429)) (node (lf 1035923583015338118) (lf 131956429054064) (lf 7969795170742057713700) (lf 1035923583015338118)) (node (lf 118211393151111) (lf 918834384642424876) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 105012488110088) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3277173) (lf 9002812823478508863496) (lf 13624500363)) (node (lf 1466419) (lf 1008926172962832400) (lf 891803992664358950) (lf 1466419)) (node (lf 121509793849541) (lf 1117015864568119342) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880243) (lf 12818645012) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 100066497314856) (lf 6936741460621285212172) (lf 14161240211)) (node (lf 135802102669491) (lf 9150449837458353291292) (lf 101162049732664) (lf 135802102669491)) (node (lf 64327672045637) (lf 1008926175781404730) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 1004411579963850794) (lf 8389615675) (lf 8389615675))) (node (node (lf 120958896808090) (lf 100066497888310) (lf 1098976173398310932) (lf 120958896808090)) (node (lf 33539064504365) (lf 837769590141796392) (lf 972886378143219782) (lf 33539064504365)) (node (lf 123709890977949) (lf 15033401428) (lf 123709890977949) (lf 123709890977949)) (node (lf 3457291) (lf 105015977771068) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 1099000919389798492) (lf 4630585349)) (node (lf 1400875) (lf 783705503087001616) (lf 846766896878944292) (lf 1400875)) (node (lf 7047012361) (lf 1116998268757737516) (lf 7047012361) (lf 7047012361)) (node (lf 1925291) (lf 882810539720867852) (lf 1925291) (lf 1925291))) (node (node (lf 112709673787525) (lf 3441021) (lf 7969876220142187741192) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 123155771621404) (lf 7969840210036866383914) (lf 8929061900174174208146)) (node (lf 100949364644900102929465358) (lf 8855364995867386429492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641205941) (lf 1004410480049553444) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1761431) (lf 98960543219756) (lf 8117414146134136815628) (lf 1761431)) (node (lf 66524816023607) (lf 123155771981852) (lf 8117477222917199183932) (lf 66524816023607)) (node (lf 135804116066455) (lf 963875881695756352) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025498824769596) (lf 1004410480989077554) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1564827) (lf 918841539252813888) (lf 990899676335603732) (lf 1564827)) (node (lf 106115557187765) (lf 918839882200645672) (lf 9002984000946279481426) (lf 106115557187765)) (node (lf 141302345474265) (lf 9150666044325327929434) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375389) (lf 1004418178778546244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 882780298318872584) (lf 4764803079)) (node (lf 1053937981793255562) (lf 123154966347792) (lf 90166933454884) (lf 1053937981793255562)) (node (lf 58829979639883) (lf 1080981565829988396) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 76972794044428) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 819744752043212816) (lf 9002956938666584981512) (lf 9731956875)) (node (lf 64325255864357) (lf 1116978477548273692) (lf 7969822200036403380274) (lf 64325255864357)) (node (lf 62127843434513) (lf 7084387493895012302902) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 1099000915631702052) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 878300895061114926) (lf 945832893065330700) (lf 3959660571)) (node (lf 16711622839) (lf 100059182366760) (lf 891820485338775620) (lf 16711622839)) (node (lf 1794139) (lf 1008923977966075980) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 860290895269298232) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 112163272949836) (lf 115455700910100) (lf 1368227)) (node (lf 1564859) (lf 136347495596072) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 74773166194696) (lf 1876131) (lf 1876131)) (node (lf 3408169) (lf 1004418178912763974) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9731907719) (lf 3514795) (lf 6272640657369000624136) (lf 9731907719)) (node (lf 11745419407) (lf 918813494458548240) (lf 801731998506172454) (lf 11745419407)) (node (lf 8634058124478159274122) (lf 1008906383766503470) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 107758515421204) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035389081661512728584) (lf 864780749122306076) (lf 7453223273088327909388) (lf 10035389081661512728584)) (node (lf 134702859460773) (lf 810733703155580956) (lf 7748479288848530505784) (lf 134702859460773)) (node (lf 8929206034056095482002) (lf 8043744286519220420662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 945860936248999974) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537319477269) (lf 878301994975412276) (lf 972867685371379732) (lf 33537319477269)) (node (lf 138001394393259) (lf 95663149137960) (lf 8117540277710028996676) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 1008926177123582030) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 105015709335608) (lf 8658034753) (lf 8658034753))) (node (node (lf 1026919682161262724) (lf 15033720916) (lf 8117315080136474017828) (lf 1026919682161262724)) (node (lf 614467) (lf 810743593928343596) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 891817738707189768) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 122609103339594) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1098993770618060882) (lf 1335431)) (node (lf 22542605918217) (lf 15033720956) (lf 7231952429390097743908) (lf 22542605918217)) (node (lf 1035941177349128326) (lf 1116992771199516716) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098345) (lf 1098953083654496264) (lf 8121098345) (lf 8121098345))) (node (node (lf 24740152582149) (lf 3375481) (lf 828737103596027912) (lf 24740152582149)) (node (lf 92484965266054652776169490) (lf 123154967003152) (lf 9002956955159259398182) (lf 92484965266054652776169490)) (node (lf 121509793849485) (lf 9150404814656219037748) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056519836713138) (lf 134155384815636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931262867980292) (lf 107215269134376) (lf 8117333081340843999244) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 7896125283639350624284) (lf 972878681561825336) (lf 135801968418983)) (node (lf 1761367) (lf 9150503900445091135552) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 972882534281707562) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 918836589504331834) (lf 945857082320945172) (lf 270359)) (node (lf 68723570860077) (lf 100061195714600) (lf 990902974870585418) (lf 68723570860077)) (node (lf 1008927827197264028) (lf 1008926177660452950) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326221) (lf 891820491177246788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 630578715964833800) (lf 2483200005)) (node (lf 32438747488267) (lf 918813493921382416) (lf 882795692287361060) (lf 32438747488267)) (node (lf 7047159877) (lf 1080976068271767596) (lf 7047159877) (lf 7047159877)) (node (lf 16846250155) (lf 1004411577950584844) (lf 16846250155) (lf 16846250155))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 891787498379329544) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 783712100156801052) (lf 882798990822244394) (lf 31339638579221)) (node (lf 131405532717199) (lf 1080962874132299828) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117027414004498612) (lf 105014366961700) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642887) (lf 102259078152236) (lf 882782498147827724) (lf 14429642887)) (node (lf 66524279119913) (lf 8043744272225569259548) (lf 1098981670956695612) (lf 66524279119913)) (node (lf 9076798002144061472918) (lf 123158188228672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056863) (lf 105015306485810) (lf 1056863) (lf 1056863))) (node (node (lf 1826967) (lf 963877535526600768) (lf 945864778902454292) (lf 1826967)) (node (lf 864795044787683484) (lf 1116998268757737512) (lf 1098999263142936668) (lf 864795044787683484)) (node (lf 140752589668568) (lf 105012756471820) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522845) (lf 990899682979577924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 1098953083653881864) (lf 10134560903)) (node (lf 24741897609229) (lf 7600869285471334072336) (lf 972867686445547556) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 131956428636204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 122606552645652) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 107212048072720) (lf 738667307118788620) (lf 11745222795)) (node (lf 64325524299797) (lf 7527055294175667142684) (lf 846774593460338738) (lf 64325524299797)) (node (lf 1728595) (lf 7527136373262611120182) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 860288695038050342) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 878307492130979886) (lf 1098955282677628940) (lf 10537361555)) (node (lf 16711688377) (lf 113254932512808) (lf 8117477227315245695044) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 1080987069562355788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 1004410481391730744) (lf 2056383) (lf 2056383))) (node (node (lf 29140078370853) (lf 123158994116684) (lf 120953259130900) (lf 29140078370853)) (node (lf 11806208975238779568160) (lf 1080981565829988392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 860278797419986952) (lf 1892515) (lf 1892515)) (node (lf 3522857) (lf 108864469794886) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2885787659) (lf 3178857) (lf 7969741112153366380552) (lf 2885787659)) (node (lf 131403384971407) (lf 8043708236831480463376) (lf 7969822193439333613606) (lf 131403384971407)) (node (lf 44535388921869) (lf 1008911881324724270) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657395039200673872) (lf 111063492804628) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 738667311682322444) (lf 9731956873)) (node (lf 1098979476296319140) (lf 819740899725983772) (lf 7305793459875714990136) (lf 1098979476296319140)) (node (lf 51132995625029) (lf 1117015865104990262) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775325369) (lf 990896932522786854) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569869) (lf 123158390014004) (lf 765703198936973332) (lf 51131384569869)) (node (lf 138001260109979) (lf 819754091852234792) (lf 9003002007648207601732) (lf 138001260109979)) (node (lf 1810525) (lf 123159127752782) (lf 1810525) (lf 1810525)) (node (lf 17249018049) (lf 1099000916973879352) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239321546759) (lf 13087244372) (lf 6936741473815424745508) (lf 30239321546759)) (node (lf 1663171) (lf 95663149137964) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 1004413776705437704) (lf 1876133) (lf 1876133)) (node (lf 3506487) (lf 115455096930384) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 118760074444888) (lf 1597579)) (node (lf 57727112241161) (lf 702640709391581200) (lf 8117396144929766834212) (lf 57727112241161)) (node (lf 5973270597) (lf 1080966172666970156) (lf 5973270597) (lf 5973270597)) (node (lf 108807751488355205487820840) (lf 1004392886252634124) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42334217805837) (lf 3473785) (lf 7231970428395444469768) (lf 42334217805837)) (node (lf 100617462112403) (lf 810733698323644444) (lf 6789203553321033809962) (lf 100617462112403)) (node (lf 13758931085) (lf 837768495059386420) (lf 13758931085) (lf 13758931085)) (node (lf 68727597867093) (lf 860285396368900132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840616371454885892) (lf 15033720872) (lf 801717706465624076) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 9150503880653881835548) (lf 7305793462074738245692) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 963875879145603136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 93465468461098) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 102265520816186) (lf 972880879511109652) (lf 221199)) (node (lf 68723839311925) (lf 1116992771199516712) (lf 115455700910160) (lf 68723839311925)) (node (lf 1826911) (lf 1080987070233444438) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 909834883244310596) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3440975) (lf 6789032397843495747592) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1116971880478474256) (lf 9002893903664964468772) (lf 90068884478223274941366282)) (node (lf 5973352457) (lf 1080977167783411756) (lf 5973352457) (lf 5973352457)) (node (lf 131957100675276) (lf 76972189941772) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 918820095555379332) (lf 3506559) (lf 891787499989942280) (lf 918820095555379332)) (node (lf 64325524299827) (lf 864776894657429532) (lf 945849385739747370) (lf 64325524299827)) (node (lf 1071978770998050958) (lf 9150548929844295155764) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 1004418176631062564) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139159) (lf 10939433004) (lf 882782499758440460) (lf 14564139159)) (node (lf 11511308769138242404404) (lf 1008926173768138780) (lf 9002983988851651575868) (lf 11511308769138242404404)) (node (lf 66526426882133) (lf 7896134317226884448332) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 1004421476105519154) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 123158187761728) (lf 945866977925742612) (lf 2214830097)) (node (lf 103916332548252) (lf 1117004865827602472) (lf 103916332548252) (lf 103916332548252)) (node (lf 876647) (lf 105015709261880) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 107759119622212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 6936714436824497684488) (lf 13355835527)) (node (lf 1433647) (lf 9150395787665754980368) (lf 1098968476817358884) (lf 1433647)) (node (lf 129207314784459) (lf 131949717749804) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 105015306240020) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 89619862355984) (lf 945832893064839180) (lf 13892968591)) (node (lf 101716973740197) (lf 7084360458003596869660) (lf 9002893911361545863218) (lf 101716973740197)) (node (lf 102158438002440724053245970) (lf 864791192335286326) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 882796792805621798) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 107214061338670) (lf 1098955282677825548) (lf 12550627475)) (node (lf 67623924949035) (lf 15032746024) (lf 972885277557784644) (lf 67623924949035)) (node (lf 138003542139083) (lf 123159127425102) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 105015709139000) (lf 1958111) (lf 1958111))) (node (node (lf 88255274414894044227608610) (lf 963883583041880142) (lf 6567788577942053109796) (lf 88255274414894044227608610)) (node (lf 11806492703664705568800) (lf 1080983764853276712) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 1004400582565707784) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 111063492853834) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 6789167505832317108232) (lf 9597722763)) (node (lf 16174669969) (lf 981863889644453904) (lf 846767994779959334) (lf 16174669969)) (node (lf 51132727140421) (lf 927837186387722286) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679251) (lf 14965932052) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 1080953531236483100) (lf 6936723446222775697420) (lf 1543675923)) (node (lf 31339772796967) (lf 7527109337371195686940) (lf 882806689014251576) (lf 31339772796967)) (node (lf 46734814781461) (lf 864793391358541882) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956054201) (lf 122606687420454) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 91266444738580) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 927840484519739432) (lf 9002920943954426413126) (lf 9224227824150620029082)) (node (lf 68725718605901) (lf 1080981565829988436) (lf 68725718605901) (lf 68725718605901)) (node (lf 1157561459784024256) (lf 1004413780195098684) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 56628540137479) (lf 1080981571400237142) (lf 7969759141945038684196) (lf 56628540137479)) (node (lf 97926681115943859833552900) (lf 864790088797028396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 945860934235734024) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 122610311200848) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p37213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfac9fa5413878e504aa0fc3f7283d09e61e9827883d307340f444c38b5a130a125c1d10495093e0e8824e849b0744126456d8b5215b2200c3f3080111be1fb846e88d30fdc234446787ee119a25ec5ad097912ee2d684ba898316b4260431d87a20c72190c3d106410c8e1e8832289cf0fe42734383879e0e0a1bec3cf06f90dee1e7837a8423073c108420d839e0832109c1cf042509460e882508553074c15442ad83a60ab2277c3f909dd13a61fc84e88417073c105441987ea106229cc5ab0a7114de2d585368a6b16ac29a431b87a20c6a18fc3d1063d0ac60e982b08557074c15542af83a60aba129c1d104a5106e1fa841a882f0fd420b441387ea104a20ac3f5082911ae1fb846a88db0fdc23644ed87f213b2298c5ab0a6114ce2d5853287cf0f341f353c18cb64f022bac5a90ae915c62d485708adf16a42b745738b5215ca9dfc3f7277d16ce2d385b28b63169c2d845b58b4e16d2a4ec3f5293952561a79494a96717dca0a547787f251daa33c1d128cd51560e69454a7df16ac9f7540d83a650329ffc3d127fd52c614c9435023d52be02e820e82f306fc04c86bb033e05e23ddc7bb03511eae43687ab02391f4644e87d0a95b15ec65c54ab8fee216643788588feb22743fa54a98e3e330aa53c15b031507b6105820d0012171c0f6528d8746301a8bed17d251952961408a5ea94709ac043824ea943513c448549f8c1a1c0a43cc5f510f15276032860f0835526e06d80d70049526600885cd03d5525e2ea8019041d52561e886cb025a0c7a943d28709e6143428491aaa50f4a1c28084fd23594a1e8e5851526cd13ae1fc84eaa2fb52548be8515250d525628084fd22f5524e0e6803f28f2171c0f55491829e05eaa47c50126d14dae28a850126d552360b280cf03791ede40d87b6a917055438a84d90aa910160208404a91316ac2d3854ca90f196432b85e2a90b0f44096831a9137227444d5483a14e41240b89054a89709a4126533b8bfa512a94bd1b326e613d49b64c21a3b24ddc27f93b089d71a542754b0398422c3c5818389159d4a368c0929709fe4a32993d1a3267613fc99344eb822213aaa39c3f70c72178a610d473185e0e2c6104407808a101a1bfc3cf06fd52060d58142a8ff06dc0a1547d8356063aa3dd47528f3016410854778b5216ac27354758c1a18243b1429983960a62a39c395074233f2a38c3f909d551be2fb81ea8f1b21b43c6546d825a0c829e9d35126b6129c9b247dfa7a61f7aa35c0c304cd0e061e78380a8d3056c0c854678c72023c12854658ece1a84394423b839201dc11d46658cca19842f15463839201dc12045b78ef216da9abc483090211dc9ab54618ea21d1c383545f8ed21ca2a2ec12f0a69516e1e786870d160e0a3c5c3ef0c4e1e2ca2b545983560512a2bc1c900f609020f7c1cd03dd208e4368822a8ab17f402381eca8a7041401b82d90a024fc4a28d3eb0239513e43687aa83cf010c0f341ef808607ba359c5f30d6551361f5848502e64fd4a0488250f5b20343d6544b808e07aaa24c5d10ba61c82a23c5c90b961c829e1c60f2785511608a817a84131d5c3a9820904f112fe2d380d5097d510e1e6877d07cd51063be85b4a87f193c1e580c304c950f645588ad110150ee3278672a8731dac1ed54378fb21f02a1ac7e90f4950ce1fa85ad0b56106aa18c77d27c950be13c808901be11aaa16c07b047d1fa645287e8a857035407d5429822213ba183c3c9060d509e1fa805f01be106aa12c08508d1508e45c87dea84306e407d47b1915a1ec205fc12f029102ee05d800b017d083e0e7820ea83f021423553c3839e4f0aa0ec19f01d9506e0a88556a7bf16b406f93dea833021423654178c5a190aa0ac04303d5504e38a815506c150461e7871d0cae1d8aa07c5a9079e1c7c3b1540d8d2a0444156540b8d0a178c36386b6a8130b1428a8103023d1c262f581e28e0b1c243a48704a7f717d497ed3fb25f9501e01e80f9017150160e282d504aa0792a01c36d037950063358286a7ff1b5409c831ea7f74fec98b53fd88664c5a9fdc433261520ae41588a510394fe6009800b00e54fde00f800b08094fd62f680390a2a0ffa203c49d080d4fce2808105023d4fc62f782d903c94fbe36a81390a694fb608f93eb8f8e1ea643e87a8a7d31bbc3f888b9112d4f9e04180b4a7cb169c2db53e387ee18e4047846aa7c3020c134824ea7bf199c25f53dd8b5a199c261440387e6100a9edc12d27b30d1c0a153d78b5a12fa9eac7450cea22dc9e9c8b910fd4f46452882aa79f0fcc20347d9914a1f62425c12f03791e1e3c3884a90f3126c20347838f0621e29e6c82d112a21229e5c3f308091e2e229878b0fb520c60e681e68f171e2c41841eb839a07aa3e6c8a50f994f260e681ee8f3f221c3cf4649826604dc01246458c9217243224135826a04c401253c7825604a401253c5818603ba244c09d09114f0e0328210a78316a422c84be99bb1cac5cfc801117222a21eec3c507b91aee04c80e68d6b1aec2e586b497232e4419a832706662e7a5c8cb9119ba0ca45db4b9186560cdc5c853bf82b2057423653bd887a4c920f0c1c503c14eee3a7874702b60dfa9dcc4cb1a81435e26984c514f140de02e8061037900a69dc9037005200b486b5037a772412c0199036a77300ac01880372071) (ReplayFast.packedGroup 6 0x112422c941b1985533e0d981448cef19dc66354b780b2083aa52c1b3028d5076a0e817c8cef19dc3bc8385199a5294651876b296e16d42bb858f19861c34a678a5f0386514e1ee94531021533ea5294b70cee1de42da818707720f3ca6754b787825296a5286770ef216d4a5b8593031232a46038cb907fa0a0452f809d226e53b62fa8400a96f19dc3bc85b50aee52945c5838515da53b4654858d19860a040a88a5f037e01ac6038099296d53b657686770ef216d42bb94a51716545452f81bf013601ac078879b106a53b2a8ac2810ced544ea7183dcaa1b1dac1ee54a58cee1de4a528ca929e654341e055118aee16346618cb902a21c342aa817b0a021ca2a86d4a5195219dc3bc8b8b070a16d42bb85930b1a2bb466181510502297c0df806b04fa301c6358099018605f4a3dd4b501cd325e29d81970a8e0d2c65f8c9709b2531c361947b10bd529666686770ef2169c1c294a519461daca8685b527ca061c26984c514be32c432d84bf01aa112426083b9079e53fc0de8529197d54361e094a58cee134ca5254d582ba15ca33bc67729aa1dfc1f194d4aa0f01ac077488b8a024d7233bc64529aa1d2c3a4876519962e2c1c2877d1946541ca86861b1116297c0e1867707b9222e2c985b30c3602c433888891116210c40c94e907b20664192832d192e151c0968321197e536465880d5098250ac02d950f8c1e1062a86c6452a0e164ca6a877d1996135452f80b1031a056c1dc550b831a54260d680faaa0f53543be83c0aa0b541426a8a5eaa0b2bb465194eb102e20a42658cb1097e112422c8cc32a0705442c095018e1a155aa7fc5770b1e330c65c870d09b21cac2a98829116553f622c8572a9ab1914a6a94f3198d53ee22e8090a9f3067ca7bc25706c553d622c93dea99b21fca118801299a0992a79c5930b69535666394f31716332c3228ccd0ed20e1430d86711102223c2da85770b1a5352a79caed1716332c3228ccd070a132c30d84d51962331c52f85b50aee1634661815111631c343b4872b116622c441488850aae19bc224864b097d53c622c94ef82ce1c7c2b94677902a2214338c6770e6a19c2a76c48d07fa32e2a75c1c129d31dc41ee54e78b1e16d2a72c23104c9538e3d08816a9c34f7c14354df807e4f22a6ec0d52781536e04280bca9b3193420584b0a9af206444554d59986534e386872aa99f169ca6894cf01ee4f9409e81bca9a306242da54cf8b6a163c2c98cc319524f9407d942b0a8e03440678cb108d2105465f84c50896102c9bd54cd833e0d8aa65d44b00e553262fb81e8a98f054438684d90aa9531682184332091530e1f083c0a983161c65c54bf887a10fc11654bd8caa099aa5dd4b502f952e6077942f0ce952de0be80f1296b1e7c3d9548d8e1a1552a45c47b246d50f6a1e872a912b112444a547b90aa1472a36c0b1031951ae41187b8a8a7223c395544d810e023c9eb544b80aa015c0de5441800e1ee2a1dc1a910e550e60768673285f1e8c445542d8cb61302a0dc70d1129502606280eea80b00fc41853f182221a5415753e187a251b29e2c1cf28f54a5e1fb942e91834a1c94b48bf8ed250ea35dc1bf0d7522f62d4948c91771684a45478b80f61e2a45cc1cf289522de1e5946a915b169ca2048ab878a50e2453c1c528a5229601c944c913b189ca1648958b42506a443c03727e121be2f794048e130714384486d80725022431c1d127c10a5e0e5829683bb07140ee43df878a0f7a132c3cb04c908f60e4823c8483072412042438392090a11fc1c9047d115e1f784569037070c9e2430987920c22102c1c7040908060e382008407071c10142678796099a131c3cb04c5114e1f7845283c707140f141df838a077a0f2c1c503c90a6e0e5829a87b70f141ed43d9878a0f621ebc3c507ad0ffe1f583fe89bf0fc426f44db87e2136a271c3f109c513761f884dc8aaf16842ab44af8b4a12ba2a9c5a10aa5206640d88189017206c40547e790361f9a3ebc81b0fad1e8e40d87a2835321bc0d447b590de1ed241bc86f106d210e4378842905321bc43147a190de1e82406c86f10511f2e40687ca8f2f20343cb47ed901a1fb2003c86d000d1e564368794909b21b4426407d910e01f2442c8871109210644388408fcb221c3f247d3910e1f4a3f7c89d0fdd215644e8854904f2274413488f915a22aa42ec8ad10b920d64568834900722b440147dd915a1f723dfc8b90f7d1e2645c878890b722e442d48519172214241dc8b91075200645c88008fe322e43f8487d90fa223a435c87d10d51ff643e87fc90d32254434482d912a20b23c8c8950f211fee45387fa8b8b22942e24781914a1e02423c8a5108d1d16460874490eb22ec3a24873917e1d12438c8bd0e891efe45b87448b8b21c42e247bd90ea17123dcc8730b8906a63df81a88f1f1ef40d447898f7206a203ec78f00f9001e3c480068f0b1e1400347818f02001a1b2c3c706c90d861e3836086c70f1c1b145558b42155228dc5a30a3514762d1851c8a3f168c28f44b18b4a12c29dcc4d1277111461f7845088ab0fbc22a44e187e21382a51c1d1294521e61f98878880b0fcc20245b78b4e16daa3cc1cf28f1101e1f98406a8bb16aca2e547383a251ca0f3c1cd03cd515e31394568413036c104542587ee5092a14c695285150661fb9418a7eb)) (q (ReplayFast.packedGroup 6 0x1dac386857f28a535e61e7815b03792a660ad838094f729ec26684d51af129ee54c84cb14f5117e0ae845f0ae54cbe127865f265d559633380df098153ee0ac80d929f5332e0938ccaaaab0e241189518aa7b0d8c1ee8803102154ee041951d8c5e093aa8aca95099a35d2a22c1510afa5112a0ec7bf2ac91fde0df87a10f6a50720d4c1270d8606a43fb8306aa23559c0765505807a02d2a5dd4bb02c20aa2a5dd40d29760aaaa7fc5cb03dd530631b8250a9771a4c2b854138522504aa54c1390a6d50f60978536a51b0fe41fb856e999b056c0c74ccb8d860c1a663c46102ca15ca661c459193932fe352811523b132c6a9e883e995305840de4ca3828601a40774c9d8e8e1d2c64bc57318d706b49eb4aedaa3605f252fc7b5101122fe0a7870f2a3a05f2458c3630aae20a440447db82a2155233bc1ad0ae5122e00387da89131224458954b198d122666588bf14be122424588b10cee134465480b1032522c66358a5f192e2bb44588ccc95db33346638c6b14be122c5768ca9192e0a04651876b193a32c406a865b27ae11243bc94ff27ca151c65f4c9d898a122264bcaed0c8931ae5768ca909a612225c5c04510f12bb62458593198d22c6140928d1945122e244848b198e16d43bc8ccb1162134465448b195da22c46518cc70912122c2da8ccd074a1de4665874b2a091e2e0208402891715dc3c58aed1162328c0e08ccd074a1daca8688170f6a2e2c6548c6b1996122c04995712aaa05340a88c9d192e330a997c63927ad325e2d483cf091213146638cb10ef2035432d93e5037a1304a0780630a52301e305841889172bb44588ca30382543440b8837074a1e2c2448677098a331c658865b097e1124603809f091610cc8984c6b971632a4268848897172bb44588ca3038233341d2943d198d1e2e52f88b119462bb433b8ccd074a2e2c3c58ca90136162405d912e8f17297c5c58cc70f16552c665478b97162bb44588ca30382543440b87b5105212242678cb10f16024ca6083a5038254540be955502a254eca548c9c8f172bb4a608489099e32c42388b8b15da22c465181c12a1a203ca11881710521dac1d286772a2a44bc9ef932f013231aca1f94530e1e1e2a5c5ccc715da22c465181c12a1a204444788170f6a20a43b583a5091254442698ca89163325c5768cc7050219146038281199633341d68b8b0efa12242da85770b1a330c0a884cb0c3622c46584c9795da297c6668c97012622fc665877b037e09f460380bb18d62e2c1d680c3198e16d42c6806b0aee330c35d8151297551a63d8817c9973128405d4c97917e332c33b877b180e0eb404c8b8b07ce331ca18806b0282410245fc4d50913122445f80f92b02328c6038677199a0e8c64b48bfab02328c60388bf0cee33343b583a3198e55b4661870d28d2332c3bc85b527ca15dca29872b1972065445988290a8e155426c8cbea8d333346639581194622fc33594690c8956062448281117e331cabfc77d0b6a164c3225579825a051aab6c15d0b1e0642a94c5fb03d15486127824b0c72548245fcaed199a22fc6548ccd091219dc603809f075a44ac07c8c97a1464cd45c581e7044a48a245fc8bf15da19dc60383ad2ad922fe57688bf0aee19dc0e08cc719461634a2194311986325c65c48bf8aee2bb42448cc70b1a330c3868c07075a50f4651827b050231ac45f8ccaa87b54343b58817102220a43da888f2a2122fe3b4943d117d12266038a5f199a55e465181c30ed60e8cabf80932a52549c63580c519624f7c66384890b6a1de4ab7c4990c89122666695791946297c0e18c0707461dacabf80932a4e0314658952918d64f7c663844907ba205c41b956f0aee164c2448ca8aaff301c666957919460e8c52f956f0cee44ac663809d28d232a2abcd56f14be55e40498cc70efa16d42bb8593195232e4322827d18d62e2c061806b01d61e6c41a957d87fa1232abdd0c920ca086483a5579aade33346038a5f0cee331c3be85b50b2632a404e912b072e529c64e556faade3332abbc49527bd55be6038a5f15da026433b956f075a328c5c58cc7288650c40358141214555d62c9954aa95b13642a954698cee164c0c8946902ba3274661838d295a4ccaab9c34b288555c61ee817d0f6a205aab7ca5f037e543440b87b50f420e94aa880ed283a31ac06285890b0232c465494f5198555b6a609332aad704bc29c554d829e5532ab4c15702b20092aa6c3992a9954ee0a681512a7520e607687a3107150be30d806b0ce250bc07855678f3e1e3a41ec85d1079559643f8672a973186c03594b8aac71dac1d1953e895f20ec25755618d9a1d8aaafc44b0caa12baaaec68f0ec5556e32a8264aab31e0c3e155578186193ca1c5555829e0e2c0be550d874a5432aa9c8270889554606180ecaa9f053caa6c70f06c5552e3bc85b4aa9318bc126554787fa4d4aaa2c5f92795212e2d5884aaa871daca295541911e2042a9fc1c3013a549aa9ec8550a3d54ee2b98cc2aa73151c05f54fd82ba53f2a9bc045080554d63e58824aa6706cc0a155318e2a112c2ab552f819a12c2a96c71f0ae954ae096831eaa53030ca93c3dd29c603b2153c71902be0a9c1c15525a81a0e0aa91c85b0f5d54860b38572aa3f1ec43dd551d8e56546e3db88b4aa33055438a8362aa2f05f4a5a80ecaa2b) (q (ReplayFast.packedGroup 6 0xb3c0f15619801207aab0bd6170bd617a475556179f7a17c476456158bca0f441e9820d2c27171c2e88646ac23171c2e986b0ac1f17cc35885d90c7d58062e385d10c8533ae1968ceaa83f18b4a0f55fb8d1257b62f986b0abcb1b7c24455d58dfa1ad2aacd5590c3d57461e783d107a6082c00a82b10ba6083280fc3cf07a23f0caf28f2a9bdf108421d8dee9eeb020c1294f0180ee028a77dd5b51bd137beada8dee9def0f3c1e98639011e094a777c009279d3b9ea27811e9dc7189c2294edd8f021f040f14edb82060b04aea4ed3800e1f2274cc3d107a639663078065042538867108e59204a1b7c80f4e598dca1b848184e219eca3dbc36e8f749baf18b4a0c45e58bca396263cc3d3079a0a0a631c7950149179671085e51e02145476e85f51c42179478085151dba100471085e51e02145476e851309363bda2f2ce211da631e474c803718c60acc0da85e51dee144476e85f9080a375c3e4944f022e05d476d82eb028517962f985e49daf1484768c05b0831179676b85e50f824f4471083cf07a6574476e84ff1dde1a2477d84211dc6148427394710a9e156400d80151dce10642e882531da20ff4779c07b0c4e115276bce211de6142c76e85f92ba138867698c791d3200dc63182b31dae3bdca2885e59c4231e474c8037038a318c15981e5110e17942f88f011dba375c24d95f09c4331e474c83cf079a57b4af58edb1da2095c71095cb83120ef276bcc791d3200dc0e28c6305660f4c1e68ed71e0217bcae5888703c657ac76882570506388407c96011df5572e63c8e991da600dc63182b32bf61f2276bced318f23a6401b8c630566583ca288dd79bae31e474c80372b9631e474c8c63056607940f195ed04423b6c1758ed6ac1f31e474c803718c60acc1e983cd1dd23b742f8960f0f920794af58ed104ae0a0c07c8e20ac1f31e474c8ed3006e318c15995fba89e57ec08f560d8312582e1e783cd077958262ac8594ac0f1b7428686a8ac0b05ac1de44078bf2101ab01c399183158061128dd6abff127c9e755fd836a050aafdc16b079e0f340ba83bd1db557e634486b09da704140818eef2bea3b4aafbc037023957d61e783d12be7044434a82b0abe301049e755ed98f23a6412a95ecabdf1f9c3a24c79a96631e2af4c5fb03d5575e07c828299fb0f3c1e995d698f357bc76b8c63079e1d3c3ae83d3079a57cc1778f012bea57a477d87030dbe33f463c82311da2093412585c9001607aaaf4cefb1c42318caf98e5900620bbc78082e31da657bc76b82b30bce57a428a95f0abeb318caf982ef1e0257bc76b83d12bea57dc77d86df182e0cb45b155f7abde3b5c1e883cd185e30341988b52abeb57cc63182ef2bde570aaf9ce211db657ccaf78ed7035e0f441e68e59031605c455d8abf065a2a6aaf9c2592bd957be63182e905da0b7c76d8f011da63964a598e212bde57c699d8edcabdf05c4340810318c60acc43687a50fd20a6c1ae95ed9da257ae1e783d32a9157a634081032b9e0cbca5055e78d02040cae7833129430474a5086a8abcb1a2c15555e38716327aaf0c07701491f163c887c4abbf062c0b895dd95be2b741c68aeeabb70f3c1e683b8abb31b7424455d78106092aaeac11d27d61c22ae9c5f52ba3126c20055c1806e56fe08e95b7a7d6078a26fc683020e137a774c5f90809318e7748ed32b6e318aaddc1e50d5221f43e34ee9ab763a64adf8c6387a20f4c7748c63079e32445fd82312a923b42addd5292b9a3b4ca2a8edd1dd23c0472c95c100721454add86812b9f0a643d587eaab9b0f3c1e882ab0552172cae4c00d279156eeadb82c51da552ae29d81449dd356ec74c94ab1de63964ae48ee92b9717ac77d55c98a1613d42868edd1dde3c042fc95bd8d121ae2774ce592b8256ec74c80372b7a04743d487c71dd20792ae2c6810d513ba677495bb1d320f3c1e983cd050603e4710825b07723b6aae0c3cf07a203f408182a91da53ba6a558ef31bae10fc77454abab8a0c94add8e992b8256f429d81410a923bec6eb8225085e2e0c3618127061252ac28f55c797020cb465055c59dae56ec74c95c504463beaae2d5bd0e9e57149f28b86ab8b56f4ae0854b170d56eeae081b52b8a17ec9e4803f028606d4add55c5a8aa3b74ae0874f0eba571477d8701028210ec6eb55c5ab82570e3a7875d0e055706ade83d1079a12241ac8ed7065e0cc45bd55bdab6e3b4cae08e992b7a3c041628e58ab8356dc76995bf85823962aded5b71da606d41e883cd0bf639649e482b7007e3b5c1ac95bb8dfa0512adcc03f0bf64f22adbc3cf07a20aac15485cb0d16003472c93c91e020b6474c55b587a20f4cad9c059041556c61e3870f0f7d549e0e19526ab5f2a242668d66aabb1a4caae55ad8e1e1caaad5d19526220b6490d55a9806e0772ad3c09b037e05f2ad2c6bf0a821b9aad1c7812b431e9408e559f835615d2acec12f028906460588190ab37059c38f8570ab33033c0688024ab2f1dd42d8559582b2055cac9c07100de0092a71d4e307bd56460a7870f06c10c2636181270611553e1d682312a9d563e3fa8804ab1b162445f558b8d320be245fc399117d19b644d88850dde1cfc3365589826a009414f831eab0f185c5f15585827214e2ac1c6bf0dd55606087810b037955b61a88142aacf056c1d9818a8aff) (ReplayFast.packedGroup 6 0xf3c5a8416f99fa142c27f8f151e2e05b62f986890dfa1ac2063c5e507a60f34063407d856617c401d85e507a60f34ade8f4b00fa031e0f182191c1e0a0a03ec10305660fac2f281c707860f441e983cd0f821f24a278823023e0ffc0b7816d1e420e2c66c8c75060a0a540fe81fb0b8a1e04310844d018e3dd403e8dbb0f1d3c862f283cf07a20f4c7904f4b8bca0f3c1e883d31e9556f62f283cf07a20f4c67e8e5d1e970d74790ccd118e207cc5d24ebd8f92208c1ff4cd5879e335475e8e5f0576326c1ae8e1c9d7b0f3c1e682d3193632841c48c0099ab335475e4ecd8dfa0d6275ece5f0a2a3d2c27f8e551e713a762f986b899ab335470e84ff0a2a3a7274fc38d17fd3a7667e8f211e2a39562f995bc9c3b33f472e4cd5857617941e783d107a63192648c819114516f60368e9f1d5638742de8cd51d7a395475382bd0bca0f3c1e883d319fa3a74632c35d18ca3b346484ee787a63194766c1f316f13af672a82b31d4e3a8c74f82f91d9a05ac1aa8039020633f42f98e9d0d620d7433e868905363af43f584ff1dcd3b367668ea695e32bc40f98aa2ab9f1dbc37588a310320f7aae6c76f07bd3b362f283cf07a20f4c67e8e9d06ba3b34a58cc0b17e607cc5a84ecd879e0f347668b0507462bf2766c3cf079a0e841d68cfe9d670e946114cd580da3aac2de8ea31d3e576c70e8cd505660bac72a8ecd02063aca762d44f2c0a047a759c5ed00720f3c1e683bd02d6062408f8ec50f52208475983fea02f1aac3d588909d6711fc75b4cd59d660bac72a85151d9916f670e85bd19aa0f3c1e68e550a22405a66ace9f0bca0bfc1e783d1079a3a9c67e8e9d06ba333c66a83a318153ace1e783cd1d663b140c483b69d67144472a4dd38b9231e62ec86b095b70f3c1e883cd1922324c1c58ada8e9f585435845bd9d3e179417f8e1d0e9e16f46e98c789c2b040c01c95ce9ba70adc72a4c7999fa3a741e783cd18f20d7475383bd02d639540818039296131e61e783d119a11d3e72a8e9f0bca0bfc70e810300720adc3a7811d0f5220841ff8eb707a2134c530474f9ba63ada036c3cf07a257d40368c790e9e3aac70e8ebd1c2a0accae68ecd0d160b9472a82b11fea13fc006801b1d663adc05a8dd381f210d46e94eb38be6395401c81af02d6063c08f84a10f5220841ff86471d6e18b42398eb2ac3f208c9fa55cd80da1d3c7558e1d1c2a573472a8039079e0f4415880fd2bea3af427e82b32c3e11c49fa9621904a1eb408e561f80da57d43a78ebd0cfe387470a82b31d5613f4ae68e55079e0f44158800d01fa006c01c961f2bae153c270884f0f5a047c0b580bcac3f3af427e8eb32c3e20849fa84731d6d587e01c87a902395736ae695f51d7a19fc27e85d91eea3a74b0a8471094212647628eb300f6189c2a884e1279a1152ae6d61f1ca9405eae58ec49c2b0f3c1e883cd05561a2c1dc8ecd1caa06bc75382d72c2a1284762818f0e4605d4577474f9bfe1d3ca598e529bff0f3c1e8868b05ce0aaa3a7d4b30e9e38a4581c2df2b991d3e1e783cd0e9e0b8c1dc474f835e38ac0c583250d320f3c3a7875d079a393438186df160531e663c85e70bda3ef263cc06d18f217a481885e9079e0f4434582ab05ce3b2263cc28f1d56407c1738fc280db0754b0b806d18f137860068dd7803602e23c6c013017101b6b15806d2c66386a036c5e51bae0854071962b007657d416681e30f92513c3c6806d1bc2385480b84ff01f237fa80bcff50bca00ec10a82cd2b7d3fd607e90169c2b57d428a80f92c4237fa6f0c5e50076085416681e30f92513cafa8e43020a13fc08e4dd7ac5600ec6eb95f52c5e37847218e1b1c5258c4b168e529bc300ecafa96332c6a378470a96311bfe10d47fa4e15ac5a38526f0cde1086a3d7ab1ad6331ede57d4b16803b0e9e05049f29635204a402cb18c2d92c62078ab1ac50b179558ce07c8dcd086a39eab17ce0f1c9958b61e783d10d160b841554e0f8bca085c07c8e0eac5757d414785e51c5e3eac73680372c5631e4b17963103c6085cb1656318a020414a28562f81c60a3cb1580370bca407c7e182e11ea608540f187c90f1a01b4b16c0f91bd101b6026806cac570accb14c2d9203d58960fe82390b8958562e585d90c8d3dd61e783d31ee9385670a8435200d3e9636f86a89baf3e946eb8e3c9fe306d403481429c7b10cc73d4dd79f4a00ec2f282192bea3fc438487c9289e375c28a84332c423fd26ebcdd7086638f26ebcdd719fa37e62198f109baf00ec2f282190e1257d46eb84331fe9375e3e48823289e179430183cf07a2041427f811f07fe10ec0b584710866375c158800d003602dc07c8df89baf19f43458dd69fe33e941e783d105660b64155868b0866401a6ebc3eb0bca071c3e087c9108e171441184e10c4e0ffc2a78ff108e2375aaebc4991bad3e967178fa51bd23f5e1e983cd2bad3e962208fa49df71fd43ce45e5ac2a179424f962a9bdf38bc12b8f088bcb3f5c2f28e991bde01a4b1296289bdf3f5c2f28e991bde3bec2f24fd78bca56d470785e51d323f5c2149000ac571794ada942118f158a66f4842f1f2d589e00493caac4b179474c843b08463f5ab11c68928e15886082811ca02f04141e783d12bea0ac43459016ac3f040c0828e9f2bea3af2b0ec07700f23c2477b8f9cac37)))) (q (q (ReplayFast.packedGroup 6 0x10542128fda9c2703e424f8e13086a3f02773c5a70b56353c2d385ab0b5a359c7338fef0b4e16ac2d4844b1b2d3b7628a84ff206a3a5480a4ecd8ee20f62762d5410e513af633586409d2b1a24a3b4e8f87f250a2744c2fd05313a062fb8e7785d207a2739c03f28dd38de16c81e29c4738dca4e8e229ccf16a42d68e638c5a119a72fc5a70b52165272ec05b0829394e38f8167070139363b5870d28a53926032950e9c871dcc3834e3d82061a04162811d286a0a6a71cc7750b6938d62f396069c530d6c1284e2790060d82712c079020a05cc23e8551023e1e949e8884708aa170c2704e0f8c5e383a668c25b19a1387642687ea9c370b5412d81e49c1f0d9c1284df985ae05c49f94ddd8e462cd26ebc257114d3736317864699bf18bc3214cd584d25472668c2d302e24fb40f24c9b8c5a11aa63dc63908d931b609f81bc98cf16540ae859c98cb1654607c59d12bb05742ba47ab858646223a7c30b042116f618582ac891704bc29943058daa561214bc03b03c907f608382bb05360c140f240c78ede01f61ed8c910dd501d61e783cd05d60ee2025c5bd00da01d403e8f2b1c5e39b401b82c10206031c7d881fd052e012c3e0961703c5012e2f281b907a60f343e687e90532170433e8683040a3eac025804d00a637a47cb803d01f2148414484e728e210549e08dd6889b17bc34081e305320c163f487c0852f179410a82171ea605046f441fd8b7a07f47d8806d1e56179417f8f531c5e0f3c1e683051f86144c14b430587a20f341758ecc83fb01b47958103058238bc2f2830505fe3d4c245806d1e561794717830505fe3d4c67e8f0902060b041e783d318d231c417582950e9d031e7178cfd1e1201b47958e6d02060b041e981fd089a031c182848b18d20bac3a7cfc30bde0f4c4ae83cf18e200dc2f28bf70e9e08d411981f889170c1467e8f090bca0f3c0f9874f1f860bac2458c9a8e9f00dc2f7874f03c50c1667e83051e11113673683cf079a11320fece6d079e0f340fe844d8a0e0a5eae58fb683fb1a047e183cf07a2031c1758c95052a326a063c53b036a051a03ec0750b7a01b403e80c71c3505be17586b4818f01b471380c702dd07e60e381f703f25102063c103058207f414b844d1c520bac0638e52889b179417f8304852f17941e783d107a6325464d844d18d107f608182c10be200ec27f85110a1614547218e491c8a394c34481fd1c5208de17595d483fb179417f821503c61f043e687e927a20a6414b85c30b82080410282370096014c71a8521082a139c252854f0ab2115c71c407d879e0f3403e81fd1cbe1444ae58f4083fb01f40fe87ab181e14447474c0f80fa07f43d5960d20511eae3d58c0f2c1a3a22607c5e50c0608642f8803b03720f441e983cd0a1e13dc2818e951d023a143448c651cc60bfc15a81e30f821f343f48201040a3fc4001804b00a6373414b8e7301f208c429084150512139c9e083fd181d319617587bd8dfa1aca3d5c5e5043217c401d82c10206078c3e4944f2c1605ac08b478f838255c20feccfd079e0f3472e85112b963c6203eccfd00fa37e40fe474f879e0f3476287c883fb33f478e407d80fa3f5c6ee84351e6d01f601d85e50e9e01f410c8eda80fb01f43a781fd2062031e08185f100760fac2f281c7079e0f4c34080c7110e078c18281f703f207cc6388233046a51023a7ce3d1d1d113611b844c83fb0b0c1608e9480fb0f3c1e6807d03fa397c3a782b307711d3e2f283cf07a60c1417f8e6305d6326c634848b846230020fec07b0be200ec2f283cf07a60f340fe82c102060c1417f844d18d20bac1de816b0312047c7b587a908f220841ff444d8be200ec1f581c703e607ec76e4305879e0f441e98cd118da08c460841fd8be200ec2f283cf079a0ee41de82b305d606247918f41042a11e475e81e280fb0c147998e770582040c2f8803b0bca0f3c1e683b9077a0bac0b5807d1eb5031e081945080fb047c10a95b680eb16f403680751ef238ac01d85f11e4e399c16080c70f820fac67e8f0500fa07f427f85151f0a39547c941fd8bca071c1e783d107a6325464d8c69052a589203ece67007617c479381030582031c3e4816d1bca0bc403e81411f1105b621a8f8080fb142c3d540758b7a01b40d7807d1c5e389c70d818b007617c415d8103089a07943e087c90f961fa4a2781fd05e20be403a829b0cfa57b437e8e45086e393203ac10300ea047c27f850b1c8605b4722407586ba389408183eb07a20f4c1e683990716337c63d82950bca071c1e783d300e907f608183eb15b6122c3a7835d03fa38923a7c5e5079e3b9a0fec5e5038e0f3c1e983cd052a0e2c633807583fa07ec3de87810c4201d4129448b8206045a226c25502df57ac712407d8b7a01b403e816f00da3cac15d85e5079e0f441e98cfd18ca3c220b7ce6d1e560be408180370bca071c1e783d107a633f4784825506ba0c1449b8c0b17e63e740fd807b0916515a03ec03b0be2335415982f105f2031c3e4882300fa397c0b784ff0a163ce40b68f3c82df0ffc238816f078717cc3a7416f8dfa3cf421b8f4480fb00ec2f882b3018e1f043ec807d02de0f0c12a8e1c878738741ae94571cee0c162f98499047b18b4323416f807617c415980c70f821fa43ec810302de09541ae82970536170c11e85e503e6) (ReplayFast.packedGroup 6 0x3bd4adc84890dba3d2a11fce7f0bd60b0412f8ee500b209a4787823f0c27388c300c03d01f201ca11fc03704ae01dc0f287c10fb21fa411f85c31eb116e62ff86030c02184c6ec84530b723e1276ac4531f9d16e630186010c2637642dc82b30bfe3b947448f9329be56e42e58f4b05a20b1476c8ed51cb53a2616082cd1cb63a2476c4f31802a0ab276acee506160ab400a874e8c27110c3094e5b8b5616b476a46138c02180c77a861308763e02309c5b90566180430186131db239fc16694551f25184e7c285ff1be616e415986010c06396c7a586fd0bf21adc3458f31057a0b043094e5b8b72180416b82d90c2756dc7c945b98c02180c3098e5b1dea05046ec8f850c02180ca448f4b0bfe37cc77286130b7217042d585a9005656147c995710f821f243f4944f1eb2572c778955b09d1572e0828501023956de7be82e928a956167cb9584ab5f0bb4a2a5571844a078aa44c6010c06396c77a86130dfa5222aadc01504213d6617e830b1e62040c14c4e5b8c02180c72d8f4b0a763d6430985ff036e05141a3955a9f9f3b94744c0590e9d396e30086031cb63a547784e5b9cb655c47e78e890c0618042218dd89d13184c30086030b8217fc0508ee528f201643a782fd28aa3cc47c9810705321faca2795f71f09396e7e786130c02180c2dc85c10bfe0bb41708f931cb600dc082811d0f4a1ea43f487c703c608946ec80a11dca3cc47449478aae310dc7c04fcf8c02180cab88fcf1e9555c62868f849f9f18043018e951de213d47c24ed59e62527476a4ef18b5616b4778949d1f9d184e309947e9f4b088c0f14613aae23c9c30080a11f9e396cadb95af020a180c76c85b9023a1ea4a2787c711223e947a5861303c63e4cadec5fb05ce537a7d2c5b90b823e927b5c74d0eb63ba47b555b78c02180c27f85011f023ba47a555afab5e00dc7c955af9f0a00e4ac2d33b1f0155c60db875b063e180430185ff28fe556e05094791dc937ce2d585ad082537662d585ad1be652746ec4f598d321804301874d0eb61c04aec8ef49db316ac2d68f59293a3b62711c5ab0b5a388aa87c219044a37627c9c5ab0b5a3e4aa29c083049d51463178862a06b16a42d6808508dd40c602293caa05b16a42d68493284940a621584211f69408e1748830a02b010caf450058b02360a7f8c6a31b253fbe33f86a89fb7169c2d68fd7899a30f22fec5fd08093f06083829a9f6f028475842038c06013410f82029f633e5c0024f9d8c5e09427cbc43b084210cc7e680a11bf93e4e30186011d373a6ca4e8eb09f231a2c74e4e5b8b5616b430186011cb6527473a4f85800a39fe73f84271cea02842208dd09f0316ac2d686030c023dce770949d1f353bd62d585ad1dea52747e94f4b8b5616b4781949d1fb93d2670680a11fa93c8e2fa93ca9dbb3be4a4e8fd49d27024c2514e518c5e1902709c5a70b52314a596c35d28ad0a5e2f88296964f1b9c3d3c89b10e11e4e17681e88b7701142fa95fe8a3316a42d684a70aa22c9a229c05b286502862d585ad1cb900160028e510b5616a4050901509d251dc74a8e93001a00542e985cb206a50cc7ed8453205a146424f8fc1083a401228cc5131e463fbc70985ad279e3f0423c840b1a7902860028e5108a6028481644538b4e16a4250859481433c8c7f785511e9613ec7494005800a02848168f231fde3a5480a8e930233024c0d885a902e606342a884fb165902862d385a901423f0424d859481433a4c70980a105661ad474e85d30d121a2c80a8f490a320adc37e8f7281433a4c3c980311e463fbc03c85a70b52166476e816b200a04843d287a70f524f443c8882101423dd42dd84cd08a50016002811920593dd623d83fe9ed71c0ca444f4b8b4e16a46c14119a06a1e4c74980311e96405408c87a910424fd47e08e258936397a08cc1051c4a00c42d385a9023205ac2cc4f4b9c4a16ac2d483f9285213a47a4800d01fa0b1443c811d1f821ea441093f49c4b16ac2d485150a023f0480a8879001a13a23cbc10505a204723c9cf231fde11dc8024005a06a3c8c7f7807908fa3dac7128e9302e6144c05287930f2e1e543d488250f9204640028f4a9ed700c47494e259c4a40d2765c5d3055938962bb80931e463fbc2d581b10b523a4c0c681730a263dac7e083f326763b2c2f7825b05b23e447128121202a1ea4a1487c71e92078c71e95e706b63dcc1f083bc9ed7144c0b98f231fde11f445293f51e92209479387ad202a041408c4f5b84be038c1414f4b9e463fbc23e803102e64fd42898121110e3f0415994551d953d161ff9535052d14662d585ad2046104c28c4f418b4e363a79cc5a90b5a023c31c846e9e47399c24890051f8210747918fda9e6f03945134469802602d2065c5a90b5a11a4233800b0b924f3a064c0c901961e02799c1b103ce06320f7c5fb03dd3c9e2d585a91d1d3c8e2d585a90b5a104c20a85d1002611ba790c48507fd3c6634586b88a3314647ed4ee7819a556a709ce131dce3c648168e9328fe144c28890351dd23f0278ccee71cbe126c7e08e13200a12547f78f73036e169c2d5875b0b5216b44fe8d67094e3f6ca4e8eff064233c417f8f492852405427f8e929e2b12547334ee78b56169c6be4e139c2640142d385ad0b5656ba709cee7037616ac2d690051c2603ec0a0806f2046)) (q (ReplayFast.packedGroup 6 0x490ab05c1d303a2581e1dc83c12c0b056c1c154db808a124ca6d55ff8be2144472f55f78ab211b27d2c5e900763e92a54c6d529510b8634582e10d6d0c1e3608306abcf163caa5538b82ba15c2866ca8f099a35ba85cd0cd0882109c85c50cda71610a486655d980c61052ae3d5c7086a10a49a555c7a176107485755bf83560632aded5bd099a13546b955bd94f2132c54955b98b2213b286bc607082d350602f81bc94e3435c53884cd1a814fb69f68a9309a229c29f6c4d509a6355a907c4cd1a3933962668ce4a317483c8c582bb22dd483e16982bd241d475e06881bca01b143c28a91d69fd356e47f493ed085e40327f4d5b91fd242ac21390b2ab7356f49f695b9201956f67f490a8ab734fb42209346ab6f493c2149244a01b40349b153ed886a4fb2ad7c42108664902ac2d585084210749d55585a72610cc9c447ab8f560b0416c92e48f571eac8e45437a86e4ba416c918ca86f0b0c16091daa7db10ec2119386a01b1104214934e9fd33fa48648421216d3fa6219841d217d3f262f28219042a3dba7b9d55d055d3d8e2d680d503793d162d18da09e6f323c0618a949e07197c2f14cc38b1a330c2da4ef5818a133c32684b09de31a2c3584e7f811a15842364e5f80763d12654c08304a122f645e95930b5232a2723c0b1285538ce1aa814696331a0414c411985b20b1475040cb836216a40658e331d2a397c7e48e47201a3e14712818d203a05cc08c8b191cce3fa258cc55108fa2c6208ccf85203a04642488fe89cbf16ec719c0cb205208fa70fc2e105591ef608281031e751e4e1a581468197032c7c24519806e4fb40f140cb9dea3bc40658eaf006e3a547d781051c4617ac28c823f085e37b478195be819708fc2178f851d2a3ba470185f91c3e01146e587bd1cbe032c3c94e1fa79e1ef62dd849b0922372c3c9ce0d023237da28ccef50a3217ec3de8ee51bda089c3c98f568f7b3ba43de45199dea56bc73f85191c3e3ba471982371d4938ce11282371bc5387ead78eaf1eae08940a08dec8a333bd4ad78e95047e06c47118e1f1c663abc75f902d080e3ad475d8ec7031e50dc28c4e339dea3a5411f81b1044a3d8c7b98ded1bce40b42038df71bfa38340c781750a31387e70f85eb044a00dc74a8f371dd23ebc7bd8e33020a334279bce03020a561270fc1b1031606ec7578ea91c3e3ba40b88dd501f63cdc75d55af8446089c7578ee91ba956166f38cd11b9555c62fd82ef03d1556e2f98e50a9570b340f14f639ec6050470154898be61acc2ec8640a86f3b1c0ba8ea8a86750cc75082d31e5150ce16082bd1d513a261f08e88a85309a41254fdbab8e3252776c23f084e3bb27e6c5ab0b5251dc27485cb001a4f2a7e4c42b047d3df62c08b389e970714443943711393c0e3a6875b05660b6416982cd05823d2c7818f951eee3d3418581410e020f841ac4f4b859a3d2c7b9cee902823d5a7a5c23f08560b041598fb51e7e1a2c2fc86b89c4708fc2108e23047e109c7d44ef5884208fa778c5fb1dca1e4ca3f4ee58bf6114a711c5f5080a08fc7128e229db3003443c4e239db2388c27d842f1c053b8624880ca9db33a547118513085e3862711c42f1c1937662898507204d1ef6ad7947e89df062c2cc423f89de388c11f8dd928de011c21d87bc9d370024a374e238b5616b474d44ef89de3e123dec5ab0b5a3dca277c5ab0b5a13bc3de8ef10a0213fc27d8f4b1c46527477085f91cb7589c20a4e239f3638947ea47bd8b5616a474a84e928ee3d2c00680150ba6144c28a94331faa21e47cd44ef89de08fc6ec802d044a17ac3de95be89df041408184ef1de21a5472d47bd9c463bd415982d9059a0b047a58ed91cb61a2c3de4e8986160d62711c23f0c2706dca55423f81423f340508ee500b2184c7118e89047e3c3e2e985c70d71388e0508e891dca388c7be8fc91d62016411f85d10b8e06dc3ad82eb05ca3b6418f8223041609a478782570c8209fc7ed8a2c9f930bbcadc4e23814208fc2e394291c463f242298eb09f9308fc2e985eb1f9150a60508ee5206b01643004fc99f0a13bc7e44fcf8b8e17443204fc985a600dc12d81711eb3079476ac7c9289e045a277c5ab0b5203f408284ef1de13a2611f85d51e963b540508e889dab16ac2d4867f0d023bc4a148e5a9d133e147448eb11e96179c3a6875b006e0b6476a8ed90e061b7c111848903c60bdc3e38f2710fa3e047784ed59dca01647a58e891d623f3c3f482d91eb2082c2f3823f0ba2171c2dc82691e1e3f247cd81411dea581c44987cb1daa095c711849f0c8d3f2601b81c50b5216b41f585150b8a189c7e4903508ce388c238825707fe54d44434fcf8bce1f044468e7f006e0b64b0381e31dea088c0a08ed89ed718743544ed5838a221c7c24e89847e171c229c03f03d508fe229823f1cb63c9c76a8ef11db23a247588f852b7a3d2c16886df1ed64cec7cd4f6b8cfe04142f4803909fe5282744c4531dca3dac7448f849ed73e142298f6b1f2e3e6a7b5c23f1cb63c9c7788ed51db200dc11185eb03c61f24a27811d1ed63bd208ec10509ea04727c0c5010d5138a627f8f74847f114c7728059036e1d6c147823f063e08420e5c7e90396171414d86211c5108fe2298ee528f252dc73f823f1d623e4c7a582c5051e3e027c9c2ed2b713e060a08347292a) (q (ReplayFast.packedGroup 6 0x5d0e4ea84d1141d5d06862924b042e4a42b9fcbe52d3f15045ea5075ad3e5cfc83a9064ae7f086c11091e8ad3f49d490d8217212d55eeb4f957aa0eb085483a573da5f2425c21d930eae7746c421a9054ae575cac10f822523b95cae901821724d15a7eb4f821f044a47a2b4fd24f042e4a4a841d69f2106421c2199084ad3f5a7c220972aa13f5cec853909f0866428ab9dd73b088210ec990573ba64a10d499a57118d2a5c42b9cc143029604bc2a652f7ad5210cc21392f6ae6f201c3f28ee699231dbc64883deae6b56042745733801e007405e57318c2e19d2b97d1cd09fa46bab40d6811a655cb63b883de8847108c8a3572b886a4aeab94c7710cdd1f1612b87c4ae4f06cc07d451b8d7e146aa8dc70f029e546ab92c70d02a216042aa551baa361caa3afc75f05615c8e6d884cb1ae95c863a5971f8a8e4f92048c1ab036602449e3571d860e06741b04e2785ee172c1584c9199221bb23f9ce270fe55b9eb73954cae370e441c98b10ae33163ca6a56b98522342ab3fc76f2cfd02de01e80b6aca35ae4b28571785a64722b8ad30f0dba4c42b89d30b274a1b7c9d152cba3224b2c1609214a96b223c39240e9a96a03a2b88c11109d95bae14e96eb06fd5c3e360832f2cb95c3635086a3150d5c2e2078066a41f483c5354fc18d023f02b59c7530eb25acab84c1c12cb959fe3b38d368ebf1d843af81092cfd0f6e3b783daae0f181c20d57058d160ab2b81c0d5097959763b7965ca707034403350bba7065c0c220842721755c0e8688429271d4e0e8629383085e4e8aae3d5c7218a4d7c2119382ae0343149af843b27455bfe30384128de35b1c37856fd936613144d74387870e0e741cf8b04adf718c42355391a722108c9ba56f9810201fc0de54038ec21d7cb7296b728055bde086836905515bd602f8416ad0f1afc20596870a3d5bce1de82f0ade318cc12756ef811606f2b76c5e109d95bae0d5831eadd3002400980bcadcf2e7cad6552587f2566c5065521ab365484a9256e58c660932b71c04327cd58e61d982a52c7151161ce9444adc3152c2db56df83e60c22b47c017082d4d469a8968e85430d1c15048ab83820e944558c912d955b763b3869f2b615b6e26295468cd3174c2ec8668aa631694a9887152da15abe2c396aeadb318a432056d7839e074c18e55b1ab621c3c1cc96d591521ca2b69c5a3298e1c34b68c85d10e95b3e31486429e07198c78156cd959a0e9462f56cb8ece1a7c37556c98a6a14c409b8416ad8f0fe41fa8530928b250c4a285e2ac770cbcb1d42a1854254aab62c2d724b15b0e62c8541189932c626680c519615b0630b861d16c11bc632485368ddb1bc439986ecad7f05740c656bd871a1c3cb5dc69f0e515a2e07081bc981f303cb4556b98e725192099c537026614c2b5bc087049d5ad69d1935f08424e0ab59c575035614e2b58c0cd1963049c65856af8e52546ea8d817aad5b1a9424456ab8b061a943974cb188161b0c6584c35987a131461a56a9a61e4c0c21092f8ab0b0e945655351ab0a4de42139350ad4f187422356a58b0655f2b51c01b002a0382b50c29d27fd5a7e961843b256d5a5609c8322ad13049c28e5437869a1c0a906d4372d125a5492f47ab8f5649448b582c524195a768ed843323655a6e1d782b105ed5a668aa86df22ad5a5e8239155087644dab4ac2c505b24842b49c41d247932c665884b0ad2356bc9274133826613b2b47d58526c956bead79236ad1b06ac191568b8ae615b40b09470ad1350dc8b95687834612c2b42d065246e10ec927568380760ffab40c4cb1a3959fe08681bcacfb035404080851ec6595c25e567b82ce057c276567982720c82b3bc5450e0d59d601d81e2ace7150c34f86f0995f29742668caea57f13f495f53e9a7d20c22525c4d50996292ab2ac10d2ca959c60e083a5115559be42e88108f8b00cc78087c503c159b60a88aed29a559aeb2c857283030d9c17b417f82fe06540c0566985b2145472f4b9d976a0cbc5ce566780c2084224ec49d0805490e925924324ad5936040964caccb4fc4191566385d25012b30c1670705597e032820eacbb0f6cb2dcc910ddd3fc63508ff0acb3059c0ae83beacaf018c2948418acab0da41575653a36240348ed56518ece1a843754469801211a2b27d25105724832b21d643182e0c9c617564d830602d2b25c081030602f2b24c2e5063d591e2a3943caaa7554c41f564586da0942b21c32b066a3032b20c40b0a3d58fe0c480baac7b006c05a563b8d821bbaa35d46b27e958e60ad837e8f4f1e9c3774c23ac720e7c1c38c22ac7330641c98c30ac6f020c05c563582120ab2b19c05b082d58c6340810305352a965dc83ad154958be5b28a9b074a2d4ab15c013049d589e0ab811283fb1a0c0fe41a98b4606a2714c0391c511136161844c99a300cc6684edb806e3b6a65fc587197d4f16ada93c4a52f0f4c94b4e5f8be2397ab12c0f92a0952ae01b94aaab2317cc3204f75806a3dd26fcc0311bf13c8601a8f20aabf0334aaf553182aa54c2a6cc4cb29b1531e2be94c683db07340f6550d8732564222fc59108bd53f60e0950ca85b1644a7e489d83922272443c1c5110d3bfe06a942c9ddb3bb477f560dac1a58944d5838b120158961c683a511d958364c989cb073223ba919c427086648ca921c43d084e) (ReplayFast.packedGroup 6 0x16842d1810509b9219e22893d110cd5f8e24f80baafc3151c6b257df89224f3abeec683053105260378148a89b196ca26951cafb70f44365876298f7023c63d55bb80ca56ea8c3c6c90e0540de81b8212a2d345a416c82c3230d56ee3078416a9831b4429b520b86de53028b4d169058a482aad3d55d0555553626b855494bf053caa68a5f2b4d28762f795ba92f75f6c4fb8a1d0d4625eabedd6ad13ea1a844b956ad8d3e5ab2346c6910d1a1d8abecc6cd0ec61a4429c4b9f973e0d8abebc7670e1e55345cf8728afab1a1c3428762afa706fc1d6809902f95f462fd86b8af9f1c342bd8724aa0f0e8c1ee54bd83861334a834f69819a52f27b2cf691eca06f2be6c6c70d8a178abe5c62f19515f263bb835329695f160e197c4af8f0d3c9f057c5a9c603baa5ac3b507cd22663b6877d2f8a19bc39f873b0dce16d444c857729695f1644188811136223c37686e7064a1ce4a2183850e4d4c6600e846ca59f4b3c98c82c324395f0e2968063083107be17781eead930ecc54c41338b8e172cb64813309da005420b57c18c5a11babdfc4132dfe5ef63058762af773c8c25157b18a825ea2bcdc617171132bebcd85932aea169cbd88caf01a653cc07d97a70e9616cc09e818d1af20564aca8f9d2f73073c13c4caf8b2622b465757b7801e005c0394cafaaea0a3252bccaf09aa132c52b57b58b8e4f2abd9c05f08295ec62c99575115a0a12bd7c1c307b91f7e32782670fbe5cc63b69730abdf16941e586552bde099abd4c64d0eda185c33a888311122154bd457ada9c603b2bd5c12d028546d68da91c69dab00dc76a81e2af53210cb4355138386544c0734c798be631e432057a78bb6173432057a58d12139abd1c6170ddd4ece9d99378ad1f175cb4757a18d7e1504b20579faa2603c2bcec07300aa016c260579baaea02c42c99799915a0a3274fcbfd1d3e3022bcbc05b00e55d265e78617179959b619c9748acb7596c1ef5665837e0eb404c966c88cf18d4233553d8c561902a74c3b50fc30d441f34771827252a49f78ce12cc909961c482310ee2193c3f082650332067ca9e47e18fc2508c401880f06c60654a7440cb81960012bcac54b2f271dd49f241218be213fc08295c082370484000811aaf23071410b804d1da73b4c0ee51b5a35210848da578987ea5e22bc7cda91b6616045a056a98c3619c25c9cb9325ed59e69e388bcacbf56540c55639a5f210dc98752f7ad524bdc97f841d260d54be32a952e85431b3c15054b98e3258e268bc6d52cf13386307965e88bf1c6c22f4cd789aa52e25c9cb9319c2335c68b4ce1865a0ce4670578d8382324266bc33119ad49de98b921d043249dabc5d78b044608748f6578ba4ae085494c57898c0e178abc3d30f24ea086490d5785a2464a9412b921aaf074a4c10a924ea3df087411191eeaf0349f410c9222a4f349e498d8219243d282660881f317ed27fe4ff8a0909b227cabbfc21922a94e1e9c3934708564d8a9c3c437083e4e1a991d33d08664c8abbec2192765435e02d90d6a523492c948821927455dee09d81bcaef3107c21b8431270d13c646092870a1613c48e85777a45e5dbe898825725654a0699e9281043248aabb2d46709454ee6bb2917c9aaf4ee4bb78d56aecb5d94219916d27655dc68fc91fb04b243c293fd27f2ee248a2bbac04110f15dce20e843326595dc610c9334aedf4ee42628d72aedb17d4202576b80b24bea40fc869103d452623c91488acf02342b38168aed3095c95651398a0244e2877d0f108e643babb3d0e304b247728fcc25b04aa481410c9118a22344448fc53b3a76613fc8ed511184aa096c888516d89fa14548b68219239d5d968be923922f745ec10c936b26f1421e8b6908722e945b627e851522d945ee8b4917b043246c2bb1d237250a08649b15101a20243b410c913eaec3095c7a550b9a1724e7c9c0842f21855d761978b96ae9f5d74196833919ed41e683c974f044a085c94d46098c12083283bd727028540ee824821d20752ebe5a98b63065e2d3a5c9cbbf175e0cbc5c95067a1a241dc10c9066aebf2ecc55783a116bd5d7669a833119b55d6e5d98b9b065e2f929d8d045084241228e6c61d0c363642771c07b1dc513d627a8507276113ce286850509e647328fcd1f904b243b2957cc27158a0e2c60d520584b6095487c512da25a48ac12b92aea07b095481e51fda40a47e427e91fca0f341e4834821921a55d6687b8217220d5d56baa90392eaf096482d544180a65102baad75304ae41baba9d03b04324122ba8d0f7043e438aba7d25b043e47baba5d17d042e5d2a98ad3c7028549ee2f6925ea32f464c8cd84fd232d495619c8331181941ee17d830b05f1416693d907b20d6416410e905ca0f74954111821520f5495692a909ca4f749ec113821b044247c293dd27b23c2087c910527b844a085c93d5301a2e613fc92952fb8c12083a92ac21920e1433e2968574a15b42b428a84ff262942b6980850125f5414e856904f20a613f482b50ada15a145427f90cea15b42d428090aca10f13fc92a506fa10e086483746ab8cfe1aaaba6d74d214e417c10c9072ae9b5d34917821f23c55d3610b822525055d2e8be821f24be4dac8b95239a47245a4280923eacbb070435f83392cb95d2630c8c90ae8f55ac2a65745aa6e3fa25cecb9d17d1))))) (q (q (q (ReplayFast.packedGroup 6 0x3f442148e069adf3c0c25d84c108c606cca6085e28f2f1e5c7d9841d1fa11e5e21284311f3113963b987632f6e1c5a226cd6f09ca1134810843f089a1e5c2028e109bd737ac7d984351c0d37ae21f84311bd5567e3a984b32773567c29a5319835a12d42ba4ead8a6614c40d987590981385e98c85e29adf1394226902108623efa546c62d08d91a5e22d85e289cb16942d085a31d5a2a342728d971ade4f7c34b852109765c0c32d82868d2f3ab454685a50b4213946b793df0d2e385c9dc93d701aa5ff42d08dad0d3e1a946d58cc12f920a0a9dcc4e5151a168475685a31b2e16946b7902b081a103c29493df140a281c34b87970ec2196c6d484d109aa35545478f6330022cfcab48e47080a00fca5b93b917b9600654684e50d2e385c0b597fd8b422cfc6d685990b0e601a815c4bb097a1d640d98538942706b42ba44e5affa2a3475687970b46139450983f92056368c50b9800a057168c25d85211b45284e27297fd151a3ab43cb8a132d660fd48158a17302140ae75687530aea2574bfe8a8d09ca284cb5984b90ec2103c2948c6b20561354c098a97142e6052c09ca8d0b3940aebfe865b151a13946d94a138b46368a272d7fd0d2e2a347568e170b461a942728a130a9a32f41aa902b0ea6198c2ba81ab035a12f47688142a0574f5c0d685751dfb1d443a3870294273ab42728e170f2e2a3434b97fd0d3e5acc1fa8efd1426604277eca8d0d2e5ff470b869f089a3ab481584e52d661d4c4ae98130b3a15d425c8761081e14a426a8efd302a284e2a48a12b02b05840b283f5004a02bc45e942ab027196cc06c5491b613bf62a48a9489cb385c3cb844d1d5a2a3434b97fd0d4a0fe477e852109ca12ecb81865b1e06237426a8a0e9dfb168c65e8efd09765c0c32d8a8909aa367a77ec5a30a9a13aca4a8cf106aa39247a38f7105fe3bf233bc4bb097a1d4c33b4c6b8ada15bc3a98c6aaffb169454685a31ace385c34b8d770d3e15246ba552d82ce54b234bc697151a363a66ec5a11b051a5e54685a11b062a342d28d5f0f2e3ab454697fd0d2e12ec1fa89ef30211a5e3a987590f2e3ab454697fd0e7a1cdc4f789f11e0613942b6895d0aea1a5c2bb8b2f02ce0a3c682950d07323372c01c8a90e5560062728f02affb2a346a9c5a31af92a36bca8a8c993b3fb42398fbe951b151c7568e170b4a168c64e97fd0b1a354c5468d5d2ff6603425f4a8db002385c34f8a8cb00316942d18d6b301a134c25f8a8a951b385c2d285a31ada134cc0684bf1519354e6a88d530d3e350abfec5a10b46366cc018d7a993b151cc008ead2ffa32742da57fd8a8e385c2d285a31aba16942d197fcb02312ec9eb8521081a06b438b8574ad675acc25d580f94de13546a447178e2e1c6c2f1580d8f2e602e32d96ce9ed7196c9eb46ab8bde13e439182d50d553ab67b58eacb0135e542da877909a236926d3cd5309a2369ac02c5a30b4a359c268954b1ad13dae2d285a31ed6601422c98091ad6385c6b6869f1ab960262d185a52f2a359ac03d00f0a023a2a7b5d807300a11647b5844d1c2e60242d285452056358ac04c5a52056357ac03d8050b4a11642a38e171aee11642d2869f1abd60167b598010a8e60127eccfd9083a3efac02c5a11b06168470b98051b561a7c6d658059ed61524c00502ba056144c74858018b46168470b98011b3635ec2d085a330071a7c6ce58018b42168c71c8d96afff5e546cd57fd9ad61a7c6b64a8d951a1a7c54557fb89a629f2bfcc759096614e2bf8c4351c213dae24a8ead8c5a1e5c3234e6f891e10026fac5210ab257dc2ec84e69b9309a4670444d9b923ab470b8df51cde12842198fb9084e11047cc8deb2ff211342208deb1ed65fc2bfcc4f9089b11347d64edf808602d2737cdf51b92385c7378433088237ac2138f99089a3b7c7d64e6f9d5a37247378df508e2385c2198e311f3e1144417878709b611047d68deb089a5fd62138f98889b1134bf84e6f8866385c7568dc91bea5fd471884271f3239bcbfbc4411bd539be24a8fb908e21684bfb8fad09b62124434858b02e639babfbc5a10b46148472e84591af55fd624a84331f72144c7374df59b9210f42198fb29b933ab4238849f093612443cb8dc9080a385c6fa85130882373a6fac4411c1537263cb84051bea11046e44df5880a5fd422884411be95fd6202882f10d6110470584050b42162c0b98dceafe718b42f14f558cf21d8a426c84d1121115e2d285a100f6189c22b4ead8f2e385c2198427088210f42008f991bd63ecc7398ead089a3eb47b58edf8a0239ba226ced70a42174c30784eb28e23b7c7968e6f01fa086401b844d05fe05047aa57f19ce63ab27b5c4db108e223442787cb0cfe179c7b58e6e8f2f17d43cb4f6b806e3daab0dc2232c355fbe24c97ed810a02e2bf5c281078111462d285a108a11e5e3cb8e168f5b097c14344db8b42168c33f84da8f2f171cbf58435086610c420e8e1120423f6476885212026168c33f85a109fa136c42787ad02823a447b880390f2d5fae2e38fbf084e110421e8f991bd65fac7d94f6b85b23dac38457eb9da214847d681410a92151c7378f550a021b7c6c657e9810a0092bf3c01528e140ce03f808527ad3f1611194aa88a301e42284e179c2e3f1421990329c2f5db470b844120655f960b9858a89bb) (ReplayFast.packedGroup 6 0x12cc0d085a11b3a330c32d8da6853311344fd86d91fa21ac43428687034212cc2d1889929ce0a642d8858309c6196c2688b3a89c7539c3a0859f0e6e168c3b1940f079a0f445808b0b15f24f94b5e832f0a7622bc44d96ca853311344fd86d91fa21ac434286890d0e19f477886b5056616842cf85a316721d8c2f28dc51b7a041c271884f0fda0a6414d82ff07322f4e6df82eb1b812ce60d088991986385a544c32f1155226622689fb0db23f443588ef1034212cc34c87410e7a16842cf87370b462ce423894f30b62161c9f2853b18d65f5432d8d99151234ac5e98619113131ae3a085a10b460f341e885e51b7a34ac67782ff11552ce62268e010b4212cc2d18d4d089a27ec36c8fd10d621a14343859f1522196c3b181b91b86393caeb84811b6d2a46b07844c95170d14a214a89874a517c457889b152116c62d085a3166e330c58b41a193f61b64259844d0b42168c6cb8a8b03422ce4af686870d124e2a0d0c5a31b46167c2c38dc70b62168c2d08d970e7a06840cd8d9f2c1e368c34c845929e231ac685868907321ac454485f91d252a2e25985a31b4616846cb89fb0db2113434c87410e7a066c39b85772bda1c9433e86870d1222bc454889b10022a2c59c859d08e2116424d84a10aea54b40d68d0b27820e64a8d950d1b3e3c2c2858a918c2e1b9a545c6870bb217cc2d085a31b2e50b43234a8995da517a4fdc4b3089a1a6439e81a103361cdc2d18a8b15222ce44fd8cbd022a2a241c296af1b452a2654585a309662a4459c89fb197a04545448e689a5b059c38f837e991b0d5c1f34a898756368a4fdca8b0b4612cc5488b391e8a0d546d18587191a27ec1d283e71a5927ee2598a8b1e8a168c5488b39089a368c2c38c8d13fa1ab44fd86af1e060d542d08d970d321cf439b87291f1622d42ce881908b24f5c06a83e715125ebc6964c8d8b4611346d186990e7a068439b83850e5222cc45488b50f6a200440c94fd1a5a0ebc6268d0b2fa6553c544827b19192a4654584b30b463d1422686990e7a066c39b8da31aa25f246968a911b5f1c9c6d2c8b507bb20641ee4d51889a3f4435c86870b462a2c2598f45089a167c2d08d9713fa27ec6a88fd10d721a2ca4a8cf1197a50b44ae8d4f08c6502c2688d9f0cb65f54a0796b91b79354672a844c9523168c6d183a318992a2e259844d0b462a4466197951aa2602426984d1151636944eac0d513a92a4625985a10b465ffa4eac65b27ae17cc25cc495047912ce22685a10b3e12cc0dc80d5097227546dc93e50a8a2a4426a8daf0b63196c2d84db9889a16842cf8a07140a2a3c6d586c909a613546aa8da90cb65f543b185f30c56178c2068e07092212ea4eac4b909665c7c22685f30372167c22685a101aa2a3c26a8da90cb65f5436c86b089cb3eb4bf88fbe89735c7c25c84b309ca14dc36481b90b3e11342d8d7d52bd914ae3a8852b263114de06a81b90366167c3b185b107ea103422685370be61c5a2d8c5390aca12ea29bc9d509a62372272c4b30372167c22684b92faa035422c8cc309760fd420685370a921b243b1871b1c6217cc2f188dd1bd613542728a0e8a6f57b422644b9896606cc3ac84b90a6e15243ac84b3036612e429c95fb089912ce7a38f1f1b9e16c425985211fb24f5c22c844d1c023a2c0ae884b1cde36e2745cd5b163616742c3900f1f7213fc7454fd9889a196c7d9c5f32db13eb621997f68967113425e84c108b238042594f9f8b9e17843584f4788e2373c2268e4f08c63cb62f986469e3f151c2d84e6f9b8a13fc6e14e4fa7ae385e7e8980a9c0317e42004dcf8b62373c70093d7097a151c70b4e318bf24f2c00785e29c2f197c22685a1140a17ccbc44e019b9e382c2d8844d1c2e38042908e069c0316c42a38e009c17198c20684c0896712cc703cfd908665fd2700c44d1b9e1684502812f2ff213042068eac9b9f373c2268e010d12167c09797f91b725f52700c44d0d12172c2cf812f2ff25f546e284ff09f6370c7378dc69b9f4f7c6e78c9d889a1a2434585cb0cfa381c23884011939373e22686890d16176433e84330882373c7cf8f2d1c9e3c2c23b8e309b9f1a242e58ee90802126c7008e0b09f6373a785c5a10b463e7c7d68e31020e138c9e684509c9f16842d194530b763e7c7d68f0b020e138c9e684569c0f16842d18fed1e8e404c08384e3109220b422b84511e3e54ec72745b1889a381c2d887591f664086344945c9f671d64b63844d1f6617cc78145b19c0e11342cf93d70982384420685b09f3340847cc4fb38b424f945024e1787ee17e49e58401001e1a5a2d8c3f7089a3ecc2d885f30c5a125470b4fb3889a16845028ead87ee17ccbf94e079d5a4f5c22c8fd10802381c1fe8f999f6610f47df4e11afaa1a248674e07898210349eb846308b20fdc226859f1f3238442f18e07219f1a140da85349f330fdc34485590bc616c44ea4ead889a17cc2268ead0d121d64b63865f0cc63e642f15021886610c48104fd18be61132756c7592b3e3ab27ccc65b1f3211c4b674f998ea63e640d593e513aa116486784bc9f33003c32d87610eb214dc29a84b3279638446618a0f09aa37ac46e8f630aba03e42514e11a7ca2752703c7170ec64f5c36684630bc537c62e985d7081a35ba0b0c16100491e5e3cb84051c0e109421f8df09c0f)) (q (ReplayFast.packedGroup 6 0x7140f087c10f0a1e02051c0a30fdb16ac2d6804d009e3b72051ce4b01461e447f584771ffd1e462388e668147392c3c88feb1e723c6c03b8e9520220fc405147919c960fbc03c80a381461e163ed8e8c814700cc0e581c50f0a1e4405180e51ffd072e0e58fb11f751e9621d80048397072c0028fff08823ba470641cb83963c6c12b885c839740bc79c8feb13aa3e140e58e4b00f218bc16c80370fb63ce47f583ef0fda17bc0e281b70b561d6c2d68a1d0f8222340f189fb1df2527445c826919aa3f541b387a500261fac1058007000a0c7c0278e35103e383250ecf391fd60fbc3f487810f4a22e477c8053009a3d223d2c35b06ce0a6c7a141cba05e3e1416c87db13aa3ce47f583ef0fda17bc04187a51e8629d43f481cb053617fc50e835b28523be253ac2d9006e17bc3e081e314ea27ec4318ef894eb17bc16c80370f82078c2e889fb1df209a4a5b8e0d044a00124fdc21900091e9604182d9006e3ce47f583ef0fda17bc0e28f2706ce4044128824b0c4217441348ef9143a17143d287c127e6078c0b5821713f528762d585ad0c0a104c7ea49fbac4a38324eacf8d04b6217672580051f2e16ec7dd47db820a040c3ed484f800a088c11282191eda3834065902f0fda3a3471182d9143a1b7440fc14120391fb6340867f0fb73d0c793901089c319fc27047978bea505a3a0c3e124111cf619582910e1e1d9c350873d11521c9a39ec7f110025c72399cce101be56ea2d9c57b117515162be87da89671ccc39884d90a3a1554235c85d10a51136175814680fb1694226807d0b4211ac25985a32fc11136259846b0a8e1132272c2e527fd113625984e50b1a11ac03e844d2f2a22b42d185a51a36357429d87411ad632bc2da86b51ada2c943a483a511562a242c3832519c63e2c096964889cb1394259846b0a8e01f42d285a3300a34fa272c46b096601f42268e010b6615147038e5d09c916ce259846b0b1e151c22685a30e6e066c2d2873d00fa12cc5928d3f09a2134c7e88d6914ea1ac43f682811a3511ae259884f0b661634259884f103e11347cc85f9286201f439e85a503361cdc2d1846b1a362c943f6879688d711347cc85f90966213c9e7800b00fa4f943cb87490e8e1764344846b2771213e7cc844d0bf216842d2807d0966168c6b293e52f261d2481086b0903f163c2d947ed9ada357434c8587074a5e5435a8d6b054214dc1978ce28f2f5e4c358416182ca0582295c03d2fd112ce03e84b30a561394b1985d31fa21134358807d0a5616947cc85a30a92359a295c07d096656ec2d28fd1089a4f2c2028009008e105c2e9852b0d621a5e1aa86b88a5741645e244b39fa21e5c03e85a51fa2168c6b3844d096616942d18d670d121a14ab544b38a921ac214cc81f0b150686576872880fb11342f9869703421d2442796c70a5612cc03e874b1be20a643f697430bc6118c9eb80d527d91fb60d0807d0fda113214cc1a1109e12cc03e874b0e8e113422c84bb05321ac429686fb0d2e051a44ccb4109aa28a2427c697096601f40d0874b089a3f44427845927ae1ac40d986fb028d213e7e885a30a5601f40d0844d1a9e1fb42688d9e8fdb1dcc3584697889a068437c807d2bd914ae2598cc303421de43ba8a90896711342f984b30db201f4358844c89670684295884f096514ae0d0852b00fa1d2c22685a1140e28146d586f90ee636a43f684d109aa355454780d51c161a5c9eb484f864a14ac2cfc54709c704bc0a344b3834214ac03e844d09c6151cbca84b28a5716842d18d970eea366a271c1a1089a16846d586f90df63dc421e8f6689671fb4358407d8342113434c868b0966138c3ba877d0a5614ec2a387490e8216840cd87370b4636746958d9b0b3e01f42d185a1109e34aa295c1a109c61df43ba84b3089a1a2c3a486990e7a16840cd87370b4614ac6ce8d2b1b3616cc2bb859f0a6e213e192832f2a5633ba2cfc5a10b460e141d2838d166e4eec68445378e5255041ed452b83421134344874928b9138e259844d0d1206843a485a10b46365ca2e84b30b42068422685cb0e82066c37c84e31b5214ac26a8ee9151e4f2c022942a89c71be43bd84e31a6114ae2d08dab089a1a246d486171f7e404c6c184ff1d21138e6d68dab0a76360c35a82a119ea2a241978b3f2d9652e44518d0f10320e341ed44b383421d1c3a5844d0d120a6422c85d90cf612ca14cc4bb26324f5a0d0c44d03420a64271852b0d0e1a2429b93df2056337498c93d70cb6362c64e861b179514de14c81a10b42360c226852b0d12138c14c81a10a6e04bcbfc45378d0a1a2c2cf97d51c22503c1e885e51dee36ec6de8d0519ce0d7417f8dc1046e36fa295c4e30532068442788990a5627bc7e88f033022118c22c85e30da214dc705452b8fda138c4278899053206842cf89ef0a5522661fc83f707ea5aca295cf031be235bc38b85e308c64f5c0dc852b0ec5213e14c81a119b91fb622685f91f3116c62e7864689c70a640d08d52896717cc31f4299ae3e06842d085a31af6330c6a1829909a235fa14cd71f0b6a068422685a30532275453e42998b460684b8f85a11af6330c6a180e32ff506860d089fb0db212cc22685a10b3e168c35a8fd10d621a1c34282991b3a539c59e84e30ec6503c1e683d11a1a34bc679838b065e2f4a271c5a30532) (q (ReplayFast.packedGroup 6 0x58b47b2821503ca56a20fec1af00a63cf4afa81f72036402c15985e5036a06e417182e505ba3b048128e851eca17bc27c8105042a57020fbc0531e7a06d4635806d03ee40940298f3d2bea402c0da8e451d0a00c46fc87a90f8e06640fe8ec083ef014c79e805103ba0f3c1e8868b1db20ac2029c0531d82014499d81dc80a733440298f8903ca17941e783d107a60d74a5841e584aa3342029c05103ba17d402983ef1fce124411e405380da39140298ec12bd63c5c12b807700a207742fa8e85020600dc15985e52f22381402081e505d6409444385ef0f8207fc31397df1fcd079676085e5036a06e40d783d11eca0bfc0fb406d80a216ec0ee4053836a0ba40a340518bca0fac02895eb1e2e014c01a80771d0a079415982411e7a040c12982ef204a14543c8806c84a7090479e8e8500a6024caf58f17079e06bc1e98f89031605c41ae88b915a909060f28051036a07f616f814683cb3a14029809300a20fec0d795db1f12062c0f281711e7a37fcafa9025250e0b5c57141e5abb63e24af58f1706ba3a140298093079e06bc7c4818b10b901b67398e0480a70144a598e4480a30fec02581fd00a20accaed4051abd63c5c760825700a2337480d40519d8257ac78b82570be200ec0f287c910461e543e093d10fb201dc64e806d1e7a0fac2f281c71d0a040c3c0805300a209043138f7508f6515c44e8ee31c52115478095e106be098426684b1107a1512120c5f309723f9a0fecc9d1d8201b479e803b0be23e241298ce319a20aec12d81e50f821fa43ec807706ba09040fe94570b86402c7f3829b0d12156407e84ec99c7406c760806d1e7a0aec12d8cdd890a57fc7424c9d9d8232741294cd1abd63c5a64ed025193a14547424c9da04a01b479e82c32bd63c5c12b8cd09817143c790425387f6012a036d5f52016302c81283fb00da0f3c1e883d3193a0aac1548e850bb2006c1298dd71e2d334672f84811ff13276afa900b1816409427e83fb00da17c40da8e85020a3344635cf8905ba051a605d5f520160fec03685f1079e0f4434c868b1d0a0aac7fa84ff05ca33447c441ff8fd2071c34081030b8a1e040ff8b1897fb00e4b104bf3a28a107489d4bf181965f525e9c5ab2ac12e3e1a2821096db55741584b3d8cfe0414a504b3b84de083a59cc52f08350da61b482b0833317bc70d40f1810a12fc3a587610cc659f49f240eb81d60664078466d8eda204c3368814966f06ac1bf4b258ed605442c0878e961715dc4564b038ed256b212ec09f04b92c0672b81191d9d2be6106820b0ba258aa578c3930e792bb612580872ddd2b762ad84e6952342b48cb4a758cc63b4250ed711060927ee26597a893ab041cbee41df8bd6077a49bc9372916491a49bc477090248d2499c7592ed60c82497d3252642109c98f492b890211ec7ef45b18bba16c2483d7c10945213e08796ed2ad107560ea916925be0b048d9481f8bd249ea31fc5db0b9a18fa3f6c1d12f711f6e1e987790cba1d8a0fdc29f063507d6ab4818a83bb1f6c75583d10fda207c0fa884f2c3a00cc73681fb1e56407c16c81dd17f507ee2f283d10582241c5fd81c705260a440f981fb125e3b4a483c3d107a62fbc1488bf0909f1f6c025481f8fb6207a0fac7db00960acc3ed8eab006607d4b0b81e483eb213c79581f5020639b20fbc215169d07d63e087db1d5600ccb0e83d103ee24cc1e98bf10bca071c3c081f5169d07de4278f2b0fda1f6c75585e507a60a4c17f8f53126e3de41758e6d00963f0c01b961d110e1f040fb892b03e6241a0fbc5e5038e0f4c3c081fb03ee2d2a49bc9fb0fd9213e73683d1056607745a787db1d56213c2f241dd8fb63aac2f281dd109f08647de41dd87a20f3caf98fab07e21f6c75585e500da00ccb0e8105038e0f4c0ee87c10f0207ec5a547ed8fb63aac2f281c7079e0f441e9884f1cda012c01b961d0fda2fcc49b81f303f6275415981dd0f821e0408181051e5657cc7d549d58fb6012c3f68e6d1d560f3c5fe82c12c51213e3ed83cf07a2302c40fc04b0fdb1f6c75580932bd637ba3edc7ed1e5617944278f5305fe1f6c1e783d1103e2e3c5a7823113a9213ea5987ed1e5639b442782e91ef21f6c0d78e2f031605c445c89fb86ba2756af58f08917317941e783d115e1217615e817115b9213e1e983cd050650140f394208fdb1fb45818f528fb7213c3ed8b031e551f6e3ed85e5079e0f4c45c885d16d522e645c884f0bca0f4c1e682911f7a087c5b68b6716960ba41c48f78917317941e883d316d2217610f8fbc909f17941e883d31ea61fb479582ff16d2207e2f2821d1f791fb62f283cf07a257cc0368dff1f5658747e18e6d07e20414280803105a21e443edce731bd11e460e3804d2b451e1601881710149078632a96b08147028c7638fb126763eea0e5c1c72881028e7d88fbb0b76392c01981cb109e1e147dd80a31dc23faa051c0a31c1a1e147dd81e10bde3ba481741e19c9601e40518e0d0f0a3eec0508fd507da00cc0e581c503c21f2474687db000e014c3f68ee90f2240ba3f6ce2300091e463ed82d92b811e167258033039617c40f087c910461e447ba87851fd51e463c8902f1d2a404427f8f848f23145474647858f220ffa051c0a31fd61e947708fba8147028c81785ef1c9600cc0e5884f00f20fbc3f680330396) (ReplayFast.packedGroup 6 0xfcc1fa8e2f13d213141fe840b268d25664ac85890b0a27da4acc9db0b0e273a49ec9d91302276c4e7876707321a7c39488a9116a200440c94fd11aa2564aa7893c929f14044f3490d929e25bc0f9890c9db35b4445d49f593b20fd41fc89f49b7b44dc76c914e942b1934a984a0ba40a5d9a500c4d92d1127d635f86c11b7927664ec8a1493cf0fcc1fc935d0a2a4e824ecd7a713022764aa5858d1416384450097a713ea177c2e686b11c5e279c1f983f507f21364770840b271a14549a44ee187ea0fdc1fc91bf2382129c8db4edd813644da76cc4fd22ad3b4e0e095429d8f42c485e842121a523c61fa83f90d7e23c2760c3b113813aae14084c69cab381472a848b1c9e185c5934e93898e1deca5a4e0587ea0fe435f86c11c0933361d98ccc93f3168c2d089f89d23552cbd3498188e22602746c399292123c636088f092370fd41fc891b060a2442592c3a516493a2e0c58e858356051a737c64b097539b6a3083829cd310f49a74e55878a0f2c46a89649baf102ca9749a9aa5a26a2245c48b1bae27c2727c64d0c9e27946ee89648917122c29e85411c9d122e29d848b13fa27ac2a197951401393ebca89f49c97488c9548257224d39161a583d511aa525ca424e358ed60f62719c70d0ed61ca2718c5f11ee9388e140968a89170fd41fc848a9bd302643c74b3784fe01ca4e6c1b10ec527262f89674863b1b2c18e49c591aa257a4e0c15b06f526eeb5a841d08664e3a4dbc1051da903a60bf81bf01d102f625080bc936b0b5416991d4870f54b42cd41e583ca0e1a4d9cddd0c7e38bc14349af87e60fd4ae34995853a0c7418d8751166d255e1ea828c92770fcc1fc928726e6245e8ea84ff275d23c64c88305140521860a092908c7f0fd41fb9702898f131c4e644f18a7613c2263c9c1098e23c46f889bb195e26bc4da863f1c5e26cc2258e228c7f131c4788caf0c7d131e6f488d512ae0f2c26388611392245c3b389c5138226544db88751006553c49d49b78b4216944dd8cc3136526564e08995136e38460978e10932b21844e48767138a23544ab83cb122e0fe41fb89952a5a26ecb6989b49bd30fdc1fc870f1bd1271646a895707ea0fdc3258655097626ca430d7951381131e31f89c1098e5b844e444c7938218fc71789b3098e26d41fc83f72a5a265446a89570caa16944d78589122e5b72263c9bb135e16240b588d512ae112ca0d88611082557c26389c50b36552a717c3f507ee370a46ad7a704fe2352711c9af07e60fdcb7e954687d70fac1af4e1b8626084270bc3f507f2168c2d289e513be151c2454e1187ea0fe42a385329c1b0d44a214e07aea20894bac4e0593160c144fe48d591aa09f4bd34dffa08240f481c4df991fa161c4f848d591aa26062e685db0c8d245e1fa83f90d821afc4c08305136d235648b89c111aa37e44e6858d137655d44788577127659943b39795139137e6aba801f07e600441fb80b5094537be08a86a52d5d245e6f789169be3163c6e34def9bba26cc4e2864d11aa03144e68769138218fc66b81bf195e23c26f5c3992b5937763338ddc9bd32654386952d137537761fa83f701be130a6ebc3f90a8614f450a8dcf917227f26e3c15d251915e62c1857914193716217934c9b87196c25d4dc1aaea5e9a6dfc0df27b936f64c2830513d536ee38694c70ece1a7c42d96d49b731a442734db7aa6e06326d4c3b5031d369e1a795788303060417d41e5874a07921c3c1e5070e578a6cfc587163536765f285431795366eadc818c9b3304bc2a48e329adf0034005818702d10afe15f82d506bd0afe6b79175057e458a6b7c2bd05ae484a6b6c7630aca11526b5c49527ad35a68cc92ff09fe4c4a6b3d17924fa38f49364d65acb20dc4a244d539da235462a385b69a9f04b41a58d4d864234fe30586d51da134c6aa9952e9a5f0d2ca424d2b8696345a68dd35f274a14548e14d0f8a8e50c2686d1c909fe4e82685c38d2b5934260389678941328245ac4cf58c161b247684cf38ab61c8265fcbbb17822df465f8aa699df196c86b41d5a2d20752671c6290c561d8a66ed6f92d1528ae1d08a2a99a320f408893ee99971d643a58706993f495c36f9258993b46cc28291ae9927182c364841a991b1264a0f4c6ba2e60af49084adb9de20bc256ad2210dba488a569c0d51ed522e609786c90a9214d2443c331192521760969666907b1b54b4a41d583aa48fa38ec71d07051e461c982912826563c66546398de615322a2c6350abe11b225cc08f0c72093a22ac68d09d9101e1ad83bc87d70b0c16a82d923090d7e1af82c105a64b621afd1a30576463a130c6cb2f8d094e0e183a101325e7a120c6bf0a825e8a0fec65b081e13020fbc777191901b626a942e80a717242ec86b880a30f340288f8900a60f3c1dc405180a207740d783851d0a01b40fe81f702e205d47228407203507f60c78407031507de02981f715b617941e98ad303e62a7a0fbc06d1d0a0b4c15e8ec11bfe3cf20f2d5dd070e5c6c57e406d9d0a409416b806d1d0a0e1402983cf035e0f34aef8e44823f327c65283891811014e74281fd1f1207dc80d80531e7a57d480581af02ea13ec0c7811f1d8237fc6ee9024823f014c79e95f5201607dc80d84fb03fa3e240ba8105056617940da81b9035e00dc08f87a9289e1f1c44886ab204a)))) (q (q (ReplayFast.packedGroup 6 0x27641fb83f913ea26844fb952d0ece27b42d0870d03fe00bc4ee8ddd1c5e257c4f9864f0c2e4f52017c4a701fe0fdc1fa802f26f610849cc402f894e03fc4ec89f70ece0fe41fb801f134254b44f6870d13e207fc2d089f51302273c46285df0b9a1ac41f483f5089e12a434e869b07ba4e042a893850b2623d41c3864d0ca6195425689f30b8a08e44af827f103a235446b83ff1eea0e9401780e8870f07fc1fc83f7003e2684a9689ed0e1a16844ec876713ea122c439885910865a1c1c344a989160fd49c484ab08422c9a253c0ff13e20fcc1fa934707bb102c1c3ce1113d508e634e869b28d507fe1e283cb138903fe07f89f101fe27dc4c089cf07ea0fdc6e088f503fe2774717970313e6135446b41ff80fa0fe41fb801f134254b44f6870d13b21d9c4fa84cb099a27cc46b827f12be0f2c32a87bf101e53f475540ff8bbe173435880ff047207fc20e84ff07ea46ea0ffc0ff07ea08e42ef85cd0d6207fa11cc0ff07ea0fe427e8515083a46da0ffc3f9083a4e3207fc0ff03fe26044ec83dd0d3e276c2c98a1881ff07fc07f85df0b9a1ac41f983f507ee0fe46e3838704724ddc9e9936d0aa226cc4f0423982b625ec1d9818e83ff03fc2ef85cd0d6227641f983f507ee0fe40ff8239070e12a434f89032a4a15f49b4934d09b2129c4ac8a0289530fcc1fc937726da154447c85872a490e1e2ef85cd0d62007c4ec83f3135a269434f857b26ed08e62ef85cd0d62007c4ec83f307ea0fdc1fc952d0cee26b44ce869f27a507fe4c0801f07ee0fe40ff8387133107fe07f85df0b9a1ac44ec83f307ea0fe40ff936d26921a7c25389e90c7e38bc47084d5143507fe00f83f707f207fc4d4859883ff0fcc2ef85cd0d6207fc1fb83f527a6163470884a909b2278431f8e2f0472236a254c3f307ee0fd49e989df0c7e38bc46c823989aa27fa0ffc01f13b20fdc1fc869f135a54b4506859909b207fa07fc5df0b9a1ac41f983f707f203fc9aa935b0a02469a07fc3f507ee0fe407f84fd083a4df207fc5df0b9a1ac41fa83f7083a4dfa011c6c1065e1baa00fc98113b2008c3b3870f07ea0fe407f801f1be212a44e789d30d3e15ec259830513a216cc42d8238896712a44e7802301fe007c4ec848b1be2274c4c186c1034a38444e844a981fe370400fc02313b2007c47a869f07bb177c2e686b107e60fd49a840ff81fe007c47e43bb832a2e7a07fc0230776371c4f88a070af603fa1ddc9d713e215dc2c880fe847322a439240ff8046276434f80ff0e1e177c2e686b107ea3814503898b0b4205545788977047254041dd8a111c5e27941ee84ab09524e221eec7670e1e0f1c24588710f7e226c45496cb2d7a0c9474943bb8d3e1d9c72a42398d3e1d9c38785df0b9a176c2ea885b11521ca41cb8944834b280423585b281ff27c41fa83f9060a27e44ec80230ece1c3c2ef85cd0d620f1c1fb869f13fa381450385b309b220a49cd938d10e612ac72789e51c5e2842011c01f1206008c0d289da80470fd41fc8023060a280c2d1801f120603fc4ec88f113ee0f1c1fb823907ba283445d8a19105225bc50d876d077621cc73789e887bb007c4818df1143108e62bb8dc70af1008e00f8903143237c450689d9078e27dc07f8991004627a411c89db08960fcc1fb96da87770f1c3b68a148473007c48181a5995e2862011c5a111e2122c1fa83f707f23774717896d1436008c3b6887310b228048158a0281ff0fdc1fc870b0e2a2574506401f81fe007c50c40238caa193c4f48e2f1435007e4ec893d01fe27dc0d2814f02d60d6c011801f0b4e0eec11c876d0ede286c46a84c71c5e552c2c68169141a07fc1e6848b0032007c25981231c450eee1fb83f90e161c54506858d0ad908e64ec83c7127a03fc4fb81a511e20fd41fb83f9047227a46ee8e2f198625b450d902b13f228343278ed9140508e64ec893d01fe27dc0d288f1029e0eec50d954b0b1a283411c896d11aa09fc1c588e11bd2252a11cc5a5078e1954439882904710eee2d289d9078e24f407f89f7034a23c4326887310523a442c68a0d047322ec0ffce11140506961fb83f90aee15f450681a5143103fe0b583f707f203fc2bb8df90b02161c4f681a58ada1d1c2da40ff873227643b3870f06b6122c2ef8023077627d407f897b055e25cc394873d115e261444d86eb066a391426340ff8776276424582b301fe27740d281c1037e27c426388d71c220a044f589fb13e5069607f8e17077627744fa839913b21d9c0d2895f11aa0f744ec8767116a37aa0d2c70f078e195443a888f1bd503fe1dd89f5073227643b3870f127a053c1e383e91bba18fc717895f11ae27cc0df80c30c9e24340d287452b621edc3f3880b0d3a05f4746943f04ce543403b803101fe08e40ff95a0921b0fd41fb83f913e2330c81584bb13f2192ca1d43bb8bbe1734358870f13b21d9c1cc869f0e5222a4400950d115e226c0b5835b07e60fe499389e707760f5446a891b07e60fe4548828f292e52148be890d05fe0cdc488491b87aa2354245893b0b9a0fcc00883f9064a0504375958320a64f24a4b86c12e96246a4f3c76707321c3c34f8729116a20644f3832506a259c426349e787321a7c3b3870f0e5222a4400950d051e526417b4959a05627a249ec93d0e1e26044ed493d92b224f24b7ce111406) (q (ReplayFast.packedGroup 6 0x1cac46fc58114091cc625388f512fe1cc40e981d106f6056cb9984a706fa1d1c25085b513791cc63fd817b094e08cc0e681cf122a07cc39891e28ff71cb40bd84a703a607441d183ad0ff62704477472d82f6129c0e981d113961cb41c483a113562704480472d82f608cc0e681d1124e237c0f9898f11ea26ac118872d23ed237e493890311be05ec0e681cf03a2478c932825721fe03e4ba649038466129c7ad48c78ed65ebca7e88c691fb074c0e6958b0ca5155603e8f8282f716c447e84a7123605acb068949120624e449a89430ed653f40e0870f029e552c40b88110aee16343da8829111e24fc394817b128214042aa491b8b62129c119825f050a2394aba8942922f129c488c23304be0a0a46bc1cd039e235a486c0170bae1062484c12d064523c60e981cf07b20c94478891e920708cc12f828491fb25240e981d106f6056c47284a711fa0e9449c48fd83a607441bd815b07e6129c49c894111ca23e62c0874183823932253c5cf0bba1d0425348f583a6073c0e8837d06f61d44b4648e9829e37ba31fc1d3039e34ba253c4a70c7d236e118891291a323b404c88d0894f08cc12f81cd003a074400788db11be0a1c4a497b7094e16c4aba80b5120202646ff48ddaaea16c246dc8db0b6222b4bdb849b213d236e11981cd003a073c0e8800f11ba236c05a88f5075a0ea450588e903e62a2c47548f591b6510c47283ab06a224b246dc77d03a6074476094e911b523760e981d1120a0eb41cb89131d82238a31fca170c7e250c0e981d1075a0e5c4d38ec111f518fe4a1891f11ba073400e800f11ea283c3bd863f016a23ec04c873121d518fe11981d3039a073c0e88ec1134e08c493291f703e6075c4c4863f12e923d6119825f280123c619694851311239ebc5927691c3521448748db91b624b44b8839712f1236e46d8393075224d246dc949071e26aa46cc34703a6073ca4248d7a2065dfc87848d5919a07340e79787039a073cbc148cd839a073cbc388c5843a088c8f448c3818a5f12460c5cf0bba190245dd72929ae3b32428c1d303a2581241dca0511f615f44f7423384661bae2e785dd0dd61902405c1c32e591fee49c89cb072e264a3f6d43105191bae37585cf001e09fcbdb968f0fcf4f2c7f447e3839a073c3f0ce072ea640e239ec38d2f5d1bae06f86670fd9069636181a4846708cc2d8435f8b225afa119c9630466255439e88e703820d7c2e785dd0dd625ac3208e4d2a9616344b0473d8b9e177432085b12aea258a398c1cf0e5e43fc10c91308e5f073c0e8825724ca1cb610c92b28d3b5da4895435f925208cc4aa83a312d50bce0e981cd268648b416192d48467074c0e782331a5e2542119c2f30e5e0d7c4a9823306ae1cc44a6823512d6239c494870f029e1d14466873d0f6a22cc34e872c8e8b173c2ee874185021902393c7690e4d1cf6be985771c72258a398c23306ae0d7c39e895284671d041198908846b074c0e683b505e108ce4b4872f0bba0cc411989670c32564498e423386be254c46181d3039a00740e781d1001e1dec14083e712522334398894d076a239c05a809921fa443488d90e9046a08cc14a829303b607640fc473185221cc23a0c2f306be254c0e981cd06a2253448482911252075c3a042f386be254c179874512990bce1a8838506be254c0e981cd0fc22534179896b0732239cbe48f9e8fc30d7c4a98745871e24a239ec29112522424398c1d3039a0ca40eb92068e5f25ac397979512c51cbe4b4869f12b50d7e0e981d106be0ebc1be87470fc10d7e0e981d11d82239c2f085cf129a1cbc1be896b0e8e0eac1f387310d72074c0e6835f24611cc64a686a106ae25a2397c96b129a074c0e88ec111ce17842e7895b0d72045435283e103a6463c0e79181290a254417f919a87e7059c1f946eb92d61a762c3895a8cc3198413c469b86ae0d4435a46778ede5f12337c15b0772064a329c72f0e621cb231fc34529691816118864f299a19ba2efc749075e0f9a2edc40b10762144258873f2c8117561d88e528b9b004407c965e8b8b199cb7d45b38a4239222bcc37f06f6147631b945289e3087c11291ec898f1bcc37c876289671d643a58700895b1b1c30844aba50e2304278891689170104039444f8ed63b141ec441fab8e122c2278431083e42da254c21f22f9072e30281ca894f249c03588de885b129c216843f2709129e86384252179122e22790a9084a42aa227c42d087e10e49a343f98afa161c6d643f7a2564ccc0b9919c87eb07040df8a6a87e7074c0e8871f07050f7606f83dc87d3037c1ab83dd81aa0a0a184c59d0add007e00f839f073a2cd200fccbb074a2b8a00cd509031500462e685db1d7a122c227801907ee00441f983f51dfe09fc1f4898b12ca07cc4b283dd003e0fe44f28f690fc61fd41848dce8917007cbca8a1087e701cc1f983f51fd1113e49183e912410fde00f834f07ba0fcc1fa92f687bb5e9c1ee8325003e006400883e912420cb44c58261025a525c13f807302850fa6b70801e87bb17341ee85db0c810f762458011003e131c140801900e626bc46a94970a965264490832520b10e1e9e88ee284731fec3e141ff8eee1dcc14440ff8186547cbe940e987620f9a017c4d90a3a0674a46401f803e03fc2ef85cd0d620fcc1fa9351129e46d200fc0ff003e) (ReplayFast.packedGroup 6 0x7443f1825724c245dc935873124cd1f8e0e981cf21b243ec884873122091d5611981d3039a073c0e891dd23be458487191f323da08c401887318a1a38f2010c2330bc2074c01081cd039e20ec3f180290462095c3aa91df22c247cc1f98e3d0a0213b48f545dd846a08cc12f81cd039e175c2ee81f310a24784198832d20b247c44668745050a271c39884270a923b448f34851846a07340e7895501f241622eec1d3039e52144a681cd03a2214446785dd23e9233e0bd8385046608c44be898f07660fcc1d788eb130e23e44bf485183a6073ca42894d02f608cc467823104ae25f44c783b307e60ebc42848cf839e07444679263044649a2467c1d1043208549534235929a08cc12f817b039a00740e8800f05060ebc1f082350c7e02d446881f3119e25f447582310132439410a910c91a30074007894d0466097c1418235016a05ec1f083af039a073c0e8895523ba438c11888d0929b08cc12f817b129a0f841428283063a0f024a6c94d001e005c0e781cd00e641624a6c17b11820c74bf5485192fe23ac59289869077073c0e881cd0e5f5cac837905a817b08cc12f828301f20a1418e801d001e02f433d85b50e5d1d561de817a8bbb07340e781d10bb91cbe0bd81cd039e0ef41f98599107641e22eed1dd043a480a253c5e51d920874751431d8bba03e44a696e1094e0c740eb895506aa25d218ec94d0bba129c397828103a6525411981cd03a21d5442880f72442480c4af8231035604f4736831c8eab0a040bd813b06aa0ee4494875501ee35e2428c1cd0bae03dc428821d12b2109c2a48ed12431214611981cd039e07448f091dd1dda08c418e88511af204f4a30431d863a264a4a6c5dd094e1cbc11981d3039a073c140894d290a03e407b8731027a25544af861d138e26340f9832d23c1257e11981cd039e0744002920323e235e411881f312f925560e781d112aa2576111895a8e6307340e780f903a22564bc58425086210f4398895b842a441c12b92688e6307342e785d7248a48f4b1987312be125660e68955244210f490e4955839e07444a8825724c608649534951a1fa0864892494d8b6205ec14085dd02761cb417581410b6e02c44a6895092a719e433d8740929b00440ae80170b9e003c202884f129925462f080210b9e366c202894d895627ba3a0c1af13991cb60e981cf06b21d0449445dd85021cb40e681cf2a125c9c07d94210376253482c85e10bae19e42d8867b0bba1d4449483470dae05140c68527129f126c7f445dd82f617840e985dd039e1d8c1918359076606342c88720929b50ac0bd85e1004207340e7905906aa0ee41f984ed0bae005c45c841b0fcf173c00787e68e7b1dac39e494b874638d20f2c3d503c9251606a8d6a857f0e1415f493d8bca2fc2120c76d048124ee2f5961a926b0314a5e486184da2182494d60b02f508d61a882349247182c59c49218d222b720fec0dd03f90da60868368833300cc0cc491b8bda302a40fc5f1103d245e1a597aa8fb717ac7e24149825605220fdc5a70fb504c609881fa8f2f12443cb4903894258fa480c083241523fe03e8e7c91fb01f47d348fb80fa37ea47bc07d200523d603e8ffc91e701f477548f180fa3d82477c07d1d7123b603e8e3e91bf01f47f048dd80fa3fda46bc07d2011235603e8fca91a701f47fd48c78022097c119949a90c318cca0148098ed65af2403d2332b5d1fee3b3967283530f240d444f58a1a13d23f2c1c128891eb63b7963a8e831d44191472f894e05ec1c281cd039e2354abd8281064a03e446b85b12aea285c4de8e35102e210c39781cf039a55ec46a823310c210ac21b952f2ec6278c398c49115a51cbe0e681d1249e095c961472d816216c2253c8dd12850eee06a93d6863b074c0e78325065a0c744be42f380fa3c4a132c7ad046505ee119825f094e0a0c132857702f6552c460417b8e6205ec2538233137a269c11888c10e5a0bcc13288df0b621cc43fd817b04661dac478880f2846200477394dd1336553c47942f38ff605ec11981cd0b9e17740e882f3046247dc2d886412aea245c058910f0e5e247a179c2650e621cb417989970b06267a179c7310b9e17741dd864084cb1cc417982650b9e177432085b1077755d44d342f38ff605ec11981d104624ac42d8849b25564ab421992b284cb1cc43fd872d02f6129c119826511de23b4118870f0ed6342c1dd954284cb099439887fb0e5a05ec253823305e6264c118814f2a9e202440388010f6a1f9445497d31606234c4e1874111e90bce0bd82330e5a53f440788111002553c44788c70ff61cb432986990e620bcc47e8970918f099439885b10b1a269a3a0c0d5278216c2132c4a702f61cb43fd87310e8208cc47788f711da1c34118955502aa09944048807100223fc41487e5101e155c77388c708922b4c47947418e621fec396817b094e08cc3a089b913461dac11896e68e831cc43fd872d02f6129c119870d02a21d044c982312a9e202440388010f6a20a43f288a92fa6155c58188d30892270c56988f59dce26c23a0c7fb0e821cb2398c7fb0e5a074c0e883f306f623d40ad87311202261c47c88ea91bf237c47d49018e621cb43b581d303a20dec1be87470e16056c1f987fb1202550c39581c1116a238c40c832d1c6924063b585770b6a23c4408888f11f6))) (q (ReplayFast.packedGroup 6 0x25c49e49455007e3cbc21d8dde92e317ec3ad81b706421a2cae482ac92df25bc1598f85059a0adc7c88ea092df25bc76782d11cad25be16682cf1d2d25b681485ab0b5a3ed47cd84431cba37b24b4c41509590ffe30b861b156500e62f4803907fd238e5fe93f48f7b02847e947a9939217c4a9a96828d530ce467541ef91c6357a027c04f03de169c2d483f90d5215ec5a246a98b52169c33ec3f9167d14162bd857d168907be7a0804f0b4e2cbc2d385a92009013e2d3850503de19f465a87a903de1aa47f98f85009e15dc0d8818d016625dc16c82d11d6a408c7ae41ef8f523e142bb81b1031a3a540f784fb0a223f948168fae83df15dc0d8818d12ee07bc3d48505009e169c24c8e9d1d6a1a2c4b88cb48f531ea44b78f850a0a15dc0d8818d0b4e16a465a8d830aa21ef44b68f3312d125b62d585a909ce53fc4b6496f9f0a15dc0d8818d12ee13ec33e8e9503de3afa3dec7a9089215dc0d8818d12ee3a540f7896e8f5314144bc85a70b521ea43de857b1982075c5ee47bd8a0a25e42d38cc903ae2f9a3d4c50512f2169c4bd8cb48d5315dc0d88973031914162bb81b1031a25dc28282e51d2a0bac0f782b302d600147c280cb0f7a1aa42f582191da91aa60db875b063e169c7508ebf1d4a13ec17f8ce68a0b14143a685a70b561d6c2a683550e0519f62bb81b1031a013c33e85130a221aa233ece9709f2143c7418fcd1ce1141633e8dd91d2e1414743467d809e15dc0d8818d056625f44bb82e905ba25fc4bc816b0b4e3e1408d87a9104219f48138ecf1b1a16ac2d384712d3e076cb4186a9893e3f1a33ec16b0566046c3d48821009e15dc0d8818d08e219f49fa86a91306127c7da49838b4e16ac4c0c5411af925fe3a6875b0e011aa602784710f52513c410889127ea1aa42f7849f1d5d1ef62d585a901fa13a43de467d8cfa19fc34094771e7525f60db814692f7075c5e5497992f2384c2bd85a718b525e62d38c4492ef15dc0d8818e92eb35dc2668a9692e716b464649719e6a0b0473c496f9d6a154475f496d8b5616a479397a516011e3607c803d0f1a01ca027c5a7009e16a46aa8d5b0af6351a4b5cf3f05823b0a4b4d01905b23afa4b3c55109f635124b1c1191d2e395c1618e60823304647a682c11d9d249e2ec85cb0c85013e733804f08ea11e47d48e67009e11f423a85bb1c81013e0278fa108fe3f8a027cfe3090616ec71d404d809a013c11f491d80121e3248ac32106460d1c15749138806100400485c7082d1a9635285870e5122ee19c86191175129e7e484a6915f17947c782191d4d177e505926521fe095c8f144e585d61392017c8b3105222bc42a802e868b0d142ef96eb0e8e0f9a488c67b1ea9242e31d863d080d2416045977a91c7133c6c548e18d5e1ab420348db879a1dec34648c985a22cf22f0c2b1055a0b94729426582ce1c7c729837f09725034a964017817a005c485823304be05ec2f08017121623644878927120a23240bd823303a600740e781d1001e05ac04c80b504ca0ebc1a889130462442c87c82ff2219178647183b5050509960b5817b122a0ef459283f31239005e13288db017a0acc48883250bc223841958925002e173c2eb800f230e4f2cbdb892988323fa246dc967017a09942f082b302f608cc46d89118ef624a246dc91107c203a448288db12c524a63a3892892cf007400780b5017a1784119825f02f6074c0e688c9120a238c141809907c243a489382c32235259616c918291c3074c0e788e092c7074c0e681d1253e47d416192a88bc30acc2f08e9c923302f448c496184625cdcaa7495f817a24124acc8ad051125563be94f2929b178c0a249498b220574a3649479d3a1c024a1c0631a8125062c09664897f0354a1584bf14ea12f2257c8d10319112e06281c3013a54fc22580ed0e6a12bc3cc493fa902062a49cd231058a4822498c0dd004909d61c181bd04ea52ba474c70f11d124b60d5818b11f3029c05685e291d733849ef95ba8927124c2fa823c91cb02f448a45538eb21d2c381451b8c0e5ef2235c51b08d6154a008c0111a11213e008884e8a570044295471780221c5a0b0c01102c107d600881f491a30044ab448cf80225f32466c0112629024600880909197004478148bd802222f2428c0112b2520ee00895948fcb0044acc47e380225622332c0110cc919260089486826b004409a45e380224f1a2eec0110c9100960088024880f00442f142358c2e5692072c4951cc502f601080bd0bba251a05ec021080e232c4a6817b0466097c14183b5003a003c05a83e1017a08d40e7833121fa49d407297b720e1177601084070466097c14385dd0b6e250a2eec54b1285101e3a28021129a101c119825f0bba0a12203c17b070a0ecc1f983af11ca25244a088f9127102f601081d3039e24c405e84068bbb05ec18e8281077908d611a85dc817b008405e4755ab6e41aa398d199043245922eec23303e600840e981cf1262101ea428021125a05ec1c2823304be0c941f0834f050a0a0c49c8947063a1dbc1db88e507b20fcc40b89410f6a1f9449f4235804208cc0f980bd91b224c2010c17b0bba0f8405e823304be05ec2ee83e1050a25341a3802103e6233c41d81410b6e2622010c23304be05ec2ee83e1050a253411a831d05d600840a0875503b2101c3aa81d3039e) (q (ReplayFast.packedGroup 6 0x4a8c9538433254927fe2dd8499077627fa502ca05214e28348514a05940a4cb42149334940b2814506c42708824282505c77311c2281e4678702940b10bc9944a03ad32448a500d3d713ff56ec7f449fda5ea4bcc36e92f093f71d3432349f9810615e412549f7810202d24f6c60d1c3527a64f689e893eb07c42f28237062e1d3420341358422234409a81a093e706b40c749f1ad0a27c48308441247927c6219843520d527be0c281a093d727ac1d183a1166927b61d18a2a93d734a41d68b0893d3288c1d68a6c93cf26e48b549e5954a0e841d18ab493c70b34ae049e1a5ea0b648c849ad935a4cda4efc5e303d92776022849f017114a6294841493b704ec2d449d9827606824ebd2290882417a4e9c13d034121de1689230870f0e1c43b49d18b5202e24e7ce430e0a17cc46749cd91a206824e5c0f5034127260d681b302250a8e1e782a30b5200924e3d64317f62ffc1978488938b2924522832f14a5270e7eb8a4e93332664af949bd8ade51224dcc2cd05a249424d9c5ef006e38da4cbc997091126c63608986935f492c9d282c325c126b616c919c93570b6499f49a9846e0ab24d3c4cb1651269665684cb1989268e2b5863508dd26862b48740933f0de4128499d8ad61c824cdd3f1133353bc74749978a8232f24c9c0f7034126460b1898f82be00924c6ca3b099a2f12297c52f180d262e046846c93134e1cb5a484f82ba213a4c3c1f306624fa24c2c145125a0624b93498387a204b40d0497f9ca65c4249cc0d30341130e1f5893922cd118e231871b1426130a1a2c3af068925f63c581448233161c08c497b8d3e161c3294979875e38324bbc8c704f10186030805d034125ce08182c511c525be018817327e525b6a42896b9a2e13aa27bc96b09ee474428791aa89ef13dc27c91b292d75cbc8ec4963811606824a1c6cb286d2446062864d19ad24160ad83b10315236e2f98e9d00a61a1434387810c811dc636a81390ee2334401287e502c60682412c7590c160eec20b427597222ddc244832f16f5001600282748f7b001446d47b9800a250a28dc0050a351e9600289048f03001448844c7800a131a3b1c0052b4d1d6e0028cdc8e9b0014671468d800a35b222ac00508a9189e0028c6c8c27001457645fb800a2db22dcc0052e6916b600297d88b5700147b945a9800a5be22d3c0050d1913be00297d488570014bdf43f1800a40da185c00529950af600297da852f00148eb4237800a55720f6c0051af107260029580838f0014a2541bd800a51d20ddc005278906de0029410836300143b141a1800a06f208cc7672d7503960a7870f0341028eadf8146814352d40f4404fa7be4cba003c0051286105a002cfb1000e013c0519775000e02847cd8fa9084e0012026c14105f5001e0268007023203947574119809a001c6ea800507f606da003c0070f4a03947d481190009001e00380e51bd9001e6e881b11b9651fc00381bb0392071c41287cb13920a5c12b825b1bb6379c1f080052a1e09a407d8282838f013c0518e311e2a37da0d8c1c7036237f20e4c51509fe386474a8e02838f06c402780a31716001421d8fa8836f10ec75741b1809e028c5c580051f2e04662208dec81cb013c71280a2809b51fc74094b30099032e17481e6809b013c05185a7036216a42774007800e0acca644007809a001c00284271d75001e0268007019600140a0842f023101360e3804d0142001408c81b7087603920dbc5ab0b5a06da0e3c5ab0b5a3ac405080051baa10ec75781b79be6171c72d404d809a39d416c8fdc8233013470c82d91ba103960268fc705b239c2003c007036e0512003cf8501ca01343a6875b0e02001c4b740e5809a409c16c8ec2800f1d34026875b0e02046400380cb056603947448eec81cb001410c8ec308563eda026c007019608dc002804d01ca25b421b843b1c1103960268007019608dc15e82b30bf21ae434586131e7d013600380cb046e00140268ee912d901360028007019608dc1fd9029086e1ef2003c04d000e0acc7c28f9128650136003804d1d9e3e541698e96809b001c0268ea905b239aa026c00705aa0b5c72b4007800e0acc002952905660134a028e18809b0acca2a843b1f8d001e7c282d7000e38b415981e6800f16a42d585fb1d1e3e1416b8f87020a19fc1f880050bce16e41598031038e3c1c0e4807701ca1ee4003804d03d9039602780a30b5216b431380e51efd071e7c282d70566071ca2a8f7a838f16a42d585fb1d1e3e1416b8f391efe01e40188f87000a179c1598e29038e07b6a028de6838f0014026881d0b5216ac06585fb1d1e3e1416b8f87020a0fc41598781038e3bb4185826903d917ee15e8f2905ae3982065c0cb056625ac2fd81e91d4917ee06585fb12c63dda4b8c01b04a125ae2fb80cb0bf63ddc752896385b239922fdc0cb057a3c941598f90857b17ec15e8f848bf70a3c06582b3036e3e1416285fb1ea250cc7ca8f932baa05122fdcf8512c6001406582c51eee0b0475285fb0566537c06582b31bc610eca2a8f5692c73e14160828f000a3a044b1823712d610ac7db84431ba925be2d385ab2e7d08fe004820e819725bc15980051f0a0b444b880cb047e51542108fc692e325bc7c282d1000a0acc4b894551f8e501421d8e1892e325bc7c282b7056617ec00281f1064a) (ReplayFast.packedGroup 6 0x19eca1594210cf218f453a87e7284206c413f80fb2d6e5424b938bc51d0655d40c6854d13090356140836d01aa1f9409683d12c261d4413f8925064638649f047e586da035409683d104fe1e046f8814327b20c3cb0340d5ac2a584c1b687e5012616ec47280d515a63bfc32d95d70cf6012c5c9856b109635b25c9c1b11cd21b5c293814491cb1f945c98757191a060c4724c8dac26001c1b685bb1fd12e4e3f28c8d0b760db4747818312a65ba45c94e8f8fca16ec049804b0fca5854b0989cb1cd304bc36b87808fcb584c1b694212a1250ac00394ed1cd1044e07d95092e4e050c0c6804906b20b743f2956719e6044a734c36d1fd1374696082572499354e004872d0f712e4e4128fe8960b16042828b2e93770daca2489490779249610780090e5a0182487c4ef0d6123961b883bc8e5b592ca84436d850203dc038836d025a260c73881cf03a62364396948486db01c4140836d0c7a26ec2eb88e50042243c492832f123e16dc6a9814127964bda4ddc0711e460db4140807100de03e433d8679160a2e4c1b6828100e239c403780f70342274c2f1845d082a262222ec45d15a526264c48dd113764d2c21393709ba35de42128e6897270db414080711ce201bc07b80f90cf619e44258b05879e0ef4aba84af128a07743ab8ea900a20504253975b1ba10db62d8878b01f219ec33c828104fe0db431684b92c26191c2e585f317263b4436b8eff1936398c00d940f05620ee458282f697271e2c1b6828100e239c403780f701f204bc42583cf03ba0ef4257804b172605042a384a7177a0ff42408b97179e2ec41978f5e97271d742db96090a690db6569827f00de082c03880f701f219ec33c828106da0244b098e712c6606840ee804b12562e4c582c14116092e4e0d0875d17252c164038e8f13122c1412b9779084a4ad2754c431086e4002752c5ad2982101a1b6d5eb0c5e372c0d896130c8e172c1b64ea3a576095c89f4ea188624ff2378c6d10c2117762ee86f129821b344854e97a4e6485c10c92fe9d2b087411191e49d27085494e4e91926e43ba4a8c95121d13a3e403898913762c1412b92b89d1b39c44c14e899ce2274a18ec31d123d3a1e2cc89069d07379c0a14b91879e068213acb9104e9106e031812f08353a06b9e8e81088210d497f4e81a12610cc84e4e7daa1203ec00385d1294539e6127808b10951276022849d2a9539d677487029b830b8c6e04e7180de20ec737c991077939b6bda94b6847f07a441885c7047d39ae1dc83c11ccf04ec0f64e658882418a730c427085241aa5c9d3e11725395672a824e9cb7109c8224e578b92101272ac08b13a5232601588c89c9f0f041de82dd1bb1391620c84132dd2390624b8ad297e7158c2cc4b118bc6051a582cbf3084a10c489943ed9c462c1457e83971621072e1f681ca9c7f18dc0d84e3b9d92095c78e4e37a2b2494c12b92c68a531ee429481a09c6b104c20a8e318b8e5862443c20d0416171c7774569835614e42b484ec84eb09d42448339110d38be09485fb05ed38b66e581b106db0db412686130bb238a609786d69c4b0de43a04b0587120e8c5824e2387420eb41ca8cfe9c3b0e6c1d383a91621279e31586469373279c4dc82cf2391386e367952a9c330d1c1dc4e178092231a445d365111646a2709d1a50a024d22708c08b2c89238e28a88e29bcf0f046f383bc9c13022c1284e058eda1bba466c0af01522332701c4ef0d6d37f65fe83829bf72a2c8ec436d86da212c36b4df9853a0ef26fbc2dd02252fc61e781b1036e2fc226fcfc11c3a137a6f9c719070529b6079803d1076029c5364a17942e184a6f8d51d143257ac06781a09bdf4be436f93649bdb233c3804deb8c5a02426b7c3710ac635ba6f3c2dd07053796239914a9bc706341de4ddf8be637763a686409bb7527c38186cb0425372e31b8dca9bb31c7cb304dd58e9a1c82403c8072d225a4c9224dd1a5ee29d47af8f6f086607723d2d51d0c5e5adc3d24dcf89de1aca6e5c36f0499371e2d394709b830e0c1de4d9b88ba4f5a6bec52f096a0682575c09915d5250e3bb89429af31ddca4f4d6d8f7210626afc0610415355676584169a8b3cc420b43238ea20dac1914d418d822a22697c5eb1da9342e3a8836b063d001614e80049a130d244708702997b488c90382c522c9108e65e93b10876108a675c7b90829338e2e9947099bb197412f823307a61dcc46781b099af0d1ca954cd1837a084265ed133227e10bc8214c6d862606c2272d3c309ca5272605c51109ed301e27b851518412ff63158bf18e32101a5e2cbd30da2101a5cfc76712812db690681d508661eaa59cc0432c6d2bc65438a59150a29845788a64964f12842ce42a7854e0e0c38f84e6961313fc28a915a9607169c580c1c928e12bb686d90e109fa437a56ec36d03060ef2552c5150a264dba545c50b0a1a141c9bb4a758a36105a369d097261e10bc98146cf8da61b3c2034a6d8bc60682529c2510bb20ac2524c6350361291637a86fb036128ae3178406927b24f43594a2383620e0c11b86d694375c3452c4a1986da022c7ce4a1786da068250ac6f70dfe06c2509d4530b925052508c5270361283e1e985e3127114be031852e93fb27f450793450dc24cf2507c6df0dca4cfa0b6c1dd02da3792497c92f2ee64cd42109328941b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c089813f050225f423983b906b20f3c0ad86d5139606342ca871f0f0111ce089813f02820ba41a384732842024ca9b804a88e711cca8589858306272a239c27f001e06240c3942b1abe11ca4bec41f0a9a044a20fc113027e0504140827f001e0d3c1aa83b9079e056c7b18d5f299211ca089c00f12be107c5448985025e003c4af82812cc603e407b806f00e229d473584af0eba0bac29a800f12fa16540ee804b0ab224ac5698c3502252a26007895f2d86014453a8985828a261447c95be94eb03dc41d89d8883f0a041aa83b9128a56741408355077225141e7815b29da584c6b6841e929f146c6b6494581ee399a412c94f2a95141632d894488e730d4abd8b5e83d3316c6158c59189a304c6228acb0d7e2a2206ac0b1160900465c983b30aee316c62c8c45183a1a7c387844e801f003c73994b32e4e5424a37800b04fe547414085f703d200441c2818b01a900460078e732676004484f4191a6c24d5c89e40d587da0dec16f81428023003c73994b32e4e17dc0f482e90285003e007827f01aa004424f953b01f23422008c0d50c7a09fc0078281002211cca8488251fd2126caa5819114ea1412703c25b1c0e451c8aa84292091381e1128e5b208d14167f4849b0a09275e2179064904b11cca84801101aa18f413f800f05023384412849b0322279453a87e6904b09fc2399421001e3424a268e7c88e7035431e840501aa03dc31d827f08e65134af58e551cf2120e72e898888e700448888473100e096c24182550866444a239c01101aa18ec33c827f001e0a0402d8ce108e627940c98495128a20947348953031511cebb891f90866480c12c90f68023035431e827f001e004423989d714eb4fdca8e49d7aeee275c71d84410d3911ce06a80110c7a1012008c00f0022427a230d27104324bca008c00f002224ba1f5c99113a5004613f80d5001e29d4aa584a309720fac0c9867d001e035425180f708e605ec230801094eb003c06a863b01ee19e44a2805b08e619ec53a963302f639ec0388e069cf7212c72e4e69ac66174c2c894a70e4138ee8208e2b84ae4202282c3ed13d6394c2828e2b21ea09649004e2b84b6095488b4e1986ea5522703c5d302ca158c012815f28912b7e70e8adf07462bba239d5eb08e536661ca8ade9aa75bd47f447e7ae9a5d54b9582591c0d0356a76827f01aa003c3f3953b1a13427c68489f08fcf584c06a87e69a1309548414b05ae4e05122efc37708ff043415843f38702057c4d4837c87d74ac4897825724590356b0983eb15a658cc13f94b7001e0a0407c80d508fe1e2c07b8d090c5e39544c443eb84fe584ca5b800f050203e406a847f2c2a1e2c038806f01ee05ec31683f31d5a06844e9884b027616dc76882fb1dfe0faa0b2c16502c61c821f5d6150972326c58285df00360fb415783eb244a489c20e922887d70fac6a98b869b0744b46c1911504aa43ca6c1c25904b647fa6a9c2192edd3426403892f23f22792582c4b91ca6398a49bc5f3121d11fe1e795eb07da11ce7538e2b04ae3c121f9c1611315033606695ee86db24dc74890ec863b11cc8a640d581f2003c0bd806f00e207d2010c6cb0e9a3422007c28100420354b70836d039e11fc1aa800f20b2247a007d6e108fe366400e85d7001e3b4477f831d077a0fccbe0859901f25eea23fc31d07810db606a802108fe0db44c9c8cd20ed251e058907686db008406a863b08fe273c3b9863d160a233c0388e75027a39c41b6899288ff18f431d88cf0ee609fc1aa834f07820ee405883cf02b6357c4a38e472e4e19e423f829717e237b43088cd78a9210524a3c355119e050409d89471bda37c4a2d4c8da1364c6c112921e972702c4a8544839d46120c20e914704ae4af21b6c1dd009638ec219836c960b09fc31e863b03a257ac6e588cf0f01249646d8a068b635564384447f85d6236a06ac02101aa584c3b980f908fe052c2dd8925120e3fa223fc0210b6203541aa95db0782060c47c89ca80eb17cc03a847e924b024c2f986f313ce012c3c049078e06461c3ae8d530831035601080d50bea57c42d896150c92279ca109727028628540a240d5ac261f9c010827f2c2a584c2d880711ce2024409e85491be23b4407b89d301aa012a048c0710ee603dc4838705139e1c1c756862f0eba02440d0490786aa04ecaed81a091cb0ab4b0348d993ce131a241d2c304ae455223fc9e7148911d6241847508fe44d23f2d13704ae4ada1b6cf1104ae3ada089cd47200e145473d40d583ba201c12b8f0d083a3c42010c28101aa18f431d8021022602c41e080af11b21b3a089c0d506da09fca848021025a1f943a880af27b20ee41918ce1129e0632057c3c1077a019e14e8cd68043035431e863b06da044c24c80b1015202bc2508ad3077a552c1e788e5120e06b41b8895302be09fc33c867b00422f14012842b00ce1834106490781620ef41e789ca91cb178c010c021123d044e06a863b06da0e14a10950901f609fcb5b8d5f0226126caa5818d2a66393c47290790cfb241c282c5050cf9241e6c78b051b0523965e58aaf17ba2ecc5f381c107f23932089c36d01aa1f943a894212a1209fc6af80fb01a2033c33d942b2e4e19e431d87e70ba6175c3088113082a0ef4a078907028a151c2cc47e7a8565424a1080071fd11f9631d80fb01a2) (ReplayFast.packedGroup 6 0x346aa581e90826105406880fb0942584a24ec427218111ce0d7874102b637520f4c1e915a6552ca1595d729ce584c72242978bea1244323415f873e0e74568414d8b765082071c3d10bca07cc609401182be003c0718011213e2814253814916be151c24e94212a1250ac6754149a14a4cf4220933081c7003c0af829701ee03e41408b530022257c13f814916c6129c071832f169e04b40ee892f16be5dd4aa540e380e201bc0718f4f25da448497992f102ca274c2198615027a0fac40b814d10760584975919116a2184c4148a9b16ba4cec0b992a10e2a155c90a84770f890526007815f02910a5e007815f028211ca0afc15f052d14164c1810d2909057e038850502be0044007828104fe1b0c20f812d03ba24bc99d8e6d08b91b0e0af801104fe4bb4979843325d64cec22e94b70caf171c20245058cae0a5e008815f052e141232bc77302be004413f8e7308ba3384a5b86c71cea24ba282c5050cae48bc11090a68caf088c113905e8a0b4bcc90a82252121118623090a704364a0a230c227043a41ca22ec45d242a478c10e922e88bb118411182152505057e0af801104fe11740af80112e9a0a5e99d909e82cb1dbc1ec415f82820a5c0af8011001e09fc2db8165267624ba0b2c16529525b0c99e9331084e4caa0b2d5b324fe059494042978282016c13f8ce102be0044007895f050216dc14b8359280a01c41e892810ee25b0a14bce730b6e09fc67080f702be0044007895f115e4a04b61813b109622f414b96330ba6182ca2e84c5839213b214bcad3081a0234428810d021e0be4a2e86851d59057e008827f06aa057c2a48141140a3384ba681e7285638d20afc35502be0a5c008827f2e9a11766708a04852f079c582415f869e0d5409d940504fe56cc07b8011001e257c457928124fe22f40d0815f02cb10f4212932c82bf1dcc6778cf503621c043a686870e420594048c15f10a100863a68f2c80230044048800f08ba2d8c2538021169a131414b8b4e898b003c1408b53066a1dbc1ec88131136008c3518b58894f003c29d84738b6e2d7a22ec00f01220526b708b5e817f260cb2a948481230084008800f12be02444c980bf04fe5eac0a440bf83ce41da048c0910042004405f827f2b660a0400789c7280a129c038806f01ee257c1dc811307d6212c2db96c324ed02463b98021002209fca6484a70122416423986cb292a1c0c345965500c21312048c00f12be117403880f701f2003c4af82812c2a39c4b0989d3012111cea64800f12be09fc23944c59e1e083a239d059094e0834b09845d8ee6113e31d863d124911364c1808d10a1107e92a8c2f065a305a1f5c3cf07d50f0e19c9708804300840088297817e5eaa0eecce11a9902fe007895f050203dc0388e8c80430044007895f017e5db44c98011004202fcbb6933b050209fc007888720b22d4c5b18b4f16be2d54197849d28562d5c48984c50da502fe008800f12be02fc4c9800f0502004401080bf03ba09fc0a4814329665c9a0eecb5316c62d3c1978e8082934164253820b1abe002439640bf817e00840088281001e0a5c0ee8e73094e2ebc7b784331ebd044e4688e6e817f008400880bf0292052c99d85b7001e257c140827f01ee56cc0208e7102265b0c588845d1cba0f0cbc58bae87874c149858427262d052605f933b0b6e004413f800f0f16221c82c8b5e817f008400880bf029603dc007895f050201c47388113162211742414113909604bc2268e73083d02fe00881130cb60f0c0a480bf2e0e26221e1c65b0cb258cc4c441138022052c08980210785044e13f80f700420044007895f050219ecb0a96131ce6107c08983bd00e239c4716884b05ee0dac511441f894e38845b141139ce619ec08941bd828623e4b934113876638bc0a34021801e257c008877302660a0408983d1057a0084b0989bb2929044e00881bd0a920044007895f026606f4089863b0c7a233c5058993001e257c140827f01f203dcad980711ce218444e98e5d079e14146f141138022003c4af8133037a5854b09841f2ae238040898ead00960774253892b16a9107e00887732c2606f42278907083d113e3b987030eba0a5e007895f050203dc0388e88837b1dcc007895f0e0a1c1c4e786c70d9218ec3168e0115a6104c4c441338cae1964470855282271abc46c40d583e20834028c5e50379004606a813f0502003c4af8011077a0f3c02881132a961de42a381330b3607a414b89cb06e210ac4124297850200441de811301aa151c007954b027e04cc4af83cf00a2166c0f480fb01a2105441241b78ba2176436b81b683d3552c720942a82670a0413f8df11c9d044e06a853b050200441e0834706aa003c62d8c2b18262b2c62c8d41188903560088281001e257c1de83cf00a20f041aa85b72b3a0d1cb6181e880a303dc0388e7113b10046192800f050209fc0899575052e01440a08949172615dc0088c5b185631646018c530d421c342274011864a00446154051801e09fc14081132aea0a5c058895f01aa2a24037807114ea12bc4a4875d00a2141409984051d52077214bc0b1069e0d541dc894501aa391c07d854918b603044a48c2b17f22d7c6098c4d187a314c3b581f30d861c34af741138226552c2db87790a8e53440c38141027e5084a158297082a107ea768fe88227)) (q (ReplayFast.packedGroup 6 0xc9e5cb8bb1064e2e0275ec77b07cd3aee5b18b4f06562d326e5c3e31b9606c275cd3c313113ad675a903e9d6f30441968c268493092413c4eb5a24a08948744c17866e0ca460b41c983920682759c6cf06413ac668b84132bb2182c1904eafaa3a360a755c09f013a287a753c6671d4d3aa6b808ea921a210cc8574ea9888210d49b84ea781be09e2746ce8d1d4b40ec113821b220d197e118865e924b09a457c8283068a0934492824a95f309a457c4e9f8362146c36b4e91802605a40304e8f85060a3406982789d1b449481f821f21f93a260d682789d0723e41584e7d82d21ee273dc37302d139e63b489409ceb09f46704e6fa61e425c112921a9cdb2d1c74e4e6b856a0b3c9734e6984da5bc2733d3110586486a299c581151d14c69f793c30a6214cc30696669cb71b247214285879a0a12086c10d070127864f092149cab23e41574e47919612ea4c7d0e302e245821bec37d06fe09144c7428587a60a0e14282828a07140c4c94e45a51248ec10c93709c83519c9ef4e3b82b63e725a3c5d9168d38d6ac38be49bf337e420c4de99bd211d2718d3231c5f10c49de4e2d892a39fa710c65d001e005c31d890b0d9e081c3084de9a2fa38847164d3985aa5c5a4d6c9ad245111d684392388323064423a8de91a7138b68bd917c9aef36cc54b84cf1aed38868b6977c8987003c3224285801e0a1215fc2bf09850c76240831c9c3f038c0c54e1d93d6312c61383a5158937ee464922e9b1f1da46c74df9a892146a6f8cc7b27bd37a62429148921f19ec31e890e9bcb18ec39087809bc75f4ca919500993b061c0d0492b8306068247cc10911f11b0e48586598cb2184227bc6c309ee144c4954c09981232724d0d19924420b0496841c9934207226ead7050d162e46086810917220aaa6ddc4890c3a5e6a630ca4908d9301eb298c61180d29263188a488c6b18c431a8a149a9b15642744d39a26e11f49a94d27883a46e2626d363189a4e62677c2bd19a132961d683a1194930d661a84b8984b00ec6124c098c3a302469c4c9d98122ed2630d653201a14449db4c51a666454c0b891c4989b11ec8aa45458a8a06c24b9c51512e530f62ae84ec986b55949f14c2985f637e417b4c25806600dc86d4c21a9de0ef2380c7510e8e1c0260cd1c322a205c499849a7934e2d025a3c5cb0c810ffe1ff8b470c3a2ac2606cead0945302e2b2855b0945302630d8617176d301e9bc851326e92fd658e8619163d2fbe2c685af178b512402849159a962eec30c8d489193232416982bb2319232696b82c1234102863bd80a089931404464444b8992112a474c12d12290e4e1c988e88d4b0eac352402f8af600ba0fac17b03e9057e70e815e852f18b414b4aa58a1a2a92011c76f0045178634585e08e8b1d1400b42358eda08d212ec3ad04b9297e26597b08cbf162452f42a58e320a92140c6930501118e32f846292731a2c70f492387a624e2485cb931215177e34985de80c7018c4914b93801e005a028c1f100a12cf630681b081ff06fc07f4b11801e0a0a579c50116792b4e1d08de8951715f46dd4a8987325f5a52fc39914bd1f8eb6b87e294eb4f7c6704a238c9218424e3c583168926ee3e28b2e93730b4c16a919a932b221c617497d90ba051a281c50312f9264e4c98a8b1939264e9b793730a2646b24c3c7a10fa91aa63548cd90662349a4c0c34727c125f62848dfa929300341854945937256aa496d2f9232a1454988436985ee0da417d447583224e5c8a9847b26c1064623a8190925713ec605936c924b1744009820e8a6f1d9c29b4907979e5d745d848f9821a0682152c2a506f923864c08d8c915f1dcc3814859961e0cc45794851825e50f43ae8ea48f8b16142c48d8e8e5b462c8cf922b05824b4a361cc21180e523c27b41c9839211520c8c19126ae379230ad0c726c210ec9d3439f873e2d922e6c28f2a19155e5e281b089e330244288bfe894f308c74f415f82be2382239c61518550f7e1068e3104150a061b582aa84ff0184107414d8d120be2071c15d08e503462ad859480232fbc0f98bfa801f003c14080d116a600445b2838512be0e7c1d2838d169a2a6c5a883cf02b624b445740d1801e0a040688c31001e0344140895f00220e14071954b0b6e5b8429d827f17ea309c2a38c29185e18741ef814d157e1afc1d587670d3e0e645ff86e718320d1c44b899528461b0a1efcc2f0d7e30344c3876718610346007895f00220e14071954b0b6e03440a685470a765b8425388870aae0ce435f861d0dde2284451885910320f7c0cb81c12c82147c3e28ac2829b0f4447c85cd030a5422068c0e3001e09fc00885b72dc214ec2a38281083e034425388870aae1afc30e86ef112e228c3f888190e5a07041ef40d181c616dc2a387792a9600441c2800f12be173406884f1029a3fa247cc12d1396062a071c281001e038c61548e1957e0eac6184825988a150c62c40e38022003c30a8011001e20940088385001e257c13f892d17f2316c071838d183a056c457c9cb2acd221e56783a518c10e2e1c58eb290a30e9455c482598060e7c62d47c588123bfa3b8ce5d0f164bda396cac7156e5b7c55d46c383e233847b48eff18491856ac28c5a8aaf2b1c1d28c5089e3006405380ad030a178c4e544a78ede1dac63041e9a0ce13c494c821724ad) (q (ReplayFast.packedGroup 6 0x1742604dcda7564d9421d90ca9b8323e42fd490992120d626d0c5430a7a368269cc44f0a691576490841f129e15742dc4cf384360b54169969c997f10fc218843d21651a463488cf2978b29a454383a5144d2ee69b1939f09fa4eaa23bd35908ee44fa1bbc1a106ee39525cbc5210b2d2e4615582be96f72cc426a8a26968305c48ae4b3f903e17bc2f5937896732f141074ab5844a428a2c2cab50b0e16145e04ab5956a160c5534b0991724fbc1ac49e9825e14d43a489e895f705742b74aed968a15ec59f4a0baa12357a4c5d5d1131526ee4dd8d4693d31d443ac8556935b0ab40948144931708346af85df00a125fe72994ba8acf043c2b34969a0da497c10f91f2803f32845718cbb1966070400f8e4c87e70fcc334c2ab0cd21d8a1f9c38107e606b43348ec28eb700d487846ad968228a42678b28889f1d443ac875d0aad108e316898a86f72e441564375aaca4f0c753435f92fe57ca0a6d711029a13b210dc9ad1a72494416b916a836b40e411390f682db06143ad40638442089c92d40218cf2018c0a58549036a00843b9816d2b863bf4a40894f1fd105b674e821b09de41641e6839f077205b210dd5fd16f506d61e781b502b6018c0a5854900421dcc7f488db1dfa253a0dac0630296152c2a480210ee6003c46d94c90e063bf482c86c50d8e242c2ce80bb290232fc4a7842316bd06069d9936b239e13f48d841338ee6003c00b844e804306040318773004204cc1de814315da050c0da814b001e005c37986ad1dda3794784835e8267018cbe483cd0302052c2a585490436003c00b81330ee60984ab681290bf60dd438182f70d8a1b1c2fb896912163b645de4375aa66520403183cd0302052c37986ad1dda37947f493c10a5100860318181001e005c099877304c257f401082f50bf604a40a1402180c6003c00b81332bfa1dcc5dc95330302052c2a486f30042242c6f284ad278257640a1418186ea018c4b8800f002e04cc3b9837b0e063bf436286c712160ecca4081810bee37346e0418183023c321bdc00f002e04cc4b883cf0296131c1b78ebb16210dd60318773001e005ca4083750e063bf417d86c7070217dc3178a0a86eb018c0a5800f002e04cc1e784c7290225c41ba82e706f62bec4f4893e95f7018c0a5854b133f11cc84f437585e20a0c1ba8eba92e30ebc0fb44618116267a177c63706ea25c42fd421ba0b2018c007801702663b3ca37800b15f6086cab38f9d1e19086e57d806302961524142800f002e04cc3b9905928de00346e38ecf1d1a17dc740826105de281c10d863b013a3ada177cafb00c6052c82c854b1d020bbc239846095f74164031877303ee55b4ab88aed8e0614bc7f449e9802e2ce478896e2938b1c5c2ba49698bee003c05d863b12d1018e0a580632bfa5204a99884b13d2050cb09890facae3fa2483caed161244e48a048598d52241a20fc1ad0372253a1b3c587155d018e03196131fd2052cb2b8142865b3b845de40638c7a18ec7f48063065a0f041de83cf001e005c789867b0cf20a0c75d836f06ce1e042ab8e9f0a361a1420c8e9b05ed0cb60318e81001e005c31e863b1e26427c4e2890f083e2e5c04c885906720cb457d490f801e018c74080170c7a18ec789909f121e3a945cb4b0d805e5f3a239cb0d08e52e5e4f2841e80c73fa4740800f002e18f431d8f130cf6243c1e68ebd04fa018c8418b971d2241644f8825717f60ebc5af95390b6a163473e4e9182963af41e6867b28de5324a40953300120ebc4258529278237e25cbd083079a3fa47408ea52d2e2e5ca9c85b50b1a39f44bc94c917f627c4a628441086a3a8a73ecdf90026005473e4b9796be2e5c74883af174d367e2cc84f69a6f28fc519832b14612c366cf8d37075a2c326cfc3a307422d126adcd9f1ab53c5651b8b54921f3c547678285001e02ec60b867b0b6a5204a99884b0cf619e44878dc71e2f13dc5e54f15801e32e22d6c12f0b593b7626983fd1db938b63168e2c93d355d42a649c593d22712789c6cf27c13c4678481429e1f4adc95f92c492c7021c4b14f0d85063aeea998278982f0034b1e4bfb9d76305c244833117f53c2eb5b8a169e1302cc05585e29e0f376425c952c9ddb0a147764edf8d9259da4b4c00f002e079c76f8469141640cc4b444c98dbe179c2644f05944e29fc2c08a869e07070cb874eff8a461a3210dc21b152103fe1e3814f01fd086e829821b22f906965a78b6516a22d645ae81a516b53be622480c127ad3bde1e688da9ddf51c45484eed8ee61bcc0104b7b89de5f421cfcb7b169a0e7c5a94eeba7ae391c06e84189b5f1dac6d74eab9a5a165270ac68305fe13fc70a4a379d562a9c04c8a36826f04dc06e970a9c7f33f471f8ca89dcf1484378890a9dc3134c51d4ed988e2191c238862d0b3a0642767d4b320b13b3604481a080c709f433c944d2946372c0318a169d2308c45b84bb9846e13bc17a4b7b96f62ee41cd8b8c95332a741188aa288cf2a64729846697e318445f84b7b87520e8c5bd4dab8b0236aa2cbc5a709cd0c262cb8dc706112ebe00a8e90883f107c5d74ec98c363172762c3430472078a04ecec5013e02745134ec5962a0264537427f80a209fa211ceab08453ac6add8eb09d8723e41564ec1850a24da75fcf231311399e73392cc972f2e6c5f2832b170d) (ReplayFast.packedGroup 6 0x1be43798ddc80c7018c646456b8ad611b24d0cd1704c215324bfc17315d91c6e62b861718b1033e09f80cf0a8e1c6c66f88ad2ba63fa2067c0cf06a2337a334c08b11f20dcc52943f396a62f2a067c00f19be0d5ca4480cf19be0f8413d834b050a04fc33483f30c2519a60678cdf07ca0f8413d834b050a003ca84942b1abe0fcc33494c912fd0fce1328598819f337c1ab86b519be09ec1a582851416337c13d83f301f6033ca8e43f3a992337c1f283e104f60d2c142800f01f650ac06783f312ff0afc4d043f392fe0fcca9e86450bea3a1a4d0cb870fce300a487c2cb02ee086c55c46eb84e231b2347c44f0a7111fe375883a85a74cd455a922885770b4c604973b238d02fe1a5948527c21d2434780bf07cd057e0af847e835f427c4f88cf305a60aec0d79189086b10d48468433211110d6220843525b913c64668644810b050c095814b290254cc1f18085119a175c48740859fd20f3429795d9129e3c340428c610e3e0efa23fcadf09e1079613a847f13424b2c0f28b4888ff36ec4f092f288a73b9422982f50b9611fa4dac9b527c1023e786808f06e92f7616895e496932d245ee48e3a5fe4c7498988e3233131ae10a928a92b7256c6354c9f843a088c36f91f298d7497c91e917311c704144714b49ad823b221dbc3b705061bac04848c9919231ac6fd4ad59c9209e475396fe8e375424a108cea835f06bc0d6871a935f1d443a38dde8e3723e449c41e583ca27821e8c3d1130623e438d49a58e0a2694b9f96c3132e075c4a2920d2e461b9456a49a58e0a26bc6dd89a5274526be38289af2e464b3c7358c9e82c7058c93c4887910e0e8c1d08b489b630f8414142ab83da0aac0c781af02ae39541a382b085570b740c189830555368e03284132dfe174412889c88e37022c73d456dab36519c128871b0ad9366e16a8e9b12d13026604839d07fd19b630b866c99bf337c07d4d978c3a186c6d84cdf81a60a0a4d6cea91359229e4539344994b190c66f8dea97bb5b045b14163a4b6085494d409182c602425a1cb430a82368c7be8d96974f16045ee430fa81e0c3c6964b71aac62eca07fcba717ce2abc07f8b70983b2b2c62d839918392b7e6528ade97230ee45c849a99b3626a26a0c2851bb931362f983550d72014c3438b4719ba2c441aa8ef6961b0d441464937850a19ec49b4aef850a155a3f2c7e5246d2b9e6008de916992b962448aef15ca2b9c5868ae295472a8c51c4b5396a62d3c54d8b651a822d8a586c7672d5a1afc5864aa395462aaa5cfd11124492a8e5e78bd1173e2f22254d053095206021c7c3a7071e2a8a18ec31d18990d9e1b38be69d9b1d9c3924b3d8386538c0734609841a1824a248b3c9cdf49bc845821f25c537c646788ae914f468491788a726712b6e56d82fa88ef0874927431d863a11da6d5ce6f1b56432411190649b57089c110924e80c7018c869822320d1272613c89c912ed1ab635681ee8a33041427d85189847358c54284cf1b21140e29d850288cf4f8c233410f89d6043a1d4c3a91845366605594fa8d2318ac34847758eea3b7a319c76b2a0d092606b824884ef18cc13b49a3811a268a515c1d1145500161e88004826b073c09a4d7d837e545a2b4c7510ad11e96af587a48547074c15149f583a627d23aed74f2eb50a9e3ae8d7c821f043c1534aed95da2cba1fcc3f91595314e62d8c530b022b2a0f7c1ef150135de955825722512d0e6d58b4299ff1a7c5684c519522060410e917c8d5b1ab42c38d7697ff411c112915495fb5d5c82f439187222d420f2c3a703ca0e3c57e43a987360e3c1d48cfe821b0ab408682aa82ef05dc628409b813629325aac09b16a90bbe17781b096f337c4753469d81be0a221caca9f169a0e545bc42d7830211d4112905285970b2c16b869c93c3079464c8d9917fd09de13b96b6937309cc144487788463b3454642d784b6095488942cba1e247ec12c922885930b5c78d82c910ee459a164c2cb059245d216bc9e11372488c16b9164889f1d2422746e1ae265c5437086e527553c765fe83809e370b3416382cf234537be6f79362936b1d644bb49ab91f20aa23b0c9ab136a5b148b741b983721d849eb4f11885e4e124d5d19f135648aa786d3d7097a198c20c4ed99db2144c27c91c0891701642454e91a7be338474843f79506132c539403187ee00c401b90f087ef45ac01990dc82ef05dc1fb4501a2d6492428092509ddb3b649ce850123893b869cb924d25824ea47a591c49db347249d084fb2751349e8e993b50a024eb24a4d6f712920aa23a7c5bd0ba61d3a59fd3f5236a10cc693481f967e207c91f85e724790726292852303913b3e1e78bfd14293b0e187836b03613aee66284d514b5366e1e782a882c305844e24931804a24c46cd46078c0e3b42675cf6319d537366e68e8d9d1a10cc21a90d49d6f46a48e3843b20a13aa61548693070105de0ba817721b915ee2bd8a809b5736ac6da457b952e15ec5474ea59b1a2d0c2c38db48a8b16bc2a24ea396023192748c4bd0976037497d4cbf835a062a044c089193510e67548cbf087210dc22190aa887332fc9b1843921910c36186830f06ee1d040d042d59d220b5274dc2d722e50b5616a8217a1aa085c94e4e9185aa089410c907c8dbb48bc91586dd24613a3685a844126f124c606c89309bcb)))) (q (q (ReplayFast.packedGroup 6 0xa1409e87770a92152c05e88bd0b720794038806f07d605040078f2314a606042a989431b8208e40e9433b8096033c2a580f9017a079409e8285117a01c403783eb13a6166408983ed268244c44bf91a083cb012c14280cf027a0504038806f001e0fac45e81e504f607dc3bb83bf1672098452982398aa6370417b41e580960a140678549027a22f42dc807100de274c2a58141001e04dc2cc811303ca294c17d41e58a96050452982c909ee2f2c30d8cb6826f0df402540cf819e151c007804b027a01c403780f901ee0a1409b8b4912be23dc1f588bd03ca09ec45685770472151c2dc8b491e460cea1cad2f7042a201a1c7d17f252a13fc9454239801e31246218c1b17ee311c5628c410e2a0f1c327876d0d7e297c4398c3b1052225425f41e580960a14067854701ee04f409b895f117a16e4038806f07d6003c5a4853b03ca08e4772933b030108e629d804b019e151c09b800f169201c403780f712be0fac0f28285027a22f42dc89d30282044c11c833b98f2060211ccee9072a0b244f088a683cb31249578b59184e2b14b2e8c40826f012c14280f7019e04f4038806f026e073c1f588bd03ca09ec3be8b3883cb04dc025807100de03dc0e783eb019e151c724828513a60fb40898f23125d04de025828501ee03e4067800f027a0504038813707aa09eca2188ad142e0e140f282fd0c7e02fc18d896d068a22f415982e505c6166c238838f1e4637a40c0890708ea2a4419d803304721c221c7c1af1c6e0e3c791895b11c507960258e73026e1d14067813700960504a21828501ee274c007807100de0fac0f2438f979e2f345d28bc916de1db438a860483cb2d1c63c8369077d06be8e69748826f012c14280f7027a0504038828304be08cc45e8137063614141e889b4826f012c14280f70506097c119807100de0fac4e98141026e50141de8452826f003c025814100e201bc07b828304be08cc1f580cf0a8e0aec72e8137035e0a1409e88bd0b7231e45488275077a0bea0d7c85925ed04de99d81ae819f012c0078141027a15340678137169203dc14280bd117a31140f28ee52676166460341e5801e012c0a0813d0a9a033c09b8b49017a03dc6228b5f050a22f41fc859902c5033e07b95b5039e01bc45e80cf04224f0c2e9860d01e214e2067d5b5039e4ffc06788f9089a23aa09bc04b017a39cc09b40bd817a247a09bc04b01f204dc07b828502822684007813d00e201bc1f581e518f2003c038838f1e4637a45a380f0871f003c13d8613117a0df4262838f076e0efcbbb44c585ee5c446cf43b793562db46dd437d80e23c8a0f2c04b050a03dc4e9800f028231e40078bcb239a2d1c1b4837b03a7483465a4137809603dc0a089a100e201bc29d800f0506097c11983eb035e0aec09b869903a60794b919681134e07043ae8c912b9e18743608b9a83cb15343ae92f70a42465497c84ff2611074e42c8bcb03a65c8cb4089a7239a5e3209bc04b050601c403780f704be08cc1f582bb050a274c2a68141001e04dc2e986cd2c665d1c34a82f7076e079215dce4106e904de07b800f026d074ebc38bca835f012c038806f01ee0a0c12f823307d60a144e98141001e3ba49e585cb026f0da41db837b03c903c645e84c4819f28749ff40cba8a627e42ec837a8097033c02580831cd2074407a81af0196050c4668fe9025e04ac0948cfd01063924aec96570a5e19a40278b790ba6519ca38959b0a8a1672065c1af019e012c0418e6919fa074407a800f0c4e3fa46e482bb03a6010c06581e7202a505416f8a13213e0acc9ed83511b9a17242e58ca906b60de40b3967b06fa03c428b8547026e137c254975e89bf2f2c8e684df1a46269c1d08c4489bf39bc26f939e81e333f4049854d1d3e16bc27b80f083a7033c02580831cd203d467e8627057606bc0078fe909e2151c293851d0efe074c3a0451d810639a413d83e50a3a1d02334c08328a64cbc2e8841689e3033c02580831cd203d467e8627057606bc0078fe909e209ec1f2851d265e10aa278ccfd15ba427c0af93db0cd231e417c40f193d603c215dccfd0dee1bfc50a81d386f238fa0d7c0cf0096020c7348cfd03a203d4a6d933b008a40c456f93d70bc6171c2e485f90c4e32a4a2988631c220de41b9837d04f6285417c938306b2242436a841281e3312c6138c43164a2b12025c04b019e52cc2dd82850a96151c07a800f1fd22b5472480f1050636c4313835106960f944568d09035e52242ae8ae681e3050c09582850a8e03d456a95d92cae14bc14180f10cc63c342eb88ad119a1512042d69b05f5012e06794b3010a012c067800f2e72294c17b81d309e1021602580cf0b7603d40a19739025e0aec04281f685770a0c56a8fe88097033c2dd88bb00960d444cf404b9176033c2dd800f00960d2c1a782ba809722ec06785bb0126012c09f8ab5139522ee06785bb0126012c09f89cb001e0e141f08db129860d541758b270c8a2d1c1de967b09ee2f2c6c58d8d117609c44ff48bb9d1e192c45d8d2296a74bbc97a84fd25d52bb60e7806500490e5617d82f10bf23bc21c8cc5b0b0e2b2a1c7c395071e0e4454d4adfaa6e40c42e788cc951308c454442bb93e2342484f82bb18052ad60d78d09180517960bd8f1c819f033c83b43f183e21794bd5948107e1294e2f98a0b850a) (q (ReplayFast.packedGroup 6 0xff423883f115860f4c22985b70a8e2b1c20594ed215639749a343f1802228841fc8ac109a60fe41f88ac087f32b145658241159a16dc2a38ac70d7e1de42da85770a86330c5648ad10e1a00bc34f8ecc87e32b1423883fd15361874a7693628483090433583eb80220a32120c24115822b141f887350e762b442c183f91102223c3958725070a1a7c1f543f987f25aa454d43f195960fc4204d795159d0fc6226876d158a090456083f908a619d4441882707fa150c223424187e211fc567876d0c2e09021f8c49d157e2b14565873b0c9a193c5618ab7198655949ef9795286222b46878ac908121124567853b0aee2b1c26c846a84832b14565849d157e0fe42298011144219d44418889104e20a4421847f159e150c222840904822b0c06294d9158e33fc2624241958a2b2c12088ad1a1e12ec568857707e11316413889b088a1b9c20486bd2c8d12760088a2103862b145659795159e2b442a1869f093912fe336880a88a700442298a20893b59b454d448f8e061b14363890a8907206439e424188fe2b3c120854115965c84563424184822b3432e8ab70cb62b0c0078a21090611fc5678acb2e422b1c35f840b1bae20fc42288550f46147c0cb845328110906241847f159e192c3ac97311112210c0088a210482297c77a8ac70812591c565448387a62b0c32d8acd07f313541fc43d3899a132c1e9447faf2a2b2a229c06b153509065618667156e030c5658667156e0f2c32d8acd0eda192c3ac9721158e1504b9886170fbe168c35f888327aa07c444d8241064a4f8455d87ad06562afc55c8979157a1c3c568444d8c322a6a1f8c3f1158d0fe60088a2087e3112422c8ac90e1a52b21f5c1f7159d0f4e566800f14410f46a8e87e6876f53bc1df436786ce2f2a1c0c4d911722e0a1bec4bb098206cc43b43799b4223821afc1d10bc60cce128824f118e07b2162d6b727ad08e64b5835e84270b14b1842058c5e17dca37800b1f3a0814a51867b267639cc1e9865d0012084c1bc86270871084e99d83d302f6155c0f28fe8840b53240fac011161906f672c8de504250386006801500e5015602a80e0829b148437840fb9bfe2bf412d8e2a81ef10d484592e308764b6a07ad09f1a12129a079c9ab06f6056c38c80cb070103c67e78e510bc902c64438d3b075a2c3a056cfcf0bea23047288dfc815302a4220849c81534e4c21490d4814f432c9d5842f2711024676c8eec811f10bc8a14071ad9a30b2037c52516010136b018c308097180c1024011850a013407c8091009a01c4037801103ea012cab383b501ee0a0c12f82331076283c4e989831096006c04780a71dd2120a053c483080a4cec713404b809a01bc00880710122003c025840526763ba43c585cb0b9e32bc41d84af091e03dc4e9898310963c341bd89a48097236c02680f700de004403881f50122003c0538147025e012a053c04d00e201bc008813d13a6327441d884f09ee2462048c04d002204ec04880f314da24ac0bd4091809a04ec008809106a203dc141847f03410246026806f002201c40fa813b028203dc1f081a11076213c2eb85cf161210147688988809b004402681430122251cba29726809b004405493db001e0d541a88cdf015a02c4053953701f603c49e1813f037a05ec07a89cb050607b44f7815702ba23445bc9425047224e4176814d1b46151c6ab957b009a2f2c9cf939926c6471c9d383fd12cd08e600780a900220d4466f80ad0162029c07d80f1037a04fc07a89ef29660be449382aa81f702a41a880110472337a054c0fb015202460a1814b0122175cb2b40a981f6004405480ad014e03c4aea81bd02f6004405480ad01f6029c078813f01ea272c0f689ef02ae057446883330a920d5c1a784e9050626ac15d8da28667004405680a702ae2bb40f380b12a6e003c84f89f119e636ec6038ca7196e2e04268957a837b004405480ad01f6029c0de80f081f7004407d823981625d120dec13f130903ee07d80a92a6503c64a6959d1219034e2e383f08153004407d8239197d02460de8011850a02a40388f230021012e4c48fcf08310046008804b028e04bc09480a900e201bc007898901f2106472e86070b8e175c4988ca4802302a4025813b00220d1c1a8833304be034c491823301220aec0788989267610142e385c90b9617e4a3c8e0904f21d7c1de82f886670cec008427b9c1209e2008c0a9002201c4025827b1d7e097c119813b12460244069804b01e24f7ca33856716122b52008c333015203e40549405027601c4025800f01ee06841418db1069650c40bd95b30122184c4d580110596360c7918431222238ba008cb49104a2d7c396801125310cee1a8828286670d5c14140f1ac66171c72e96332d1e17442e980f113d102a6025814b01520d4466f85bb066502a602594c302f60ccc19d80452a6e02a44a6433b80962c12199c04b087108e61f08cde83cb146c20c41d39c264d4209bc08d0ad61d02067cfdb06660ca466c40bd882a104c00497b4809b365c71a404b809639cc02580f700960a140678549027a02f44af88bd0b7201c403783eb0282003c09b804d04f6294c3bb806f0aa6250c6ed82391b822db4573404d809602f44af828513a6033c2a5800f03a6294c0a0804d0592300a0e9c0711ce102f602580f7009639cc067833b0096) (ReplayFast.packedGroup 6 0x3c321d4d217244210cc90d4397a592457c12b925e871f163c2a6437f94b61334656437b835a0632193d3ff13ea345a13bc5f300ca183c20c8527082e3a640e786f90e9a101c3438bd30cce3382123ce491d4e5ecc56a41bd8c7a288c48541338ef609f459c41298876430a08fc28d0506197413c410f82aa22c2068c3a9023e129c1cb83a31931015602a8da7079e03440a3814b19961c14a3081b3021e04a409995670ee613bc74e416d842a088c1c7413380aa369c068870528c2051c0d9810f029604a448283ea8253004400b803d1e1258da087c15b2d9205b2068c05502b6034409d81ed021e04a4380838306fe09ac6d84129821e034409d81ed02b60f3c37a86fb0252062c0998df306aa3a72099c08708fd04a6068801102b60f3c01e830a821f004402a8357002e043c2ec85cb0d1637b43b983ea821f034400880551b4e0d5407082ac81a3043c1aa80d0821f0d5c008828d00aa12cc380814502520d5c1aa8da702b61dcc4d483830506091c66e85f5087103461e788da811300441444055821e15242a5815b079e004402a80d1011204cc755859507621c7ca968f0708ca1714ab284c7142a0a9c0c4c8af051904ce0088055026655940ff810f0a96022402a81330b2a1c7c008854901a254b4231956502b60f3c0de8189069e04b4bd58933057906f600880170b961a2c11b8a07096e189a0c4c3cf021e152c04480550266165438f956500221524068952d186a5b242ea837b096e06c40088725051104ce044810f0a96165402a854902b60f3c6b686630ba6392413080110a96043c06880170e3e54b498c84c7142a11940f6837b0bc60eccab3804305f50226008854b0a92043c02a80d102b60f3c0c68ccd031e36dc257959b076202240998e491ada09847654133802224742578549002e55940c494190a56174431a86312f5606f40994189923a3c3425d8dc313710226acd818904ee31ec0444277ac0e1c743a99419097506261e796131ad903460ad83cf09d6034425784e928e21c7c6ec94d50ba635b461a40d189d60f3c06885950ab20e0c9ef80891ada1ee42e896b71e19022625d82770979015608785490a96004404484eb03120154755418989d6056c0c684af123a13a420a871f1bb230d4a6a4055811206240d9854909d6043c2a5801102b60f3c068838312c6218450a814304d601520c4c549021e0f3cb0a8b008113043c2a5815b079e02240f689d3130604a40c483cf02b614a41d883b3064e165438f952d27c65854472432782b636dc7f44089821e00442a4815b079e06cc044818d1b6e24744e88415007a3fa2044c10f0a961654044952c8313063c233952d0b2904ce0088326821f004400b810f03da3c24482815b079e189cab38133051905b66ea8382821f004408780df03fe00440b6810f01be062224bc15b0766063c24b956683131bfc144416d821e1dcc37f80df1621043e0ad810f031a063c05980ab076205b41e78011031254cc0e38b3700a906263b985490022005c37b828301b6197413784150c7a2fc20b6c01102b6043c0c783b10519043e008816d07620a342a4859102da0624ae9810f0022005c31d863d119e1dcc1d983b103660f3c46d87810e060dac0a08e772c4e385c141410f9b72139c274810f0bb2172c3a28cdd1ca105b60ad818b02da152406d841517161d7c008815b031602cc1e7872a8ebf05047f4416d82b6062c0558b8b03660f3c008816d00aa017c7f4474589ce043c2ec96b68e834fe402a473d9d2a3a5a392c6c50d8e1d441e785490a96242c63385951ada1c9472985490d8e1bdc008854b0d8a242c2ca83cf0ea216746338d6d0e4a37643b986ff0d960ecc472837b001a1cae18595328e4b18bc61a94a31d451bfe1ab80e88d130f840a54583a5da4cd436f933689af263c8f1430d846e0c32124c4070cca09221c0c6ff16fa004451884d3170e2e345c083fd0702152c35a96ad0e550e065be8b8d1702160c392858f170a1cf470086b507024d9c34487348703135c1c0473d8e562e04bca96ac8e6b004427684e701c25672395d4ed26c91c96acb86b52d5a4ed237fc7250dfe1222392c53b2f262e1a37fc54317011b3675e82868cff19fc7c046758ede0ce4b2d466da8c2332c6774669894218a679696150c5257b4326c5f311b118fe0d989d1007a533a30dc9892c6610e230cc91d02da02ea0dece492aca06f2302d3f9007a541403980e3038d173e2db8378848b006c005824512ed168e2fc90308ad7141c0ba811a8acf17cca9e96d9148a52222abd2e525d2155c220908e8aaf4ba497284332eda4b7a2a2c011050d01ce00880728a5f4cec01044c392061284261420580160814a8e4525a7d6046a28ec03d2c9a0c2a28bc55703c91156630801b08a90c9e010828a819f033c19345058386039a278ca91196912be00b800d002a378425744df8a4e253a26cc655196113166df8ea70cce2844724449d9d620c1223fd20b04ee06c2170c6fd05c111ae521806b1699114e1a5837a889b2a8c5ac409b813630ca0b1d27923de058a223c3af02d1102612b92a684f706b40ad827a87f3057c4fe430d861a0dea1f8c03f2f2d0f4e32e96d884832b2c2048ac51596090456687790a860f4c56085b70b6a2b442a385770b1a1a7c5638ac90d7e1c340178ecc87a72b145658241159a))) (q (ReplayFast.packedGroup 6 0x1d9c6578a2700fa1afc43888750f7e226c401880f04691b6ea7e8a68846b004452a8a83150e5e54542823514361b344bc8a652a9e2932366d4fd01711a0600886b90d02295235cc27d0b6e151c29d9795195e004435c8b231aba2f0c6b18d1914e606fc35f86758c3a19d235cd5772a951a06aa5858d0aee32bc56c8c8b18fe320c5b781510cb601ac5fb97d30f5e1ecc42d879f2a023be435d4663956202645b0409d8032532204dc09d01360902330c6df08cd195e3e3887d0cfd190e2f989cf0c92131a318c5212c451566398917889eb0064a02401b8a42006a262ca35001e2ea2257c55918f5006e6a6801b1be910d621a817502e644c221acb4126810fce9e18283023e0dd4b7a433b85760a0a176c1c30d8219d2174c4af09ea144c27d93ae85bf44dc0b89320854b264c55285030a224ed2102c9db280d07d6bcb89888033006431882e905be0bb4a3794b31ce6081499d802700220a940fa909f2106531403b8259048227046e6843506ba084c52387eb09a6318a152c2e90c620064a598e732676520c84f8171208610cc82341f5a11642ac86590a3210a0d744369435042505360a093e480330ba42fb814d003252cca37823d001232fc99d80690c8a584c7b58169882e3fa200cd4b305d2053400c85f7040a51bc00484b302d219e433d8351023e27b43028e1e82d33f3c3208287051a2e3c3304019a966053403482e9003105361748205029a4cec03485f702d210e47f48351050a0a0c123852713ce1e020b4c0110bee0534321862d0c565804a37800905d2081499d806908723fa4143828d050a0f942628416829b0ba499d8205029a0a942e981f50c7651bc006800b001201a42fb81cd0cf219ec14284391fd2145c20b871702d20cec06f8626829b07d499d82e9040a01a4485814d1fd2183c753833a829b195c0fa890b039a17dc324800f267651bc00482e900d20b7c176909f08723fa420a883d029a198c29d835106aa151c4f283f28cc701a403584a90a8e2a0232bd33b03ea01a448586358c1e3fa2318ce7328de011c0dcceb72e763adc22081b886230c446af43e987d20b2a1e6d6e5079918162e982a1042109260818681202d043e38a810e81ff144407f401d803a0922229c35108a50dde3ab837680bb017459d45f18c5e528a2f1c3fb167d17764658eea8baf3bfc6e345d58bf2380a1e6c3cd1b95171631e8e208b632e4c2ee43778d260dda2c9c0111459093e4b1824e8abb28dc1208b55145902a605480a68a571d542958e611cc914ae4eb924089d313a49838429213913a6213844121290816102946e88f32e9c5574447af965d92204c62f2bd63c2a1f4c3e9173e10cc1dd43e987d2444412a825b086644621f4d777086635da1ddd0f724060964bbb43a9881248821c8c3b5088d0e1e1c88c4486db0e140c98e1c81170a14a518cd515f2022c18881a08613411c842825720c90b166e8915283734154219904e81eb0ee407a40ff88f200e206cc027016a00a205bc5c7080a17442e380b70c8102e669284d514d102de05c82c5016e198c9eb80d9036606b425d840d0c1e0eec0dc93df0bfe175c2e985d10b8e1294335867b289a0fa47598df12c26541425185770d72157415995050db20c2c14180272f2a1b344b882e506122d7c51d838701fe12dc2d8836c81ff01f407f438791ee03fe5cd8bd5024e03fa184c3872f0e23141844387870e0c2618483a91d2e139e635923c87530ea472f816d1ad10ea61d4921109ce494a184c309075238dc908923d09cf45cc70a91f0870f10cc39e430992ba254412b8a0c816f198c9eb80d9035a12ec20683bb0372171c23895f1016e0644b00867b01c25e5418442c58cc612ec1dd80b90c1606e49ef85d3050e19ec30282c486db12dc1c38471280e0db225bc4b7249e17a491b44b78bd617c49b14387a49e47ec92383870c3d0b1633184bb081a104433d8657037217442e386470946164402a8df88513356c4dd40b98cc64f5c06c84bb081a104430783bb27be174c05c82890c0203840a0828307c20a1c1a88d4f055a173c757872d18050a2605c866327ae06cc25d840d0a9a051a05cc5c70cc60eec25d840503724f7c16280b90b8e182c25e84b70c16183c4c085c7097a174c0a084e70efa0a22273c1b10d620bdc17d836b01c217ea25ec77913f502e62e38663077612ec20282c527ae036405c840d0c1606e42e88cc30946164c32096110ef216dc0d88e7d02820bdc1b582fa858b198c1dd93df058a16dc25bd43105110b1633183bb09764f5c06c80b927be0b140d9840d0c16183c0dc85d70ba2171c29d84b7097a1de44fd86b508e2330c6578b9702823acc07089a909ce48340c0848911c62a8c1988c9489cf2db42448ae509ce392c54886db143632cc4a08cba89cf122464f8d370dc62e344a08b84897b198c1dd94e08173541401e8caf017112de33183bb27be0a1c2e985c70cc64f7c25d83bb081a4f5c0d681b30d6e174430785d702823acc30581b90ef216d44fd8593198639f41ad830b01c22fec0138eef055a28246b344b393e6128465f42c58cc6174425c82c4895f13d469344a7807a03e4bf74467894e119c8d944a7894e5db482b44a7a3b611048e4446788ce472223fc05900e5119e21991da88cb00f4bf64463856a155a047d047011e45521e7c1ad277e) (q (ReplayFast.packedGroup 6 0x11b428881732d7e2c520b6c3fb1ce612040a08477086610741ca816d1cba3b4430385c70ba2182c05b84b50dce04dc33d941682db10cc1fd859f0a42351c0b693008e7b397476885d1016e39fc25a86e6872b0e549474481828211c4739878b09ce1ebc18887b9090211da188c31112a1139e74b873d09cd11de23b821504464a4a23bc47723d10c4618882150446441a3dcd787090225423d7d407010301fc04086e6862343dc10e90e2850b0a141884643850a190a3d1c28513b11e261428e82897b0a1425e4781850a276a30cc2850c311dfe14289628c7f0a1431f4517850a145a26fc28509bd19a614286688c530a14314464d850a1932336c2850cd91156142845486fb0a141be41e5850a0792186c285061903ce14280f280df0a1403746eb850a1baa3b1c28513551d5e1428ec28eab0a1443b42ef850a0bba304c2850c11072614281c88baf0a142eb45ad850a16b22cbc2850b2d1d361428e7c8e8b0a144e845d5850a175213fc28504fd1cc61428df88e570a146e34725850a2eba38ec28511f11c5e1428c9c8e2b0a144d74701850a292237fc28519dd1bee1428dde8a530a1429446f7850a35b237ac2851b9d1b9e14289d28dc70a1466846db850a2852369c2851abd018614280608d9b0a144fd4135850a04d235dc28511b5001e14280068d730a143dc451b850a146a357c2850f01131e14284c68d430a143b1468d850a1d32340c2850d19189e14286268c270a1430945fb850a17ea2dcc2850b7116ae14285aa8b530a142d445a7850a169a277c28509dd10ae142842a86170a141854655850a212a11bc285046d071e14281c683630a140d841a1850a0682327c2712ed5192e1428b028c930a144a49405240d17363bc85678b1a16d229ac4e90da5147e02d86008a3b2d6c5b08b5714be2d8a127c511049d0fb65c08cb715c62964655876d037e2442130c2cf08cd081e51d84d517c506260c49495040e3e420c4c26103ee0622150ce9d1df9098610386cb04c20a1410388db1285098605780550771081ea4a820703ee0b944a142078d9652541a783eb0ee6081c1738702840f0984150820705050a8628e949507d6098483d87730022005c15086af0c9227d21c5c3ed07151476a4a82e503131b2c1a7801103110e2e120804d87160132285c54b0b2914266ab800f14e1133e147869905f1132e14289cc88930a1428e4429850a159a20fc54b0d610fde284850b08cd0be617c801905e90f0eab28282864701a40a5424f8a1e119a102c285040908d6142824e825f56b445488010b9a0bda05cc0112f2a02e4aa585770b1a043c11a812f1a5236545438d890ede0fda097c235021e02e42db85470a765e546578011025e1ae42668322825f08d408780b92a9616342bb85b70a8e14ec0089795025e29fc6418d7b1a42361c06186bf0ed653f4409881710aa1e846218ad30d760674214851e825f08d408780b92a9616342bb9795195e004470e83c3083e31d461380c3025d107e0df8e4c87871c347698a6886472a1453e8a3914d22f1435f861d078508d608780b9002232bc51384cd0d720a0a087c0b92a9616342db85470a761de4bca8caf002209f40878b33144e2b6459a8b2b15561d9c266861d164626c457b812d2ae6125411a410f817209f4aa5858d0aee16dc2a3853b0ef25e54657801106462a145438a5514fa29fc51c8a4d0ece1afc30e83ad136229840969573083e225c3738a1b12f229944b0823114e6043c2248234883f2a1c53f870d079601f442d87bf2a061954224823514e50c8e05c954b0b1a15dc2db8547195e01f40df84cd0d020f2c06183231b0236245e88c4b02a201ac04c86bb0f321e6c3c487b1024e05f467683852ae50c8e06185b70a8e14ecbca83231af6361c5e48c430d7e1d9c035861d0d761e743cc889b10021b9caa786a11a0625e46594323818613340df954b0aee05441918c3b17865f4c04c806b28f50c8e38680c32a9615dc2db85470a761de4bca8011025e31046248b590ece18744d88c11025a55cc1c282350892540c42d9802846b0a147b58dc31d22107c1918e7c825f0544be987b30f3e1aec0358aa2817332bc00880b9025e08d445685770b1a2dec26a84cd1b2636146b0815127be11246f18c46846b32bc0088b7b025e08d426a8d9287ef05445698c4a846b08d41fb94fd1a490fde097823529fa0fdc73c8c2687ef0fdc0974235825e02e411a83f789aa04bc6c28cc3099a358211ac811111e205c4149795002205442c0950108924f7c6118767046a34941d294d2846b16040df84cf046a3462097c2850022132c53f8a872f2a2a143b38a83195e289c05c83f70c2e55949ef84492a06217c432889b103204bc3be8d0f1cfa29f44bc8a1b2b4904be0088a87025e289a265c01119860fda097c0110db502e600880b91506132c09740b9995e004426a84cd16f6321c6b08d930796330c6c281510b0202e432588650f6e14d2325c2852f2a36446878d7f0d7e1df46c98d850b021c340a8876700fa5404224864f116621cc32584bb1cfa25e465b83ab28c9193e6c98d850b0205443da8535afa6311a05cc581037e02e411ac3a51c9904be6578011144e29cc5438cc31e0a29fc0a8870d046a29f42a38d0f025e4f943668749102e14d4414954c846b00445418a550c9e0f2c5439795150a) (ReplayFast.packedGroup 6 0x16945d98d1d044a4f7c25388fa8107024c46b807d034e1cdc008953b01062774074811b0cd623f4a28827d0bda23dc47994b30c0623bc01d8219025e28ec3838bb28237235c049801101d2046c04189dd0c5e23f4a51804f094e23ec0b7c43b11ed046e03e87430b4a066c0d3873714f250e46b940e9aa760044049807d0e8616942d0819b034e1cdc08d864509324f7c0748a77287235c208dc7790cd6004404189dd11fa51442f688f711e652cc30188ef0076086409788f1029a10ec47d40e9af961c7c00894ef2e3232e205fc75106ee0c7a050c24d079a184c2e885d9025a38a2037c419096a195200ec01d195e191200ec7792bce552c03786750a8e152c65786792c2a584c1be801d0b92028413e94e901d21c8435786d7122e52dc05f40e98cea32bc00880e9120a04fc30c40bf8022245c3a080be814300742fb85c9195e579c037867906fa398c33a85470ef2165cb09862929da05ac14180a103060bf4096811b02de00240098015066625da08dd4ed1fd205043d7816d0235060e0508283003a17dcaf386750a8e1de433c8597195e01bc1be96132c2a53b4aa5854b0dae07ec07194470306189c373802083070a0c65786750a9653b42a385f101b6060c261836b076627241ac82750ee201220c1c06f031618047f440a18cea151c3bc8679195e584cb0a954b0c52152ca76806f10ba01740f681a10e2e038c05086d6803b19d42a38779195e584cb0a954b002218a42a594ed00de1b3451586d7003a06b40ad81872ae6047c050c313062e0bd4068892e803b32bcb0a86750a96151cb0987790d9a1b5c4c1805d0142007406d8282825f1b7caac893a8237207c9a892f7100e309416781e30f921f1ca2788230ffa046c1a086df063a178c8d8401d995e584cb0a86750a96151c3bc86790d9a1b5c4c1805d0142579c2cb806f06fa004431494ed050605bc00e8fe90282501c739818b070a04bc0b6c16d09cd04be5e18bc9177628e45d8844b16b1028665796150cea152c2a396130ef219e436686d704fa245c1a580a1025d05be8be81810c060bf4141825f02de5eac6288a91166e39cc1008027103e11d43e687c1295624ec233416f828224a2037c6750a8e32bc0c186f70b8e182c25e8675195e151c03785af0b1e39240b78b790a89060e037858f195e06ac3aa867500de16bc2a3858f195e05bc0d68f6b0c8905be28084130856056ca24406f8cea151c657806f02de244c6db8403080206b40ac815d001217242368f0c80df19d42a38caf002201bc09e805b1da239742e883cf031a00f43a2416faa9622b433a85470a9632bc192813f0306064c0c696bf0f7206b42dc855902de13da0c1c675027e0c942da874b0e921d94aa588ad0a8e39242a58caf0022024c34e80150d72017c0ad815d030616e43df93d716f24efc2ec8dd3055623a427b82f909e62bc414585590186134c38347bf8cea1a7402f85470d72060c09f85b50e9222b4724854b0826174cb0882ab05f2242234ec6750a8e32bc20a84190ba20f3c33a8547082a04fcaa588ad00221a740d045598a8e152c008980f0ab101be2da87470cea151c65781432a66520409596572b7e57642e885d31e1a01bc2b894188f731d540c84791806e3d62383c1c32f59061601e8185061519d600885b70fd915666a18d131a9635245378541097d13ce2798ca08a031ae420a44f39a52347c6908cf90f22336223bc28b0022295423b832506ae0d5463a8c69038613cc1eb839b17ed13ce279801114aa2dbc2808c870b6e3212280c815110a1354b5444f389e60a2a23bc28b08ee13ce2a58c8488ef0a2c141877702961c143838ee919ea26221edc1c30ce90a2e1ed853b190a16dc008828b07b614eca188c8487b7321423b8c8709e60f6c2808c750ab22fda280cc8900222954a188b6f02822fdc035861d0a0231f4aba8ad9075a322a280c4d321910f6e27983db18ea50c40a08c8916de18740088a5500d60f8485343db89e60c9423b8c871912004452a81c30ede0f6c409889b064a16dc2a38c810d7e140437745598746322a279cc8908ee321c27982828a0318745b744f380222954456944316de15dc1c28bf700d618742798c69066e075c11687cf0fa6223c44f9651191513ce5fb88ad0aee510c3bc801114aa52d41d78ad9191631c40df80990ece22fa23bc011280110763b4958c87fb32dc7f88d9085d30ff417484f308cd0fb61f684888587095c44e42c1997a0b0c23382c10aad0b0e161896487fb0ba4693846709f2472a0e9ca0303a60ff436f8e0f2f090ff692882571c1e4b120e9d24f04ae383c961412f80224fe4a8e83e7089203842a58547115a574c760872b03a60e544a2812f179e28e45ac8b8114060264a748aaa825f00c44a288ad0aee0e145dc8dbd0a0224b44458f0f1f4a095c3e48b6516c62d343ca876707fa0ebcaf0812f16a1074e45695d30a8e152c008844927f210742ac890703a6181c24a8a8d071e11da303c0b71da2370a23bca371e2a28b476e8240884f1b9c7168f6a83a7060472e8477084e074a2acc011021e28e4240c4d3177511de2198180883b139c628810f02db00440b6439588ee5e1a0b6ce73028205b4bc38433028239cc0b6855927f20fec24092f7072a167c2908d691a8d0e5673981410f5e0c442408e5d1da21cf42e880b702c6))))) (q (q (q (ReplayFast.packedGroup 6 0xd641718aa706ee2c5c35f800f144a0f6c58388ad048209f456b806b0c3a1de40668b210b361d9cb65827f1362228c57a87d72ae60d2c4b6822d2f5652140eb878b15c20b9454842e386ee2c5c2a0835882630ddc58b835902620d6436c8aa717ea2c740668377162e1afc70288a310320b8c1af8b0685c7033440583ce826314fc58a40cd82622bd40668b1d06722c1c1be8b1a82630d641988aa6819b0ce4583877b064a0ddc1ac86d9019a04b475e93e1290a2a9c13e82410eb20cdc56b8ae1068a04c417182e515fe0284ab682310f162c54395917d042a47f2066c37703e20ce4583877b06b22c5c35f8aa704fa2c6c19b8ad715c20d145908aff0ece1c3c0668b132a9609fc2cd433986720d621bbc3771aa22c6a1bbc35906be0ddc583444b8aca1152201c62f04690f3e0088a2486b30d6458f43cd851e34b21bed795163e19ac1afc35f06fa2c6a1afcb1d0c2e0f3458e8617002228941a5835115ea2b8455386c100d60d7c45187d7045a075c120435f8c2e0d7c70243cd8022289458e84d5261d0df658e86170022289426a832528860e145538331066e2bd4570834515fe2c8438786711102223c393869f16290dde58d85470b6e0ddc19cc339154d0dde58e8011144a135425f835f8a862c521acd79516350d4ebc0931c869b49b410c92d0869308748f943338aa617cc1e9431f953e2d345188b89171a39e45c24201829e080213fce910abe158413f431d825a1e4a18bc4f91fdd0c4e3818efd0d960352187c00f002e24c217ac469082d0bceb3f86ee857b16b42a642ab8a42370a152c2f7076617ea145c28b14510a662da854c851714cc54b428193521d5c2d54261859a0982135c0510041083e34582e50d6d0146028820e849709ac125426784be08cc332424d820a34ba104c1050f21006e00d87a6840b006ca0e4201803654420fdc01b0f75069e3bf835e8337293c26a8c5680c30184108418f8a06264c152824f23a5060e6a384d3150105b677e86fe82371e2c0b64057823603b42f9800f002e015c72189cf0d8a1b1c364862d0b76177430d416f8c0e397202bc77301da1bcc346816f0be6191c02b827d030600f40c781892b65063e00780172f2e06f202bc11b001e005c3b980ed0de61a340b786430be6191c4858b11030600f430093f901c2015c104833308d1060e07685f30ee61bcc346864702de046c48585bb0c6a00820b7c0ed0de605a634386ae8237313407640f58746483a076c5bb0ee6003c00b80ed093218ec247863d119e37b435780f502362ff4be5816f001e1dcc24781410506047c9ef8d52823703d4007801701da18ec31e88cf0cf21dcc6f684990c22046c14193df02d211a466b41698c22174c07185490a01046e3b980ed02de123a07ac00f0ee603b4247863b002e18f46f68141093223ac7f440ed82d20814076818301ea0d4c1a4961305f2003c480811a81eb05a4102800f031e02ec02a94b32f9603d20c7c16f02d1060e0b482050cf21b6c21c416f87c207da0b4c00f123a19e43b9816e81db19e43b9800f01da24740b4816f9dfa1c1437f87af004105a600780ed1bc2247433c8773046e08140b7874f13520abc15e834d06d60c3c1418b792c2605a20b7c6790ee6003c1a483532c2605bc364892882df0bbc08dc3f31fd103b63b9848f06aa003c33c877301da305c0c489a881db003c00b863b0c7a233c35787730cf208dc25080e303120a040c74083861a0afa01cd3512c66373201ac2cd020a13ecae0401b807205bc47d80350a3e006a01ac8d5006a00e647e85bb003500d621088f6803723fc47b803911ba00d41fd88ed0b4217a400d808311ea14440b982991e41006e01a801b0be657e421b84210876234c46a88fb0df2016c290892103c900e64768035003613fc26e88490f0e20b4434882101da00e423d88df0c5a3cb201cc03911ed03b62d0847108a2237c24a97e511e900d6476801b11fa17e40c188ff11ee3ba49e588fb0236003421788d311aa18c446e80ed09f600d424888de8307006c70088fc823723ec22188f681d31c5403ed6d9098e31e203cc4c72bd900d603c85a50b4211f4433811a803723fc01a801b00fa03a446b411b8b4211f4bf240e991da237c47e85ed0a2a03a201ac01b00fa235c47688df006a03b6ae988f4806b168423e8451105e21ac47f85132fc9006e03e88d711da006c14b88fc803723dc31680ed11ea125432385f711de006c28a88fe803700d421088d500361f1c49d843b11e210dc47d814111a5006e3c384db11ba006c21b88d281db168448d84850a1e2084435858b02e623fa074c47b08a220ac7ba408391da23d424288fc80fb01f404188d701d203b4322847105e6237c22b93d1103a4fd447f40ed8c8a127c47e40e9aade01f62dd807d296623ba03ec8fd11ee020c179800f11ae00ec03e80e911be115c41993d10f9620744378555120623d407f88fe81d3003caeb84992bce02ea03ec8fd01060bcc00788d700fa293c12a8555120623d42878a8080fb23f447b867b01060bcc335809300fa066c0d380ed0f32508c0748283030609542aa83e111e2088c08d41838e86069c5af8bf90432099a08dc03b11ae23dc2f38743064a1b7c09784210c06235447988b700ca376c64740e991ee024c03e81a70e6e09f407495270e0e09541118b5e81d3) (ReplayFast.packedGroup 6 0x6ee548818108ea09846dd40bf838e0ce409e801100f20a84143844901c20f8c05f83b10516250c1998efd135206ec744838285170a2c1cb43398c5e528c19c428b8c8a39cc4a2819b040e116c0eb94f527be0a2c24a921f08ae496a05fc28727f239cc7ce833f072e251422d956501be199c15d8d3f017e06c21cbce731d7612246dd8a03249e4b0c12b8c02867f0a1c4a18efd057606ecade8395128a2e1a15bc4670aae0adc16042a180220a1c0e393f901c20f8c1ea8e7300f20acc17b83af168e19147e782b112863e741cb82a1067e12549ef8038872f03842fa804109160f4c4bb433f872e2d2400880e1168e0ac417e864508e24fe47ce8287089239cc03c82a1092a4f7cade978503a61f9404f833f04461ffcb0f916a872f191423880111ce601e41cb819b16be493c9d591c7072a59a42459362872f00449fc8f9d0c8a0a1c2248e7300f20e5c2518797092a0a82251c25f27be56f420fd155249e471c961976127310a8600880e1168e0ac432282870892128c316829913421b54327826f0362267437341c7802239cc03c944305920bec28781f71d7a19146dd847127f212fc17d82c9249e4eac8e38b87072a122c81a8cd51bde0b2cb3440b78be60ffa03cc0790a9631e4af687790cf213ba03cc5f301d218a433c800f002e18ec0a085f300f23c4c09e8ee5016e03849fc89370df21bcc2a484c70d0213bc0de82a11cba016c0e3845912e21cc20e3c00f002e19ec2468499092a2c440b497c10ada5afcacd85e12de505a61ba95650c1611f205bc0791dca071c0b4890b2bda02dc13341698d0a05a20e3c07900b6071c20f86850d0e254a20fc00f002e242c0de86f10c71099e66b84ac80f301e42f980590282156c20f407980b217cc0a0855b04ce15043a380788a83016481a85f30282156c1338ee90a82155437984c7031209dcad9956504de1b9c4d180e317e6128a2a0c0590be605042ad82670a810a2e14584d52f1d156e0e785d30ab608422afcb470c8a3f3c606455b8bb21a2c70d45558d6a181435845418be6191c3268dd288f704f43c580570a161ee45de446d83a62d7a232c55b0a461aba11ec773230e3bf41ac8c0e8317003c08d832d27f21e2c3168c9b08da08f42e385f308ca0e3c3b98189115e062cb5f855d08f5062e32d800f27f211b419680e10ac216744a2818b054a2e1a1c7c00f08ca18b49fc846d19360cb409e810102ba5afc37381c700de57dc1c780df0a7225143a4828329d22e1a080c00f020215741968a028a5b14b467197c2891b13bc756441d9da23924010425d87c244920bfce9324bd027e5f6855f1566004451f81bf0a822efc5b1810117d2134404f856517ca0eb42c48769083a1fdc5d58bcf116625e4b558488820315045df8b630abe2acc04f8565001e09f451f8b73037e134caa880c30f361ec43ee8835111e2fb41d6858904ba5a94329817f1afa12342f682d9020257022a0cbe50aca1df42a094f3156515065f2816b0a8215545f4454197ca15945f68b63115a16345f08e790a8115962ac83ea8abf00745f2455997ca15645598bed2aea2efc5db800f147e070c5b183a30afe579c5f0455996c62edc5f6800f147e157c2ac8bbe8abf070c319881701320e842c484d30fed15665f295750aab2acc5e7800f147e15542e685b717c22fb42a3815117b2531c43287b72fa62d8a2aac57d17ca17345f04541802228fa200d57b013a0082069c0d30801099e13392fa8a6705dc0c982cb048114761f08e4e8a23064c48742e18bf20b82287c2c905f607dc24445038f8a271c4dd41d58e3e1662067c1d50582098484380ce87f30fe47334419883200ec0199136896b1b1c32c44198eb648da06ec0dd096a02dc20c44ff8ee6123a27dd79508b50a0615982810f5513e69f68dc314e113de32e865b2d4513ce059804889bb1dbc3b68c2c89b71dac6d28e3287775ddc1dd825504b64462095ce7324fe5db4739812b1c6112fe16482fb1d75116e00895bc87ff2b6c35a41f588b6391a095c14108b9012e32b89b280071fa43e682ff043a2c64001804a807f00fc0958146807f052c300944303ee00fc1ff814b002212fa01fc011007e07d499d843883eb17f40fa44bf9d0a0c2a01fc03f02950ffe74583ff0296529474280410caa5cfc4c48e49072a10c427343ff83ee3af40a583232886004427193f92a0a12fcbcb8e49007e0ffa25fc28713125594245933b2b7a5e2c921933122a2096c28e43ffaf16081c60c83ff27450b961728f18897b1bf4af64485825a58d223ec68d29461dfc7ce826d1c4a068223dd13722aa5a5c2108cf52285118e19196391d4210f497f4323a5fa4fec19184052131115e8b88bdd24b911568638f11274d11468e2930d273a431c9d384c92751020e159808305910fe61678462816302c44ca43cf85920bec1fc848887932794b1743c79496133461f43c580d60a2a1bec3c9078a0f1c66743778da60574304435f877e596438f8cc72a410d662a4947085c74654171844123310b8e171904c86733844373433785661aea171d19523325db4219919284ff31e4106c679126d07eeb0a86b281ab08343698d6501a904d63078065026904c6a3481fa819b2c6c1718131001e2894553835906ee2c5c35f861d00d60f6c583827d15ae0334589840b099a34c2066c131162a)) (q (ReplayFast.packedGroup 6 0x3beca04401b803a0d440f8834719b62ecc0f98c771d4e34740de86c10c3a26fc67d837d034e0c9404a815303f21c4c328967f0035025600e835117660d1c66d8cfb002206f430e81a70d8229ac19282f31142228c44d880d0f421f5c22280eb045a025412d81cb0e2608ca0dec34706aa0d4400e80111a6a027c0de806b152906f619281bd013e2a5467b8d11099a070c1c48d7507ae0aec4078c8f1e6e508c0f9823104c506f604f8325047a2a520d3c34706aa0d4419281d5034e06f409d80690022061400e81dd013e2a5469a823d9a22070c1c483d7102e1e8449a881b1aea0aec64741dd803a150c0ee8d2284671e7440294f701d504961498125060d07762a180690022061400e8d9d150218743b781c30cee230cae680c1033e030c4098817101e06843e887a11002057411680eb04ae096c0ee8c73057634020eec3632a321c3c6d641bd8a7600740de41a78a760d5400e81a7037b56741bc41a786a200641aa834703aa004409d818503ba0a0c00e845b002226349fc80e1087a10c429d8215046601040de8e57034d08ce4c4923d0c36147c2e8910104a2095c95d421589163ae20eec34706a20cea0eac01d104907265af861d18b1061666681852acd06f632e897680070ae400141bb8cb60c3a026ce23009906060d58284811718bc045413d802218fa067c751019d04de38081368217042c2964087810e092a08dc00f09ed043e0088016820314ec2e740cf8e92137a05fc1c90c9501e607c844880a30a7418d401f9ce6007c03c80510282040408780cf02c6071c00780bf0a2619ec33c811b091e18f431d828303160c440c085b501c2097c119976d05321aa41b6826109ce2bbc22e88a506d60d34903410180a20a0c0e3800f0cf2007c0c581810cf6033c2da813d01c2050403c81010a925db43958f1683174fe4070803d2a0a0c2c71d89768203156433d85b5001e038433c828304be08cc73981010c7618f40c593df2aca3a9c0b482bb00b651cc38c851683174fe44c68945170e0bec23682f68203003c1968101128a064c15283808303071c33d80cf0b6a007c0a089a0819f5dd400f81c7001e038433d867900a20a0c12f8233028239cc03c853b03aa06042ec85cb046e37c478982f704ea033c5488cbb09122e046508c9514b230041d1861d1e0506060e3800f01c20754bba801f027a19ec02881411ce601e40c581bd03ba06042a6848f0a1506060e380791ce601440a0800f027a007cbba80e103aa062c0de86af27f2152c00e9505003a003c335859b121617fc30581bb08ea30940c041bb803a113405c83948303207c5488475037606040979350837b19ec007828304be08cc3a8862b1dfa1c849f0847d023e08542a3801d048e06f42cd42158b32165425983b306d609d406784f08317071c00780e103aa5dd400f867b0cf201440a08e7300f2062c2a385491a2e077438f85fb05ee09d45c880d107722d4c65a418b838e003c07081d52eea007c9fc80510506050473980790316152c00e85cd2a0a046c39e855d0ab255944838a031786133451c418b803e071c00780e10cf6050473980790a9a123c0c5823c83bb071c357800f01c2075400f81411ce601e42a385490da2242c632811b071d075633d86790b4e13b4232872a803f071c00780e10cf619e4028828304de1b9c0ea801f0b4e30f200fc1c7001e0144141826f03aa109cadd86e700b201cc33c81410cf601e40b6848b1ce6077400e801f1852057c1e0892e803f15dc02c8e7328f21b8c2e98d6f0ac60da4164815f04ea2d4c00f41ddab761534ba3849d0da251e20eac1c7001e0144141826f0dce19e40a080590cf601e40b693f919aa03842da81d50a9a07749ef956506ea382c3168d3f064e18f409b41ddab76127415e85690dc507562da81c90a99071e1f58051828201420ddca910302088c23a417f85720b448b1416fa2d6088c8e3410f86a605fc1118348817f0b8c05f8223043a458205fd173042a45fa028c0bf0cf209f400880e1038e0f8c739807900a215242a5870306263bf4247872b0d8a046c0c58c0f08f50146bb680bf0cf209f40e383e31ce601e40dd810f0a9a0144ad9816f023631443de8ee682df19e400880e11ce605ba028c1c707c602fc13e86790376043c2a6976d0022112400b813d00a226820b7c3e302de17ec1d789a882df0bdc5b68b86821f5db4008844901c204f473980790a8e0074aa5872b021e2a440c08c51120e027c2ae86df092a05bc9a841bb817e00440e3844900f206ec04f8a3916b22f2c00e954b15562a8c04c858d0902280a0ddc1d5038e0f8c05f827d03761534bb68679002211240708017027a39cc03c80511a56046c0b1826107620ebc1af867c80a309f41f1805900a2082ca5b8e750c56342c2e396132892302c34741d5838e0f8c05f827d03761534bb6813d002239cc03c81d52c2652dc08d41d58cf209f407083e3002e18ec31e844f15de0754348853903ba09820eac3b103a909862fd82f716da32d20ddc13d1ce6552c08783950172046a087c05900a2082ca5b8d0b17de584a05fc011050e071c19c80bf0a8e091cbb6854b04be11249fc80e107c639cc03c85b52aca2d1c32294710b1a12540dd83910dce09bc0878a910302314404f86df26a1043e08781af083e4eaa0ddc01d002206ec087894507d9) (q (ReplayFast.packedGroup 6 0x8d203ac2eb00ea07ea033c01d0199014608d86a0800b0014558801d17c500165f1815301ca027c5da80051752004451e8bcd17d6161c40484831169001608a8bd702a6027c35f8bcd0a7e004451e81bf000a2e243518be301ca2ed41ce8335018d00165f18beb022a2f5c0a9809f0d7e2f3429f80e5176a22ac1d28325173a2a2c096806700a22f7c3a8860d02ce00120a9d79517c504565f1979517c6027c08a83250b3d04560088a3d037e2f8c0728bb517d62f342c3869f074a14dc39c8543018d039601780e5070a0e9c7068b8881cb2f34bca809f02d6004451e8663037e2fac3b385870d3e03945d4897917121ad408a846682671d7c4c441279312007c7f4411b8552046c3b141258f025412091c63708c104663bb918681df088c04f40c5882610542e997e680e306d41118221209100be0778c4f0022294462380c518ae0074bca824118ba1afc29f8c5f0ece048c1e38cc318aa1c34545802f0d4a0e1408c8070824703140088a5109a630da062c0c50482007462b40c58c8a317c62b8c4701de313c09180c5185a53f4409881710aa20a4a638c550b1a330c71c8c3f2f423172062d79518ba03141c283ab0233383460240c5988e03bc627853d0246004452886bf151631546618c3f2c820314205885310ae223c42081190e7612c2091cc47002229440778c4f0346048c0938c150312317435f853f024a30b43be9573070a2a2c2b38c54824b06fca7e88ab102e0c943d08ca281df311c62b8d0f01de5e5462e40ef985a0044528801d048206fc62f80710b0e53f434f8813101e204426d87ef1002223c62a80ef024a30141e08115066a0f3416d4125985a00741208c5f29fa203c4008811111e03bc0998325065e0492099cc2d09ba00741208c5f29fa2044447801114a206fc2c380710d3e1ca439c85432b9d0496b508c1481df090462f8587185a1dac03881c1183e0ef438783932a1a1ca42678c0481cf399c1fc964e81ab0b0415b82cf02fd034e9ef85448187140c14440a3842e25a2050c0a104fa028c99d8e7300424f6c1ef40a18142007ca1840a1803a028406185cd20b2510c06a83af0e4a04ca061c27d0142030c0699058818709f4010891729021b4a050c91704fa510c344854b01ce0ebc050809f0a8e14ec007866b070a03bc0a9855d0176030c0668a1f1532134c88940c3818628e423b8bd1174a197c5dd40c38aba1614092869f14822dd45d08bdb175a06fc1e580c3024e053c0984153a886039c1d7827d0efa173445686092ba60082092c55d0b0a04945178a4115121312092c1bf024a2f045ba8ba117b62eb426983cb0186049c1004125837e1d9c0728b6b1746030c26988392af903be0078241145a2d645b28b51034a06fc2c387670d3e17342ae80e481cf510c344854b122e039c5fd8241169a2d6408a82e281cf09f4a21868901aa008448b8143024654cca40854b013e151c00780e7052e3daa073c53b0a52039c5b38b8314622ddc26c8b7e81cf039c0778a3317322e545b481bf0132031426685db0f325542077c32b05c6045423b8bc7178613a40f040e7943e2a745568aa109b22aa206ad44304fa1df448b80d481475154a02823f0041025ea7e966f2a050256061827d1695021e0c680a3003e520202fd0fb223e08648734023931a0dfc0eb89c2803706b4008828d023e19ec33c89ed0c0a038a00cc34706aa0d4400e8011034e00645af81c91856293c62c82ed182500661a8801d0022006c535801b0032559c0498011030a0ecc0ad81a7068e0d541a8801d002e34d466d86c10046483c26984d51a2a34cc24b8f090166370c9ef8f6b00be0a8c2bc4023976601ac30e832501d61e7441387d111365a9c1158e0507f607c42008d3280370064ab38093034e0d1c1aa8325003a004400d8023013e01ac04380c1167a1dac6da4087802200741928355068e069c00c815b0036008c04f806b030a559c00b81ed0c4e3c246ac84d32189008e0e1956701260ecc0ad801d2b9a205c3d08023173601ac1ed80e70d7e030432a8cf08047070cae688170f42204c44d87f50ede008c3d6869905f20a3c18381a30a0a1104383401b952a28ec531861d0f5a228c40c894b152d00660d38347064a007400881bd00321dbc00d80871026226c51d8a630c3a1eb2043c3d90712299a00dc019037a069c1a38351064a007400881c32b9a203ca11801b010e334c5cd8ce507b60aec39f8c6f01865392043c6c107b60cec4c6401b83865734409889b003a006c36083db17965b2c5f3401b838657344078801102e1e8440987d119a62e6c1c4861d00d60f6c33b822d01d61ce4a7c4019868e0d4400e801100360064008801d14d600740358bb280370cec9074019837a069c1a38351064a00745d98cdb0c3a1b0400c822b0fa6227c1794019837a0d4400e834719b61b045d9861d19f6069c192801902a6049200cc01d06a22ecc00d808703e2069c31780190022094470493f90c4e07a200dc01d06a20d1c66d8bb303e631dc0f88325002229ac0de861d012e069c0778cfb1d4e047c00d80951a39025e04b81d901d6261c11641538fe2225c17940ef8c3a076c11687d50fa6203444f96a70bda1bb204ac0c5052a1c4404a815301d603bc0498197197e0c1c1c287f282a71e743cc87d1100208b41b0825506c902560ce8195060e) (ReplayFast.packedGroup 6 0x25404682970c5a51640d6809d000e0114008801708de575c32d8049098203041e08a1902260d1c20883f281830a5caeb804908460234316846f0182031e1c5909e818306b432d84c10c7a26440fe84111d9e1532058c0a3012a5164058867b0cf213bc25e40b1814602540d68f6b013a001c0228011016228643178e0906e60be415f815f06fe0b4c5c340b1814602540d68f6b008a004433c811f2b762804051809528b214ec0d6809d000e011419280110b760a5cae98f6b018214ac058838507820ef450c82eb06e2059c063898d16be2f9c23c82c4818f031c907951502ca1874409889b0d5e1af417940c78506097c06382c5078a0c22063cc531dc102c650280b10792381c30e8241138610d48e340c1800e01141aa83c102be2812051c0450ef216d49f295d30a8e0a0c051801b0c4e584ca13812681471de49f285470b6a574c0d681271c92091c051862f1c12104c0b38f6b092a2de205ac247024d02ce20981268147146c0918246812b025400d94ed0871025600d80450022189c060809501462ef451d8b5f16e22f9a051c0450036584c3138095013a0a0c05a957a812b0f74284401b808a006c3bc85b527ca126c24a8547024e140403ad3df0505006e00d809d000e011400880750c4e0a0c33d86790be209bc06f80d701b61cbcabd920f1386036404a96f50a02099c29095151d82187405180b3103e06e468489f105ae530c16e851d04ae075c59780f7219a2c9412440b3852e126c83c856f0cf90256093852b0b76095c3f0407588720a5ca67863d0c76027400380450cf619e403a809511d611cc502409588e65d3203ac43909360a5c04e8011002e530c1de835529de01d4475811f03d241e41b78aef168501d6008801710a242ec5a1842c803718f431d8007008a004400b83c90cf619e400d94cf087216dc14b8f6b131a01d4475811f012a0ef41b78aef0855025685193350886052203ac011002e281442890bb29860d54b9f401b808a19ec141862701be006c2a385b50a02126c093401b808a001c141862701be09bc2f883c90c7a02740088017131a2d7c00d94c3077a147417582dd1bce37f43a88659048e14845e585990121006e16597e3213d001e022801d000e006c04a96130166006404e82830cf619e405a957b024e0e7c1c085f5279e28140068075050102d6137898300c102ce1e18508812b004400d8007003a057421184f928b2056c0ab809d008a0064b0a83b901a20abc04a80570a16064a04ac1fb057e0b4c1c0401b800e025400d812680ff0afc33d8679046e16f200dc15b0c763824022807f0036002479140958022005c04a81a10c4e3c24adf849b0871025633c867b008a0a0c04e85f104de025411b85a70166272204ac007008a0a0c1378095299e036cab28679003a242c133854c812b19e433d863d0c76004400b844f0b5a1b0a003c09d008a004400b80070c7618f4141867b0cf2025435c8517010606cca6785f10e6612cc06b82470a4202d4059c4f30166126c0c640b5804a27246fb836b0771020e32a80830a0102560d6815904f623ac09a829709e5020e7b581a1092a1264adf4007808a0a0c33d86792c2a584c041841b0826001c0a2852701c5020e9ef862d277e01be35c806e80ff16ec24d80518cde0632022c69b016a02541f083510ef60d2c022883100fe300c15f8051294e090413e898b010605040968b5e816b020c09f8141012a0d44022883107c209f420180ab81f60eec22082ca810701fc1a88045106209f41f0877b06ae020c0a294cf2b3a060433c80b481070d5c1a883e1008a20c403f81150156025413e877b00224fe418597971d5e06b433c85b10106265a055c07f06a2011441883e106ae045404a807f06a20114418827d07c21dec1ab867901560514a67959d030202d60418997019902ae1f0878b0195025603f8351008a20c413e83e106960d5c008809501561e3405d891d027a567410580f3057e265c0f483808157025403f8351008a20c413e83e106960d5c00880ab024a305c23489f727ce56740dd820b135a0afc4cb8b8706fe5d02055c011002e3c2405581452f2e2774093409580fe0d44022827d07c21dec1a58011028204fc2d48745016a12cc00885a9016a20c400b89df01e60afc5c389dd2fde3dac1bb837f080101fe0228011003a025405a89f700fe189ca184095812a0d44022883104fa0f843bd834b06ae16dc68788ad027e21e406383e8812b00741a88045106209f41f0877b06960d5c19280110482039408d82bf051e01444c58265025a164c5a7809516ba06fc0a881a916b6151cace412dae9a1f846cd82d502e2135c10f904a823712245a6846b0c3a520a072c77b029901161f0877b06a20d5c02284f5007a050402080cb01ca4f9408acc03104a1d82072c35706a20392065c27d019503963bd86790de9032e27a87a507d1011604e8045001a0f843bd835106960d5c02480cb0cf226a42ea82be819709f43bd80490012082c00595d3032616d45c383d1070e41e2022c27d06960024105800d07c21dec1a8801129660114065959d0a8e19e44d4869b057e2e1c65a957b09520dfc2eb82aa81971dec1ab80110196007405d943109420a62065d4b304fa0d2c004820b001a0f841a883570a9a0de4a2c94cf019626b439680cd83d22e1a063c613036e)))) (q (q (ReplayFast.packedGroup 6 0x132a021c023246e095407c800725f20b1c9b1822303be1f043ec84a726a62cb496d91a900b205ac44e825f096e0e1411784a10086584c9ae94b7047101661208cb902ea4d82021d1a9004648dc1668208804b0bf417f92851cb252dc9a3842f2155008e00891a9000e4be4012957126ca0b4403c828704be0a341ea93631bde39cc8558227013e10bc1a18943268e1fe49e18022804b46a403e913726c6010c00392f900f2073403490ab280a03e477282f9051a37bc0fb809f043a4a14a498059062a0a7c2d4802480d3001c97c807d226e4d8c11380690086052c0f595e903ce172c9b28def05f2132404f935d02220d6203ed1a9000e39cc049932105be01f495b8259127e090203ec5f71ca201e600394b3226e4be403c8ee52ae254a49b190ab00424c8417391a9044e24940b892db256e0d7412c8b511382090203cd2f90cf219eca378e7326c637bc00490ab0042089c0b6809e80e30204a82406f8e2a17cc03e406d80e23ad2035c2fb05ee0ebcaf940678e0a1b84073848880cb18bc4e78e5080a7014c4e78e6c8037346c00d93650a1a46a202ac28d2f2a311403280551a0a06246738bcb00ca0154be48189050e019c65a835700aa5f240c481f703ae0ca414886492a661d8c9664065965e5e540328bca80cf0aec0f74065800a2a0462281bf013201b2002cd8b2f2a00141fe86b5035e01bc9d54005802202546c5808d1b220014032833101162cc40088a8306a238340178099035e01ac84e807904b9019667480111506022c5988065188e02646c58b0b01162cc41a28d07029e364c1cc807f00cd01966748347011a36446c9876701162cc40088a831a4a0e9404b80650f1e067ca8980692f5501960458b310022019204bc08b16623494a7e88170f4200140088a830b1216046c580491b0a330c49a8d60811b5e546c5408b811a022a04ac9571a490236abf8d8a81173494008895680ff362c037c011150602e4269804880cf004454181bf02fa1ecc3cf80eb00d60012032ca830132311a02fc0070295017624c80ba80a3025cb9285511c99011629080c480471f3400c401b87ee346a00cd363250a080c8554007800e006400897990032001c3228fcf0022126c24a828d1a1e0a1c9ef80b280330044003828d07c20f9400d808b013a0064011801f206a01641ab835106960b2c08a87150dc5008e011801b000e004414683e101160274684801b000e0044143827104de0a341f083e5013a0d5c1a88b4918060c344644023800e004414683e5003617d42dd87970c8a350424d89ed00125eea00dc0070022006c0118287051a0f8400f809d00320d441ab8115043636ec927933504aa096c961915504da062a011c011000e0a341a884288037006c00386448037001c008828d0036001c00c809d2af600441f080230b761264143813327be2d7c046862f294632a4294815b1f9e0bd2011c3e100320274abd8023093627c4b4b909f04b62d7a011c3e100320274abd8193003205dc557401b813a0064abd8b5f0872001c0088019051a0f8404e85f5093e394416540078cf6008c31e863b000e04ec0088141002e19e400d8aef10a234e4bb6851f1816169c39a401b808a0a0c011863d000e027400d8405024d006e0038e5d01ba091c02881230035014602d81e48047001c3c581410046584c30d40238cb6001c3c5801127f20114141867b024e4f7c06f8a8d0f46059c09b8d3f0575006602e805f00ca001c0118019000e04ec0088045002e196cbce800900cd008e0088065000e4fe40a0805d00be12540228499092218f431d809d002e1b3c1a3834f0d6a063c65a836d00a211bc01195152d7e02bc36e4051892a18f4248834f0022001c0a083470932011435a818f06da005c31d86cf01c2027422c8051015e113403f812a80cf19ec32d863d0c762c440b4956506ea01bc091851680bf01940038065008a01d400cc06500220114192809d0282263490789c312ea252c40987d10136008c00c8067068e085409583bd06b6226c1aa95150c3a1fec16e812503b2205c3d087b50ed601a404a8ce5099a1b0459486e9013205e471e805e813701a4a5f8229045a07c4219976d1c890256008832500ca011490789c312ea252c408888f00ce0d5400c9515145225ec540406793860e8c1cd83a1168a00641bf401b8f46006a032c0112b7a5384008805d0922019a02ec01127da19ec00893ed0a1253b4b0a96130306017432d801700ca02543168ead008a0a0c94b818f095e12aa04ac04500e9019600893ed0282001a02ec65b1d22017426080652786392467089ed0dd604dc22586270a610236684849f0155019e04e80172b7a0a1c14693df01be0f8424a8499168e157c1a88453057e3aea024c64500920c9404640498092344c6198bbb002229bc0358067012a01141a88357194e24540eb822d1a8e1f5400e87a1013603aa04ac645011b012468980a11a8d019e0088a6f0092344c0c184d51a920114050404980922eec0088a6f00d630cc0468d4b0ede094c0338d46811b5e546a3404987aa0a0c0088a6f099a34f49ef956501be0a340c187790cba01249e18e4902721b5409b81a080930f54141801114de133469e93df2aca037c14681830ef2197408f8b7928ce059c153940e800f02c40518095000e011414b804902ce0ef406340498146) (q (ReplayFast.packedGroup 6 0x4f7c9eb81ad06f602b41df853312b23aea00cc0190cf219ec760979500ee006433c867b00d23b04ae98ee92a8a002427794ed1216016413b84c70e1618ec14b8385001e005c2dd86990bea0fec003806304fa386c10540638cf212ec33d800f000e2c44137807b131a483c03189751b5e07040e180bf0af62bec514407b804a11541b395bf0285016614b8679000e01641334077803219ec33c84ef001e005c0038e010c76273caf640698032001c17886790cf601a200cc5f5000e101438a96d9003231e2030c00701aa0acc73682b30cf219ec030806989de3a72030c00701a9015628d8e46808f29d425d402780aa574c71c83fb00223c8c01380470082052ca998143290201a417b80d51d76009403083fb004a029c77e85492ba61b6422a852b0bde078c3e3887d062e42e42dc87970ae50186085806080d301a40a58715098d01a63ac874b0aa617e46a0406181222e0202ac0072eda574c00880170286520402a818d1e1236da02ad5d300aa1524275953329025eac0348061267638e4008807708a201e6031820680cb25140324077aba638e433e40698ae2566c349878880cb47149d4924d273a012e2f7804a80c301542a484eb2676574c71c801105c255142fc868b0b463ba417281432f560034adf848505620accacd867d00c6081c8e293a7249a4e740bb824c80ab01542fc868b0d2e0154774814a80ab1c146d395d306aa5034174801100a90166a9993d6809f145427e91c0809b148c3954035849e004a019c67f109a1382012c0132676004c0118007004900b60b782e2804b010423f83948047001c6d54019898e052a009d363000e4be401186e526be007c0198025256e00d43e087cd0026097c134801880270044003951d05060a1c009877b04d5008e0169363004648dc00380ef25f100d69b18023246e001c97c8223096e52ac8d44033805a4d8c0119237000e4be411180350ea61d1c760802da6c6008c91b800725f2088c01292b7096e1b64019802d1dfa1c5434385f30cd6015c51584190bfe187c43d87cb066e078a019c0070cf23ecc2a9402d804a4adc2f88011005a07fca8e84b90362004c9eb8c93024d00b601292b7000e074401693650be6131c032402d804a4adc134825f000e4be42f8862f26c6008c91b86990e0a00b4be58e09083224ec3e087cd0dce0062016c0070d321c1497c8023246e0b3c9b18025256e09a4942860304be1b6411184b7048a00cc9b0802d083224ec09787c10f8e049c33587cd10fa3f3c00c83171dae4d72016c00725f2008c91b8025256e09a412f93630be2015c7e786450932013c016893b0f82049c3e69633003100b60119237005a42ac021d633024d00ce0119237006600dc8d44033800e4be4011923726c6009495b8269250a180c12f82230be212dc49d812f0f82049c33587cd1f9e191400c8495009e58ca012c00725f2008c91b93630446010c36c802526ca0b3c8d487db0f8e1ff402c804d000e4be49b18023246e46a43ed87c710fa1f043f4822300861b6425b802526ca0b3c025935d00664c84a0692db0006084cae2928506b6144c1df83b926c235e40c3806080b30bf41a0404d804a001c01182f725f248dc9b1822300861b6425b9365059e46a4025935d02221c1434a8358804b00cc99085f3004a0b9496d4025800e4be49b18023246e46a43ed87c70ffa0b3402186d904460d048d48103000e4be49b18023246e1f6c3e187830f824f443ec82cd006e00cc2f980430db2088c25b81c51f460bfc1809285009a564438a96d90c8a3f3c310862d098e11c4012935326be097c1f7807b1dc63bcc4f18243058603240aa8ec51daa141c0e08130809b073c33586790cf6187c27781270bfe3ab44754043800e4be4011923700664c8402185f3041e4b6c15a9363044612dcafc935d0d06041c8d487db0f821fa44ea829b06b626dc0b583bd2c2231e413e80248087001c97c8023246e4d8c11180359bde027a019c033226e00d400392f9004648dc16383851bde010c238864501da0bec2444043804648dc00392f9058e4d8c111825503be1f1c43e87c127a21f6401a8def006644dc9b28043093212849a99361165a3bcc35592db0a9e01e2021c64501da30e2019c023246e00d49b285ef000e4be416382551f4600cc03b81990f821f243e387c30fb21e5443e87fd0f06010ca319457047616fc2e186230c4a4d8c6f782230d4e187c3b48723040a19cc444887f106e508c24380a51e020e9445b83030679010e1ad8043004648dc01a936503321f243ca8077006609541c280070c8a11c4052816b009a510c60e4043804648dc01a936503321f0c3c187c710fa1f043ec85ef000e4be416382550cd619ec9b18def0446049c30f85bf0bfe17043019463083a1a9c9429187071a39d46174035806a44dc011923704aa01dc00392f9058e4d8c11181df0f921e548d4878508e20e1416f82410c523a2a01ac023246e095400392f9058e010c9b1822303be42ac02c93610f92513c2179347006a46a202cd3630cd2110c9af4035804648dc0169363044612dc163803502ea15ac9ae811726be03f43184043804648dc00392f9058e4d8c111825503be1f049e887d9070a03e401e84a726a62cb496d91a900b2010c9b089f328fa01a42388ef30a9e154403cd71126b901a61c2817b123a) (ReplayFast.packedGroup 6 0xd6003801f00361c14a528e850caa0de2018c01b003e00f200dc0090002116c7e78b470062005c2f9959100e6023c9ef80348003002400f800700021b6463c86e0800300247e78b470062005c00085f32ab6564403996d90036011c753808f006b02241f186fb19ea31e200dc001003e01dc0048fcf0c350006003801f0e0a005c01b80350002126c00d8d8c807b00d401bc009063a0faa01ac0091ce6001c03583ea80673ac4093403180120fac003801f007d00b674089f11b9a185416780350f5100ae004806e800302447398945000200ac92692512492493c2f3867f020a2244019944f0a9e15444b792472bae000a015ce730002251401b802b273e4eac2f78af2805739cc0008037128a17ac015822326122bcc988402b8bd639cc0008037128a019438487c9289e00b49d0802b023a4e92016c0370e121f24411804b261200b40228002805b00f42dd8079002603fc9ca4001812225141718467238a471c8e0916b005a179c18b888d1126211c3e587091f4a0004018801309c2124c2a891bc80bb01748e3402ba7424ea428c816b02e600ac001405d8cc20b8a008c01100b9024e0088a56805f0044017408f821e07d2046c011063d022e008819a810f004408f408380223aea040c011113101fe087816080fb043c4e2407b802211a203cc0112fdd01d600883f480e7043c7564071802229ea036c01114b501a60088a9480c70044549406180222a0202dc011145101660088a6a80af004454b405580222a3a029c2110daa1f8a024c0b9000a1344024404f8022002414640418012151201dc0f7037225cc6e6402b81f201c2014c0090049008e004933500465db40e38e30804b004402040238012004499a8041213d003e0278d0c8007000c8a8800f086e4552001c02900561b64001800f07f65a5a001c02521e2003c02d807321ba05040069123059a000c01186310242453a001c02521e2000c8aa402ba2864554217801f208d00a6014802521e2003c8aa802b00b601cc86e800d0282448c11182cd013e04845018631229d00ae01290f117fe027c003827f140500a600783fb024d0096008800f07f65a5c1f881268007003c8ab85ed00760b3c49d84210f821f1c8a1887d004a16cc2909103000613ac88e4025a2ae003c1fd914f1b7a3fba007d137267643c48aa85eb226e4374007802922a2009400380090022448c37282cd12ae3b12014d137005217e400480e8805344dc014933b21e100a68ab9155004a43744d99137001e1f24a2782d92b96453c014802b0a425db4047402b89d63b6c88e4029a1ba44dc28995d322a5008e8aa8bff04460504891401780121912007c031005617f48234009804618f400b8009024e003c21f8425087a101485f400f8012008c00781270c7a101485d400f8012049c33d801700120a5c6e1976d001e001c99d80190052028413e898d20b25eac4c54029804619ec33c863d2676006411b890b002e002414b8dc309365db42dd83fb0c76003c14180290d3257b466e84b50e1616d402a806280530a0c33d86792676006411b801700120a5c6e1849b0b76003c00384ff005201844e1898d20b209a402c402980120a0c2e2867b0b6a1d72011c00929da049a00bc017003e00244c485f5080a005a010cec7272210ec6e24017801219ac003814b0cf619e400b85bb267653b4ae98019004600a411b890b0bfe115429a808f0a56008405485ef025e471c022c2cd02e6144c29289b2804317d40048ec105ca131c03484b4802f049c004c67b0cf2014c00380172b7601b401094ed0c7617d424f849b092201147588009001e14bc82c8019046e242c305851b05de177c2b7872106d60bec29983ff131a1dd405e405580ae25d2004c053003e532400b80072b763ac40108f23001200346aa8018802f014c00f8017000e5eac9e140178cb619ec029800f002e001c010852f0bea574ca768491003218ec7b58075046e06b40d9840700aa033c1f38321081a0dac4cc89bc80db007c029c053000e052c739851f1d7a3a2c0368e5b016e0f3a036c053000e052c28f8e8b1d7a39cc0368ed1000e003c00b85d1139e0ffc1e7406d800e171c2fa841c80af03d44e14053801e001c0a58e732eda19e433d80530e0a015c03c80e10b6e5294742806d1cba3b44080872b2c26239c255808308b22a8c5af4079800e052ca528f6b00da397202bc00700f1014e33d8679000e052c02d800f002e014c0f8860f19c219b449e848d27be1392029c00702965db402d8e73001e005c10680571c86273c649863b0c5a19d403a8053000e0ed42ce80c30322058c5de40798c1e25f2036c00709c501a699d80190a6609a470c405580aa101a020c06926760102034d5d32f3101063cb85f50c8a126c020849f2db256f41bd93d68083191424d85f52a7a5b643cb80410cfa325c35640418c8a3c8c24d8007008201e202cc05900da0ea4112842f2431016681f907f04ae4172017ca5d15d600ba00cc05900320186a768779093616d200cc059000e006417b8061001e0fec034837f004a2e1a034d4ed092217d47b58405000e54ca02cc0110c8a127c24d8007010e191424d87970bea54f4003801905ee127c728806100b201a44568ebb0a2259ac1fd8025063d01a6b038a570a650166322849f093617d472896d90f2e001c00c82f700c2))) (q (ReplayFast.packedGroup 5 0x400f814a804718b422f8c20803f07dc2a64015a9ea00c2006c01f001a51bc000801f002a13ac00380230056052a011c00705ee007200fc01700122d1ca388fcf092a001c014802b003e520403e85f700460072014c01700122d1ca388495000e00d40a58e851ce615d438a8023802a005c24a952d00122d1c2c8800705ee0bec15883bd000e0c7400f97aa802b005c24a80091f9e001c006801500fe17cc2fb801d05ee04240218146803b00d40048037006a00742a58007001200742a9801708e200a401880012992010406f8d6b00463a9c82c8e510bea00b400940238012001c00e803100825594724811907d5007600e8029000e008c01789450bee537ca2a8dcc805f001c4a280070bee537ca2a80391d01008e00b8471001200d47e780290062129400384890076008ca2188ad0936128424a8013024e000c9ef9657005e102430b92c327564e6477193d1103a4fd402e40238052300c0048cc50c2e005c574806d1992026473c83ad0006008c66084c309320eda014c0310012013c01488ad002e125406940298052002404180010d76001c7408e8d00730b440dc40378be6282c35a4033802e002426a805900b6015c03a94eb102e20a4028805529ea022200ec007003a0004b9c4031801200c401980710126116c02486a30d6a00a47e78038806700c400484fa806300c42fa85cb0b8e00dc00381271d623512018c0371f2253240038945001200cc01b8b47009e0f8cb6c8035000e00f401f85ab055a00c4021c01f028500fe01f8009002e126c7e78035002a007c494403f801200cca9e8037168e5954320862d006a5b64a64804f07c6350401f8575000e149c18286a10762007c6d5808c807f0444026403d801200cc01b804f07c63504320862d006a00f4291899a807b00dc7c8804f115a024465a4033807a17d40048b471f9e00dc01982ad002a105c0934033807a17d4019403d801200f4a648e51007e574c2dd8510807f00245a380372a7a39440868033800e00ca01ecf91006f532401b403b82be0f042c1403780123f3c00c8013006e005c2388043007500de01b97950d6900de35d801708e2000401b94550076004a01bc0370002001c0739075170d00deadd94c90032049a01ac00700be39cc01a84630d76001c382805f000250c4abc8274806b1aec01a80070052019a01ac037006a0ab40048b46806b04240038146806300247288fcf03560c642f283e31a81006e003814b000300040048b47003e39cc0038147090a1aec06a808300cd000601a801b000200a400f8031095500d60048007003e006c3828b471ce600d419182f7294a00dc42c871d0109) (q (ReplayFast.packedGroup 4 0x50c4000c0210036007c00e800d002e0024003802b0002127c01285f509364cec9e58e510c82006417d800b058a074c33e8ea50232008a000c01b0056000400f800d1fd214840138005165e000400d802b001a3fa42908027000a000c0304005802637345dc84fd0251000e0138013003600340008fe90a42008401580091f9e007c04c81bf0006004403d8417001e4f7c0028d8f2aae11da013c01b001a00040158dcd0012009c26a80051b661a7cc064027800e0024006801b004200ac0008dcd003e020422d806100c6015c34f83ad00d204640194021803600342a480090116006c0158009188a1c6c62c8c5b0d3e4eaa00fc01d0012001c00f83b302b603c42f985f705f5007e0048545003a005c00f84a1009e0ed40008007127d007e00b8021003e09bc138800100123f3c00e800d000e009c01485f709e600b4260840f1b32014a016d5bb024d00a600080090c8218b45004027893e064c1da804e8043002472885f5088d007e00e8007003e1d2c13994b5010d007e004801d04f206b46d483ea801b003400e4015875e0f8c3a6400d8002013c0068009000e006c2a687772f9225c42cc867d0e9a009c010400d8012151400b801500120fac00f83af0a8a003400b80070002052c015854d1dfa009c6638f9d0169007e00483eb000e) (ReplayFast.packedGroup 1 0x380010006510c02740038002013c00188ad2ba6005c4aa858d003a049c2a380148007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37213 : (runProg 6 (evenMask 217) (s37213,get4 s37213 0) p37213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h74 h76 h80 h84 h86 h88 h104 h106 h116 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37213 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R (R Z6642 u104 104) u116 116),(R u1 Z5 1)⟩,⟨Z939,Z4688,Z7198,Z939⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5333 u86 86) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2597 49),Z6007,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,Z6782,(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),(R (R Z4885 u48 48) u106 106),Z7348,(R u88 Z1228 88)⟩,⟨Z1937,(R Z5488 u106 106),Z1937,Z1937⟩,⟨(R u49 Z2921 49),(R Z6146 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4186 u126 126),Z6922,(R u1 Z411 1)⟩,⟨Z1344,Z5132,Z7651,Z1344⟩,⟨Z2146,(R Z5683 u48 48),Z2146,Z2146⟩,⟨(R Z3118 u116 116),Z6290,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z697,Z4428,(R Z7067 u74 74),Z697⟩,⟨Z1497,(R (R Z5228 u84 84) u106 106),(R Z7776 u104 104),Z1497⟩,⟨Z2358,(R (R Z5842 u106 106) u126 126),Z2358,Z2358⟩,⟨Z3317,(R Z6506 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z6679 u116 116),(R u65 Z31 65)⟩,⟨Z984,(R Z4752 u86 86),(R Z7235 u116 116),Z984⟩,⟨(R u36 Z1821 36),(R Z5361 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,Z6038,Z2700,Z2700⟩⟩,⟨⟨Z269,Z3863,Z6830,Z269⟩,⟨Z1265,(R Z5060 u84 84),Z7423,Z1265⟩,⟨(R u118 Z1970 118),(R Z5535 u106 106),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2978,Z6184,Z2978,Z2978⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4240 u48 48) u84 84),Z6971,(R Z485 u12 12)⟩,⟨Z1392,(R Z5164 u126 126),(R Z7690 u104 104),Z1392⟩,⟨Z2217,(R Z5733 u106 106),Z2217,Z2217⟩,⟨(R Z3175 u126 126),Z6346,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4488 u106 106),(R (R Z7125 u74 74) u116 116),(R u15 Z734 15)⟩,⟨Z1514,(R (R Z5246 u84 84) u126 126),(R Z7822 u104 104),Z1514⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5858 u48 48),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z6540,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z6720,(R u65 Z65 65)⟩,⟨Z1048,(R (R Z4783 u84 84) u126 126),(R Z7258 u104 104),Z1048⟩,⟨(R u36 Z1837 36),(R (R Z5397 u86 86) u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z6076 u104 104),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨Z300,Z3886,Z6855,Z300⟩,⟨Z1296,(R Z5079 u86 86),(R Z7470 u104 104),Z1296⟩,⟨(R Z2028 u104 104),(R Z5577 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),Z6214,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4294 u86 86),Z7000,(R u76 Z611 76)⟩,⟨(R Z1418 u12 12),(R Z5187 u48 48),(R Z7727 u116 116),(R Z1418 u12 12)⟩,⟨(R u36 Z2250 36),(R Z5792 u48 48),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3242 63),Z6434,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4540 u48 48),(R (R Z7152 u74 74) u104 104),(R u15 Z761 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5284 u84 84) u126 126),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2515 49),Z5911,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R Z6560 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,Z6754,(R u65 Z128 65)⟩,⟨Z1142,(R Z4831 u106 106),Z7294,Z1142⟩,⟨Z1906,(R (R Z5417 u86 86) u126 126),Z1906,Z1906⟩,⟨(R u127 Z2847 127),(R Z6120 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,(R Z4048 u126 126),(R Z6900 u74 74),Z349⟩,⟨Z1318,Z5106,(R Z7613 u104 104),Z1318⟩,⟨Z2108,Z5623,Z2108,Z2108⟩,⟨Z3087,Z6256,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),Z4350,(R Z7037 u74 74),(R u79 Z657 79)⟩,⟨Z1470,(R (R Z5205 u84 84) u86 86),(R Z7750 u104 104),Z1470⟩,⟨Z2330,(R Z5820 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3261 127),(R Z6467 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z887,Z4632,Z7176,Z887⟩,⟨(R u88 Z1643 88),(R Z5305 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2538 113),Z5982,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3538,(R Z6603 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z6651 u104 104),(R u65 Z19 65)⟩,⟨Z962,Z4700,Z7216,Z962⟩,⟨Z1765,(R (R Z5339 u86 86) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6012,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z6808,(R u65 Z233 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4890 u48 48),Z7357,(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z1948 u54 54),(R Z5492 u106 106),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2946 113),(R Z6154 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4194 u84 84),Z6931,(R u65 Z446 65)⟩,⟨Z1366,(R Z5141 u106 106),(R Z7667 u104 104),Z1366⟩,⟨Z2150,Z5693,Z2150,Z2150⟩,⟨(R Z3123 u116 116),Z6310,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z717,(R Z4454 u48 48),(R (R Z7100 u74 74) u104 104),Z717⟩,⟨Z1502,(R Z5232 u84 84),(R Z7781 u104 104),Z1502⟩,⟨Z2368,(R (R Z5846 u106 106) u126 126),Z2368,Z2368⟩,⟨Z3325,Z6514,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R Z6690 u116 116),(R u1 Z36 1)⟩,⟨(R Z991 u24 24),(R Z4764 u48 48),(R Z7241 u104 104),(R Z991 u24 24)⟩,⟨(R u36 Z1825 36),(R Z5367 u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6054,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z277,Z3873,Z6839,Z277⟩,⟨Z1282,(R Z5065 u84 84),Z7433,Z1282⟩,⟨Z1980,Z5557,Z1980,Z1980⟩,⟨Z2989,Z6192,Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4254 u86 86),Z6982,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1396,(R Z5168 u48 48),(R Z7698 u104 104),Z1396⟩,⟨Z2224,(R (R Z5737 u106 106) u126 126),Z2224,Z2224⟩,⟨Z3200,Z6408,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),(R Z4500 u48 48),(R (R Z7130 u74 74) u104 104),(R u15 Z741 15)⟩,⟨Z1518,(R Z5255 u84 84),(R Z7829 u104 104),Z1518⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5863 u48 48),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,(R Z6544 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3701,(R Z6728 u116 116),(R Z87 u74 74)⟩,⟨Z1065,(R Z4788 u86 86),(R Z7272 u104 104),Z1065⟩,⟨Z1871,(R (R Z5401 u86 86) u106 106),Z1871,Z1871⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6086,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3982 u84 84),(R (R Z6866 u104 104) u116 116),(R u15 Z315 15)⟩,⟨Z1300,(R Z5083 u86 86),(R Z7487 u116 116),Z1300⟩,⟨Z2034,(R (R Z5583 u48 48) u126 126),Z2034,Z2034⟩,⟨(R u127 Z3050 127),(R Z6222 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4310 u86 86) u126 126),(R Z7009 u104 104),(R (R u76 Z616 76) u80 80)⟩,⟨Z1424,(R Z5192 u126 126),Z7735,Z1424⟩,⟨(R u76 Z2278 76),(R Z5799 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3249 127),(R Z6440 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4548,(R (R Z7157 u74 74) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5293 u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z5955,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,Z6572,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3745,Z6760,Z141⟩,⟨(R u88 Z1156 88),(R Z4852 u106 106),(R Z7304 u116 116),(R u88 Z1156 88)⟩,⟨Z1919,(R Z5424 u106 106),Z1919,Z1919⟩,⟨Z2855,(R Z6127 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z375,Z4134,Z6905,Z375⟩,⟨Z1325,(R Z5111 u48 48),(R Z7631 u116 116),Z1325⟩,⟨(R Z2131 u106 106),(R Z5635 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3093,(R Z6266 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z669,Z4362,(R Z7043 u74 74),Z669⟩,⟨Z1479,(R Z5209 u84 84),Z7755,Z1479⟩,⟨Z2340,Z5825,Z2340,Z2340⟩,⟨(R u63 Z3266 63),Z6476,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4648 u126 126),(R Z7181 u104 104),(R (R Z912 u84 84) u86 86)⟩,⟨Z1659,(R Z5310 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z5990,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,Z6612,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z6660,(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z4712 u48 48),(R Z7224 u116 116),(R Z967 u84 84)⟩,⟨Z1810,(R (R Z5345 u86 86) u106 106),Z1810,Z1810⟩,⟨(R Z2645 u116 116),(R Z6019 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z244,Z3848,Z6818,Z244⟩,⟨Z1236,Z4896,(R Z7378 u104 104),Z1236⟩,⟨(R u118 Z1956 118),Z5509,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2955 113),(R (R Z6159 u74 74) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4204 u84 84),Z6936,(R u65 Z452 65)⟩,⟨Z1375,(R Z5147 u126 126),(R Z7672 u104 104),Z1375⟩,⟨Z2154,(R Z5703 u48 48),Z2154,Z2154⟩,⟨(R u63 Z3137 63),(R Z6322 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4468 u126 126),(R Z7107 u74 74),(R Z721 u80 80)⟩,⟨Z1506,(R Z5236 u84 84),(R Z7791 u116 116),Z1506⟩,⟨Z2383,(R Z5850 u106 106),Z2383,Z2383⟩,⟨Z3375,(R Z6524 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R Z6706 u116 116),(R u1 Z40 1)⟩,⟨Z1025,(R Z4770 u84 84),Z7247,Z1025⟩,⟨(R u36 Z1829 36),(R (R Z5372 u86 86) u126 126),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2738 113),Z6063,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z288,Z3877,Z6844,Z288⟩,⟨Z1287,(R Z5070 u84 84),Z7440,Z1287⟩,⟨Z2002,Z5564,Z2002,Z2002⟩,⟨(R (R Z3012 u106 106) u126 126),Z6200,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4262 u86 86),(R Z6989 u116 116),(R u79 Z550 79)⟩,⟨Z1403,(R Z5175 u106 106),(R Z7713 u104 104),Z1403⟩,⟨Z2236,(R Z5743 u48 48),Z2236,Z2236⟩,⟨(R u63 Z3232 63),Z6416,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4522,(R (R Z7134 u74 74) u116 116),(R u79 Z750 79)⟩,⟨Z1529,(R (R Z5261 u84 84) u106 106),Z7839,Z1529⟩,⟨(R Z2501 u104 104),(R Z5869 u48 48),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3452,Z6550,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R (R Z6741 u74 74) u104 104),(R u1 Z100 1)⟩,⟨(R Z1074 u86 86),(R Z4796 u86 86),(R Z7277 u104 104),(R Z1074 u86 86)⟩,⟨Z1893,(R (R Z5407 u86 86) u126 126),Z1893,Z1893⟩,⟨(R u63 Z2820 63),(R Z6092 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4002,(R Z6875 u116 116),(R u79 Z331 79)⟩,⟨Z1304,(R (R Z5087 u86 86) u126 126),(R Z7575 u116 116),Z1304⟩,⟨(R u36 Z2042 36),(R Z5591 u106 106),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z3061 127),Z6234,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4318,(R Z7017 u104 104),(R u15 Z622 15)⟩,⟨(R u76 Z1432 76),(R (R Z5196 u84 84) u86 86),Z7740,(R u76 Z1432 76)⟩,⟨Z2300,Z5805,Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z6452,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4600,(R Z7162 u74 74),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5297 u84 84) u106 106) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z5960 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3510,Z6583,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3765,Z6767,(R u76 Z178 76)⟩,⟨(R u88 Z1162 88),(R Z4872 u48 48),Z7332,(R u88 Z1162 88)⟩,⟨Z1924,(R Z5447 u106 106),Z1924,Z1924⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6132 u74 74),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R Z379 u24 24),Z4148,(R Z6910 u104 104),(R Z379 u24 24)⟩,⟨(R Z1335 u74 74),Z5115,Z7638,(R Z1335 u74 74)⟩,⟨Z2138,(R Z5639 u48 48),Z2138,Z2138⟩,⟨Z3097,Z6272,Z3097,Z3097⟩⟩,⟨⟨Z688,Z4374,(R Z7049 u74 74),Z688⟩,⟨Z1483,(R (R Z5218 u48 48) u84 84),(R Z7760 u116 116),Z1483⟩,⟨Z2344,Z5829,Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R Z6483 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z917,(R (R Z4660 u48 48) u106 106),(R Z7185 u116 116),Z917⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z5995,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,Z6626,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z6672,(R u65 Z27 65)⟩,⟨Z974,(R (R Z4720 u48 48) u126 126),Z7229,Z974⟩,⟨(R Z1815 u100 100),(R Z5352 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,Z6028,Z2665,Z2665⟩⟩,⟨⟨Z261,Z3859,Z6824,Z261⟩,⟨Z1259,Z4901,(R Z7389 u116 116),Z1259⟩,⟨(R u118 Z1960 118),Z5521,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2965,Z6170,Z2965,Z2965⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4226 u84 84) u106 106),(R Z6943 u116 116),(R Z481 u12 12)⟩,⟨Z1383,Z5160,Z7681,Z1383⟩,⟨Z2191,(R Z5725 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3163 127),Z6334,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4480,(R (R Z7115 u74 74) u116 116),(R u15 Z728 15)⟩,⟨Z1510,(R Z5241 u84 84),(R (R Z7800 u104 104) u116 116),Z1510⟩,⟨(R (R Z2397 u106 106) u126 126),Z5854,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3392,Z6535,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,Z6714,(R u1 Z44 1)⟩,⟨Z1038,(R (R Z4777 u84 84) u106 106),Z7251,Z1038⟩,⟨(R u36 Z1833 36),(R Z5388 u86 86),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2745 113),Z6070,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3881,Z6850,(R Z296 u86 86)⟩,⟨Z1292,(R Z5074 u86 86),Z7448,Z1292⟩,⟨Z2022,(R Z5570 u106 106),Z2022,Z2022⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6207 u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4270 u86 86),Z6995,(R u79 Z557 79)⟩,⟨Z1412,(R Z5179 u48 48),(R Z7720 u116 116),Z1412⟩,⟨Z2241,Z5750,Z2241,Z2241⟩,⟨(R u63 Z3237 63),Z6426,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4534,(R (R Z7142 u74 74) u116 116),(R u79 Z754 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5267 u84 84) u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2509 49),(R Z5883 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,Z6555,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z6748,(R u65 Z117 65)⟩,⟨Z1084,(R Z4819 u106 106),Z7286,Z1084⟩,⟨Z1899,(R (R Z5413 u48 48) u86 86),Z1899,Z1899⟩,⟨(R u127 Z2837 127),(R Z6106 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4028,(R Z6885 u74 74),(R u79 Z341 79)⟩,⟨Z1308,(R Z5095 u106 106),Z7587,Z1308⟩,⟨Z2084,(R Z5601 u106 106),Z2084,Z2084⟩,⟨Z3071,Z6248,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4336,(R Z7024 u116 116),(R u79 Z646 79)⟩,⟨(R Z1442 u84 84),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z7745 u116 116),(R Z1442 u84 84)⟩,⟨Z2326,(R Z5812 u48 48),Z2326,Z2326⟩,⟨(R u127 Z3257 127),Z6460,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z876,Z4616,(R Z7169 u74 74),Z876⟩,⟨(R Z1628 u24 24),(R Z5301 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),Z5968,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R Z6591 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,Z6775,(R u1 Z201 1)⟩,⟨Z1181,(R Z4879 u48 48),Z7339,Z1181⟩,⟨Z1929,Z5462,Z1929,Z1929⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6140 u74 74),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u88 Z391 88),Z4172,Z6917,(R u88 Z391 88)⟩,⟨(R Z1339 u74 74),Z5121,(R Z7645 u104 104),(R Z1339 u74 74)⟩,⟨Z2142,(R Z5656 u106 106),Z2142,Z2142⟩,⟨Z3109,Z6280,Z3109,Z3109⟩⟩,⟨⟨Z692,(R Z4418 u126 126),(R Z7056 u74 74),Z692⟩,⟨Z1493,(R Z5223 u84 84),(R Z7767 u116 116),Z1493⟩,⟨Z2353,Z5835,Z2353,Z2353⟩,⟨(R u127 Z3298 127),Z6494,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z926,Z4676,Z7192,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5323 u48 48) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6002 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3581,(R Z6634 u104 104),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R (R Z6643 u104 104) u116 116),(R u1 Z9 1)⟩,⟨Z940,(R Z4692 u126 126),(R Z7199 u116 116),Z940⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5336 u48 48) u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2598 49),Z6008,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,Z6783,(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4886 u106 106),(R Z7350 u116 116),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1939,(R Z5489 u106 106),Z1939,Z1939⟩,⟨(R u49 Z2932 49),(R Z6148 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4188 u126 126),(R Z6925 u104 104),(R u1 Z414 1)⟩,⟨Z1350,Z5136,(R Z7653 u104 104),Z1350⟩,⟨Z2147,(R Z5688 u106 106),Z2147,Z2147⟩,⟨(R Z3119 u116 116),Z6292,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z705,Z4436,(R Z7095 u74 74),Z705⟩,⟨Z1499,(R Z5229 u84 84),(R Z7777 u104 104),Z1499⟩,⟨Z2365,(R (R Z5843 u48 48) u106 106),Z2365,Z2365⟩,⟨Z3320,(R Z6507 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z6680 u116 116),(R u65 Z32 65)⟩,⟨Z985,Z4757,Z7237,Z985⟩,⟨(R u36 Z1822 36),(R (R Z5362 u86 86) u126 126),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2713 49),Z6040,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z270,Z3864,(R Z6832 u104 104),Z270⟩,⟨Z1267,(R Z5061 u84 84),Z7424,Z1267⟩,⟨(R Z1972 u104 104),Z5540,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2981,Z6186,Z2981,Z2981⟩⟩,⟨⟨Z512,(R Z4244 u84 84),(R Z6975 u104 104),Z512⟩,⟨Z1393,(R Z5165 u106 106),Z7692,Z1393⟩,⟨Z2218,(R (R Z5734 u48 48) u106 106),Z2218,Z2218⟩,⟨Z3196,Z6402,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z735 15),Z4494,(R Z7127 u74 74),(R u15 Z735 15)⟩,⟨Z1515,(R Z5249 u84 84),(R (R Z7824 u104 104) u116 116),Z1515⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5859 u48 48) u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z6541 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,Z6721,(R u65 Z67 65)⟩,⟨Z1049,(R Z4785 u86 86),Z7260,Z1049⟩,⟨(R u36 Z1838 36),(R (R Z5398 u86 86) u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6078,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3915,(R Z6863 u104 104),(R u15 Z308 15)⟩,⟨Z1297,(R Z5080 u86 86),(R (R Z7471 u104 104) u116 116),Z1297⟩,⟨Z2029,Z5579,Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z6216,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R Z4298 u48 48) u86 86),(R Z7002 u104 104),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R Z1420 u12 12),(R Z5188 u48 48),Z7729,(R Z1420 u12 12)⟩,⟨(R u36 Z2256 36),(R Z5796 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3244 63),Z6436,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4542,(R (R Z7153 u74 74) u104 104),(R u15 Z766 15)⟩,⟨Z1553,(R (R Z5285 u84 84) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z5915,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,Z6566,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z6755,(R u65 Z129 65)⟩,⟨(R Z1150 u24 24),(R Z4834 u48 48),Z7295,(R Z1150 u24 24)⟩,⟨Z1911,Z5418,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z6122 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,(R Z4122 u84 84),Z6901,Z353⟩,⟨Z1319,(R Z5108 u106 106),(R (R Z7615 u104 104) u116 116),Z1319⟩,⟨Z2109,Z5626,Z2109,Z2109⟩,⟨Z3089,Z6258,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z658 79),(R Z4354 u48 48),(R Z7040 u74 74),(R u79 Z658 79)⟩,⟨Z1471,(R (R Z5206 u84 84) u86 86),(R (R Z7751 u104 104) u116 116),Z1471⟩,⟨Z2331,(R Z5821 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3263 127),Z6472,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z888,(R Z4634 u48 48),Z7177,Z888⟩,⟨(R u88 Z1647 88),(R (R Z5307 u48 48) u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2540 113),Z5984,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3539,(R Z6604 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z6654,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z4704,Z7217,(R Z964 u84 84)⟩,⟨(R u36 Z1770 36),(R Z5340 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2634 113),Z6015,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z6811 u104 104),(R u65 Z237 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4892,(R Z7359 u116 116),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z1949 u54 54),(R (R Z5493 u106 106) u126 126),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u113 Z2947 113),(R Z6155 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4198 u84 84),Z6933,(R u65 Z447 65)⟩,⟨Z1369,Z5142,(R Z7668 u104 104),Z1369⟩,⟨Z2151,(R Z5694 u48 48),Z2151,Z2151⟩,⟨Z3124,Z6311,Z3124,Z3124⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4456 u48 48),(R Z7102 u74 74),(R (R Z718 u74 74) u80 80)⟩,⟨Z1503,(R Z5233 u84 84),(R Z7784 u116 116),Z1503⟩,⟨(R Z2370 u48 48),(R (R Z5847 u48 48) u106 106),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3326,Z6519,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R Z6691 u116 116),(R u1 Z37 1)⟩,⟨(R Z995 u24 24),(R Z4767 u126 126),Z7243,(R Z995 u24 24)⟩,⟨(R u36 Z1826 36),(R (R Z5369 u48 48) u86 86),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6058,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z282,Z3874,(R Z6841 u104 104),Z282⟩,⟨Z1283,(R (R Z5066 u84 84) u106 106),Z7434,Z1283⟩,⟨Z1989,(R Z5559 u106 106),Z1989,Z1989⟩,⟨Z2990,Z6194,Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4255 u86 86),(R Z6985 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1398,(R Z5172 u106 106),Z7700,Z1398⟩,⟨Z2229,Z5738,Z2229,Z2229⟩,⟨(R Z3201 u54 54),Z6410,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4510 u126 126),(R Z7131 u74 74),(R u79 Z747 79)⟩,⟨Z1519,(R Z5256 u84 84),(R (R Z7831 u104 104) u116 116),Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5864 u48 48),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,Z6546,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R Z6731 u74 74),Z88⟩,⟨(R Z1070 u86 86),(R Z4791 u86 86),(R Z7273 u104 104),(R Z1070 u86 86)⟩,⟨Z1873,(R (R (R Z5402 u86 86) u106 106) u126 126),Z1873,Z1873⟩,⟨Z2806,Z6088,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),(R Z3986 u86 86),(R Z6868 u104 104),(R u15 Z318 15)⟩,⟨Z1301,(R (R Z5084 u48 48) u86 86),Z7567,Z1301⟩,⟨(R u36 Z2036 36),Z5584,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3051 127),(R Z6224 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R Z4312 u86 86) u126 126),Z7012,(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨(R u76 Z1426 76),(R (R Z5193 u84 84) u86 86),Z7736,(R u76 Z1426 76)⟩,⟨(R u76 Z2287 76),(R Z5800 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3250 127),Z6446,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4550 u126 126),(R Z7158 u74 74),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z5956,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,(R Z6575 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3746,(R Z6761 u116 116),(R u36 Z160 36)⟩,⟨(R u88 Z1158 88),(R Z4855 u48 48),Z7306,(R u88 Z1158 88)⟩,⟨Z1920,Z5429,Z1920,Z1920⟩,⟨Z2859,(R Z6128 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R Z376 u24 24),Z4138,Z6906,(R Z376 u24 24)⟩,⟨Z1327,Z5112,Z7633,Z1327⟩,⟨(R Z2133 u106 106),(R Z5636 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3094,(R Z6267 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z671,(R Z4366 u126 126),(R (R Z7046 u74 74) u104 104),Z671⟩,⟨Z1480,(R Z5210 u84 84),(R Z7756 u116 116),Z1480⟩,⟨Z2341,Z5826,Z2341,Z2341⟩,⟨(R u63 Z3268 63),Z6478,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4652 u106 106),Z7182,(R (R Z913 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5311 u84 84) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z5991,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3560,Z6616,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z6663 u116 116),(R u65 Z24 65)⟩,⟨Z969,(R Z4714 u48 48),Z7226,Z969⟩,⟨(R Z1812 u100 100),(R (R Z5348 u48 48) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2657 36),(R Z6020 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z247,Z3849,Z6819,Z247⟩,⟨Z1247,(R Z4898 u48 48),(R (R Z7380 u104 104) u116 116),Z1247⟩,⟨Z1957,Z5510,Z1957,Z1957⟩,⟨(R u113 Z2956 113),(R (R Z6160 u74 74) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4206 u84 84),(R Z6939 u104 104),(R Z455 u74 74)⟩,⟨Z1376,Z5157,(R Z7675 u116 116),Z1376⟩,⟨Z2155,(R Z5718 u106 106),Z2155,Z2155⟩,⟨(R u63 Z3139 63),(R Z6323 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4470,(R Z7108 u74 74),(R (R Z723 u74 74) u80 80)⟩,⟨Z1507,(R Z5238 u84 84),(R Z7795 u116 116),Z1507⟩,⟨Z2389,(R (R Z5851 u106 106) u126 126),Z2389,Z2389⟩,⟨Z3376,Z6530,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R Z6707 u116 116),(R u1 Z41 1)⟩,⟨Z1031,(R Z4771 u84 84),Z7248,Z1031⟩,⟨(R u36 Z1830 36),(R (R Z5383 u86 86) u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2739 113),Z6064,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z291,Z3878,(R Z6845 u116 116),Z291⟩,⟨Z1288,(R Z5071 u84 84),(R Z7441 u116 116),Z1288⟩,⟨Z2015,(R Z5567 u106 106),Z2015,Z2015⟩,⟨(R Z3013 u126 126),Z6202,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4263 u86 86),Z6992,(R u79 Z551 79)⟩,⟨Z1405,(R Z5176 u106 106),(R Z7714 u104 104),Z1405⟩,⟨Z2237,(R Z5747 u48 48),Z2237,Z2237⟩,⟨(R u63 Z3233 63),Z6418,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4524,(R Z7136 u74 74),(R u79 Z751 79)⟩,⟨Z1532,(R (R Z5264 u48 48) u84 84),(R Z7841 u116 116),Z1532⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z5870 u48 48) u126 126),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3455,Z6551,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R Z6742 u74 74),(R u1 Z104 1)⟩,⟨Z1075,(R Z4797 u86 86),(R Z7280 u116 116),Z1075⟩,⟨Z1894,(R (R Z5408 u48 48) u86 86),Z1894,Z1894⟩,⟨(R u63 Z2823 63),Z6098,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4006,(R Z6878 u116 116),(R u79 Z334 79)⟩,⟨Z1305,Z5088,Z7583,Z1305⟩,⟨(R u36 Z2043 36),(R Z5594 u48 48),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3062 127),Z6242,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4322,(R Z7018 u104 104),(R u15 Z632 15)⟩,⟨Z1433,(R (R Z5197 u84 84) u86 86),(R Z7741 u104 104),Z1433⟩,⟨Z2316,(R Z5806 u126 126),Z2316,Z2316⟩,⟨(R u127 Z3254 127),Z6454,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4604,(R Z7163 u74 74),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5298 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z5962,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3512,Z6584,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3773,Z6768,(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1165 88),(R Z4876 u106 106),Z7333,(R u88 Z1165 88)⟩,⟨Z1925,(R Z5450 u48 48),Z1925,Z1925⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6134 u74 74),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z380,Z4158,Z6912,Z380⟩,⟨Z1336,Z5116,(R Z7640 u116 116),Z1336⟩,⟨Z2139,(R Z5642 u126 126),Z2139,Z2139⟩,⟨Z3100,Z6274,Z3100,Z3100⟩⟩,⟨⟨Z689,(R Z4396 u106 106),(R (R Z7050 u74 74) u116 116),Z689⟩,⟨Z1490,(R Z5220 u84 84),Z7762,Z1490⟩,⟨Z2345,(R Z5832 u48 48),Z2345,Z2345⟩,⟨(R u127 Z3295 127),(R Z6484 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z922,(R Z4664 u106 106),Z7187,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5996,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3574,Z6628,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z6674,(R u65 Z28 65)⟩,⟨Z978,(R Z4728 u126 126),(R Z7231 u104 104),Z978⟩,⟨Z1817,(R (R Z5356 u86 86) u106 106),Z1817,Z1817⟩,⟨(R u36 Z2666 36),(R Z6030 u74 74),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z262,Z3860,Z6825,Z262⟩,⟨Z1260,(R (R Z5057 u84 84) u86 86),(R Z7392 u116 116),Z1260⟩,⟨(R u118 Z1967 118),(R Z5525 u106 106),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2966,Z6172,Z2966,Z2966⟩⟩,⟨⟨(R Z482 u12 12),(R Z4232 u84 84),Z6959,(R Z482 u12 12)⟩,⟨Z1388,(R Z5161 u48 48),(R Z7682 u116 116),Z1388⟩,⟨Z2210,Z5726,Z2210,Z2210⟩,⟨(R u127 Z3164 127),Z6336,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4482,(R Z7117 u74 74),(R u15 Z730 15)⟩,⟨Z1511,(R (R Z5243 u48 48) u84 84),Z7807,Z1511⟩,⟨(R (R Z2399 u106 106) u126 126),Z5855,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3393,Z6536,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z6715,(R u1 Z45 1)⟩,⟨Z1044,(R (R Z4780 u48 48) u84 84),Z7252,Z1044⟩,⟨(R u36 Z1834 36),(R (R Z5390 u86 86) u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 Z2782 118),Z6072,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z297 u86 86),Z3882,Z6851,(R Z297 u86 86)⟩,⟨Z1293,(R Z5075 u86 86),(R Z7450 u116 116),Z1293⟩,⟨(R Z2024 u104 104),(R (R Z5571 u106 106) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z6208 u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4272 u86 86),Z6996,(R u76 Z599 76)⟩,⟨(R Z1415 u12 12),Z5180,Z7722,(R Z1415 u12 12)⟩,⟨Z2242,(R Z5752 u126 126),Z2242,Z2242⟩,⟨(R u63 Z3238 63),Z6428,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4536,(R Z7144 u74 74),(R u79 Z755 79)⟩,⟨(R Z1549 u126 126),(R (R Z5278 u84 84) u106 106),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u49 Z2510 49),Z5895,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,Z6556,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z6749,(R u65 Z118 65)⟩,⟨Z1093,(R Z4822 u48 48),(R Z7287 u116 116),Z1093⟩,⟨Z1900,(R (R (R Z5414 u48 48) u86 86) u126 126),Z1900,Z1900⟩,⟨(R u127 Z2840 127),(R Z6108 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4032,(R Z6891 u74 74),(R u79 Z343 79)⟩,⟨Z1311,Z5102,(R Z7590 u104 104),Z1311⟩,⟨Z2104,(R Z5604 u48 48),Z2104,Z2104⟩,⟨Z3082,Z6250,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z647 79),(R Z4342 u106 106),Z7026,(R u79 Z647 79)⟩,⟨Z1447,(R (R Z5202 u84 84) u86 86),Z7747,Z1447⟩,⟨Z2327,(R (R Z5813 u48 48) u126 126),Z2327,Z2327⟩,⟨(R u127 Z3258 127),Z6462,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z877,(R Z4620 u126 126),(R (R Z7171 u74 74) u116 116),Z877⟩,⟨Z1629,(R (R Z5302 u84 84) u126 126),Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z5972,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R Z6592 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3800,(R Z6776 u116 116),(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),Z4881,(R Z7340 u116 116),(R u88 Z1216 88)⟩,⟨Z1931,(R Z5463 u126 126),Z1931,Z1931⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z6142 u74 74) u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4174 u48 48),Z6919,(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1340 u74 74),Z5125,Z7646,(R Z1340 u74 74)⟩,⟨Z2143,(R Z5659 u48 48),Z2143,Z2143⟩,⟨Z3110,(R Z6282 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z694,(R Z4420 u126 126),(R Z7058 u74 74),Z694⟩,⟨Z1494,(R Z5224 u84 84),(R Z7769 u104 104),Z1494⟩,⟨Z2354,(R Z5838 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3299 127),Z6496,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z934,(R Z4678 u48 48),(R Z7195 u104 104),Z934⟩,⟨Z1712,(R Z5327 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2576 113),(R Z6003 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3582,(R Z6635 u104 104),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R (R Z6644 u104 104) u116 116),(R u1 Z15 1)⟩,⟨Z941,(R Z4694 u48 48),Z7201,Z941⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5337 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2610 49),Z6010,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z6786 u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4887 u106 106),(R Z7355 u104 104),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1942,(R (R Z5490 u48 48) u106 106),Z1942,Z1942⟩,⟨(R u113 Z2940 113),(R Z6150 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4190 u84 84) u86 86),Z6927,(R u1 Z415 1)⟩,⟨Z1355,(R Z5137 u126 126),Z7655,Z1355⟩,⟨Z2148,(R (R Z5689 u48 48) u106 106),Z2148,Z2148⟩,⟨(R Z3121 u116 116),Z6306,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z706,(R Z4444 u106 106),(R Z7096 u74 74),Z706⟩,⟨Z1500,(R Z5230 u84 84),(R Z7778 u104 104),Z1500⟩,⟨Z2366,(R Z5844 u106 106),Z2366,Z2366⟩,⟨Z3321,Z6510,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z6686,(R u65 Z34 65)⟩,⟨Z986,Z4759,Z7238,Z986⟩,⟨(R u36 Z1823 36),(R Z5365 u86 86),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2718 49),Z6042,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z272,Z3866,Z6834,Z272⟩,⟨Z1268,(R Z5062 u84 84),(R Z7427 u104 104),Z1268⟩,⟨Z1977,(R Z5541 u126 126),Z1977,Z1977⟩,⟨Z2984,Z6188,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z524 15),(R Z4246 u84 84),(R Z6979 u116 116),(R u15 Z524 15)⟩,⟨Z1394,Z5166,(R Z7694 u116 116),Z1394⟩,⟨Z2219,(R Z5735 u106 106),Z2219,Z2219⟩,⟨(R Z3198 u54 54),Z6404,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z737 15),Z4496,(R Z7128 u74 74),(R u15 Z737 15)⟩,⟨Z1516,(R (R Z5251 u84 84) u106 106),(R Z7826 u104 104),Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5860,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R Z6542 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z6722,(R u65 Z68 65)⟩,⟨Z1063,(R Z4786 u86 86),(R Z7262 u116 116),Z1063⟩,⟨(R u36 Z1843 36),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6082,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3946 u106 106),(R Z6864 u104 104),(R u15 Z309 15)⟩,⟨Z1298,(R (R Z5081 u86 86) u106 106),(R Z7473 u104 104),Z1298⟩,⟨(R u36 Z2031 36),(R Z5581 u48 48),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z3045 127),Z6218,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R Z4300 u48 48) u86 86),Z7004,(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨Z1421,(R (R Z5189 u48 48) u126 126),(R Z7731 u116 116),Z1421⟩,⟨Z2274,(R Z5797 u106 106),Z2274,Z2274⟩,⟨(R u63 Z3247 63),(R Z6438 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4544,(R (R Z7154 u74 74) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5288 u48 48) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z5931,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,Z6567,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R Z6757 u104 104),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z4842 u106 106),Z7296,(R Z1153 u24 24)⟩,⟨Z1912,Z5419,Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z6124 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,(R Z4126 u86 86),Z6902,Z366⟩,⟨Z1321,Z5109,(R Z7617 u104 104),Z1321⟩,⟨Z2121,(R Z5628 u48 48),Z2121,Z2121⟩,⟨Z3091,Z6260,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z659 79),(R Z4356 u48 48),(R Z7041 u74 74),(R u79 Z659 79)⟩,⟨Z1473,(R (R (R Z5207 u84 84) u86 86) u126 126),(R Z7753 u104 104),Z1473⟩,⟨Z2338,Z5823,Z2338,Z2338⟩,⟨Z3264,Z6474,Z3264,Z3264⟩⟩,⟨⟨Z889,(R Z4636 u48 48),Z7178,Z889⟩,⟨(R u88 Z1650 88),(R (R Z5308 u48 48) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2541,Z5986,Z2541,Z2541⟩,⟨Z3540,Z6608,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z6656,(R u65 Z21 65)⟩,⟨(R Z965 u84 84),(R Z4708 u126 126),(R Z7220 u104 104),(R Z965 u84 84)⟩,⟨Z1808,(R Z5341 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6016,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R Z6815 u116 116),(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4893 u126 126),Z7361,(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z1950 u54 54),(R Z5495 u48 48),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2952 113),(R Z6156 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4200 u84 84),Z6934,(R u65 Z449 65)⟩,⟨Z1370,(R Z5144 u48 48),(R Z7669 u104 104),Z1370⟩,⟨Z2152,(R Z5697 u126 126),Z2152,Z2152⟩,⟨(R u63 Z3127 63),Z6314,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4462,(R (R Z7104 u74 74) u116 116),(R (R Z719 u74 74) u80 80)⟩,⟨Z1504,(R (R Z5234 u84 84) u126 126),Z7786,Z1504⟩,⟨Z2376,(R (R Z5848 u48 48) u106 106),Z2376,Z2376⟩,⟨Z3357,Z6520,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z6692 u116 116),(R u1 Z38 1)⟩,⟨(R Z996 u24 24),(R (R Z4768 u84 84) u86 86),Z7244,(R Z996 u24 24)⟩,⟨(R u36 Z1827 36),(R Z5370 u86 86),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6060,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z284,Z3875,Z6842,Z284⟩,⟨Z1285,(R Z5067 u84 84),(R Z7437 u104 104),Z1285⟩,⟨Z1993,(R Z5562 u48 48),Z1993,Z1993⟩,⟨Z2995,Z6195,Z2995,Z2995⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4258 u86 86),Z6987,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R Z5173 u106 106),(R Z7702 u116 116),Z1399⟩,⟨Z2230,(R Z5739 u48 48),Z2230,Z2230⟩,⟨(R Z3202 u54 54),Z6411,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4512 u126 126),(R Z7132 u74 74),(R u79 Z748 79)⟩,⟨Z1520,(R (R Z5257 u84 84) u126 126),Z7833,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5865 u48 48) u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,Z6547,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R Z6736 u74 74),(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),(R (R Z4792 u86 86) u106 106),(R Z7274 u104 104),(R Z1071 u86 86)⟩,⟨Z1881,(R (R Z5404 u48 48) u86 86),Z1881,Z1881⟩,⟨(R u63 Z2814 63),(R Z6090 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3990,(R Z6871 u116 116),(R u15 Z320 15)⟩,⟨Z1302,(R Z5085 u86 86),(R Z7571 u104 104),Z1302⟩,⟨(R u36 Z2037 36),(R Z5586 u126 126),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3056 127),Z6230,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4314,(R Z7013 u116 116),Z618⟩,⟨Z1427,(R (R Z5194 u84 84) u86 86),Z7737,Z1427⟩,⟨(R (R Z2289 u100 100) u106 106),Z5802,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3251 127),Z6448,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4552 u126 126),(R Z7159 u74 74),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5295 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z5958 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R Z6576 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3756,Z6763,(R Z162 u12 12)⟩,⟨(R u88 Z1159 88),(R Z4858 u126 126),Z7320,(R u88 Z1159 88)⟩,⟨Z1922,(R Z5436 u106 106),Z1922,Z1922⟩,⟨(R Z2880 u54 54),(R Z6130 u74 74),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z377 u24 24),Z4142,Z6907,(R Z377 u24 24)⟩,⟨Z1329,Z5113,(R Z7636 u104 104),Z1329⟩,⟨(R Z2134 u106 106),(R (R Z5637 u106 106) u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3095,(R Z6268 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z677,(R Z4368 u126 126),(R Z7047 u74 74),Z677⟩,⟨Z1481,(R Z5211 u84 84),Z7758,Z1481⟩,⟨Z2342,(R Z5827 u126 126),Z2342,Z2342⟩,⟨(R u63 Z3269 63),Z6480,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z914 u84 84),(R Z4656 u106 106),Z7183,(R Z914 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5312 u84 84) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z5992,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3561,(R Z6619 u116 116),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R Z6664 u116 116),(R u65 Z25 65)⟩,⟨Z972,(R Z4716 u48 48),Z7227,Z972⟩,⟨(R Z1813 u100 100),(R Z5349 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2661 36),Z6026,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z250,Z3854,Z6820,Z250⟩,⟨Z1248,(R Z4899 u48 48),(R Z7385 u116 116),Z1248⟩,⟨(R u118 Z1958 118),(R Z5514 u106 106),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2958 113),(R Z6166 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z478,(R Z4210 u84 84),Z6941,Z478⟩,⟨Z1381,(R Z5158 u106 106),Z7677,Z1381⟩,⟨Z2156,(R Z5721 u48 48),Z2156,Z2156⟩,⟨(R u63 Z3140 63),Z6326,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4472,(R (R Z7111 u74 74) u104 104),(R u15 Z726 15)⟩,⟨Z1508,(R Z5239 u84 84),(R Z7797 u104 104),Z1508⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z5852 u106 106) u126 126),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3378,Z6532,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R Z6708 u116 116),(R u1 Z42 1)⟩,⟨Z1032,(R Z4772 u84 84),Z7249,Z1032⟩,⟨(R u36 Z1831 36),(R (R Z5386 u48 48) u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2743 113),Z6066,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3879,Z6847,(R Z294 u86 86)⟩,⟨Z1290,(R (R Z5072 u84 84) u126 126),Z7444,Z1290⟩,⟨Z2016,(R (R Z5568 u48 48) u106 106),Z2016,Z2016⟩,⟨(R (R Z3014 u106 106) u126 126),Z6204,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4266 u86 86),Z6993,(R u79 Z555 79)⟩,⟨Z1407,(R (R Z5177 u106 106) u126 126),(R (R Z7715 u104 104) u116 116),Z1407⟩,⟨Z2238,(R Z5748 u48 48),Z2238,Z2238⟩,⟨(R u63 Z3234 63),Z6420,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4528 u106 106),(R (R Z7138 u74 74) u104 104),(R u79 Z752 79)⟩,⟨Z1538,(R Z5265 u84 84),Z7845,Z1538⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z5871 u48 48) u126 126),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3456,Z6552,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R Z6745 u74 74) u116 116),(R u65 Z115 65)⟩,⟨Z1081,(R Z4806 u106 106),Z7282,Z1081⟩,⟨Z1896,(R Z5409 u86 86),Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R Z6102 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4008,(R Z6882 u116 116),(R u79 Z335 79)⟩,⟨Z1306,Z5090,Z7584,Z1306⟩,⟨(R u36 Z2049 36),(R Z5597 u126 126),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3063 127),Z6244,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4326,(R (R Z7019 u104 104) u116 116),(R u15 Z634 15)⟩,⟨(R u76 Z1436 76),(R (R Z5199 u84 84) u86 86),Z7742,(R u76 Z1436 76)⟩,⟨Z2318,(R Z5807 u48 48),Z2318,Z2318⟩,⟨(R u127 Z3255 127),Z6455,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,(R Z4606 u48 48),(R Z7166 u74 74),Z864⟩,⟨Z1606,(R (R Z5299 u48 48) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z5964,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3514,Z6588,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R Z6772 u104 104),Z194⟩,⟨Z1167,Z4877,(R Z7336 u104 104),Z1167⟩,⟨Z1926,(R Z5457 u106 106),Z1926,Z1926⟩,⟨(R Z2884 u24 24),(R Z6136 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4164 u106 106),Z6913,(R u88 Z382 88)⟩,⟨(R Z1337 u74 74),Z5118,Z7642,(R Z1337 u74 74)⟩,⟨Z2140,(R Z5643 u48 48),Z2140,Z2140⟩,⟨Z3101,Z6276,Z3101,Z3101⟩⟩,⟨⟨Z690,(R Z4406 u48 48),(R Z7052 u74 74),Z690⟩,⟨Z1491,(R (R Z5221 u84 84) u126 126),(R Z7763 u116 116),Z1491⟩,⟨Z2347,(R Z5833 u48 48),Z2347,Z2347⟩,⟨(R u127 Z3296 127),Z6490,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z923,(R Z4668 u106 106),Z7190,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5316 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5999,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3575,(R Z6630 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,Z6676,(R u65 Z29 65)⟩,⟨Z979,(R Z4732 u126 126),Z7233,Z979⟩,⟨(R u36 Z1819 36),(R (R Z5359 u48 48) u86 86),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2667 36),Z6034,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z263,Z3861,(R Z6826 u116 116),Z263⟩,⟨Z1262,(R Z5058 u84 84),(R Z7396 u116 116),Z1262⟩,⟨Z1968,Z5530,Z1968,Z1968⟩,⟨Z2976,Z6174,Z2976,Z2976⟩⟩,⟨⟨(R Z483 u12 12),(R Z4234 u84 84),(R Z6964 u104 104),(R Z483 u12 12)⟩,⟨Z1389,Z5162,(R Z7686 u116 116),Z1389⟩,⟨Z2212,(R Z5728 u48 48),Z2212,Z2212⟩,⟨(R u127 Z3165 127),(R Z6338 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4484,(R (R Z7121 u74 74) u104 104),(R u15 Z731 15)⟩,⟨Z1512,(R Z5244 u84 84),(R Z7819 u104 104),Z1512⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z5856 u126 126),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3394,Z6538,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,Z6716,(R u65 Z62 65)⟩,⟨Z1045,(R Z4781 u84 84),(R Z7254 u116 116),Z1045⟩,⟨(R u36 Z1835 36),(R (R Z5393 u48 48) u86 86),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u118 Z2791 118),(R Z6074 u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R Z298 u86 86),Z3883,Z6852,(R Z298 u86 86)⟩,⟨Z1294,(R Z5076 u86 86),(R Z7458 u116 116),Z1294⟩,⟨(R Z2025 u104 104),(R Z5573 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z6210,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z600 76),(R Z4280 u86 86),Z6997,(R u76 Z600 76)⟩,⟨Z1416,(R Z5182 u126 126),(R Z7724 u116 116),Z1416⟩,⟨(R u36 Z2244 36),(R Z5789 u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3239 63),Z6430,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z4538 u48 48),(R (R Z7145 u74 74) u104 104),(R (R u79 Z757 79) u80 80)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5281 u48 48) u84 84),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2511 49),Z5903,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3464,(R Z6558 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z6752,(R u65 Z126 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4823,Z7289,(R (R Z1102 u24 24) u54 54)⟩,⟨Z1901,(R Z5415 u86 86),Z1901,Z1901⟩,⟨(R u127 Z2841 127),(R Z6110 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4034 u48 48),(R (R Z6894 u74 74) u104 104),(R u79 Z344 79)⟩,⟨Z1315,Z5103,(R Z7594 u116 116),Z1315⟩,⟨Z2105,Z5606,Z2105,Z2105⟩,⟨Z3085,Z6254,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),(R Z4343 u106 106),(R Z7031 u116 116),(R u79 Z648 79)⟩,⟨Z1452,(R (R Z5203 u84 84) u86 86),(R Z7748 u104 104),Z1452⟩,⟨Z2328,(R Z5817 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3259 127),Z6464,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z885,(R Z4624 u106 106),Z7173,Z885⟩,⟨(R Z1630 u24 24),(R (R Z5303 u48 48) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2536 113),Z5978,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3528,Z6600,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z218,Z3823,Z6778,Z218⟩,⟨(R u88 Z1217 88),(R Z4883 u106 106),Z7342,(R u88 Z1217 88)⟩,⟨Z1933,(R Z5474 u106 106),Z1933,Z1933⟩,⟨Z2912,(R (R Z6143 u74 74) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z4176 u48 48),Z6920,Z406⟩,⟨Z1341,Z5127,Z7647,Z1341⟩,⟨Z2144,Z5661,Z2144,Z2144⟩,⟨Z3113,(R Z6283 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z695,Z4422,(R Z7062 u74 74),Z695⟩,⟨Z1495,(R Z5226 u84 84),Z7770,Z1495⟩,⟨Z2355,(R (R Z5839 u48 48) u106 106),Z2355,Z2355⟩,⟨(R u127 Z3300 127),Z6500,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z935,(R Z4680 u48 48),Z7196,Z935⟩,⟨(R u36 Z1723 36),(R Z5328 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2577 113),(R Z6004 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3585,(R Z6639 u104 104),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z6650 u104 104),(R u1 Z18 1)⟩,⟨Z961,(R Z4696 u48 48),Z7215,Z961⟩,⟨(R Z1763 u106 106),(R Z5338 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),Z6011,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z6790 u116 116),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4888 u106 106) u126 126),Z7356,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z1945 u54 54),(R Z5491 u106 106),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2943 113),(R Z6152 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4191 u84 84) u86 86),(R Z6929 u116 116),(R u1 Z426 1)⟩,⟨Z1364,Z5139,(R Z7657 u116 116),Z1364⟩,⟨Z2149,(R Z5690 u106 106),Z2149,Z2149⟩,⟨(R Z3122 u116 116),Z6308,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z707,Z4450,(R Z7097 u74 74),Z707⟩,⟨Z1501,(R (R Z5231 u48 48) u84 84),(R (R Z7779 u104 104) u116 116),Z1501⟩,⟨Z2367,(R Z5845 u106 106),Z2367,Z2367⟩,⟨Z3324,Z6512,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3654,Z6688,Z35⟩,⟨Z990,(R Z4761 u106 106),Z7239,Z990⟩,⟨(R u36 Z1824 36),(R (R Z5366 u86 86) u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2719 49),Z6050,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3868,(R Z6836 u116 116),Z275⟩,⟨Z1280,(R Z5064 u84 84),(R Z7431 u116 116),Z1280⟩,⟨Z1978,(R Z5552 u106 106),Z1978,Z1978⟩,⟨Z2987,Z6190,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4250 u84 84) u126 126),Z6981,(R u15 Z531 15)⟩,⟨Z1395,Z5167,Z7696,Z1395⟩,⟨Z2223,(R Z5736 u106 106),Z2223,Z2223⟩,⟨(R Z3199 u54 54),Z6406,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4498 u48 48),(R Z7129 u74 74),(R u15 Z739 15)⟩,⟨Z1517,(R (R Z5254 u48 48) u84 84),(R (R Z7827 u104 104) u116 116),Z1517⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5861 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3415,(R Z6543 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,(R Z6724 u104 104),(R u65 Z71 65)⟩,⟨Z1064,(R Z4787 u86 86),(R Z7265 u104 104),Z1064⟩,⟨(R u36 Z1844 36),(R (R Z5400 u86 86) u106 106),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6084,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z314 15),Z3978,(R Z6865 u104 104),(R u15 Z314 15)⟩,⟨Z1299,(R Z5082 u86 86),(R Z7476 u116 116),Z1299⟩,⟨Z2033,(R Z5582 u48 48),Z2033,Z2033⟩,⟨(R u127 Z3049 127),Z6220,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),(R Z4306 u86 86),(R Z7006 u116 116),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R u76 Z1423 76),Z5190,(R Z7734 u104 104),(R u76 Z1423 76)⟩,⟨(R u76 Z2275 76),(R (R Z5798 u48 48) u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3248 127),(R Z6439 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4546,(R (R (R Z7155 u74 74) u104 104) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5292 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z5939,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,Z6568,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3742,Z6759,Z139⟩,⟨(R Z1154 u24 24),(R Z4845 u48 48),Z7302,(R Z1154 u24 24)⟩,⟨Z1918,Z5420,Z1918,Z1918⟩,⟨(R u127 Z2852 127),(R Z6126 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4130,Z6904,(R Z374 u24 24)⟩,⟨Z1323,Z5110,Z7626,Z1323⟩,⟨(R Z2130 u106 106),(R (R Z5634 u48 48) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3092,Z6262,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z660 79),Z4358,(R Z7042 u74 74),(R u79 Z660 79)⟩,⟨Z1478,(R Z5208 u84 84),Z7754,Z1478⟩,⟨Z2339,(R Z5824 u48 48),Z2339,Z2339⟩,⟨(R u63 Z3265 63),Z6475,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4644,Z7179,(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1655 u80 80),(R (R (R Z5309 u48 48) u84 84) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2543 49),Z5988,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3543,Z6610,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z6659,(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z4710 u48 48),Z7222,(R Z966 u84 84)⟩,⟨Z1809,(R Z5343 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z6018 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,Z6817,(R u65 Z239 65)⟩,⟨Z1235,(R Z4894 u48 48),(R Z7367 u116 116),Z1235⟩,⟨Z1955,(R Z5504 u48 48),Z1955,Z1955⟩,⟨(R u113 Z2953 113),(R (R Z6158 u74 74) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4202 u84 84),Z6935,(R u65 Z450 65)⟩,⟨Z1371,Z5146,(R (R Z7670 u104 104) u116 116),Z1371⟩,⟨Z2153,(R Z5698 u48 48),Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z6316,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4466 u126 126),(R Z7106 u74 74),(R (R Z720 u74 74) u80 80)⟩,⟨Z1505,(R Z5235 u84 84),(R Z7788 u116 116),Z1505⟩,⟨Z2378,(R (R (R Z5849 u48 48) u106 106) u126 126),Z2378,Z2378⟩,⟨Z3366,(R Z6522 u116 116),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,Z6700,(R u1 Z39 1)⟩,⟨Z1023,(R Z4769 u84 84),(R Z7245 u116 116),Z1023⟩,⟨(R u36 Z1828 36),(R Z5371 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6062,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z286,Z3876,Z6843,Z286⟩,⟨Z1286,(R (R Z5069 u48 48) u84 84),Z7439,Z1286⟩,⟨Z2001,Z5563,Z2001,Z2001⟩,⟨Z3006,Z6196,Z3006,Z3006⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4259 u86 86),Z6988,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,(R (R Z5174 u48 48) u106 106),Z7708,Z1401⟩,⟨Z2235,(R Z5742 u126 126),Z2235,Z2235⟩,⟨(R Z3203 u54 54),Z6412,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z749 79),Z4520,(R Z7133 u74 74),(R u79 Z749 79)⟩,⟨Z1527,(R Z5259 u84 84),Z7836,Z1527⟩,⟨Z2492,Z5866,Z2492,Z2492⟩,⟨Z3451,Z6548,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z6738 u74 74),(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R (R Z4795 u48 48) u86 86),(R (R Z7275 u104 104) u116 116),(R Z1072 u86 86)⟩,⟨Z1885,(R Z5405 u86 86),Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6091 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3998,Z6873,(R u79 Z328 79)⟩,⟨Z1303,(R Z5086 u86 86),Z7573,Z1303⟩,⟨Z2040,Z5587,Z2040,Z2040⟩,⟨(R u127 Z3057 127),Z6232,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4316,(R Z7016 u104 104),(R u15 Z621 15)⟩,⟨(R u76 Z1430 76),(R (R Z5195 u84 84) u86 86),(R Z7738 u116 116),(R u76 Z1430 76)⟩,⟨Z2295,(R Z5803 u48 48),Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z6450,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4596 u106 106),(R (R Z7160 u74 74) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5296 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z5959 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3509,Z6580,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3763,Z6764,(R u76 Z172 76)⟩,⟨(R u88 Z1161 88),(R Z4869 u106 106),(R Z7325 u104 104),(R u88 Z1161 88)⟩,⟨Z1923,(R Z5439 u48 48),Z1923,Z1923⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6131 u74 74),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z378 u24 24),Z4146,Z6909,(R Z378 u24 24)⟩,⟨Z1332,(R Z5114 u126 126),Z7637,Z1332⟩,⟨Z2135,Z5638,Z2135,Z2135⟩,⟨Z3096,Z6270,Z3096,Z3096⟩⟩,⟨⟨Z683,Z4372,(R Z7048 u74 74),Z683⟩,⟨Z1482,(R (R Z5215 u84 84) u106 106),Z7759,Z1482⟩,⟨Z2343,(R Z5828 u48 48),Z2343,Z2343⟩,⟨(R u63 Z3271 63),(R Z6482 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4658 u48 48) u106 106),Z7184,(R Z915 u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5313 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z5994,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3566,(R Z6620 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z6670,(R u65 Z26 65)⟩,⟨Z973,(R (R Z4718 u48 48) u126 126),Z7228,Z973⟩,⟨(R Z1814 u100 100),(R Z5350 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2664 36),Z6027,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z259,Z3858,(R Z6822 u104 104),Z259⟩,⟨Z1256,(R (R Z4900 u48 48) u126 126),Z7387,Z1256⟩,⟨Z1959,Z5519,Z1959,Z1959⟩,⟨Z2961,(R Z6168 u74 74),Z2961,Z2961⟩⟩,⟨⟨(R Z480 u12 12),(R Z4212 u84 84),Z6942,(R Z480 u12 12)⟩,⟨Z1382,Z5159,(R Z7679 u116 116),Z1382⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6330,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4478,(R Z7112 u74 74),(R u15 Z727 15)⟩,⟨Z1509,(R (R Z5240 u84 84) u106 106),(R Z7799 u104 104),Z1509⟩,⟨(R Z2396 u106 106),(R Z5853 u48 48),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3380,Z6534,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R Z6713 u74 74),(R u1 Z43 1)⟩,⟨Z1037,(R Z4775 u84 84),(R Z7250 u104 104),Z1037⟩,⟨(R u36 Z1832 36),(R Z5387 u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2744 113),Z6068,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z295,Z3880,(R Z6849 u104 104),Z295⟩,⟨Z1291,(R Z5073 u86 86),(R Z7446 u104 104),Z1291⟩,⟨Z2019,(R Z5569 u106 106),Z2019,Z2019⟩,⟨(R Z3015 u106 106),(R Z6206 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4267 u86 86),(R Z6994 u104 104),(R u79 Z556 79)⟩,⟨Z1409,Z5178,(R Z7717 u104 104),Z1409⟩,⟨Z2240,(R (R Z5749 u48 48) u126 126),Z2240,Z2240⟩,⟨(R u63 Z3235 63),(R Z6422 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4532,(R Z7139 u74 74),(R u79 Z753 79)⟩,⟨(R Z1547 u86 86),(R Z5266 u84 84),(R Z7850 u116 116),(R Z1547 u86 86)⟩,⟨(R (R Z2505 u80 80) u104 104),Z5879,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3458,Z6554,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R Z6747 u74 74),(R u65 Z116 65)⟩,⟨Z1082,Z4818,(R Z7284 u116 116),Z1082⟩,⟨Z1897,(R (R Z5412 u48 48) u86 86),Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R Z6104 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4024 u106 106),(R Z6884 u74 74),(R u79 Z340 79)⟩,⟨Z1307,Z5093,(R Z7585 u116 116),Z1307⟩,⟨Z2083,Z5599,Z2083,Z2083⟩,⟨Z3068,Z6246,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),Z4328,(R Z7021 u104 104),(R u79 Z645 79)⟩,⟨(R u76 Z1439 76),(R (R Z5200 u84 84) u86 86),Z7744,(R u76 Z1439 76)⟩,⟨Z2319,(R Z5811 u48 48),Z2319,Z2319⟩,⟨(R u127 Z3256 127),Z6456,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z875,(R Z4608 u48 48),(R (R Z7167 u74 74) u116 116),Z875⟩,⟨(R Z1627 u24 24),(R Z5300 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2533 113),Z5966,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3515,(R Z6590 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3793,Z6774,(R u1 Z200 1)⟩,⟨Z1171,Z4878,Z7338,Z1171⟩,⟨Z1928,(R Z5460 u48 48),Z1928,Z1928⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z6138 u74 74),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z385 88),Z4170,(R Z6914 u116 116),(R u88 Z385 88)⟩,⟨(R Z1338 u74 74),(R Z5120 u106 106),Z7643,(R Z1338 u74 74)⟩,⟨Z2141,(R Z5648 u48 48),Z2141,Z2141⟩,⟨Z3107,Z6278,Z3107,Z3107⟩⟩,⟨⟨Z691,(R Z4408 u48 48),(R Z7053 u74 74),Z691⟩,⟨Z1492,(R Z5222 u84 84),Z7765,Z1492⟩,⟨Z2348,(R (R Z5834 u48 48) u126 126),Z2348,Z2348⟩,⟨(R u127 Z3297 127),Z6492,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z925,(R (R Z4672 u106 106) u126 126),Z7191,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5320 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6000,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3578,(R Z6631 u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,(R Z6678 u116 116),(R u65 Z30 65)⟩,⟨Z980,(R Z4751 u84 84),Z7234,Z980⟩,⟨(R u36 Z1820 36),(R Z5360 u86 86),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2669,Z6036,Z2669,Z2669⟩⟩,⟨⟨Z267,Z3862,Z6829,Z267⟩,⟨Z1264,(R Z5059 u84 84),Z7411,Z1264⟩,⟨(R u118 Z1969 118),(R Z5531 u126 126),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2977,Z6182,Z2977,Z2977⟩⟩,⟨⟨Z484,(R (R Z4238 u48 48) u84 84),(R Z6968 u116 116),Z484⟩,⟨Z1390,Z5163,Z7688,Z1390⟩,⟨Z2214,(R Z5732 u106 106),Z2214,Z2214⟩,⟨(R u127 Z3166 127),(R Z6339 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4486 u106 106),(R Z7123 u74 74),(R u15 Z732 15)⟩,⟨Z1513,(R Z5245 u84 84),(R (R Z7820 u104 104) u116 116),Z1513⟩,⟨Z2401,(R Z5857 u48 48),Z2401,Z2401⟩,⟨Z3395,Z6539,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,Z6719,(R u65 Z64 65)⟩,⟨Z1046,(R Z4782 u84 84),Z7256,Z1046⟩,⟨(R u36 Z1836 36),(R Z5394 u86 86),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z6075 u104 104),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R Z299 u86 86),Z3885,(R Z6853 u116 116),(R Z299 u86 86)⟩,⟨Z1295,(R Z5077 u86 86),(R Z7468 u104 104),Z1295⟩,⟨(R Z2027 u104 104),Z5575,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),Z6212,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4286 u86 86) u106 106),(R Z6998 u116 116),(R u76 Z601 76)⟩,⟨(R Z1417 u12 12),(R Z5183 u48 48),Z7726,(R Z1417 u12 12)⟩,⟨Z2245,Z5790,Z2245,Z2245⟩,⟨(R u63 Z3241 63),Z6432,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4539 u48 48),(R Z7146 u74 74),(R u15 Z760 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5283 u84 84),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2514 49),Z5907,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R Z6559 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,Z6753,(R u65 Z127 65)⟩,⟨Z1129,Z4824,(R Z7291 u116 116),Z1129⟩,⟨Z1905,(R (R Z5416 u86 86) u126 126),Z1905,Z1905⟩,⟨(R u127 Z2846 127),(R Z6118 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4046 u126 126),(R Z6895 u74 74),(R u79 Z346 79)⟩,⟨Z1316,Z5104,Z7596,Z1316⟩,⟨Z2107,(R Z5607 u126 126),Z2107,Z2107⟩,⟨Z3086,Z6255,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R Z4344 u106 106),(R Z7035 u116 116),(R u79 Z656 79)⟩,⟨Z1465,(R (R (R Z5204 u48 48) u84 84) u86 86),(R Z7749 u104 104),Z1465⟩,⟨Z2329,(R (R Z5819 u48 48) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3260 127),(R Z6466 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z886,Z4628,Z7175,Z886⟩,⟨(R Z1631 u24 24),(R Z5304 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2537 113),Z5980,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,(R Z6602 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,Z6781,(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R Z4884 u106 106),(R Z7346 u104 104),(R u88 Z1218 88)⟩,⟨Z1935,(R Z5481 u106 106),Z1935,Z1935⟩,⟨(R u49 Z2920 49),(R (R Z6144 u74 74) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4178,Z6921,(R u1 Z408 1)⟩,⟨Z1343,Z5129,(R Z7649 u116 116),Z1343⟩,⟨Z2145,(R Z5662 u126 126),Z2145,Z2145⟩,⟨Z3116,(R Z6284 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z696,Z4426,(R (R Z7065 u74 74) u116 116),Z696⟩,⟨Z1496,(R Z5227 u84 84),Z7775,Z1496⟩,⟨Z2356,(R Z5840 u106 106),Z2356,Z2356⟩,⟨(R Z3316 u126 126),Z6504,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z937,Z4684,Z7197,Z937⟩,⟨Z1737,(R Z5329 u86 86),Z1737,Z1737⟩,⟨Z2594,Z6006,Z2594,Z2594⟩,⟨Z3586,(R Z6640 u104 104),Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37213 ok37213)
