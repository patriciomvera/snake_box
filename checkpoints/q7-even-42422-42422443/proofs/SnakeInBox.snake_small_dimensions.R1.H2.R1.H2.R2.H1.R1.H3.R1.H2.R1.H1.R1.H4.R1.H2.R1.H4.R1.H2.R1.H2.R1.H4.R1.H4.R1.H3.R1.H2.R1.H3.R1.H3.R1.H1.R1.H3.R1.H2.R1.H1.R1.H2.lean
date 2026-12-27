import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 945832893064970252) (lf 57349)) (node (lf 303139) (lf 119859854393428) (lf 891816085010481208) (lf 303139)) (node (lf 1646665) (lf 136347495596076) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1004411578487455764) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3195219) (lf 801722100888141844) (lf 13624500363)) (node (lf 12953444497) (lf 9150449830861283524624) (lf 9003074072938827055186) (lf 12953444497)) (node (lf 7583948817) (lf 837769591886659638) (lf 7583948817) (lf 7583948817)) (node (lf 16577880275) (lf 105015977410598) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 3506559) (lf 3758407716) (lf 14161240211)) (node (lf 31339772698647) (lf 12885426200) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 138551351017536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200461528) (lf 111063492804664) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 85835946946058649289785356) (lf 131952334995500) (lf 1098976173398310950) (lf 85835946946058649289785356)) (node (lf 106115557187765) (lf 963856087936237596) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827031) (lf 120959097626716) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 1098989372571549770) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3162419) (lf 7305676342096147333132) (lf 1204363)) (node (lf 10847144912193109418018) (lf 1135026965952036954) (lf 1062964968028782648) (lf 10847144912193109418018)) (node (lf 12175328519692063703115) (lf 102266258800686) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 110016382146554406048989228) (lf 1062954525352886292) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017453136398098436) (lf 3178845) (lf 6567806583544469602324) (lf 81000834017453136398098436)) (node (lf 92487031301390908245950482) (lf 138548129792016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668838203410) (lf 1080963973643862070) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 112434528969722038816768052) (lf 134148203995174) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99516339626131) (lf 10939924496) (lf 1062942977795899428) (lf 99516339626131)) (node (lf 35737953542169) (lf 688152) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564376776) (lf 981897974504865868) (lf 14564376776) (lf 14564376776)) (node (lf 2072701) (lf 134155384815672) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 13087703092) (lf 1098999263142838310) (lf 121506840682637)) (node (lf 1564735) (lf 864790088797028396) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 860285394758287372) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1099000918718709842) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3522875) (lf 972854491232010252) (lf 1105927)) (node (lf 129205167022219) (lf 79170474541072) (lf 945859282820808764) (lf 129205167022219)) (node (lf 6241755211) (lf 100067638165556) (lf 6241755211) (lf 6241755211)) (node (lf 16175194347) (lf 108864469516324) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3309933) (lf 972858889278521364) (lf 5301985295)) (node (lf 31339638579237) (lf 5637505048) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995624981) (lf 9150449853951027707962) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 990896932791222314) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 1335320) (lf 134148203675684) (lf 14429905047)) (node (lf 103916399583387) (lf 10469343260) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 131955220676686) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180253) (lf 1062954528037240892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 12483584058) (lf 846770195413827626) (lf 221199)) (node (lf 17248559293) (lf 1116992771199516716) (lf 17248559293) (lf 17248559293)) (node (lf 958565) (lf 972882532268441612) (lf 958565) (lf 958565)) (node (lf 3260685) (lf 1062970465587028060) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646737) (lf 3162439) (lf 7969903243938975268876) (lf 1646737)) (node (lf 11068532865973856059428) (lf 7084360451406527102992) (lf 9003002008747719229510) (lf 11068532865973856059428)) (node (lf 5302214727) (lf 98961684267060) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 6980100132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715085) (lf 3424633) (lf 9002920916466635718676) (lf 10805715085)) (node (lf 64325524299813) (lf 837769590141796376) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215151174) (lf 109964048269376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440295481) (lf 1004418177570586674) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107389979) (lf 1116982328255512604) (lf 1098993765584617508) (lf 6107389979)) (node (lf 33539064438813) (lf 9150404801462079504412) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718491165) (lf 136354072559706) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872510601273245884) (lf 122608834904134) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564823) (lf 13423370312) (lf 1098976173398360114) (lf 1564823)) (node (lf 12027736550504854519879) (lf 963880277192015916) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66528037642313) (lf 81370236092436) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 6272559594774731063308) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 90119) (lf 3211559) (lf 1062926485121433612) (lf 90119)) (node (lf 1400995) (lf 131954482479188) (lf 990895278289027128) (lf 1400995)) (node (lf 7047028807) (lf 14630469676) (lf 7047028807) (lf 7047028807)) (node (lf 16846250187) (lf 945860935041040404) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3342675) (lf 972858889278357524) (lf 15944059559941)) (node (lf 1974417) (lf 963849490866470928) (lf 1062968266563846232) (lf 1974417)) (node (lf 7583899665) (lf 7379562420672666271798) (lf 7583899665) (lf 7583899665)) (node (lf 16309182643) (lf 111063492804646) (lf 16309182643) (lf 16309182643))) (node (node (lf 29138736029715) (lf 89619861700624) (lf 118753161691172) (lf 29138736029715)) (node (lf 93696104730989123407757334) (lf 13422362648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603545) (lf 13422395464) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255332443) (lf 118760074313784) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663780156267462668) (lf 138551552344108) (lf 129749620293670) (lf 85837127663780156267462668)) (node (lf 139100906021045) (lf 113260167282716) (lf 139100906021045) (lf 139100906021045)) (node (lf 942181) (lf 134153237332063) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 972892974609006674) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3309875) (lf 8117333081340843999244) (lf 1597587)) (node (lf 1400875) (lf 16644595832) (lf 1062968266563715128) (lf 1400875)) (node (lf 12175328519692063694858) (lf 113261375242286) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 139104396091627) (lf 1098959680724262932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 702640716170477700) (lf 3514795) (lf 9002776801278559600660) (lf 702640716170477700)) (node (lf 133602945179827) (lf 819740897712504856) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361344659) (lf 12214501430) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641320629) (lf 1004400584847409194) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966516703378) (lf 1134996725959720976) (lf 972875381952888868) (lf 98966516703378)) (node (lf 11511308769138242404404) (lf 1135026961187029016) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16644776136) (lf 688204) (lf 16644776136) (lf 16644776136)) (node (lf 68727329366077) (lf 909830485197799484) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730837) (lf 1135014320561684532) (lf 8707664936990316838954) (lf 121508719730837)) (node (lf 516143) (lf 98961684070444) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 860290892316508172) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 118754235899992) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 1098955282677432332) (lf 4765048839)) (node (lf 1053944578863022218) (lf 7084252365015470014480) (lf 972880880585080892) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 837768492375031860) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 111057050353700) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3457393) (lf 1098959680723943444) (lf 11745222795)) (node (lf 33538661834773) (lf 138546786959384) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241853525) (lf 1135009369000869946) (lf 6241853525) (lf 6241853525)) (node (lf 16712130803) (lf 122606955855914) (lf 16712130803) (lf 16712130803))) (node (node (lf 48932092846101) (lf 810737553593761820) (lf 990895278289027108) (lf 48932092846101)) (node (lf 9224227824150620029098) (lf 783712102170083356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 14362001492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 1099000917242314812) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778255) (lf 1135009371618508858) (lf 8117477213021594533930) (lf 778255)) (node (lf 1728707) (lf 12482723884) (lf 1728707) (lf 1728707)) (node (lf 16376496357) (lf 990868890211549196) (lf 16376496357) (lf 16376496357)) (node (lf 3408145) (lf 1099000919389798492) (lf 3408145) (lf 3408145)))) (node (node (node (lf 5033271307) (lf 3293511) (lf 7969939272735994298380) (lf 5033271307)) (node (lf 25841409253391) (lf 7084369458605781860368) (lf 8707836091368343273546) (lf 25841409253391)) (node (lf 131405532717199) (lf 113261777895476) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 129749620613156) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3539321) (lf 8707809040083765051412) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 100061195714584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 12885524544) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 1004423675128807474) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 107214463729708) (lf 1098997064119549988) (lf 14698127515)) (node (lf 35738221977629) (lf 102265050841116) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 138555109113976) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 1004418179181199434) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 1335372) (lf 9002857882564526833714) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 113254932774956) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 860280997248581652) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473693) (lf 7748299120674179547148) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 846753699786440716) (lf 1106053)) (node (lf 10773348927599370608674) (lf 981902379597906006) (lf 972886377069330488) (lf 10773348927599370608674)) (node (lf 7047159881) (lf 1117024657037197356) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 972858889748545556) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 3490135) (lf 1098959680723779604) (lf 42334217707533)) (node (lf 32439284441139) (lf 113259361976336) (lf 1099008059235991656) (lf 32439284441139)) (node (lf 1513271052548505616) (lf 8855301946572114755638) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 68727597867093) (lf 118760074313766) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 837759150552727568) (lf 801734195516096548) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 622616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865737) (lf 13422461000) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980599003) (lf 122610311200824) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 13087653934) (lf 990895278289027110) (lf 121506572230805)) (node (lf 139101174472861) (lf 119857237147676) (lf 139101174472861) (lf 139101174472861)) (node (lf 13060808272824844976162) (lf 105012755988492) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 9445859000902036996286) (lf 1004423677276291154) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 801717703244398604) (lf 2483134469)) (node (lf 32438747488267) (lf 1135039058432458864) (lf 129749620686904) (lf 32438747488267)) (node (lf 1053962173398212802) (lf 131953073193006) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957302051044) (lf 105014769303588) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771571798148) (lf 3309923) (lf 7969795161945964691476) (lf 85771571798148)) (node (lf 133603213598867) (lf 1116978477548142616) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089990970752647314) (lf 119858981978166) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641205941) (lf 860290894329774122) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237015) (lf 100066497314840) (lf 103358120001572) (lf 1237015)) (node (lf 32439015923739) (lf 1117024657037197336) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 14630469708) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 1004418178241675324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 12215148598) (lf 945849385739550762) (lf 8117414157133615939732)) (node (lf 1564847) (lf 1080962874132037676) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 891789698409218060) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 1062972122102333528) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 7969840193544191967244) (lf 13355835527)) (node (lf 59926403964965) (lf 810727101253910544) (lf 8707854098070271393852) (lf 59926403964965)) (node (lf 630797) (lf 864790089602433076) (lf 630797) (lf 630797)) (node (lf 16040714415) (lf 122609640030244) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3178869) (lf 846758100785922068) (lf 13892968591)) (node (lf 64324987412501) (lf 864790088797028376) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385237) (lf 1135009369000935482) (lf 5973385237) (lf 5973385237)) (node (lf 16577880279) (lf 105015306289202) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330573028832560988180) (lf 837759151358033948) (lf 972886377069330468) (lf 10330573028832560988180)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 16643981396) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 1004418178912763974) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319055) (lf 13087801408) (lf 8707854088174666743850) (lf 1319055)) (node (lf 1459221260487196744) (lf 900825483422728236) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7047274535) (lf 122604942589964) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 134153237332072) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597722763) (lf 3244363) (lf 8707836057283482812428) (lf 9597722763)) (node (lf 11745452175) (lf 9150404794865009737744) (lf 1062960569982451786) (lf 11745452175)) (node (lf 1071978770998050958) (lf 117659824472116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 134155384815652) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3391869) (lf 8707836061681529323540) (lf 5570453523)) (node (lf 134702859460757) (lf 1135007169977434136) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 8855365002464456196160) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 1062954527366152242) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111115) (lf 10939367468) (lf 1099008059235991588) (lf 14698111115)) (node (lf 68723839311901) (lf 864776895999770652) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944732) (lf 105013293342740) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 990902975072010314) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214797329) (lf 138549404860492) (lf 9002956961756329164850) (lf 2214797329)) (node (lf 127008023109831) (lf 622636) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 105013293023252) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 9002677717688710758412) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1062926485121449996) (lf 1597573)) (node (lf 30239724199943) (lf 14631067738) (lf 990902974870536248) (lf 30239724199943)) (node (lf 1663051) (lf 7084369475098456277038) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1004423673115541524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 945837291111497748) (lf 81000833945388945089052676)) (node (lf 32439284424723) (lf 117657408552976) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618214931) (lf 109963377180726) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329300533) (lf 12818645030) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 83418980840616371656237074) (lf 89619862028304) (lf 945849385739436068) (lf 83418980840616371656237074)) (node (lf 66524279136309) (lf 113255335444504) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495457864) (lf 131954818023496) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846250203) (lf 129755190755384) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 98966985932852) (lf 1062958370958917670) (lf 88521223348365)) (node (lf 9298023808194401697948) (lf 9150666010240467468316) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876163) (lf 122604942049292) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 1062964968028889170) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 303109) (lf 3359035) (lf 9002812825677532119052) (lf 303109)) (node (lf 90068884532266470469812234) (lf 810727101253746704) (lf 7969903270327254335548) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 7084369478396991160372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 12818251812) (lf 1957999) (lf 1957999))) (node (node (lf 3154239499) (lf 3309929) (lf 846758097833099284) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 105557411594264) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610195) (lf 9150666024534118629430) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982863540) (lf 945860936517435434) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282159251) (lf 10939432984) (lf 118753161838628) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 837755296490553372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 13825114190) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 1004423675799896124) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 1135014320695902262) (lf 1062942977796014122) (lf 270363)) (node (lf 96718788228421268288241696) (lf 900819985864507436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 1004413776973873164) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 120959097700444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3227973) (lf 9002857861673805905932) (lf 1646727)) (node (lf 33538124849165) (lf 79169937834000) (lf 9003074060844199149628) (lf 33538124849165)) (node (lf 6241755149) (lf 9150449850652492824628) (lf 6241755149) (lf 6241755149)) (node (lf 7584211049) (lf 120959097602084) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956877) (lf 3342709) (lf 8117459186528457113620) (lf 9731956877)) (node (lf 31339638464533) (lf 12080021528) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045589) (lf 136351925076026) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 909832140035276850) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 107212853379100) (lf 1062960569982205988) (lf 3959660571)) (node (lf 68723839311931) (lf 6863008536317934354460) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 131955757547606) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 990900776048754758) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269903) (lf 109964249694280) (lf 846774590507515954) (lf 1269903)) (node (lf 1459221260487196676) (lf 1116998268757737516) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040911047) (lf 1098983321835044876) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 1099008059235991647) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11476787339) (lf 3211601) (lf 1062926485121990668) (lf 11476787339)) (node (lf 1071961176664260750) (lf 7600923328666862616592) (lf 9002984000946279481426) (lf 1071961176664260750)) (node (lf 7583948877) (lf 138550545711156) (lf 7583948877) (lf 7583948877)) (node (lf 16577896691) (lf 105015306240038) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 3539325) (lf 1062930883168501780) (lf 14161191059)) (node (lf 134153036538004) (lf 1135009369000722456) (lf 134153036538004) (lf 134153036538004)) (node (lf 9076798002144061571270) (lf 117660629778496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200477940) (lf 105015977410616) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 33537050976269) (lf 119857706909740) (lf 1062942977795899430) (lf 33537050976269)) (node (lf 68723570745373) (lf 900805692481929244) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 12818571320) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 122609103339594) (lf 2105567) (lf 2105567))) (node (node (lf 12953329821) (lf 13826023502) (lf 9002983983354093436978) (lf 12953329821)) (node (lf 7896134315035445444742) (lf 13825065004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266859) (lf 846758100181942292) (lf 8255266859) (lf 8255266859)) (node (lf 3522847) (lf 76969572335628) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 972854491231846412) (lf 90117)) (node (lf 319523) (lf 688163) (lf 909830483788398648) (lf 319523)) (node (lf 598087) (lf 138546787287084) (lf 598087) (lf 598087)) (node (lf 15906726059) (lf 909832138022010900) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 81367618846740) (lf 7453250302387237781643)) (node (lf 16174669969) (lf 900799095412162576) (lf 990910672257384536) (lf 16174669969)) (node (lf 7583932489) (lf 102266795671606) (lf 7583932489) (lf 7583932489)) (node (lf 16577880243) (lf 122608163455014) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 3539327) (lf 103358119854116) (lf 14161436819)) (node (lf 30239992635415) (lf 1080969471201902616) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 9150666030031676768320) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 122609103093816) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 136350381572140) (lf 103358120001574) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 981870486714155036) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 14966128703) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 1098989367538212938) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3195187) (lf 7453250294686092181516) (lf 1335435)) (node (lf 10847144907794593103878) (lf 16107462768) (lf 1098993765584617528) (lf 10847144907794593103878)) (node (lf 12175256455500821782538) (lf 105564793733166) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 110016824881924623630434348) (lf 1062930883168428052) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 86321394720907) (lf 3244381) (lf 765693304271880212) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 9150666003643397701648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668972421138) (lf 1116992771199696950) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 112434676543674628493180980) (lf 134155384815654) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516339626117) (lf 13087408144) (lf 1098971775351734308) (lf 99516339626117)) (node (lf 66524816023605) (lf 136347495596056) (lf 66524816023605) (lf 66524816023605)) (node (lf 16644776150) (lf 13825065036) (lf 16644776150) (lf 16644776150)) (node (lf 70926889558125) (lf 891816086688284732) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719763613) (lf 1080962877555081268) (lf 1099008059235991590) (lf 121508719763613)) (node (lf 532543) (lf 900818886352863276) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 801717705861644300) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 990910678095855704) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 990868890009927692) (lf 2617368583)) (node (lf 837765199679471754) (lf 9663873040) (lf 8707809062073997606972) (lf 837765199679471754)) (node (lf 7315497035) (lf 8855256909476329340980) (lf 7315497035) (lf 7315497035)) (node (lf 16175194343) (lf 108858027065380) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3342701) (lf 990873288056438804) (lf 9731956875)) (node (lf 31339638579221) (lf 360472) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433491) (lf 9298023806540972556346) (lf 7852433491) (lf 7852433491)) (node (lf 8121147479) (lf 1004423674591936554) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870385950048390) (lf 1597464) (lf 891816085010481188) (lf 963870385950048390)) (node (lf 138001394393259) (lf 1080949679992438812) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675210) (lf 136353267253326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 1062952873400983612) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778267) (lf 13087752250) (lf 8707709972986590625834) (lf 778267)) (node (lf 1153027620231151776) (lf 864793387331960876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564517) (lf 972854491702034444) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1062972122370768988) (lf 3293453) (lf 3293453)))) (node (node (node (lf 109960827551876) (lf 3211591) (lf 8117477196528920117260) (lf 109960827551876)) (node (lf 11068532865973856059404) (lf 810727102864588816) (lf 9003074066341757288518) (lf 11068532865973856059404)) (node (lf 5302181903) (lf 12080218164) (lf 5302181903) (lf 5302181903)) (node (lf 16175194349) (lf 14966128676) (lf 16175194349) (lf 16175194349))) (node (node (lf 1319057) (lf 3449251) (lf 7969939277134040809492) (lf 1319057)) (node (lf 64325524299797) (lf 864791188308672536) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 9150485886046581620800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122665) (lf 972882534818578482) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361555) (lf 1134996726765027356) (lf 990910671452045348) (lf 10537361555)) (node (lf 68723570860077) (lf 7084387479601361141788) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839352759550854397980) (lf 138553095848026) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1056891) (lf 1062958370959122502) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 5637767203) (lf 7748479285549995622450) (lf 1826967)) (node (lf 12027664488512367419398) (lf 981894675969933356) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 108807751488355205487820872) (lf 122605478903828) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375389) (lf 6567707499954620760076) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 1098955282677268492) (lf 155655)) (node (lf 1466531) (lf 136350381572180) (lf 103361072824376) (lf 1466531)) (node (lf 57730333745223) (lf 16107044908) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250155) (lf 945837291984273428) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740152582149) (lf 3359063) (lf 990873288056274964) (lf 24740152582149)) (node (lf 16174817425) (lf 981863889644388368) (lf 1098997064119681112) (lf 16174817425)) (node (lf 1513271052682756168) (lf 864791189114060854) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 9224480056519836713138) (lf 122609103093798) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 810737552788455440) (lf 120952453382180) (lf 29139004497941)) (node (lf 135801968418967) (lf 1117002666804314136) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882121) (lf 1117002666804346952) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255135803) (lf 118753631862840) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736230924) (lf 878300895061114926) (lf 909830483788398630) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 10469670940) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 860268902083624972) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 1004421478253002834) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 765688909446594572) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 16912769148) (lf 1098997064119550008) (lf 32438747504683)) (node (lf 129207314800843) (lf 981880382318870574) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 1099000914557960212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79174300680324) (lf 3162467) (lf 801722101290909716) (lf 79174300680324)) (node (lf 102816485367955) (lf 864776894657298456) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970954113218) (lf 1116992771199762486) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664576181) (lf 105014769418282) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966046916740) (lf 1135014318145765392) (lf 97863514603556) (lf 98966046916740)) (node (lf 11511308765289750364184) (lf 16107044888) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1794139) (lf 136347495596108) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 1004413780195098684) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730829) (lf 837769597188259894) (lf 9002812842170206535722) (lf 121508719730829)) (node (lf 1581247) (lf 963869282075574316) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 846753702135431180) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 122610042863704) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3440961) (lf 7305757406889440149516) (lf 1171591)) (node (lf 8633913991695749628042) (lf 702640711807500304) (lf 8707836083671761879100) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 102266661453876) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 122609103093796) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3482023) (lf 7305757411287486660628) (lf 13892706443)) (node (lf 64325524299827) (lf 864786790262095896) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 113262180548666) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130791) (lf 1062972119015325738) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598996) (lf 878300893853155356) (lf 103361072824356) (lf 10330428900450345598996)) (node (lf 9224227824150620029082) (lf 95667980976156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 14630469716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 909835989198389318) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572614215221262) (lf 927848738507571264) (lf 8117513241818613563434) (lf 86441664369572614215221262)) (node (lf 5704884297) (lf 1080966172666970156) (lf 5704884297) (lf 5704884297)) (node (lf 1892455) (lf 1004423672578670604) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 129755190755432) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2885804043) (lf 3342663) (lf 9002956940865608237068) (lf 2885804043)) (node (lf 61026049810471) (lf 819734302119346192) (lf 9002983996548232970314) (lf 61026049810471)) (node (lf 131405532684431) (lf 981883680853753908) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 129757338239012) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 3187075) (lf 9002956945263654748180) (lf 5570207763)) (node (lf 103915996995733) (lf 12214255640) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415315) (lf 1116998268757835840) (lf 135804250415315) (lf 135804250415315)) (node (lf 66527500640313) (lf 105015306682418) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 100066497314860) (lf 1062970465587003428) (lf 12550627475)) (node (lf 68723839311925) (lf 8855274910680699322396) (lf 68723839311925) (lf 68723839311925)) (node (lf 16913244378) (lf 9298276037806919712880) (lf 16913244378) (lf 16913244378)) (node (lf 1007711) (lf 972888583004946506) (lf 1007711) (lf 1007711))) (node (node (lf 2214830105) (lf 1597516) (lf 9002902918560800620594) (lf 2214830105)) (node (lf 127007486189767) (lf 5637767212) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044872) (lf 1004396185324437524) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490077) (lf 7969660049559096819724) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 891789696731234316) (lf 1138821)) (node (lf 10773348923200854310916) (lf 14362632278) (lf 108858631045176) (lf 10773348923200854310916)) (node (lf 7047159881) (lf 1135043453861691436) (lf 7047159881) (lf 7047159881)) (node (lf 62129722712141) (lf 1004421474092253204) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217674757) (lf 3211609) (lf 801722100888158228) (lf 42334217674757)) (node (lf 63225610018867) (lf 9150512881256066826256) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 122610042732582) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 864780748316999696) (lf 93462246801444) (lf 46732801187861)) (node (lf 135252682399894) (lf 131948912148504) (lf 135252682399894) (lf 135252682399894)) (node (lf 48933972287513) (lf 8043744296414825070664) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980598971) (lf 12818645048) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 1135014320159031342) (lf 103361072824358) (lf 103914386186381)) (node (lf 139100905971869) (lf 131951865233436) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892581) (lf 76972189581324) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 115461539561554) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 106501) (lf 3424567) (lf 6936777489418304241676) (lf 106501)) (node (lf 58827831894059) (lf 1135043456478969976) (lf 1099008059235991608) (lf 58827831894059)) (node (lf 981897982089117834) (lf 136351119769646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168874) (lf 122606955348004) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1171471) (lf 3342691) (lf 801722104512135188) (lf 1171471)) (node (lf 6863008549520194945170) (lf 98959536521240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8929206034056095482002) (lf 131953610063926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461493) (lf 1004406082405629994) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691192343) (lf 102265520603160) (lf 108856349229092) (lf 3691192343)) (node (lf 67623924949035) (lf 1135043453861691416) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 16107044940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 972882535489667132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 13087719478) (lf 972870983906426922) (lf 8117414157133615939724)) (node (lf 1581121) (lf 1135006070465789996) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1004411577950584844) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 1098997069152944216) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8117414146134136815628) (lf 13355901063)) (node (lf 33538124898317) (lf 819734300642869264) (lf 9003002003250161090620) (lf 33538124898317)) (node (lf 6241755149) (lf 864790090139303988) (lf 6241755149) (lf 6241755149)) (node (lf 8855513644349823500462) (lf 118760074313764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3228021) (lf 8707709960891962720276) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 900818886352863256) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610133) (lf 117660227125306) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 122607492333618) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028833030774806) (lf 864780749122306076) (lf 108858631045156) (lf 10330573028833030774806)) (node (lf 35738222026805) (lf 810733700471226396) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294557) (lf 16912449620) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 972886383981690950) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564833) (lf 1080971125838446656) (lf 9003001993354556440618) (lf 1564833)) (node (lf 1459212463857270788) (lf 105558217064492) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7449927719) (lf 1062954524816015372) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 134148204068959) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10403029131) (lf 3293515) (lf 9002983962463372509196) (lf 10403029131)) (node (lf 16040452267) (lf 837748700628860944) (lf 9003074068540780544074) (lf 16040452267)) (node (lf 1071978770998018190) (lf 119858847760436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 105014769303590) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 3416479) (lf 9002983966861419020308) (lf 10134659219)) (node (lf 103366241173652) (lf 864793387331960856) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804116164807) (lf 12885590080) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 1062972119552196658) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698373275) (lf 10939433004) (lf 801734195516096550) (lf 14698373275)) (node (lf 33538661785629) (lf 105563585773596) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553297944732) (lf 12818571300) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 1004423676739420234) (lf 2105595) (lf 2105595))) (node (node (lf 4362346521) (lf 138551552344140) (lf 8117540267814424346674) (lf 4362346521)) (node (lf 118211393151111) (lf 131948912148524) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 81370236256276) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 76968364376076) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 6567806579146423091212) (lf 1138823)) (node (lf 56628540203047) (lf 14631329882) (lf 1062960569982206008) (lf 56628540203047)) (node (lf 50033081294923) (lf 819750795330633774) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 105013293416468) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 972858889278373908) (lf 81000834017446539126980612)) (node (lf 63225878470707) (lf 119856431841296) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668972429395) (lf 9150485880549023481910) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727329169461) (lf 129755190755366) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 107212048072720) (lf 972870983906312228) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 13825064984) (lf 35737953558553) (lf 35737953558553)) (node (lf 103972048106303450790821912) (lf 136352864600136) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16846250171) (lf 129757338239032) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 963877534721294388) (lf 1098987168514752550) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 11677319212) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 860280996711710732) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 1062972121699680338) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1155205) (lf 3391803) (lf 846753699786588172) (lf 1155205)) (node (lf 102816082649227) (lf 819734300642705424) (lf 8117477222917199183932) (lf 102816082649227)) (node (lf 630859) (lf 7379517383576880857140) (lf 630859) (lf 630859)) (node (lf 7584211023) (lf 14965735460) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3342697) (lf 891794094777892884) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 109955994976280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369429) (lf 864793388137316410) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117027414004498612) (lf 1004418177033715754) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642899) (lf 13086916632) (lf 120952453529636) (lf 14429642899)) (node (lf 103916399648939) (lf 864776894657429532) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 8043744299713359953998) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 105015977771068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 864793393975787578) (lf 1098971775351849002) (lf 270359)) (node (lf 11806492703664705601568) (lf 100060658843692) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 945860934504169484) (lf 7852630117) (lf 7852630117)) (node (lf 3457291) (lf 120953259155548) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1187973) (lf 3260741) (lf 7969885229540465754124) (lf 1187973)) (node (lf 59927477723173) (lf 79170474704912) (lf 8117540278809540624454) (lf 59927477723173)) (node (lf 7315496973) (lf 9298023803242437673012) (lf 7315496973) (lf 7315496973)) (node (lf 70926084186217) (lf 120952655151140) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187983) (lf 3252619) (lf 891794097059708948) (lf 1187983)) (node (lf 64325255864357) (lf 1080962874132037656) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433429) (lf 138550948364346) (lf 7852433429) (lf 7852433429)) (node (lf 9150697582724241866934) (lf 909824987639660594) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 10940022812) (lf 972892974139195428) (lf 6107144219)) (node (lf 33539064504365) (lf 7084369465202851627036) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556749) (lf 136353804124246) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872513900345000124) (lf 1004423676470984774) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564827) (lf 963880282359513160) (lf 972875381952938034) (lf 1564827)) (node (lf 1630279) (lf 1135012667535654956) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1098955282677751820) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 1099008066416705644) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624270987) (lf 3244369) (lf 1098955282677825548) (lf 13624270987)) (node (lf 1581231) (lf 864770298930003984) (lf 990907373722501202) (lf 1581231)) (node (lf 5302231057) (lf 9298239976024551850036) (lf 5302231057) (lf 5302231057)) (node (lf 16846332147) (lf 122607492284454) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 3359103) (lf 1098959680724336660) (lf 12013723795)) (node (lf 1499191) (lf 900825483422728216) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 119859653066816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 122608163455032) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 51129237020685) (lf 119859854393388) (lf 97860293378086) (lf 51129237020685)) (node (lf 95507501207548606221221916) (lf 109961632350236) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 778327) (lf 105015977697340) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 1062960575552520266) (lf 2105535) (lf 2105535))) (node (node (lf 12953329809) (lf 1135020368882270286) (lf 9003001997752602951730) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 117653516222508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 1004406080929234964) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 846753699786424332) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 990868890009763852) (lf 155653)) (node (lf 352291) (lf 1335380) (lf 945859281344233528) (lf 352291)) (node (lf 5973286983) (lf 14362001452) (lf 5973286983) (lf 5973286983)) (node (lf 16040943819) (lf 909808494965243924) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3277139) (lf 846758097832935444) (lf 1155085)) (node (lf 1581201) (lf 109960827043856) (lf 8707854113463434182744) (lf 1581201)) (node (lf 5167980561) (lf 9150422830154240180278) (lf 5167980561) (lf 5167980561)) (node (lf 16846315731) (lf 108864469516326) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 89619861536784) (lf 108856349081636) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 1116998268757737496) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 9298276011418640646208) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615707) (lf 115455096930360) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 136352529055788) (lf 108856349229094) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 10469605404) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 12818645087) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 1099000918181838922) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3227955) (lf 7748398199865981878284) (lf 1597579)) (node (lf 10847144912192639614982) (lf 16107724912) (lf 990910671452045368) (lf 10847144912192639614982)) (node (lf 12175328513094859710474) (lf 109962840309806) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 110016824868412175078228012) (lf 1062972117538930708) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86321394720901) (lf 3277149) (lf 6936741465019331723284) (lf 86321394720901)) (node (lf 102816619602099) (lf 85764859985944) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361377491) (lf 1135007169977614390) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187076642734132) (lf 860285396771553322) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 810733704834072708) (lf 1080953530431176720) (lf 97860293378084) (lf 810733704834072708)) (node (lf 66524279119897) (lf 14362001432) (lf 66524279119897) (lf 66524279119897)) (node (lf 136354006221000) (lf 117653516222540) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926889558077) (lf 1004411581171810364) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 103914386137229) (lf 1080971125033140276) (lf 801734195918815274) (lf 103914386137229)) (node (lf 516155) (lf 98961147199532) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 105012756152332) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 990910671653404760) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 76972793724940) (lf 2617434119)) (node (lf 1053944579064422562) (lf 1116971880478343184) (lf 9002956967253887303740) (lf 1053944579064422562)) (node (lf 5167996941) (lf 9150404814656219037748) (lf 5167996941) (lf 5167996941)) (node (lf 16175194319) (lf 122608834625572) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3285391) (lf 81370840236052) (lf 9731956871)) (node (lf 64325255864371) (lf 131948911886360) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704933397) (lf 109963645616186) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 105014769811498) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301653) (lf 138549404860440) (lf 945859281344233508) (lf 31337759301653)) (node (lf 138001394393243) (lf 1116978477548273692) (lf 138001394393243) (lf 138001394393243)) (node (lf 8191345281055680184474) (lf 138552290541646) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 1062972120223285308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188431) (lf 1080966176089964602) (lf 891806191687614506) (lf 188431)) (node (lf 1630403) (lf 102259682132012) (lf 1630403) (lf 1630403)) (node (lf 827429) (lf 1004421473555382284) (lf 827429) (lf 827429)) (node (lf 3326221) (lf 1098999268176199772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3227975) (lf 909804097522712588) (lf 1138699)) (node (lf 11068532865973856010252) (lf 810727103401459728) (lf 8117513259410799607882) (lf 11068532865973856010252)) (node (lf 131405532717255) (lf 1080962874132234292) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 129749620351012) (lf 17248952557) (lf 17248952557))) (node (node (lf 1204243) (lf 3473785) (lf 8117513229723985657876) (lf 1204243)) (node (lf 64324987297813) (lf 900819985864507416) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 9298059838636526469184) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 972875382422962226) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 1135014318951071772) (lf 118754235842596) (lf 10537361547)) (node (lf 68723570860061) (lf 837755297698627612) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121517887267174711324) (lf 136355548954736) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056879) (lf 1098987168514957382) (lf 1056879) (lf 1056879))) (node (node (lf 1564815) (lf 13086916684) (lf 7969840214434912895026) (lf 1564815)) (node (lf 12027736546106405347334) (lf 13422362668) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13282196226605860044900) (lf 105013292875796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 666609714423037964) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 765688905285812236) (lf 155659)) (node (lf 29140078338053) (lf 138549404860500) (lf 1062952873400696888) (lf 29140078338053)) (node (lf 729161) (lf 16643981356) (lf 729161) (lf 729161)) (node (lf 15772246187) (lf 1004418175557320724) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3408215) (lf 81370840072212) (lf 24740957921293)) (node (lf 131954281660560) (lf 9664299024) (lf 9003074076237361938520) (lf 131954281660560)) (node (lf 1513252360850833424) (lf 864791189650931766) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2007157) (lf 115461539381286) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 878300893047848976) (lf 6979633188) (lf 46731190542357)) (node (lf 104465887019158) (lf 5637767192) (lf 104465887019158) (lf 104465887019158)) (node (lf 48934106505241) (lf 113263120072776) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599027) (lf 122610042732600) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 107214061338670) (lf 945859281344233510) (lf 86322065875085)) (node (lf 106115557138589) (lf 1134992876326518812) (lf 106115557138589) (lf 106115557138589)) (node (lf 942183) (lf 666609717040283660) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 990907379560972370) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3391797) (lf 8707628891700623392780) (lf 1089541)) (node (lf 58827026571307) (lf 16913031292) (lf 1062970465587003448) (lf 58827026571307)) (node (lf 120410416439435) (lf 11677630510) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 12818104356) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798154) (lf 3195235) (lf 6936777493816350752788) (lf 85771571798154)) (node (lf 133603213615283) (lf 85767007469592) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 1135007169977679926) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 93464864161834) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 810733704834072708) (lf 89620666875928) (lf 1062947375842476068) (lf 810733704834072708)) (node (lf 1531963) (lf 16643981336) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 981902372551442508) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 945860937725395004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6936696433977169445004) (lf 864791194952532022) (lf 846770192461004842) (lf 6936696433977169445004)) (node (lf 1564859) (lf 981883680853491756) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1004406080392364044) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 1062968272133914712) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 3473729) (lf 7453331359479384997900) (lf 1237127)) (node (lf 33538124898341) (lf 702640712344371216) (lf 9002983988851651575868) (lf 33538124898341)) (node (lf 761933) (lf 9297996781644673400884) (lf 761933) (lf 761933)) (node (lf 16040911055) (lf 115461539381284) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3506545) (lf 7453331363877431509012) (lf 11745222791)) (node (lf 29140480991253) (lf 11677319192) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076821) (lf 981886979388637242) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130775) (lf 1098983323848310826) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573015638421454868) (lf 819744752848519196) (lf 1062952873400696868) (lf 10330573015638421454868)) (node (lf 9224227824150619963546) (lf 6715425576528734748700) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 1117012562409111636) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 909835982755938374) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319067) (lf 105564055699520) (lf 8117540263416377835562) (lf 1319067)) (node (lf 6778691661) (lf 1116994970222805036) (lf 6778691661) (lf 6778691661)) (node (lf 7449944167) (lf 105012756545548) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 129749620686943) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033517067) (lf 3162443) (lf 8117540246923703418892) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 819734302656217104) (lf 8707854105766852788298) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 12080283700) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 134153237332004) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422740499) (lf 3219847) (lf 8117540251321749930004) (lf 3422740499)) (node (lf 134702859460787) (lf 1080963973643681816) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441748119) (lf 1135012667535753280) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943288) (lf 97863514972210) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111123) (lf 102265520603180) (lf 129749620686884) (lf 14698111123)) (node (lf 35738221912093) (lf 9150422815860589019164) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832844956) (lf 105012756471820) (lf 14832844956) (lf 14832844956)) (node (lf 974943) (lf 972888576562495562) (lf 974943) (lf 974943))) (node (node (lf 2214830097) (lf 131952334995532) (lf 9002920932959310135346) (lf 2214830097)) (node (lf 113812943986823) (lf 117653516156972) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860028488) (lf 860285395295158292) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522845) (lf 666609717644263436) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 909804095509151756) (lf 1204357)) (node (lf 10773348927598900822020) (lf 14362894422) (lf 1062958370958917688) (lf 10773348927598900822020)) (node (lf 14564270279) (lf 810743596075876398) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930637) (lf 990896931314827284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217805837) (lf 3277145) (lf 81367618863124) (lf 42334217805837)) (node (lf 32439150206995) (lf 9664364560) (lf 32439150206995) (lf 32439150206995)) (node (lf 50033618231379) (lf 9298023804341949300790) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306045013) (lf 120959097602086) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 83417800140907063963435012) (lf 878307490117713936) (lf 846770192460890148) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 136347495530520) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865689) (lf 117661166649416) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846315739) (lf 6980100152) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 878301994975412276) (lf 1062952873400696870) (lf 121506572230797)) (node (lf 864795044787683484) (lf 136349911810076) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925349) (lf 122604942032908) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 115455701016658) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 7969795157547918180364) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 702640708586242064) (lf 7969885255928744820796) (lf 90067113590792198824411146)) (node (lf 1053955576127045770) (lf 138550143057966) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554371817700) (lf 105015306240036) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154255887) (lf 3178857) (lf 8707664924895688933396) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 100059182366744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076883) (lf 136351656640566) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982863588) (lf 909820589593149482) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838675991) (lf 105564055535640) (lf 111055640920100) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 810733698323677212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 16643981388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 990896933999181884) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 1080963977066709046) (lf 990885382684344362) (lf 8117414155484147122316)) (node (lf 11806208975238779568160) (lf 837769590141796396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 909832137485139980) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1098997064119607384) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187975) (lf 3178821) (lf 846753702739410956) (lf 1187975)) (node (lf 59927477723179) (lf 864770297587662864) (lf 1062952873401057340) (lf 59927477723179)) (node (lf 7315496973) (lf 105565196386356) (lf 7315496973) (lf 7315496973)) (node (lf 1974385) (lf 118753631862820) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3277173) (lf 9002857866071852417044) (lf 1187857)) (node (lf 33538930286613) (lf 98961147199512) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852499029) (lf 119859250413626) (lf 7852499029) (lf 7852499029)) (node (lf 16577781975) (lf 860290894866645042) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028833030774804) (lf 89620667269148) (lf 1062958370958917668) (lf 10330573028833030774804)) (node (lf 35738222026797) (lf 98966515908636) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605901) (lf 119861129461846) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104127525053) (lf 972886377539240006) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826977) (lf 1135012670153392192) (lf 1062942977796407338) (lf 1826977)) (node (lf 1459221259950292996) (lf 105558753935404) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7986798631) (lf 1062926485121916940) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 134155384815720) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11476770955) (lf 3342667) (lf 990868890815528972) (lf 11476770955)) (node (lf 16040452239) (lf 102264245534736) (lf 8117540285406610391122) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 131953475846196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 93464864047142) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 3441021) (lf 990873288862040084) (lf 10403094675)) (node (lf 134153036538034) (lf 981886979388424216) (lf 134153036538034) (lf 134153036538034)) (node (lf 118211661586583) (lf 1116998268757901376) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283609) (lf 1098983324385181746) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1286173) (lf 13086916652) (lf 93462246801446) (lf 1286173)) (node (lf 68723570810925) (lf 9150449837458353291292) (lf 68723570810925) (lf 68723570810925)) (node (lf 16913244316) (lf 105014769737770) (lf 16913244316) (lf 16913244316)) (node (lf 2105591) (lf 111063493050442) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 113262784577614) (lf 972875383026942002) (lf 4362346513)) (node (lf 127007486173319) (lf 136347495530540) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960523) (lf 122605479067668) (lf 7449960523) (lf 7449960523)) (node (lf 3473695) (lf 765688905285795852) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 765688906225369100) (lf 1204359)) (node (lf 56628003266567) (lf 1080983768276009050) (lf 972892974139195448) (lf 56628003266567)) (node (lf 58829979639883) (lf 100067235512366) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 81370840555540) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000834017453136398098442) (lf 3490139) (lf 1062930883167961108) (lf 81000834017453136398098442)) (node (lf 92484965266054652776169490) (lf 131951059927056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470404365078758055954) (lf 963870381587398710) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 112434676557187077582389332) (lf 129757338239014) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371454885892) (lf 963859940119330832) (lf 990885382684229668) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 1135020364117164056) (lf 66524816023607) (lf 66524816023607)) (node (lf 136903762043081) (lf 138551887888456) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 134153237332024) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 981891933230809140) (lf 1098993765584617510) (lf 121506840682645)) (node (lf 1135011022429913244) (lf 819754091852234796) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925351) (lf 765688908842614796) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 1098993770618060882) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1220741) (lf 3440955) (lf 909804095509299212) (lf 1220741)) (node (lf 129205167055019) (lf 864770297587499024) (lf 909830485801779260) (lf 129205167055019)) (node (lf 7315497035) (lf 819754093328646196) (lf 7315497035) (lf 7315497035)) (node (lf 7584210991) (lf 105015977410596) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 3178861) (lf 909808493555810324) (lf 3154239495)) (node (lf 1482805) (lf 5100634136) (lf 1482805) (lf 1482805)) (node (lf 6241820755) (lf 864793388674187322) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513980596) (lf 972882534281707562) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 117658683621400) (lf 6979780644) (lf 12282159239)) (node (lf 103916399648923) (lf 85767007600668) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 117661569302606) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 103361073111100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 927848738104918074) (lf 7969840210036866383914) (lf 778273)) (node (lf 11806492703664705568800) (lf 100061195714604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 893029) (lf 945832893937762316) (lf 893029) (lf 893029)) (node (lf 3178765) (lf 122610311299164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490069637) (lf 3293509) (lf 891789699013197836) (lf 13490069637)) (node (lf 59926403915789) (lf 9664036880) (lf 972886378143219782) (lf 59926403915789)) (node (lf 59929625468941) (lf 109963242962996) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194665) (lf 122610311200804) (lf 7584194665) (lf 7584194665))) (node (node (lf 10805715085) (lf 3375481) (lf 9002902902068126203924) (lf 10805715085)) (node (lf 64325255864341) (lf 1116991671687872536) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 9298276008120105762874) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1004413779524010034) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 13087506460) (lf 990907372917112868) (lf 3959644179)) (node (lf 33539064504349) (lf 819740899189112860) (lf 33539064504349) (lf 33539064504349)) (node (lf 51132995575837) (lf 138552827412566) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872513899808129212) (lf 108864469794886) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826971) (lf 963880284506996808) (lf 97863514652722) (lf 1826971)) (node (lf 56630687948871) (lf 109956263641132) (lf 56630687948871) (lf 56630687948871)) (node (lf 135255904018630) (lf 1099000914021089292) (lf 135255904018630) (lf 135255904018630)) (node (lf 3424537) (lf 666609713080860684) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11476885643) (lf 3260753) (lf 9003074034455920082956) (lf 11476885643)) (node (lf 1433745) (lf 105562780467216) (lf 9003002015344788996178) (lf 1433745)) (node (lf 7583948873) (lf 7084387493895012302902) (lf 7583948873) (lf 7583948873)) (node (lf 16443662547) (lf 12818251814) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 3383707) (lf 9003074038853966594068) (lf 14161207443)) (node (lf 31339772796967) (lf 105558217064472) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 131954281152576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437720) (lf 108858027065400) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 51131384569877) (lf 1335340) (lf 846774590507466790) (lf 51131384569877)) (node (lf 95509714830349899919687724) (lf 927827290380402716) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 778319) (lf 111063492976714) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 1062960569982378058) (lf 2056439) (lf 2056439))) (node (node (lf 105563922071696) (lf 117660831105108) (lf 1062947375842918450) (lf 105563922071696)) (node (lf 8486466154191170060422) (lf 119852807913516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 891817739512496148) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 891789696731217932) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 76972793561100) (lf 286725)) (node (lf 417827) (lf 1597524) (lf 972880879511109688) (lf 417827)) (node (lf 7047028807) (lf 1117010363385823276) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 1004413777510744084) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740152582155) (lf 3293523) (lf 945837291111481364) (lf 24740152582155)) (node (lf 1974465) (lf 79170474967056) (lf 9003002018643323879512) (lf 1974465)) (node (lf 7583932433) (lf 9297996782744185028662) (lf 7583932433) (lf 7583932433)) (node (lf 16846315699) (lf 122608834625574) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 734172510832263184) (lf 115454224154660) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1135012667535654936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 981894675969966152) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 122609640030264) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 138549404860460) (lf 118753161838630) (lf 85837127663781805736280076)) (node (lf 103916399665309) (lf 1080949679992700956) (lf 103916399665309) (lf 103916399665309)) (node (lf 876645) (lf 129755190755423) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 972892981051457618) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3277107) (lf 7969759128750899150860) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 16644333688) (lf 118754235842616) (lf 88859811120685952352403462)) (node (lf 12175328519691929477130) (lf 11677564974) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 110016824881924623227781164) (lf 1098983322371915796) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 702640716170477700) (lf 3318163) (lf 8707628896098669903892) (lf 702640716170477700)) (node (lf 100617462112403) (lf 810733698323546136) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410953375891) (lf 113261912113206) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 801734198536060970) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771907383428) (lf 1116982327450206224) (lf 846774590507466788) (lf 85771907383428)) (node (lf 66524816023577) (lf 14630469656) (lf 66524816023577) (lf 66524816023577)) (node (lf 136354006221000) (lf 119852807913548) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329366109) (lf 909832140706365500) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572181645) (lf 1135006073083625524) (lf 6936777505910978658346) (lf 121506572181645)) (node (lf 516151) (lf 927840484519739436) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 122604942196748) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 1004423677678944344) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 1062926485121597452) (lf 4764917767)) (node (lf 1053937981793255562) (lf 6641530507245635469328) (lf 8117540273311982485564) (lf 1053937981793255562)) (node (lf 59929625469003) (lf 7084387492795500675124) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194287) (lf 111063492804644) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3375473) (lf 1062930883168108564) (lf 13892722831)) (node (lf 33538661834789) (lf 136347495268376) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 12482871354) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 93465468461098) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188949) (lf 89620667007004) (lf 972880879511109668) (lf 31338296188949)) (node (lf 7010609527555859234970) (lf 1134992876326191132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 9150666037728258162766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 1098983325056270396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778263) (lf 1116994973108994106) (lf 8707755008982864412714) (lf 778263)) (node (lf 1663171) (lf 102260219002924) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 990896930777956364) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 1098999263142862940) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2885787659) (lf 3260743) (lf 8707773006888699510796) (lf 2885787659)) (node (lf 1433647) (lf 98965710602256) (lf 8117540281008563880010) (lf 1433647)) (node (lf 113813078204559) (lf 1135006070465986612) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 129755190755364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675923) (lf 3506553) (lf 945837292588253204) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 100060658843672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 105558754033728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528306077753) (lf 990896933328093234) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 98966985670700) (lf 1062968266563715108) (lf 12550643867)) (node (lf 35738221977645) (lf 837755298235498524) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492372788570325020) (lf 138554572243056) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 1056863) (lf 945866978798223434) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 622627) (lf 846774593460338738) (lf 1826959)) (node (lf 12027736550504451858438) (lf 1117002666804314156) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13282160193960349040712) (lf 122605478920212) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440925) (lf 6936642381429482881036) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 9518673074317735018500) (lf 3162411) (lf 76969572352012) (lf 9518673074317735018500)) (node (lf 10773132750418740527108) (lf 138551552344148) (lf 1098981670956531768) (lf 10773132750418740527108)) (node (lf 860233) (lf 16912449580) (lf 860233) (lf 860233)) (node (lf 9224444023324234301610) (lf 972882532805312532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143965709) (lf 3424599) (lf 1062930883167944724) (lf 42333143965709)) (node (lf 1466419) (lf 1134986279256686608) (lf 9003074078436385194076) (lf 1466419)) (node (lf 1513271052682723344) (lf 105565330604086) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 68727329415221) (lf 122609640030246) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29138736029701) (lf 819744752043212816) (lf 129749620146212) (lf 29138736029701)) (node (lf 135252682399922) (lf 119852807847960) (lf 135252682399922) (lf 135252682399922)) (node (lf 66526426882073) (lf 963880277192114248) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 120959097602104) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 11678277678) (lf 972880879511109670) (lf 103914386186389)) (node (lf 139101174472885) (lf 117658213859356) (lf 139101174472885) (lf 139101174472885)) (node (lf 942187) (lf 1004384090159480844) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 990907373118521426) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 9002776796880513089548) (lf 1409392645)) (node (lf 58827831877675) (lf 1117024659922944112) (lf 1098999263142838328) (lf 58827831877675)) (node (lf 129206509461643) (lf 117659421818926) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 14965588004) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771370446980) (lf 3228003) (lf 7748434233061047418900) (lf 85771370446980)) (node (lf 102816619585683) (lf 10469212184) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089988771729391762) (lf 117659958689846) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028021) (lf 122606955462698) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 98966516703364) (lf 10939105304) (lf 1098976173398310948) (lf 98966516703364)) (node (lf 33539064487979) (lf 16912449560) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978123) (lf 14362001484) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419804) (lf 945859282216828988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117288054694580748428) (lf 107214598209590) (lf 891806189405798442) (lf 8117288054694580748428)) (node (lf 1564855) (lf 12080021548) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 891817738975625228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 1062968266563772504) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 3506497) (lf 7748479264659274694668) (lf 1630343)) (node (lf 24741897609229) (lf 85771570872336) (lf 990895279094595644) (lf 24741897609229)) (node (lf 893005) (lf 7379562419573154644020) (lf 893005) (lf 893005)) (node (lf 16040911023) (lf 115455096930340) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3539313) (lf 7969840197942238478356) (lf 13892706439)) (node (lf 64324987412517) (lf 819754091852234776) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852466261) (lf 12482936890) (lf 7852466261) (lf 7852466261)) (node (lf 16712130743) (lf 1099000916034355242) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210772) (lf 878301993364799516) (lf 1098981670956531748) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 6862999529118679597084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 16107044948) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664527069) (lf 945864779774967878) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 12886237248) (lf 8707836073776157229098) (lf 1319063)) (node (lf 5704884229) (lf 1135009369000722476) (lf 5704884229) (lf 5704884229)) (node (lf 7047274567) (lf 76972794044428) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 129757338239080) (lf 3490065) (lf 3490065)))) (node (node (node (lf 80396297311661228071944203) (lf 3195211) (lf 972854492306014220) (lf 80396297311661228071944203)) (node (lf 11142328850567594819598) (lf 100065222246416) (lf 9003002010946742485066) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 1135006070466052148) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 134148203995172) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 3375485) (lf 972858890352525332) (lf 3422773267)) (node (lf 134702322573461) (lf 1116992771199516696) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415303) (lf 113262583201856) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 122607492726834) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627467) (lf 105564055535660) (lf 134148204068900) (lf 12550627467)) (node (lf 68723839311917) (lf 864776895462899740) (lf 68723839311917) (lf 68723839311917)) (node (lf 138553297944732) (lf 122605479125012) (lf 138553297944732) (lf 138553297944732)) (node (lf 909407) (lf 1004421477716131914) (lf 909407) (lf 909407))) (node (node (lf 4362346525) (lf 136350381572172) (lf 8117513246216660074546) (lf 4362346525)) (node (lf 127008023060679) (lf 119852807847980) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1004400583371014164) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 8707529812508821061644) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 972854491231862796) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1135024766928781398) (lf 972888576092618808) (lf 88255274414894044026257412)) (node (lf 14497161414) (lf 98967723868206) (lf 14497161414) (lf 14497161414)) (node (lf 68727060930605) (lf 990873288258060308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 846758097832951828) (lf 80999653353768227677749252)) (node (lf 63225878454323) (lf 8043744265628499492880) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026216531) (lf 900819986133090358) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305913909) (lf 122610311200806) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980732527781374738436) (lf 89619861962768) (lf 891806189405683748) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 138546787221528) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426767385) (lf 119860189937736) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846315707) (lf 14966128696) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 837768497676632116) (lf 1098981670956531750) (lf 121508719730843)) (node (lf 1135012671898730676) (lf 138548935098396) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990885) (lf 105012756004876) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 122609640210514) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 172037) (lf 3277113) (lf 801717706465624076) (lf 172037)) (node (lf 90068884478223274941366282) (lf 79167790186512) (lf 891816087292264508) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 6863008549512073887796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573168868) (lf 122607492284452) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301739535) (lf 3211625) (lf 9002812830075578630164) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 102258474057752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385299) (lf 138550679928886) (lf 5973385299) (lf 5973385299)) (node (lf 9298276040563618513076) (lf 1004413778987139114) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838921751) (lf 109964249595928) (lf 115454224302116) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 819740897712635932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 16912449612) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 990895278490615868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615890572) (lf 1135007172595253302) (lf 93465468141610) (lf 8117414157133615890572)) (node (lf 11806492703664705601592) (lf 864791188308672556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 860261) (lf 909804096918732812) (lf 860261) (lf 860261)) (node (lf 3326211) (lf 1099000919121363032) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13490069639) (lf 3195205) (lf 8707709956493916209164) (lf 13490069639)) (node (lf 59926403964941) (lf 900799095143497744) (lf 1098981670956892220) (lf 59926403964941)) (node (lf 7315628109) (lf 8855301945472603127860) (lf 7315628109) (lf 7315628109)) (node (lf 62129856946281) (lf 122610042732580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784716) (lf 3309941) (lf 7969885233938512265236) (lf 1224996691971784716)) (node (lf 64325524332597) (lf 98961684070424) (lf 64325524332597) (lf 64325524332597)) (node (lf 6241820693) (lf 131953878499386) (lf 6241820693) (lf 6241820693)) (node (lf 16577781943) (lf 1004406082942500914) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 89620667334684) (lf 990902974870536228) (lf 1269787)) (node (lf 35738222026781) (lf 9297969746852769595420) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398229021) (lf 8855419057754612645974) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513900345131228) (lf 990900782491205702) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269911) (lf 927851485340483656) (lf 9003074050948594499626) (lf 1269911)) (node (lf 1459221260487163908) (lf 12885426220) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 6912794663) (lf 1062972117002059788) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 1099008064269221996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13624254603) (lf 3178833) (lf 8707854071681992327180) (lf 13624254603)) (node (lf 131403384971407) (lf 7379562399781945344016) (lf 8707836095766389784658) (lf 131403384971407)) (node (lf 5302231113) (lf 136351522422836) (lf 5302231113) (lf 5302231113)) (node (lf 7718199347) (lf 122606955348006) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3506557) (lf 9003001981259928535060) (lf 12013707411)) (node (lf 134152566751380) (lf 12482723864) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804116066455) (lf 1135012667535818816) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284696) (lf 1099000916571226162) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 33537319477261) (lf 117658683621420) (lf 846770192460890150) (lf 33537319477261)) (node (lf 68723570810909) (lf 9298023790048298139676) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 105015306608690) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 111057654505546) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 13825761358) (lf 8707836078174203740210) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 138546787221548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960491) (lf 860290892853379092) (lf 7449960491) (lf 7449960491)) (node (lf 3490079) (lf 801717702841630732) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 6936741460621285212172) (lf 1335431)) (node (lf 56628540137479) (lf 1135026963804553306) (lf 990907372917112888) (lf 56628540137479)) (node (lf 50033081278475) (lf 837765193840148526) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824881924623630630956) (lf 122605479460884) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81000834017453136196747268) (lf 3539291) (lf 1098959680723795988) (lf 81000834017453136196747268)) (node (lf 92487031319406406334308386) (lf 136349106503696) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470512451469814947858) (lf 12214435894) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 112434676557187077582389300) (lf 134153237332006) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371656237060) (lf 981891930814890000) (lf 93465468026916) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 119852807913496) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006221000) (lf 113255335444556) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 134148203995192) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638221) (lf 12080930868) (lf 1098997064119549990) (lf 103914654638221)) (node (lf 1135012671898681500) (lf 837768490630152236) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1990887) (lf 1004396184787566604) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 1098993765584724050) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 945832893065134092) (lf 10000375941)) (node (lf 129204361715851) (lf 79169937670160) (lf 7969939299124273365052) (lf 129204361715851)) (node (lf 5167996941) (lf 819754093865517108) (lf 5167996941) (lf 5167996941)) (node (lf 7449731119) (lf 122608163455012) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3244397) (lf 945837291111645204) (lf 5301723143)) (node (lf 33538930286643) (lf 113254932512792) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045651) (lf 105565599039546) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748852) (lf 972870984376451114) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429642887) (lf 117660831105048) (lf 129749620293668) (lf 14429642887)) (node (lf 138001394393267) (lf 85767544471580) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855819) (lf 119860592590926) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 122608163815484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 107214866645050) (lf 8117414162626811232298) (lf 221207)) (node (lf 12953559201) (lf 12214255660) (lf 12953559201) (lf 12953559201)) (node (lf 7315693605) (lf 1004418175020449804) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 1062970471157170268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646725) (lf 3342661) (lf 8707754992490189996044) (lf 1646725)) (node (lf 59927477723149) (lf 95667175669776) (lf 8707836089169320017990) (lf 59927477723149)) (node (lf 1695823) (lf 9298059832039456702516) (lf 1695823) (lf 1695823)) (node (lf 8657969257) (lf 12818645028) (lf 8657969257) (lf 8657969257))) (node (node (lf 1187981) (lf 3408249) (lf 8117477200926966628372) (lf 1187981)) (node (lf 33538661720085) (lf 1135006070465789976) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 900825483691229248) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393833) (lf 945860937054306354) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959644171) (lf 1080953531236483100) (lf 115455700910116) (lf 3959644171)) (node (lf 68723570860085) (lf 100066027552796) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556701) (lf 131956025983066) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 108858631249990) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237135) (lf 13423108168) (lf 1062947375842525234) (lf 1237135)) (node (lf 47834057990151) (lf 109956800512044) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500755017) (lf 105013292859412) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473689) (lf 666609713215078412) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624369291) (lf 3162451) (lf 765693303332306964) (lf 13624369291)) (node (lf 1974447) (lf 8855301925681393827856) (lf 1098993765584797778) (lf 1974447)) (node (lf 5302198289) (lf 837769591349788726) (lf 5302198289) (lf 5302198289)) (node (lf 16443662515) (lf 14965735462) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 3408255) (lf 93461307244580) (lf 12013756563)) (node (lf 31339772796951) (lf 981890277923356696) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 136352327729216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477912) (lf 122608834625592) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 51131384569869) (lf 1597484) (lf 1062947375842476070) (lf 51131384569869)) (node (lf 95509714816837451367415836) (lf 85767544733724) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1827035) (lf 118760074371160) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 1062972121162809418) (lf 2056431) (lf 2056431))) (node (node (lf 1335331) (lf 119857706909780) (lf 1098976173398753330) (lf 1335331)) (node (lf 8486466157489704943750) (lf 688172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 891794096455729172) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 909804095509135372) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p35414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c6387870d0b5d02b6056801301614d0e03b8434a6831c442b4875c88e3160c0688470a67f01dc21b533d807e4b24015533b8e16058419b53398c821e4299bc57f075a1c743c853358d12040c15b41b78cf216bc36586ba836b06d40e681b6a6670b4426d80e902394cc62dc8214a65b175c02483e6a64f0b8412d8216a63703dc97c47ad8f5a489a983c65d0c3d4bee3908572a5f300fc97ac1a502494ba610087fb10aa22d410a83d70d2e17a2380c7130f211bf638087750df948763d0875690db069c0574861917e1ffa3dac72708ba18923d6c8610f5a485c03b904108a21ed2407d2cd10a91eb621d886125f248ac407866f243a163c03280210b6216642cb92fd25ea21543d6886d084e14ac258480f90c24ba440791b300ea0204993480fa5d244e4100931b10c20194010801325f248ac2d8859b0b2e4c1c903824d26461fec3d6880f265a410403b80df242e02c422085fb244a08e40d3832d065e0be497d532d88a24ba2983d30708a24102983c01300ee037c90b80b1088206ac91252e9a272080443092f9245616c497e92f510aa1eb445587b5208201dc03a9217236617ec99652118eaa0e6a3dac5b125f248ac43092fd25ea21743da88032272080498d80210b36165c90891b3254a085412c82bd059e481c98391daa42321743da8803042644e2430d2f92456218489c92e924214cbe39384d90d454cb62c885d1230d4cae100803104ba085a992c1a90ae54c7e2f88620a5d3166c2cc82e5059e43048ed803d01ee00aa908d31f25f248ac2cc8595264a1fec3d6887f242200ec01e90412182111422c84db242e48949748436a4234c9440187b510ba44e401c886125f248ac2d8859b0b3200ac90890c109b64ca620783d6a64f41042229216a423039440187b510ba1fec3d6887f25f248ac2d880f701f2476c90e86710986127c1eb84dd24214c9689c8039040216c410a532180764c5298fd1390072080497c922b0b624c7c01e90c105ca4bc442e87b51006085298fd1390072080443092f9245616c42cd859900564c7c42e87b51006085417282cf26424302991c20105c2093410b532181ee476a98fd2f107b2430426180f924394c762f982570c4148462cc85930802101c1fe921090c3218498dc03922714c5e42c88bf91b622fa430c861262e44e298cc19f25a94c5e8c38203009a012c00e801125f248ac2d8859b0b2e3c247868215057a0b9417082cf2182481c8ed82b906760cf48d981e90426066c96b904090c30074020804f10c2484298ac0df0155218640187b510ba1fec3d688610b9e4be491585b10b32165c20383e707ae137426184af24394c4e170930b8e521a8a97cc5c724524c2c89c80390b624be49525301a602203a97cd2f9227200e410085c7245216c42cd85951e123c3412e825104b641048d99207048e0924138833b23b6085415e82cd218200fc0d292d6a61b094495252f9a27200e42e392290b624c3497c92fd07a94be689c85c724524be401c85b1262321743da930f90064a92986c44308b6485c03b9040a617200c3da885d227200e42d892fd089e0f523d8c7b111aa1a8a984c6d902820c42983c33b05714c163fd92a4a60721b4980c8eb10a94bfe32e8620a5fb103c91352fb8572476a97cc25104ba46cc03a9040a5ef21b447587fa842700cc102824f0b8a084a97ad2f12182008400983d107aa1354019922520824bce0d38126a5e3170401b84db07b14bbe26380eb02394bb62e182e5042d4bae36c814109f94ba62958537243a19bc07584a0a5cf0474972c8010fa723143e952e3826a1b0c970c1530de24b763f088a911cd04be3888546825304bc00a81288c4f01d40534623878e4b722c3c6270b0e188a96fd2c90249111e2f884470c494b76306808108694b6e350858d0bd14b6638d8348a5af049401092c925ab038405352c981ea03cc0f4480789ee1b6a003c5d1000e17a4964880688e3194423852d38b06194423a476184aa44723afc75f0ee61d8295ac20b05de4ad2406c58308e11ee63dc880ca5a3202c434c8a710d14b3e475886ca59b1eb44304007800e00042e88222a5972184964c8eb11694b1e475880ea58b008409648b7904621ba442c7b1110921ce00088638b9e0f923d7c7af116d209e3d8882690471ebc4314809901223b4411481390e6204a961c8ed10114b0607b812c90e71ed4439482591d6201a408c82511b6204295fc0f902591f3646587cc8c6f04ec09f802a8c6718dc2ca8632a57b04f409c802a960b1c440b4854687770e8c1dd4aef80aa016c01546bf811a035a35cc6bf0b2e1ae2571caef160a0c9418c8ae2960b2bbc649831716092bbe191831506422bba95dd2bb06ce0d4c5e452bb997e0d6c5eb52b986b632f295bc4c9097a487295ac0f70cfe0ada959c1cf03ae06ca90cc459088a4862958c16502d210da957c44508b6486a956c191033a07a2955c1d103b206ca953c4d5097a488a952c20104254a8e95292a3254e453c16091e8a54b4a9416b82bf05a644ba954c77b0ee6059c1a552a7858a0b6c89352a3a5464a9695282cb05c24492952d141058e4782951d13123b20b3c90752a1a4161974906529f88fa348a94ec48508ee2a4294dc48308f2343294cc03f02594a5e25b84c921c94a5602f802aa5274a4c838845925094a4e22d845720d9) (ReplayFast.packedGroup 6 0x1f6e3f287daa6bf1f8442741c183820ce29a9c88510b54d3e44784e2a67301e4999c08110194cc6025804d03d11ece3d987f4a65f072c45753238c8a11ca98cc5c127694c4e3228666a5db0fa427f52e990720cda971c1030d120ae2130c81704c14b5e008801d0259240e105938a9203170497448ff807e4b5a47ec5c7269d23ee28792e291e716ec99748f18b864c4a3dac5bb0f691afe0f686be91db15e49d048eb87624e72471c45b26e5236e387933891ab0e8c9af48cb8bf64d4a454c03525d9229e2e19322913b0804998485380764c621dec03726650a76103829c841f080410743a787460ef2136c3a904d908e61028238846f081411b4309874e0c22112c2030449088610182208447080c11142278406089a137c3a904dd0cd61d28334842b080410a42118402084210bc201042d0a8e10382a2853f081c14f43b987460ee21dbc3a3076d0ed61d183b48a6b15e429a47ef90a61fba428c85310a121064298840906b214c41a41cb9152072a3f5c8a90fd52116454889c8f9f22a43e747e191521f82007c845001d201642288048f8b21143e247b3914e1eca3e1c8a70f85221e453888680df232c03748c99196232240cc8cb1031223e471888e918b23cc478489991e6226241dc8f3107520b6479882c902f23cc40b48ad91fa22b23dbc8fd0f6d225e47e8896911723f4445483991fa20e2417c8fd105d22ce46288d4914b23144524895918a2252421c8c5108520de46288369147236c451487b91b621ea438c8db10e11efe46d87be912723b4449487991da21e23fcc8eb0ff11eae47587aa90ff23ac43f477192061dc2458c8ff0ee122be4808770915b23ec3b84591915e1642455c8ad0b211fe645585908fef22cc2c847f5916216420e5c7f703951fce3fa81ca8fdf1fe40e547bb8fe6072a3dbc7ef039501be3dd806e801f1edc00747b38f66003a3d5c7ab001d4c9e10085bb264d0cde1d2833686730e9419c45338af214ca270c57b09c1138e2bd84e289cf15ec27344e58af6139294fc483253d4a5e2689296a76308249d853ab8afe4eaa9cfc3ad273d04be2bf812ea7070eac9c14cc1841233029c2c3ad27094e3e1e4938ea6e317ec9b85349878e4d229a5c3c726954d36344934ca67f0f1c99f532b8b7e4caa99dc3a526754d0e1e39342a5b30eb496c4b058ad22c1213cc3b104f111d62c184748487082412142478412091a122c2090489150e2bf854288730f1c21c4433878e10ca218c3c7086111be2c1846e88db160c23644738b0611ca187c3af061d0c4e1d7831289570f24255434f875a0d3a1a4c3ad06910d1e1d683468493082412442b384160aca15bc20b056d12ce1e484b2895b0f2425643fd878a0ff2280c5810a0113fe2c084fe89fb160427e430d875e0c32188c3af06210aee10582ba856b082c15a42b984160ae2125c20904950ffe1e283fe87f70f141fd43f7878a0fda1fcc3c507f110d61e38434886f0f1c21b44b1879212c227cc58109f113ee2c084fa87870eac1e1454b8afe152a2a3c57f0a8d15162bf85448a9315fc2a452b1878e4ac29c4c3c927114df6104937ca5d71604975533584164cd2984c3af26114d66150935902394ee60d481288fbb238c3ee47f18fe2072a84dd09b213e13448cf489191522242419c8e310654ede0b381aca76b1a849d9c3d7233b217446b5099a13246729d8c27100f2091a9d7c7d511ad4eb6314862b0b5d4eae0b8812ea753082c389870d0575033606680c900554e9e26784c309b6438a9d2c7110ad21d6a257c3c9095d426e26784db2135426626184db21314e8e0f7835702b206123f6c8530fd94e860b0870b092a14ca9cfc71306914e7611e8348a73714542838b24a733190c32085ae91c3238c4705369a1ee131493e4bcd8eea1df43ab4b6d806e046c9b483d6895f1a242574b45979a2dd45b6835516894e5e2c086d507de13fa8ced09f098a46729cace2b098a3e82922d0d5098a4912257c103095d4e4e82784c51fcd33061e3860d0b5d2f366608bd906ae2f329c8c03f0c4d0d2e1d6834aa71f03e4258538d8b02148a9c5c2bb005608ec0b7834ca71315fc2c084aa8543081c1504cc186c20db46605387879203e425753858e260d2a99cc7a126714e0e3d183c2a7030f2425752ad8f121e1c956434d875a0d329bfc3ad0e260d329bec60d010209229bdc5b70bd108d6102806704694de6327864b0b5d4c06102806704712a0e5418b79011a2f7262cc2572601311628b8d1495bb143c2868d1a95a32b4456e844320ed2b762208ad1a0ce115c8314acf95c62b3c5688c39064e3112568c31b063e3162567cae315ba2b3c18e8ad0a6ef1df43b986fea6eb1e54399537380664dba9b8c20500da08e29b7c5bd07b14c0622d85bd0be60814033803304724c041ec485d914e21723eac8a70fa94db62e387510d6d4dae3a986b8a6d3217c3ebc8450fad4d9e2ca85970e3d4d960898184a6c71e8c3ae53618c7a0ea405a826ca6bf1e5c1dc535d889e16f41ea535b8b761ca4312535990421f429abc0b10f3e1e429aac3c50b0616041ff535380da08da410c8eb10414d469a886170c3234da9a8cbf10c2a303a9a7c5af0d4e18b29a6c10309650c1e1d38306a69701dc219534982d2059421953478b0218dc015816303d14d16423881b91fa206a3f2c8f30fc9)) (q (ReplayFast.packedGroup 6 0x101c742950389d2530602783fc9ce75404a7a87fd0f5e1fec96794f7020e38b461d83ad076217142628e8d0cfa53a417987530d6a3a6436e94cb1d0a13a425593810a5614dc010801d1d1253041fe859d0b96092c2f48e73079601b42fd8426aa0353dc2688e90a9ff0d5c1b88cd0a9ef53dc716803529ea200c42e83d729fb103c74c54bb9c5a0eb41d594df29763a047398251049e3a6c6cb94fb8eaa53e60d5839aa9eb38b401a94f529ef38b42dc8e98a9eb38b461d82bd042953ce0d583ad075653c63a9839aa9df1b9426986a098332004459869e95970ebc1d883ab18320c7c56554bb9c5a538ca6e94baa9db113c31254eb8cfa1ad2a74c3ad075e539e081868905755396300862ca9b7083ca6d809a9023000c002823910220a8aa6fce2d04b60934a6f54e3875a0ec4a6754e197b20c6c5e054df9d3639cca6ec3ad07624fdaa6cc1a50729535e33f82b4987730ec71654b980ce027a73cc32f0be64c0261dd4b91cf230ec16682c71bca3a04a6b8e990b7204a40d28d9700624a94a6c94db8f7e1ffaa6cc3ad076205d40d481a51d2a365c22c809f00ca019c0348e731d12183412554d7a97239e461d82cf1d3e0b1c74082cd1bca0eb41d58395072e06943a894baa97b52f410a54d5834e4a62a69c67d0e9e1af2a68c3ad07560e5aa67c0750485533601a811b25cb4b9410a54cb880e173c9bd54c987620eac14654c789d24e1aa62c67701e2127aa61c03d1cfb03e40954c3b875e0eac73e8acf00721dec3c48e990dfe22743fe87af075e0eac56786dd2982103c1d783ab18762b4c18d8c4ea983100420a937b0b9e3a12a5fc77b0f121be2a5cc3ad075e0eac15a933528ae19fc7468de51d3e131c17280350b86085440088b329721b745678e7ca97b1a844598800a9773a6c12e8d96a9730eb41d782b50cd219fc3508e9ea96f19f49c754a78a1e529aa5ac36b11a952ce1d28707115952c668c8d0d09022a12a04c687281152be0eb854aa7a72034239842b27a552b6208937aa95705cc38e85468187030c062802aa76b4ed41d354a982b21c1c19b43098d8e04dc18454a7826a1b0c27154a5900a1fdaa51c5c507ad527e95e802b054e0c4299ec07504124cf29a8d49f26a2302aa50c31f02661b14184549fa6a2359c30d8d32988b311491886e92521311637286eb24652b7628785151a91142e56e8b2d1612142c5924add95ba31146ad549d981a2f9428b8ac2a93705f40bf8feaa933185c39c549782821402a4ac6c30ddd49b6568844508b649b207ec10101fa07a2609c6190c2a304a64ec133026a3272a49ca9f08f6350a9f9c7970e0a15549f95491875a059c0f45425819e1914a12548f82ce0d32a46c31b1659522e0fc938290332064a45946ea867091c3249432a9172064a44c06128e751cc69a54879aca2a7c2408d42a90b19440688472a907467434e5451826e5142a40c47101a219449be8278a8ff066c964547d857a515c951547b80ea51d2a3cc28d28ef07e41c89382a87f50fc1ea54758c06091aa39cd650906346a40cc2891031504e1c59412a6670b3c8dd4819850e09fc54f8cff1032350c23d8d34903330cc05a81f5181a1e8432286670c2218a469a80911032205466c871302ce4dfca349333048d20561158355102920661a8838b19b208ac40ac263102a206440d884d04da1d941dd546fa8de2a7aa38c167270951be6b284871a6951b633f86baa8d7056c2a99364a8d307649d8834ca8cf00ec05354658fba052aa2ed45d02da0acaa2ed33528ba0ad2a31c10b03d60612a30c7050e695126a248184a8bf2e542b08d34a8bb1a1c2a3545b807a018aa2cc1390619515e07b82b2a8ab050427f545387920f1c2a254518d8e0c1aa27c7730eee1524a26c1d91019512e3f68186a8931fac41f47bb8fba1eeaa23c7ed0e6551160ec8548a887026ca20c7c510bd50fe2f4943d8f5e215aa1dc1b5036600f402b9418a8170eb4a055439807a4cc4015543787d211b2a1ac7dd10960e9aa19c60d101950c62ed83fca85f09f4123542d81ee50ae01e812aa85316542d286baa84f0a24319542587da11caa11c3e9082d21163bf8666830704340c14535908a14d2a10c3bb030e1fac427541fa7d20f5aa0ec6830db5506e0b1816515dd4d1e0529346a833058c0b2802aa82f04cc0a954158cfa4e1aa09c16726fd50463ba877d0eb9503e3e288c2a81b1b443c8540b8e2e0d2ca04c6830f21501e31f826ca80b17a4a01c7af0ff95006019809ea7ff182c12553fd8e360d329fdc77d09f94fe60ac8357030d4f361b893cc867305643838338a7ef180c12253f58f2e4fce1dd873527e3231442453ef84560ce29f6c1530fba1f2a9f5c21527d3201442f53e78e16106c29a53e587724d7c0a953e3a57a0c4a9f0c71d0a954f7e2ba8548a7bb1b1c09b84e4a7b700fc05442b18e2e05ac158834e912f225c3f153d98fca1fc23f6c7ed11f14f5e813825d239d4f56157830ca7a70fac2d746478c8e199a9e8d3b507754f3e09a8152a79b1e5c1dd47db8fb605329e5c1690a914f262df93c784ba4cac9e2c8610c490706463881b1072070413653c382e61c742a453c187d211ba9dfc10d03094ef60f793bb8f3a0eea9dac7cf109d09961dd8265103221329d0c077015d4e763888548a7171d8c1dd48cf90a2233a9b9c7ab10a9) (q (ReplayFast.packedGroup 6 0xdc3e9886c985700dc26188d70faa21b608e8175015d1c9ea748e4d098619bc15e85a51f1a38c43938e6710da333435188d110fe1284295933f1c8e17ec615486d8e4e399ca7495491bbe169472684c30cde0af443686a3199b1c847ce486d91a200fc7c68e310f06076c61585fb1c8e01dc716886d0a8d30ae61d82030ff2174472f47278b4a3e3471894e91c9a130c2f98727000a55246ef82eb1c7a1ca412a951711a7217422783d88e4f16947c68e310be653a472684c30cde0af43938ddf05d638f439482550d46545c4698887117e128478e935a8e4f1694a748e4d098619bc15e8c2b11ae1a8c3908726985719bca7e4727875a0eac394872717fb38f447dd4f91cb11e3ea7483ad075e0ec41d582b328ae0ad400a80e50042169433f824b1c6223ec1cb8e4d1bbe13143c183ad0f1e1dec1d883ab072a06ac5828e590eae38b4723852d199a30ac1158bfcaa2f2304a7654fd898a221c42e84a125e23c762958443267e391a47dce6d1c9a377c26280370cd238f41718f1d11f63e747334f1d8e421a8c46b80af0faa05d497748fb89b600dc1d683ab05c61ca44788c4d18b6235c1ab94fc8c2708b42db8e5e845b54fca7483ad075e08b430980392a9655f46dd8d8b098a23ec78e8dd891f7184c116954b2afa362ca748dbb098a03ac01c82e50cde085447d880310021f544599516aafb53a470d8f932afa0b9426280eb0072085440187d510ba04741eb817508023792abed4e91f26131401c83ad075e3f4478ec67f05763c7400a801d042a200c42e83d70802018aabdc015004202aaabcc5f30c4155de01d957580c655ce00d80aa9bcb00ec6f25571802a55be01080a89e3b0eb41d782bd05b20ad433f8f1caadb0f6498b8620aad319fc17682b4aa9708b406f8dccaa870394aa55527802a0084057551782361a841d783ab26170c7c1938c8c91f70b9410a866f098e03ac3fd8803100221fc3ea88b3093e4bbc08d86a10d4607ac3c988fa91e3131c337930a8c2708b430948d9843608cc3fc4613875e0eb4a2b82bd0072184c74488d88c270ebc1d6945705d60af4a9885970b4a19a495a94e90c2636ec6ec8da909861a8c47887210c6a374a309c3af075a515c175953101ee4ad4a7486131fa23cec33482bd0d461c844788fcb1f3b165ca934f8d875a0ec4a8b4613807e184c01f84c309aa4bcc7c646139f3a12f49798fc4845b53a461d8203075a0ebc2e88039045a4ad4a9880f728ae19a42d28597057a0bac44e87fb100620043fe87f910ba22cc3d79569007e30ec2e887830ef6103c1eb83d50bce184c32a8127034e1d6c3169542aad336ec6ec8da51f03130c60fc6e70d4108b601c94e9075a0ebc1168e091b16307c2618e270cfe0ad415e8f80983f00e461d85d1081e0f5c42b87af183d4ca601c822f913a200c42e9328845b08b401c889d10062174a749569045e36eaab4c0391f0322743fe87af187617442078c1faad2179a117c4c5265108b601c8c3b0ba253a410183ad075e0ec415e82e505660ad407280210cd2169433f824b1bb23b347ce84c51f024a9420783d710aa1fe4116822f183d3e0661d82030ff621fc3fc84a10be617ec2958fd71c5a3e02ab5c04f00c555a632a956787620eac06f828caacb0eb41d886032a2d558e12e92a48f6b17cc3da55618a5a109aaafc40f07a9557615e889c90c32184310555b8b9e1974aad4447813e1564223555b8812179aaacc6eb0bd1555e2f985f11d8a544c7ba5555865e2042aa9cd9b2a2636d2aa8c5cf0bcd22de45b842494a70c6c529554f842a55369f483d49913322418f8ce2aa9703ac1d683af29d20aec33f8f9caa9303a40758e3529d23932aa3c4dd2701551618f8327176d550e7eb84d51f7d55062ce8634aa7f16dc2e28e5eaa7b06a41cd553b8caa18c2a9cc2f92a620bd2a9bc5c70d6a54d62d2862caa67164c2ce8630aa630eb41d7952f81ee0aeaa96d2dd029d1cae39586a2aa5718049a155298e9e1ad4a93c5a50c69549626284db09ae39347368e590cfa548e2e3874f0d69546e01c951b042954862d286b6aa3f004400e812aaa3b1d4435e551b8ffa1ebca655519a83e0852a8bc07504955456033809aaa270eb41d895118c1a0204125550f912222baa86c43d0c41542ea0185e6aa1317cc3fc4e999d3234baa7ec7d5023953be2fd8424a9bf2c5474ace95194550163d58e9f8ff6085274ccd350a1e2c425c1c52d17053a5618d831f19d53a062da82d11d01219e44288669d2316e4a02889c9d1b143c54c4e858afa03040e54a3b94760c7451e4e818ce253ba739d29d1a1a11ec5424e2d8c024cfa6f2c0631b2f006c0544c3b9b2e3a542268e2d007217146cb8e951ce6379461d82bd29fa132425e84d51d223a3474f82f11d02537c10b880310ba0f547428e98a9fb38b401c85c518760af4a5dd3eb07b13a2640282149b2f38b461d82bd2976171401c821710062174a7e8e731bca114421d8d971d1200fc0d393a0aa0f1fec40187ff259e1f0c45f84250136120431054fda9fa0f52a82c6dd0a51540603494f790061f0c04f54f5a83e085a1f0c5cf07c13a167398de5080e3a14a63859f2a0939cea7b8e7309b63a7a74dc537267d39cea7b8e7309ae3a52739ce732a0253dc2c985c71d323a6c2628e8d2a0a53d4401885d1c5a00d49ae55058802) (ReplayFast.packedGroup 6 0x200c43f885d07b2115c70a81ab0ea615cc29585371c120cae078832a999b171401c92a48fe709442e280390fe6234c63e82cd042e0a6c3fd4c7d8b8a00e4773845718734c441ec48d3875a0eac0d588cb8ea60e623f9c2510b8a00e415e85e5842e234c401432b8cee12820a2c06f045a179476a8df71b5200e42e282cd042a200c42e8c7d1e820514227936e828b0514a718eb0828b37dc63e8f410072171476a82cd042a1ffc45f82510be653b439082f30be6094426d8f47098a3cb433e80390b8a0b3410a87ff117e200441b87fb259e4b1c4028d7b1876080c1d083af07561af435c85950dba1fcc79d8ef91e4e174417e806d11964dc42218c930fee30e4195826b06620ccc21287970ce607cc0a28e85115d31f601c85c51daa37dc16682150ff6559475882f30536131426b84db1e5a3cd463e8f46995b1d3c46cc5c70d790a6e61d8203075a0ebc1d88c3f1892305414d88d88fe7131426b8f2d1d363cd22f2c06f045a074c0ed85e51b4206b416382f30fe5324e22185f10c491fce61d87f3190f0bf46d24c7f849a096c6cd94dd1ba51796037822d05e6179261bc5c71857180431a478f900621741ec45e5875a17943c78ded058e31241978c368f1f0eb41d582df1892314c1aa8ba88bcb1e3c6f684db1dea131476f867d09ae3b9c16f85c5007208543ff87fd117e1ebc615824d0bca1c843a78ef118d717cca7645e598761ae435e86dd0b8e3bac77885d10cba1792615d4e31d491e3e61d83ad075e0eac1638c2b186e131426d84d718d60bf43c74c6b98fe171401c83ad075631ac78c825b0be2110c10b87ff117e18945cf8c8586b22e8263fd5651d9a3ae47608c7d8b8e534a635ceab2a263c0261bd4e31bd130ae16383ad17fb09345acc32f173d2d3642888e880df08b40378e3891f71e6c444c6ef11d221441d344638f360e9a0afc52d18d501ae101806b0086003a037cd9102be01ba113c2f10731057e113815f075a0eac2318ddf09ae23ea231c3ad075606941cd422782be38d461d82fd075a0ebc1d58e3d29c638c41978c7d190e0dbc5da415f82be38d461d82fd075a0ebc1d582271c7a222417982f508c61abc7268c85192612f41ab8e59034e2d82444c2bf18760bf41d683af07561e3e61b8c3906aa2e72231ce3d1c6a0eb41d782f305ea1abc642878f065e55947184227844e393444482bd07262d3417886af08c52d3617b8ae1807e2b2e07c81269113089c72683ad0756222472c81ab0729222626b8ddf007e2222113c4c3097a39b43a98e5882bf38d461d82fd075a0eac36e822702be0af415f82c5058638f47368ddf034a0e643c787531c9a12f472c415f9c6a30ec17e815f064e2b2c1d783ab075a31f4a718bb7045638c20afc6dd08c600fc1138e3518760bf40af8e6d098613547268e5901f24bca478c3ad07560e6a0afc78f1c9a12f472c81a702be1ae41788e3d11e20cbc7188f8d11e716542d286b491e30eb41d783ab18fa321c1b88b5882bf0eb41d787531c7a538c0af8e308fe70eb41d783ab186e30e41ab8b4c8f1f00fc73387830ef6076c07c867d09621e3c72c85492a2638c43f9875d05e222260d292be8fe70eb41d786b905e238f4396832f190d1e3e33e80f9096200fc73381a70a6e04b472382f1088638f41d683af07562d74645835718fd118e71a8c3b05fa0eb41d78ddf098a136c26b8e4d1cda396433e84630ea638f41798c370d760cbc2ca8f8d1c61118e1d683ab0d7253e417942278dba38d423182272a4a377a113ce35075a0eac01f82271cda130c26a8e4d1cb2069c95f921105e9089e61d82fd0b8e089c72684bd2a523962113c5c72aca38c41d683af0cfa1ad43a88e3d02bf0cbc570406f9c6a30ec17e8d9100de16242de85c11cce39b4113815e88c755947188c3b05fa0eb41d783ab064e2b2c63e822b176d089e16182271bbd057eab28e31075a0eac0af832f1c7a1d441cb839b05e205d46ef80e9006e4d620afc3ad075e3202037ce3518760bf46c883ad075e0eac0378ddf044e057c61f8c8d19020c9c655846305e21abc71e83591959118e71a8227075e30ec17e8c3f007e39b417a86710d4206944688127104203941504227875a0eac15e82bf29b238f20afcc3b05fa0ebc574406f9c6a30ec17e8d9101d200dc16180df00de046c5b687d310b60f641d7848514d901be161803701d230ec17e8d911ae6051c0a481451ca600ec0af8063082a3904024806e82bf30ec020804f1c82175c72f84070f1d01be61d85d704060e8420183d710aa4b3441288210f560f94113829d02be1184231823100de1fca3c7c3d7044a1c9e3dc885e8c2708842c682a0845b0eb41d794e9045a184c6c88e4d0f1e0af43938e6d05de19fc1768ddf0576550c26280150042222406f80a6911322242e38ddf006e074c0ed8175036204743a787d310b60f6431a86010876391a444cddf1c7a538c7188e670be609542278037075a0eac1ec885f10b21f5c45f811d0c4a0dc4436c36519791c9e11694e91c9a19bc3098d910f1e0af426187272a62377c1d683af057600540728021006e33344788e671c5a14ac25088890fae21b2478c22d29d2393433786131b221e3c15e84c30e4e54c46ef83ad075e0aec00a80e5004230ac3518721075623c44798bfc999b39342618e47199a216c21d92f0999b)))) (q (q (ReplayFast.packedGroup 6 0x371426883d710ae1ebc97f8dc51b4f1bac6d352e58a1e31c2744cdd11b6616dc7448d8f006e525c9ac4e899d123744a1092e503aa07742bf8129036652ee3a7856aa84312b46df8dd11b6616dc2c08ddd260e130c1eb942110ad12b62c0857f09593a269838e88a6b34d641eb4e89857a37442db938d0dba4bfc45d8e891b29525e26d84c51bba36fca36c67d271150863d7940525fd12b607c84aca80b1b7429148098ce203a41eb885510be216c41087d71011500e1e4934ca6b71d5499252e5a5ca4d6a9c2c2e504294d6e6d993070b6e0f549acc8570f5e4bfc36e938ca60f00e46ca52e5a6524b949838dcaa65315fc2c1930f8c0210c2983c57f0eaa15aa6d9c5810b06100420392e71b654bfe2db85810b06532c6d98d990ba217a4979c40125cf013c1fc52e5888211646dc52c38e3a05cc1a652bf8be216f4ab646758cea1c1c1514fd787124e127e2c7a50dfd1c063d087009f7f50f42f34f8d882216dcaac4e8d9d1a2a7a7bdc32d0491088e02482229e8f01a422495609e6b20ec19b4f2d80d217c4a834ee78c063b9a713c2591c4d3c9e3e1930e9e3b0cec9be47d190fe1f42414c88710513c3e3c286669e03127c00583e69c1309747044ea58c063a9276ac4930a9a3b52778c2e104b2085a773c33b04913b7e37285189db31c442a14ed58a8614b42248d269d9b14b46934ec18c0618d275cc6030c613a96a9d85e69d0b1b542d74e598b724a92713c2df02f24b9c10b4e218c0210d270ac60d086d38262d9955b1c07500c9524dfd88aa4bfa6fbc7110f2137c6034844b013537b62948daf1bd31e943c84dc78ad605a42ba4dbb8ad615d46dac1690a9536be29486cd0a41366e3cd932e9b1717c432e950c990f0cec15c4c1580d217c460a4c818e4215ce0ba857298ff17cc12b930098371c4c3ac4c15889610925dec4dd0dba14925dac77d0eea209e3598758902301fc040834c8b131b64a4b429b809e0ffa118c0f1058e0a8c1188216801b0a6c2c482110ff64b1c410800c85370a7c40888271002083a14cc2ef28d900266d08009058236920afd35307b100260048da91196371c17885c5007230ec0af9553176a36ec33e829909923704a638da51b5e0bf42eb8049042a089496187fc85330eb41d78c3f18920a6414d4bb5897a03c414d415f9b8e1e0c0ed84190a9252dc6dd84bd02bd232e17883ad075606a4465400998fe00e42e282170ff64b1c4108bb51b36544caa992cf104a30ec3c1877b03b61e246d282fd177a0a842c7858d0cd219dc1128dbb001201249c78daf0a561524a6384270886374c37f9522977b30ec00582250ba237325dacc3b065e321c0064b378cfa14dc9c7400d853e0a742c7800d0471202645982a3077a0d94351465b8b8a187e01c82148c270eb41d594fa8bcb170c3388215054208c641087fa845f08bc3fd82150b1216141508809044108be41288210c2505160a2806f045a30ec1d780390b8a08bc6d08d8b059a03a41188d9b1b4a0bf410a87fb104a2084150858d0cd219dc1128dbb008201246d785e51b8213440a48ae88bcb0eb41d8841509d20ff49c0859d0042092a118c2311b4a30ec17e8bbc853730ec1d683af076230fc6248c1b182908c607482cd0b8a00e426284d709a2136c6dd8dc71b82376433e8da518760bf410a87fb104a208496782a1053a163c2c68221044a08c402080491b5e105427483f90956117c2958537085236d2117c3ad075608bc2f28ded09ae136c773829b1de9179611785e50c3e196c26b8e1a8cb708bc2f2861f1c363ee426d94f31fa1187e32d8b371c2a06ac6f88c3b0ba2171401c82fd058208543fd88251042089400582a10ce2187a59bcc3b0ba2171401c83af0992383c6f882fd058208543fd882510420884112800b00920a746fe822b082a2ee41e58bba8cb7171401c82cd09ae134426d82150ff6209430f81ab1f4630ec2e88f0f05fa089401d804100923d5c06f841500c5187e61d85c5007208543ff88bf06a20eb41d783ab07361c8464087530ea23c3c7df82fd04a217cc30f8bb5176e2cdc32d8331199b07bca104c8187560eb41cd87211f8a1d547eb82510be64c1a2f2d4e3075a0eac6f484d709b63b04766829b835653c2117d4e30b8a00e414d8ea51bd20b3411794e31d890a6e2f2829b1dd637b477a82e518f9179614d85c500721794117829b190217941a88fd10b8a00e461d82150ce203a43fd8803100220843ea885d11660a8415183bd02360f5c1ec86a30d420bf4182833103d6145c2b08793030e1bc447087e69903179463e8e1a983708c460d4c7d8b8a4ca23f9c5c500724faa2f2c2cf059a389a14dc29b0bca37b461d8bbd05fa37c22f2c5c5007230ec1d683ab0bca1fcc16680e9177a0bf478c8751073605d40d5811d1e1e1f4c220885b07b1306e2e2803904060864a024bbd875a0ebc1d88c81183608ac5de47f38b8a00e41d683ab1de21d441cb839b057a06ac7738441297517962e2803904a2110c1ec885f100a085c15e82cd11a631f214dc29b0b8a00e476c8e03059a03a43f98f7b04a217923f9c5c500720eb41d587511bed0a6e03b87f3199a388477885c500720b3470482150ff60a6c1c98e47807602ba704c0e9059a171401c83ad075637de1cd817525ca0472666c751186d1fce2e2803904a21fcc6f68ccd0ff6) (ReplayFast.packedGroup 6 0x17d67388e5109862ffa297c67f05de32b2270c66f05b63e02223c44508920f544f184468893111420883d4888f3dbc7db8f8b098654c2212d44107a902667038099087e118420ec5831a4502660238e071c0201a40358445013210747124099806616dc58c83d510ae1ebc42f87c50b0616046c1857f0bd2179c212856f02ea02642408d3d1a72141c68f8e12884b2c642db803307aa215c3d78d830bd21b743a78e2b0dca4e34709441d9c0e01ac222878b0ef2184405fc6670cba34ca023c06b088e10947038b1d008e347c70040479c56386426a85b5006653e442a92cf089201a4281804708c2108a023cd8309aa16d401994f910b622cc42a92cd1ade16042bb857f0a5a14bc70683c9269a37bc10386711a9a1b7c37187f90bea10744578891017e13842718407008e0f926c1c5d11bcd353633886a1058a37d258ece2b1c32135403587790f0e384c37b86e51aa11efe36e94ca884b109458e8459095a160c3df8f691a3e3d442308d228f7f1efc21244998b1e162c78043df89320f7c3d54d1f8b02160ca694b1d8f0e111c3bc86f7084a01ac68f8b1d0dce1b947864d1f80d63edc3c387790dee2c743758f20963b2c747c28fb7099212b42bf8fa10a5a353258ec4d51aa11096223842493c716042008526884b10940188e5c884b3f242568f910cde01ac2da8f7300d2278c26184450b0215fc2c18d251a4e347c1ec8499083a109442a49e384023972223c06b163a111c4f145338ea23ce2212d2cf0a6610924f1c445006601ac2db946d1f2201a42c0857f0b06360c6928d271a3e278c1ec84970932107442a85338f561fe402083df0a65360e6c1844528da3e442c0857f17de12545f64d839cba097412782591f863b0c79c85c71cc5111e58e806928da1e0422485b70066360c6e8840f07aa217c42c87c5088e3e6c2e38e1f013e394412782591d763cc4731c7511d81387e2bf85531a6137462248d289b0712f476a4b1f8c0618ba58ed46d1ed23dcc3dfc459097a34a2223c8710f7e111a57fc0312549280e2dc8031042d226e296832a8fdf1ebc2f14447917e111a299c5cb26aa3d6a25ac67f01ee0bbc15c444780d217c47a38427088e0974728444780d2111a108c5c504210f76a5c944126dd0ce66a8858115b902fe2c085831a7901ae035946d1f2e15fc19c8e89097a387c7de80bf1e7e1d4c99240bf9cc6171401c8f170a660b4c1ee8fcf04b6085c401885d017e0f521eec06b28da3e5c19c84bd2a763ef219cc4b506720f7225ac5c51cc50f7625a85331a220f5c1ee8854883f01242eb83e487bb01ac2c0946d1f2e15fc2c18d4b1a9234e45018499092e2c7c2bf858307be0f743d587f900ca107c2f784391ef112d63c387790b0212d47d58add0dfe3542299c58108023d842908faa80d716042bf8fd500d650842e08f79088211147de8dd1163a15b42b58175034e1c8470f80372a9214cc7cb83c9269a4e247778669275d14ce3378aff25dd01ae7ea8b1d00d60ce601c8e6280d712d42c0806b0dba4e3456e8faa80d73f54035866f0b820f6442d88b30d423f54a788f1680d754a47ea85c107b2216c45988551042217c25a8d830b0215dc2bf8f9707924d3477795170ce21f5c2e082d1077a03a435186a103d6056c33a82a30542156429983650266226c44f883310821fbca50806b0671556e22185f111062214438885b084e000c9b7554b809e4d5258ec4db09862c7470f47b18f62216a7b0cb19080a3d82aa0c5932a8155261728e62a75f0b442bf84db0ad615b439081750b821a8c9d783bcaa7715fca5d5531888a0f62a94c57f1a9554961ec93e90421545e2568e1e8f6b095c3da54ed8afe160c040860d08714bce33f82b896531d4c2b74b1f882a3d8258ec4ad1f2d2c662c0858325e512d658c8721096a15fc2b54b19963212d4a7687810ef216042bf856d0ad602fc5878b0d092a3e5c9c484af095a19f47778e1f1faa1d64168839315a902fe7e7942108863de205dc0bb017e1eaa58cc57f164e4ca47bc8b1d29da160c2568b19092a3e5a58ec57f0b064ca47bc8b1f16522c7420d8b16963f387c9948f79096a15fc2c1874f1faa136c58f8b19961a106c58c53f1a7e21cc2a86c33b072d541e2c0857f280553f619d8394987300e461c54f988b20f62764c0f702552bfe9d786a2896b3ef43c08779096a2bfc3ad8ec9072615fc5578b270aa62c82764c4b51faa3c5ca788ad895ff3ef4a7c857f164d12d67de857f1d922b6457f84b5155e2c9c2ac8b2e896b160435786ab2712148c7cb8fab096a2c8257fcec915b23ef43c087790b0207540ee857f29fa3cfc1e181b303620bbc256834b1f2e2bfc357875d0a4638b47d58f79096a14b458f4aff8afe53e457f8af506b22ca2a7ec57f07262c9ca7ccb2f0aa22c82764cf17057a53e473182d305b20b0479f8e1f1dde069433f80f71ba20ae419d8ec9049e2b0aa7dc67f0d7953e673182bd1e2e0b640948e1ea9e70304a0354f185b6398aa76c5811649534e20a92e69127224c42b54218afe160c9a593291ba2116c7e753598b022a642c085831a7a11ec6974e8989b613147ea946d1f2d36ce9f887329b4f37447448dc51b4e3a246e29359260e36cc6e85307896e12b46df52ff81f212ca6d9cdb30b6e4bfc45c885d260e0f5a9accdd11d12363c01b8db30b6e)) (q (ReplayFast.packedGroup 6 0x4f6a19cc7790f0e3a8c7438d1f1d261bdc37284cf06713b3601a93849d97131c3504eb3898a54c2754d54b1d0d081e41082070ff20a8c2f78f7a9d4b06940944e89a56a39ea2efc5852a3216142c685df2979187642c88bf0c3937f60d381289bd717446f58e931bfa3a3c25b85d11cfe37ac74986eb0f0e1de437f83389cc7069c2b6433986722c8a709c039082254626fecdfd095a0a4a6fecdeb0ba23a4c73f81490f0e1de437f86eb165937ae2e885cf1a3e3a1a6f3c4ad1d1d374601f812a9b4f00e4a8c45918526011c035857f095a16447288d951c5a54ec7258e5d0b6e110425e83d110aa21fc44d8da71c6d36e603a82469b4f0a4c95a81e30f0e0c4a6c1c5c72a3935be0238da68443099c1104cad8b02160c9734c81807e1e040ee80f7096a00ac03a92f5069916462c88293008e369c01f82bd025204ac0d280f718b3316416082d31dad316677d82c71da52c6625e84411d99164603585b9052612b4023857f0072369c10a8e2d100621741ea83d72a76164425e88ab88763dca3fad2e515b116467c884411ed10a4e023806b1b1e378c1498e25163216442dc8b190072316442b87af10be20142e38d83115619a43fa8deb26f64a9410a86dd049a0af49b68dfa98b315fc7168e0707aa1104a9d8e18915715fc7168e070b7208046c1885510ae1fe43d785fb0fea37aa2c8ce2b008e363c1498e2500d616446f147f58b72360c752459198b215fc7168e070b7208046c1803908760f5442a885f0ff220142f785fb1bd601d41248215059e0b846408dee8527011c6c7857f0b0632b40358b191bc60804149806b0b7235bc6c18e2b18b222ac3d7843d0cba16442f142939bc6011c6c7806b16320a4c58c85b90afe160c01c955d100621741ea844319590a4e6b7806b1bc616e41008d83008e363c3fa85950072367c703844307aa215442f88250ff220146dc8deb1cb2096c6fd8de7042a01d4124824704ce0cec6f78293044136e62dc930c9b3f15fc2c18077087135be2f885f31c0e53b46f547f59bc6011c6c787f500d535362bf858326951fd62bf85830fea32b69a58e0699030cec6fd47f5840216e46c1803908860f5442a87f90cd2215c3d7937b0dba1aea2c8c5910fea22fc42e861d0d220f4262cc5810afe19bc3388e0d280637ba60ccd9f29da36e2600c2050b665422501cf7f0a5a3e6a3dac2890c5d02fe2db84d507a2216c42b88b30f5e4b6a023c047265202fa2c3c0210026049a22ec25302fe027a05fc0bf0b0e378a05fca030b0e011c03594ed1c6602fc72e845d0be6095c03385b300661ed473884ad1ca212f44718c5910aa217c42c832d10fe1f1445f84b5013e189471b8559065502fea768e3308b600cc2d9955f0be6095c033845b006602fa594c411295a50f41ea47b589aa1ed498b88e2940739ac2c3c04700d6280c2c38b291c4a306460084ad1f3530662e88e9c980315fc2c182010b7253b458e8c19180217bc2184c19a9da2c7401885b92609300696387f9260219dc337832d1de612d47ed4b199632101c7004b29808e280c2c3806b0be653b458e85b91bfa00c42dc8d4c8b0f011ca768a031bd653b40188b1d1d9601ac5948c1919023b0c60085b90f161de4333865d195a161c6a6c8c3100a558a656c57f0ab2357a640c57f0ad930662bf845d0ada3b0a600c0310b7215fc2c18c00965300c42dc94ed0afe160c0ba8b2903523b0c22e8c01a54a200c3ff87c3117e027c03284390bde37f2594c175006253b43c081dd069a3acc594880326564c9c1638ecf096a3aa2594c7c30afe160c219806508b6027a58ec25d049e3b2a501d329008d230623f8bf88fdf09641708a028beb118420f44e1a882027a223c821053d02fe2bf85f481331fbc42b4047808e026422380bf09c22c7422585f100d200cc03585b30afe2ca4390862511821f0c04f81750ad92ca60238099088e02fc270806b0b6600cc58e8069089615fc2b78175013e1f144618d8a963b00cc03584e10b66392cab1806b100621742d9845b2abd17d642f88590f8a22fc04f8c810c49138627080311cd5138603584e10ff6396473544e18bea20944108b1d00d6078c3c38e6b1e360c4c74e84e1256a174411282fd1de52c762fa84ad1f36078c3c3800b1e3639ac1898e9d09c24ad477982c10cee0bf415049e38b6e557a2fac2bd095a3e6c0358f1b0bea0bbc7358ef3140603c433b87fb10420a8417e8e9c8beb3c6c03587790f0e3f6c37c86e71fb612b47cd938d1f6212e460040bf888e011c04c80bf0bea3d1412c8e6a8beb12b47cd806b006615fc0d4852f1fb619bc2b787211cd604a42da82bd1e3655743738c188a5f06a42bf8b2889c33c6c03587790f0e3f6c37c86e705b631da05fc25d1c96112c223806b0f161de405f44478132011c2fa80330afe4d6c27084ad1ca201ac2db8e3f04a638cc29784471ce2216c261866f1166278c35083750d39278e36e86e5271a395a297c6030f0207743a785c70a5e18bc1a5827f04891386a9d84e08dc717442f344e184b201ac2db84ad0afe111c270935b1e91138642d88b300d616dc25686e31e62138477d46e38afe4d6a2fac04701321b8ca9d84ad0be91b8e256857f297600c403585b92622111e36f84471ed2130c7c2444780d61de42c08787088a111c1ea86f70802148236fc45107b1) (q (ReplayFast.packedGroup 6 0x622ac8c569279554b6a9686eeab1f0cec12244e3984e11ec6144137826e138a9cdd58f27362cd2ac7c10b021a2ea2ac6c7770f0a1be2ac5c385071e0ae2ac4c47d09062fa2ac3c13b0961435e86b840721dd56161528fd6ab07075c188558182663de2abfc5490a8605b49c0557da6be24fa272c6c309c955be2a78cfaaadb173c748556380720f62ab0d2c90285557e362831f0de11eee3dd814eaabb03fc0f452e18d8a04cc970554986420c6c5ce52afa55e411c221903caa6b05cc0b584b0a5bb054c96e86eeaa6305041895529803a018aa92d1d5080e471aa25c0392895088e2eb8222a93352646065271a4e2111483c51f5a1de0b348fa54ad81fe52b2a25d3111f793c9e0188f272a294bde0ad944b28c1209e97b842683170cec17b4189831206e40c541558efe1ddc413415182aa06ec0a8551d837e0612a8dc2e509b63a02a8bc33b073554260b58aeea9f332e463b8c43063e2b6a65cccb9064a0c645764cb999720c5c5984d0396060c9468154f1870e02ba643c2ed190d4f960f993e4a75f01cc9d754d3889e114480454bd82e60d3aa5dcb2b0a2a353aa58c05309e20ff2a56c33d057152a63c986930ddd365e0088d96a87750ec5e0831517b152662878c04a75f064c0534869807e4eba405c80b10d24cb29c4c013271152365f3832717a1515618e8ab4a8831ddc3c286b10df150ee18c8323176d50865d9861517494fe607b82b6a7cf06ac05653cd8dce4a329d7c1a52ade04929cdc111167d028636286f0813b0284001809c979f059c1a54bc397860dac1a98bce97872f0c1af8bdaa72b01d405553898036018a9c2c0fb056d4d6e01d80aaa6b307dc0d6534d809e0fea993cfbf07a91c9e39383d48a6b1e5c29a4b298b6e2ca2118c67704613cb621e8f2ca64b181421b4c1f8b6a307a004c22d0011159625e85649c1300c470445df8072177a22ec06708b93ace01b8eb29c2716dc7094449806611222f2c2cf0bc9389e0188e26a61b16dca8d53058f2a5262751d39b1d453a062e28e80a5eb00c4ab1440b806a102a248c5c709214bbe01995308e030eb43804f8d8ba23e32972c03329f1324e2de8c929cf3095473c52db82c24f9a7dec5c51f7908de12b8236a57f04f41894e1f8aba387a94ec36529513f6e1c6948a9fab07bc9e648eb8e3623aa454c20111513f3e0639322960b15fc5824fbd80720f527d8c20b04123eae1cb839f02ce0d3a7cdc5c509ae3a0211bc0670be608da7cbc537086d3e060fb943a8c3f16dc30f4f7b8db251527bcc6c5060d3da679f94b09ec305a42a34f4980a60fe27a2c1d7039e06ba79fcf3f08fe12246a04f3f952211f454e4f218bb20fea78bc05103d13c1e94e8a8d08fe348a780cf01153a120c5464f01891212146994ef39de642c416390889de70b7c1649128818b07dc06281e89ddf30ec7898ec51dd6093419782fd00193b56a0482b8946b160c06381e8927f07cc0a7493d927a24fc2d748a383de07d40f98a348acb1104296889b0aca228c4414d5b8af6356a754c4950aa64392751cb2d0a12356a74ec29105d13a4e30680810ad210da747c6490b5d3a2e3bf880c9d1319fc35a4e8380fe14f421b4e818072549273fc075049139ee3cf86f69cef1c4c15283890696075c18645358aaa1c14a3093f311ee06e429a4de783f20f0a6ccc1ef27f1362e18e948c817f1b9c16d80be990319c415049db85ca0b4471b488b834a4e423dfc5c70c06124224cc88b11b9102e16c821487cf171c9b687512a690ce619c8deb03c61e1c20580470526366471784ad040216e4747849907ce1efc18992b51cf619dc2038ed50b22085474e87fb1cee1fe23dfc4c31d45126601f82bd09323a8c16782e11cf6362c741449983c61e1c73f831305823a22205ce8b07cf0ce42038ed50b6e0f5c42b87af07ce3a4c3df938c87cf3aa419c840b1bd616dc76a8e81008e0a4c6cc8e2f0402379c2c084df096e276c4ee83d710aa4b3443f849907ce1fe4020866f0cee3a8c73d82ef19013a0676a85b71d520ce420585811d160f5c42d88b31d023a3c26f8d0e9d0316042bf8e809dab00e47174e8187924d34a368e7b1d023a8a754c33907b6140c20b4e8b9d163b5475482d928da13147834ea99daa51b474585b90672160426884c51d523e2a76ace8b0b72041c19c85810afe136c26893951f6e0f249a68ef7059a3aa6a02951a9d173a2c26d8e709d171314a368e509d0f21a44014e778bde17c46cf8e8a9b170694960433986723a1a24bd50b042912463a8862e867338bc19c946d1a3e3a4c76a829309a232b420085b7006e0f5c42b887906723aa42ce85931d1e03ac24b80d501be36642288e271d06362c74e865d0921362e06a87510c5e195424844979daa0a4c74780eb1bd6347c74984d1195a10042db803707ae215c3d78859117e217c40287d710aa013c19c8ea90b4616842ce8593092e36647138e831cee53b47458d8b1d3a1d4431786550bc61bac73f4d8b84ba362a73bc2131ced125e14980eb04024b3c01b85b71bd6367c745843b1dde39dc2fd806d0ff2109c24b93589ddf00ec0f181dd00ea00ac1249467020a05d419d811d05be3a0a76accad0802347c74983391d52167408384ad008e16447478d991c5e3a7425b8d9f0072113c32e8e8b257e094412d8e771d063b3e03a80df034a) (ReplayFast.packedGroup 6 0x2f24925845520a12dae1b08cba96872f2c5a1835516d52aa61938aa8829f053c68d4d8b8f0a0d441c48b45108e206c94f8c3119ae3504605822b29e52d7e0868b248143212c470962b0f362d7c05096270c32327a0a7cd1116f634245f2814f16112d16b008b450f360eea65acd8b196a0c9c575548da91a2aea5ccc4c321c9289e5cc8a268a2357ac5848b210a222cb2b1ac79d074d512e2e2944aac670c741938ae6ac5b58b429156319a660f2c6a7562f99660c6c595562dab3a15b294dc0f7024d366694f929b1a11052e144814b050a018457bccfd19d2120c67048cf864e0c74498414b8512052c2fe86110c62510403087850a52233ca98850b0f5a20641938af6919f18e440c88cf03e62bde5888b0909062caa467c79b0a5236643d683a7119e2bdab15cd331726302c5958c3119ae0254193822b203958a63bb87852bf31abc37c54898ba23a425e5c36d06ae2f2a5e4c36d06ae2f22444c79b0dba1b146c58888a747489c8d99041227216dc793c24f1e4d3666193831d15d52e664ef879b144602844d8414b8bfa0a243189441029652225a2d601173232d47eb8b45277635925ccc3b5074e1e745cc414b80c21e6cb0082890bfa18c4a2085930c2218e40a583510eaa0eec42688c91b320c9c18e8aaf15d614a457b8785257e1e6c14486392a620ff4b148b0924b7496c20492829b3358043cd814b06a20eec42688c928820a2431c961115ef52ecaf586610bc22c220a5c79b2c021acc3bf87770f0a1d6c2a6814b064e0c7417c8aeb020e3f5c5578d9907762bdc4274d9986da0d5c55b4af78fd62bdc9d18aae82971acc13e82892bf2031ca20859b0b2e1e140a585290f5a54c4285414b8296038c9ef82f496bf213c3f5884b11c23664b138b5f012a58ac663822b184d052e3cd9601074e212c41987dd01c6052ab15c849102e212c470879b2c4e0db413180951a12327c0508d32829709f414495d10f1a1e2ca8482f905ea07a4083828f02623de40a58aeaac5358a433085e11a22157468456299a9e15746994d998f362d7c6cc8c83198a028466b4b5f8f362d7c5bd80a11725589e3cd8bbf17ca02846054b9997320db460856258bc21982b11cbf306da2e1ab10c44d087648eab00c1f303de2abaaaed55d06b20dc45b4555d99b60d5c5cb53e58e0e05649f2873496c32d8418d8ab0a7bf557415d4cb59b1632d28edc16d27bd21068609139059a476a418c8311ef120d63c6878b0c0e092cb00807903d11dc61d286c506320a443b88835108249b67bc81bf837e0cda568cad108b249b29dfc04904493cd62af93be90633cd4418561f87d21402b09c79b2c2530a605b80b5185122c62a788b0ac3b103c2db944aac2f11ec6a05495969a5252524c1f303d62922540d0b923b20b348984a61824e0bca522d61715f528f608184b0947328e45228a81064a28f2522c3210646291251ccc7714c20c9c51c4a71854a560c1a54a698076018a51dca7114760c9c18f8a6894e32a04522831b14e157aeaf585170a2a3442b0dc50f185d5866396837eac2f0c94627559d8efe1e14ace5615880e5542554caab063a2aa2b09c7931a0155763c6878b01f65572a84c16f2a11580603e9600ac2314a43d6560f8f360ee2ae8c3c52ba132fe5b98cbf06ca3402b06cd651656143c6ac560b8cfe0adaae8c3c72ba25826063846eac0f11e45c45605a57e527a8fad1f522c9580e56787acac03181c1254d039a06315aaffc5d907ed57e62c995f8abfb0b248f0482d905a2122afdcb09064e346aacfd59f16212b4e193832315a557e62ca8652abef15842ac8d30aba31684ae855f58c0a10d2039c07300e207a2af9c607048d51461489450a69f01f40f4449389264d3aaf8caaf02262b627ebc2a52b063f5aaf7c011003602baaf6c029004e0ac49cc55eb9aa2144c68d55e98a2a33ca0a7c5150f360c9c0a755e780360feaaf2c6070489053e1b6810d0aba053aaf1c04d028556ce28a95b298cf185c30c8c66abc30e1c1568bceabbf0da4a3555dd8536105a5dbc317176d576e961856cabb3167c2d28652916315f496d870b1161053e0f583b91096213c3ee87eb029d575e09986c52a5957561908c7696732ce459a8357173d2ce61b483531671573e0b395ceaba71adc951559b8abe566aad6cc0d2b5a2ffaae8c5a70ca5573e3bf8387291e54740d6536582b20d749b255cd83ae0d3aae5c5fd0c5d57260b38387054a0d2aae3c20b061d54763038db8829f54740a755c58efe1ddc1c987589163226445855c38abe512694e836502b25122ae0c84f0fd64e8aadfc5fd0c613a3e3268e8eab7b0ab41a555bb8f261a4437750e9896e43a2adcc78d0f1656de964812696770ddc59d55b5a452116c82055b382221a5ca9640a18bc20282ad8c03f024d56be3bb87850d521be25dccbd106362ee2aa2c3c9078a13e2a70d54529c126164c189850b5d25fe4be897f0b5d4e6e154831081430c740504aa5a7362acc5608113154956b628a8ac2ab5743c422d8feaab5305a425855a786b21c1c3488732ab4b0e2c3ac558789fe561c27c55a380f2091aad0d3810a95567e68485171a6956762a581d70a01566e39993e58fda061241dc13527c91fc641d87f0ab331c1c19a4abf957e11dc55e5597ab2e0c9c1918ab2ab2f2ae41928ba0ab2b0dc45a05593821a))))) (q (q (q (ReplayFast.packedGroup 6 0x39baadbc28901554e86038807710193f4e2be85790be210821f0c57d0af60f8278fcf1f015238a401b8d891fa616dc1ea885f100a102c7374fb580d2108a7b2c0f900553a860d293a090b315f442c40a9815236262078fd28153362422880a91bb5362601e8e6f0afa3ef442a8857259a1ebc43c848d01aa36242bd80631fa63a8478f932d1f1a3d9420a8fb49b1315f42bd8041009e0f8c7b248599f7a216424640a9807a36242bb844d089e10ec7e38fd91f06069c3008077268602a406380dd2b6d21ee2be887aad1719dc1505339897a3a02223c645267251d2006c2fd041e00343fd858f088d5a262408c68ad0f39cc68456858d4e1ab47475683875e1b3c3c84e15810238523afc3930ebd5a0636686f8acff005c01180aaa0b7416c203906e89ff1b5427f567d8d0a1a043c8567b89aa130c8ae487b9f7a122c42cc87b10b159e633d86790f2152560fa879b292a0e9ab3bc1ed06f202340c356758e260d3ab39c1f52ce30dbc1dd566f83ea0d541dd4f0d9aba0d646694f099e1a3c240f4566d8fca21241da566b8d961b242d756698f3e599e6d786f8accb180c73f56638f4e5962b30c7a5275a1b2435386f8acbf1b34b2ec3e925da077c239493f826a1b0c3cd83a710961f7444788e1127e529c26386ee89cb04d428784e4acb752041465659871a379ab2bc42d08e959561f49484aca71e8446d87910e224cfab28c4511b4939ee3538e7aac9f2c142d68027270155761c3948e87bb116c1ee53d18b3a1694258801d07f54ae62ed879087f32c1438894150ead014602883f8997b0d7c1b58cbc99cb07d41dd4c8583ea4f4406b4c5f8cfa12aa5e3cc5f190a2ea41a98bc6990b0d9c1aa8c4898bf2f5495c8c52989f3214627836f18bd32161b3837519c920c62c9859d0c5d0ce612a914a860f2e7c6428bb2837707b41bc808d25ed06e60dd81b9106106fe4258847106620e40df8306823f0ce40354119823e001408c4cbfaaba32fa909c40f0806484a224c5b7089153862e294e095c3069c5704a4983e229229cdc6d3273554c63679530ab030c7cac052f58b7e4bd2af0c7172bc156463889590ac9b1b64a985471871651c2b25c2f30ea20bdab24c7550e9e0be2a4cd4991585419e2279066ac8b113c2289046a4cf09748894d51a0da11149334b4580622d1256ecea31aa22b7459055ebabd658aeb22962aac8f2f4c5e58b3ca3ab45b48ea9078a0cf114421d9066ac8b097c12a825b1fe958aeb158ffb04a2407ab15c25d2c55590e2079248ac83013c790563fa74e134425b90eaac7b452c82a824f23814a7e9c785691595053e94f814ea6bf100c2079236a233054c9af83b4a04b155c6a55001a04a446412990010986402a812c259049a4094261902eaa9f171401c954eac7710ec7ff562999ce0db45bf527fa4fe131487d54f5807253d28b0d62922c24242b14c4c309b6421a352c5c1006e136c9d986a49c133824b144bfb97f658dab1cc251236d2fee88982571ff12b065ef8ac10a1a2feab1bd13f208e093c8dc562b84ae097c88a4e099c12446c12b9002ac53473c838824f22cd10f622a843d20c153be09382f6a1cb1abc29444cb80da53ba25dc4bb099a49f225cc4d3099612e48725627a0a2451c12791bcac470cbc1185119a246130c88c53aba7563882aebc1fb2ba30e3c9c1541f8422171401c941eab9f17048b755c5a192130c85f55b981d613145b6558984224fa47de529b85f24a6c17a555b8b724a42a70c5bd0b6e45b28acc43b089e4562a6dc0391d21523626d84c524451ece024820300da1eca8b0c4c522c10caeaad832aa8e719bc35154559a2a142458453d78d664f5a0aac77f0eee1d640aa93d78d564e629d1c9df263327a42418a2292733a8c49c51d5849e4752704c25127ad282e2df85b322c924e649c8a0a9b3309349254d8b9b1612dc26792809b174a342619276979300dc26d931896f309749e24a3d8d1228f25a2c067049e536a5a1c5bf04292afe2e28f26944f1acc2e449ef89d21482467c327162111de3bf87770eb2055423b478ba9c22ae223bc6ab1d1d0286b1480a08553366468c814f9a6611dc6a040a1851209f4ae880db0141052ea709455158d0286144827d050a052c06a878500aa016c03080df01c602841c995c52b9e14a428895e50552053c57b42a9ab8e0c3ca0d82ef0359053eae286ab072605543bb877f0eba4d043c6878b0f0a2de4090819103d2050cac385d9269a3a3c0a793a32c6627ba0a7d5b5119e2062050caf70efe1ddc3c285290a2256e455f95e516860d445a2884b11c202843ab86b30d560bb4187814f28e6289cb158e8f253d02863c28351168a5794288854d0ea60bdc2e4814f28e6082c6c580a105523a3a5a1c77f0eee1e143ac815505e62de4355820b062654c47478f491c122d0c5e48bcb17092afe28885290efe1ddc3c283891fae1d643ae815505e61aac2b6820b25863a3c3118f21157e382691a9249249641447049146a7bf48c412e913c96f31dfc3bb875905e61aac9ef4b61863e575a55fcb6106da2afcb11958917b92afe957948d29c22afa5b0caa9255e588c5bc847d16f92aa65548b60ac0f581c69a55cfab9e0bbca3855e999fe57a45805607962214546945601a0aa09748a555eba0ae470c127914c92732b7449c4bcb86ae0db45e24bc9ac0e) (ReplayFast.packedGroup 6 0x108c27984eb0daa105c4eb85ae8ac70f242bd846d0bb613cc50985ae891716d42bb83c70c0238b49a186310c6a19143d08db1002e00b401f86df028a594c742848b1d3659f472d85af0bb6158a245c57b1c16136c6a444218aee36dc6b68dc90c0218c431a87a10e421d543a08dab091610842ef86838cc61e422efc6690d021a0c6de8da3091b130c16583d90d46221c46b448b8f4235b42bb857b0c861e442ed86d5084611cc03d8f971b7a130c6a444238afa15ec69e4421878e33042d78d9d0046082c7cb8d931b4636f401c824d2c45000e04380a90afa15ec5f88f2f0006123424580d50caa18c4adf85ef0b4a180421180ad084202345418b7d286e2e02211c5792b2234c2210c5b50fde15f42bc8db7084221bc967882310aa0f8497885df07a1000e2da87ef0afa15e443b8879259a4b3c42b83e107aa4bc41e8802d000600cc26a84c3084638143188e6f1b6223364668dbc9b6301dcadb48cd919a36c42cf8dc31e7b1054a814e6f9b6e3dc47378f669c0b16943008f671e9a3db4a638e049e5f02a42da87ef010e15f42bc86350c6617bc2d286010caa122c43b8879259a4b3c42b83e108424bc41e88f4d1eda381426194c71ecd10a62be857900da17ec2144f238afa15e42bd8d5507d234fa742c6310c6a19143d087110f221b447424f0b857a04a2782c57d0af634f46ad8edf8c8a3a863d286668bc716342f14e4f803a049a721cae11c4538a62bd8ede9bc31054a2d4d8d81be4f9a6b9c0df0159348603a93209a0f10546844a358be64f12480c0772641220601f8ea0823301dc01f80aa817f01dc05540878152021c08c80be90cb11347e0485990aa215c966887907c203747e08f991ec6113426a8faf09d228d206ec57d089e197424540bf81ba16c405f844d1cb600e42b1851910b23e9228cc57b099e1b9428c83d690b316c401c86df1f1e165ca638e1709b60b94a8c456380723d642e783e1259a240205fc0dd0b62158c42a92cd07c202fa2b1cfbd07a2135472d40bf81ba158c7218f59017e3bf22b1c5b101ba1fbc4408d0710ca216401c86df0ac636f242cd67b1c9e0f649a983d08ac715e401c8fbd10b21b7c42d80d51f1e229426a85629a0f15e472a8fa51b863ef442c84d510b6035445285638ac605d40564a358af63492440c5b101ba1fbc01986df110221947278f8f017e3c12440ce551f4a02fc785486589d2165c2c99381003a10541fe4119810e02a406e85970b620464432845100661fbc36f83d510aa4b3496783e11bb6393c7218e491caa14dc27484aa90cb046404380a901ba16c46c9886509861b7c1ec802d006e2204442882310b60f841e8843b0b3616642ca85771ae637847218e49009e069c03b9343005603cc71448658152037404381191b26165c2ca85b10afa15e47278e9b1c9210ec3f78e55146a390c1f08865259a21c442a842300060f5251ac57b298e13a46f084db1a491fbe2bd84cf0dca0f4428cc8930a31177e26188cc8233021c05480dd0b921fbc683843b0b6200e436f85951a4218cc32a8d8d1e4602b40ba81a7146a0b9401c857d037a071c0e484db07ae177c42f88570fae20143d788790232102c2f1848f01ae1b949f64f238b6200e436f85970b2a36f46db8f970a6e00842584d8d8caa16c401c86df0b2e15f406a848f10ee21e4966885707c20f5c26784db01be2332690cd0708761d5469085b100721b7c2cb8f2301be36f46d5853705c24e3c70a8d8d1b3a136c126941e9e47037c6db4f1f89b639be5708e049a4316c401c86df0b2e34846db8f67015a55ec2b484b09a4316c401c86df0b2e16546908dbd1b5614dc170938f1c2a36346ce824d09b653d2690ce9b267e2c140564d0790b221ec06a86550c661d5469080ad1a0d34862bc85691a61341e6d582e12a9d1fbe2d880dd00721b7c22883d510f6215442f8655259a4b3c40283e10fde376c6838d211e51341e6838d218eaa18ca683c57d0af215ec7978f230a6e341c69083e91a59376e2be85791f6928d67028e9b1c1523366de8d8d1b62531c6e1411989b60b9408c48a98ce20b3c14f449d89b60ef2043c0a901ba021c30885c8877b15e46a540878b62398401c86df093a216443d8e611f7a2154966885f100a1f5c967857d0af6021c70e83bd0082013c1f18f5e877b16c401c86df1f2a00f47de885b114a21549678579146a3eec26a856302ea2b2a043c76f0afa15e40de81c90ece22a433088cd0f9e035c35f824f010e09641de8ec708463cf4776833b26fa3dda51ac59b0b32165c2be8579007a03e49c7802b0a6e01942118f76893b113424e46df89861b7a24ec4510876127236fc3d726a60f6224ec5951b9e3eec7bb8e9b1f29126e7e08dd51efa3a6c7cc43d98af215ec337849a81bb166c2cc85950b62164c2bc85770af61004207840d080636147d48f5f269a52c402794c109d23e54261866f0936221442d86df018e03741ec92f1005a00cc70e8dcf1bb6127206ecd8508a2113421d8dcf1f763ddc06e853d267d1b7e53480631b9e00b436f40dd81ba28d2714c03b267e119c03b853d25aa07a26ffc0770055376e03980dd14d1362626a84db1eb22b846ff449d8056037496440a99b123c7c0548e290af215ec01b8451089a113c21d8ddb1f8e3f647c186011d363e7c07584c5093a221442d83d70b8a)) (q (ReplayFast.packedGroup 6 0x34c41f08d5f090e018454d43e19e4615f42bc8d3f0af63554322932308da597c0ef807b086e358497686090c021a4434b87751ac631cc5e68759072615b20c2c003015215f42bc857b0a060f844eb81851aaa34fc43e84e908da582423787770c8a2a6c0e88d5f0912345c28e8b271ac21a4434b849d1ac631cc4668cfa90fb275c001849b01511fbe236846f0f0a1a2e0ef8500830b0f8443e81850d161054236846f0efe07642a5468b90fa0f843f7846d07c221f43f796090792021c322868b094a3a3c473ca231242121c4f4468b8af61a2c6ac47ef882a0612345c57b2c122a642438d2e830b21f41f081850d1619141e4808712821fbc9d188e6928327bc0c2468b8af6203423680c709d22a6468a84851a5d06160c2887d07c2021c4a08719078a1a2c406885903b228ac3f0c7110a951a2e43e83e1030a250438c83c513ae021c05485770f1a192434589df1a123a143f0468b87c21dfc6da887d030a250438c84ef078a2e043ed8aef090619143bf854d13ae021c3b581c3037a4e8c2ba8b85198e3c0474780a10d16318c147936506ba4ba43f14aef90fa1914b1849418af6357468a87110a9634bc0ec8483101a19146ac41858a420f84683808710fa1c641e28185101a2164063886793be248424289e8830b0f8443e8d070e3213bc1e287db13ae021c0de877f1b6a06144ef8b7b198a3a3c3458b09051e0434ae14185810e275c43e83e11982153468387db0e320f14277877f1b6a219c2a585030912343c57789c112b606144a04aef82da05c41e28aee90cf19143bf81bd1446335c5c98e8f10ce2caa687c77f037a24845278a751d1e290c433c68b021a219a683c08707c221f41e4852109d2129423696090c8a3a3c667c9df124212245114cc1970227bc236846f0efe51125c0c5430a8a1dfca2641858abe04340c24a979e5a4caa3edc17327c106160e181bd038e0d943ed818490fb15f405483e113ae21f46914a83940a344450388590c8a2a0a4ebc5791a9615f469c808707c2235c4eb846d078a281442c49d78c8a021c1f088d713ae3444541cd4f090634a24ebc57d0af234e45028d4b140e0fa442c959d11cf129474748d78af63522466c38f0785221e2268f7090fb113426184510876136c7374867851e512242cc46d101a13a41f881d90e2a152a38cd59d08d91c5638a87190b5d208e322880c8dbf18547e043e187c2000c0548fbb089a1354694456388063d7a24ec76d037a1d9c19386f1169a58d21f1c0c708e50f8600180a9093a0f8429b8415080215f42bd8f5f1f2a170426186df07b2000443383e287c30f84246449d87c215f42bc857b093a158c6968d3b1a26120c2428d571f9e2a5a3f7c57d0af634bc69e8d15090612146ac8fcf1531158e29b849d07c2158a3f0c44f09863e622b1c003015215ec7ca8f5f0986100c687449d87c215ec69783e1078e15f42bd849d0a76158c69e8d1508ca1f843f784831ab11fbe2bd8a13010e15dc28f966b1bd11f860018d848ac7167421583f6893b0f842bc857b1a26120c2428d5705122a5a1f0c579093a2c9c1f088590fde01fc21c81d903ae0f1c2818003015206f40e387670ac613a408084731a9612c432284db029a1f8447388230a3a358434b955f18e64e6c65848238af2357c50c882290b312741e38087015215f42bc8577039e07440e98a191a7e216443b847309de3c8c1f88d4b09b6130c705819d0ade4d5c29448778f0a11942804859893a15f42bc8d3f03a213a423986451abe34c42b6848703ee2a6a411cd1709122bbc54d47ef893a15f42bc8d3f0ac613a43f781e50f1a11ca3f7c56309da0f842bb81e900f63e5a2efc31f261232c22b1c49d000602a424d83bc893b02a4001853709361274043800307c20f1c2bb8d29140a113c22885631d0a3f322b1c3ad1ada361cab2822d1aea35dc6678613065e35ea28cc4010a51127600183e1268612742288dce891f005c013812687c318041f0842b091e113c24ec57d1a450f8630083e1091f000c7e643e1891e0f8224dc4c31f29123e2bc8d310c3230221f0c6050c0215e46af86670f4215aa001c0a907c2000a246c5790af635521f0c65d0b6a103c22780dd10f61fbc43b8879259a215c1f092f107a24d742618033119a39541e88d07098636247a743e188120f82245c3e91a91108e30085ae8007103c05485b50af215ec001842308a200cc3f784210dbe0f547d78f7d1f32215424592cd1f820f8429b8f6309d234b2211c40f000602a42da84230dbe00e473444239baa3e642118f7d0876122c7e08d2909b6390a245c5b50fde153426a848a884716d4211854d089a13543f7848b90b20f42211c4191f323f0424d85370b4a4e3c24e8e22884300cc6ed930307a9000e05485b5010e000c228844d087610842458f710846180c28c848f091a3ca2247c57d0eaa4f9c31980d50caa123a28cc5b510ee21f443c92cd10fe225442b83e10a320f6471483d7006e381228cc4cf09b6130c702448d8b6a177c7b38f1f0b6a177c7b3848d0ac614641eb8f6d10aa4b3425783e109d23d32246c3511d6a3b6c96c832f199d108e6be85b50aee18c431a87a10e421d043aa8f29084619a4331967d28123d9c2468eda884718c433186350c621e846be85b50aee1e442118f670bbf1b7c2b1c0391c91108e2be83c90ac6) (q (ReplayFast.packedGroup 6 0x219e50c8a1b0d1a105c2818b2725ba0c7c1928cb118e61b6402f949e88430fcc21080dc89ff171c33344218af221f21f9c0dd03ca15dc00183f32cf2031c2b1887908da0f1c4ef84eb15de219c21084fe95df03741f9856313be13ac43c8416950b0e9c5a686ec93bf0fcc06e856310f21b3436c877d03ca15dc0019679018e076466285470a06548c001868d0eda06f40e387670cce51bc4ef8a85090e327c5778b10950b29bc5778a4293bf32cc5778b2a93af342454284871a3121e63be84f31a0d158e06381e503be15dc3c88563078a0fc423383e90006219c38a85c70936199c7808d088ac7140429f846c89173f34734846b881e553a1f9c78501ba077c2358501094e000c33e83c908d2033c06580c70c8a3c041f98185830a34221f9c64509363a3c5118487124106164f4929481bb000c346876d037a071c3b380dd0a0606141f9848b0a3a0fa42378473078e10b43c289e9162234d496e831f064a327c631805f2c09122e1f9818501ba122c27484ef0ac620346848577081e3e546c284bd0f2214ec7dd456381ba14a40c2877f01ba0fcc24584e908ca2e046da83c5000627a4b428574891711bc23985631a110fce0c2887101ba122c28e83f308de277c239448b8916061406e8d750a510fce43c8003030a122c38880dd078a13a427783f31afa1194227854b170205c40b6874f13ae00aa6bec711000615dc4068d130f221d3c0ed85469aeb21c400183e908de4c8c2398d750b3616b451186bb090e02844904d75800635d443b867d0a6e0f644324d75885a0f1c388800303ae13b431b85470e9e113c4eb448b830a0374001848b0a3a0fa4237932308e654dc6b6842d078e219429b88770c6e4d444eb4d6d8b3616b435a4d57885a0f1c31b802b094e21da577c31f25b9122e0c2887101ba000c245842b15de1bcc4ef8d131a77171c31a4d138aee11344f787910a76113c7e049df885a10ac1e380030c8a4e8c47e844d089e277a577c52901b927be2278d8693bf3f0429b88770c6e275e7cc84c508a2388c01f8dd489172034227849b0c8a572c24549418abe511c79a48858aee1e4429d8fbb1f82396c32e840f10f7113c43d4185830a203423783e90c8a15e4214c9d71a2d061606e850300061a343b68579037a071c3b381850a3a10a46b08b27147a177c96e418581ba15e40c284e91281220e17683c290e319341f884728ac71194251c40f0ac5061606e81850a52000c2bc8b271432345c251847307e20f6433389d690df103c78a44a39a2e28641e384651d1e1624358921319620c5c639418581ba000c346876d0af215dc0de81c70ece19fc33e81850852345c29486a918e64c245938cb1062e35e478a96790812119477e44298a0614741f48b271ac24c8c2c48d5f19620c7ca9686ef2b6604344748c7317222144b1a8423acb233ea0c2c57908e22034237864507d2345c2bc8d5f000619f433f86690906103c2bc857b1eee3bb47ca80f10946220c4388fd30852376c7e68ec728f6373a06ec0030af215ec0c288850c92191432880dd0cd219fc33e8cc507d2119468b8d5f164e120c2898f6d1f123b9407884a3110621c42148ddb1d7e36e46e140dd8f0a5514ac38465000621bc74785c7093603742114885830a15e423983e9094a345a437c5791431108e7d784d1096e388c9c78f9887b30f1c2e38422830b000c2bb83d9101a11cc1e3842b07d20fc4210818510de16bc43cc3cb13bd21beb3c867d10f1061623983f1101a10ac1e380030aee21bc4f485af030a21e633c81e109f921be1e3867d13d216ba210c0030b8e0f8422784a51a110f867d784b709923e6429b8fc087b3000c1f083d90b8e108429b84651a26105c6848865889e21921ecc00307c219f43c295450c9219341ec85ae8843126c21080dd894a03747e98f771c92197443d44a5881e27ba06ed2cf10aa21bc43c80dd1f7a3982210c49b0006171c2d88f7d1f5e3f3420784d1099210847118fc115c2375224dc0030b8e113c245c43b1ef90f863c2888519890f664f4864514464e8c24380611241061638a8791101a1b4421585ae81531ddc3ba965c810f167c2d183f109fd000e0c280030152126c57783d90af6122c0438aef030a15ec69d408795de0f840c280870af60f242528aef07b215ec24544a59a92129450284fe9a7733146a44d2d82da00aa68dc37917f12bbe0548003030a15f469c849b899e3ea21ecc57d07b22bbc68643d987c2061404380a90aee0f641e4849b094a2bbc4ef8d111d1e13fc27983f10e2a16bc215880d03ca031c3c88a851a3634642438d089a3715dc46d87a51a3a1a4468d44ff9d1e11b4239842b03be13fc2d74d13881a100c7aa449b8af62bbc68a43d98af60f6400180a909363522687c1d703be3a2c2a543d987c2061466283d90f0a22163bf8465295e13f21ecc3e11a1e077c406842d0276061466283f3078a000c0548f9509360f64442885b01522bbc4ef85c107ae00b40154d0f830a33141f883c507c2021c27e877d0da2341c406842b0b5e2bbc4ef4d0783b2119c2a54cc589f613e40ef878508e533061f5864d08e52bbe0c2800313df10347d443e18af20f846988d170796352a4a0cd170afa34fc4a084730c8a275e6af84831a6125062bc857d1a7e21f60638a9b093b121469843e18af2352c2bc81850152) (ReplayFast.packedGroup 6 0x1ddc2bd83f31a5e10a42748473019e0474236842d094e27ac25181848853000c02b87750eee1bd406e43f38006015c37a811d00ba1ddc3ba83f30f421ad42e3849b08522192245c61b18090fce00180570dea047402e87770eea0fcc3a386b5093610a629b80dd8a52148c1f480dc87e7047402b8003289e21942e3874529c904762bc857b1aaa04742148cb1077b4c2451e92ea823b015c08e83bd07e65412214c57900ae04741de83f31a2e1b7402e8003063a0c6467d87a30f52358c35a8d5f093a171c241848a87e715e42bd8d550eee1dd41f480dd164e28f42ef43bd823a015c3bb80030eda15e40de81c70ece15ec6aa83bd1a2e0fa423980cb019e219a1dec11d00ae15e421483f31ac61e8c3d08cfb077a357a1f9c429023a1234474885111ba20bc02b87730af206f40e3849d19f60fccb07449d80ae15e43d48d5f0c2e3022214c11d091a2394464805700061a343b7876b0af206f40e38767085258946af44298f421ea46b1842919f51236001868d0eda1d9c37784130dd910a63b988dd11be23a441788c510a21cc41f9d4b506a20dc41ac8c731722335495495c9051e3de465843bd80061a343b681bd0ece1974542411d80ae12343bb80030af2358437a87a52cbe10a202ec05d0af2015c3ba8777000619f42bd8d5501ba0fa468b8d310906357c3d285290949017602e8057000604742d288650e8a199423b405d80ae1dcc3bb80030cfa04742a381d703b211cc3ba857b1a5e017427e411d80ae000c3a387730ed606f43b3857b023a15d41f983bd0dea148a1f9cd5d1a921a343d287a90d7233e4af08f0d07e50ef62bd8d591aba352433e85970b4a34bc6e3862d0c2a0f842a5411d80ae000c33e85ad0b561ddc3b9877501ba0fa4683880d085a017427e863700061d1c2d685ab0b4a167c2ba811d0f4a23f42528d111a323474684861507c104760ba802d0cfa19fc334857b0d72144415e81231dca3e2470880e9098a127c3e8811c80bb1bd402e40dd8d1611ca02ec3e90a51015e00180dd093a015c2cb867d0cf201743f783e9077a343c54184fc80bb03742bc8d4b085a000c02b867d0b5a16ac24e80dd1a5214f432288771a9e18dc2438483152a01746884563821631b229ec67f0aee59e41d78c3b1aee32a417e8d7880af127406e853d0e3221e450280571d1e216421585af0daa158c438405781ba000c502853d093a171c9898d4f10fa34a42438483152a344406383e908e6015c02e8d5690fb126c6944879893a037425294231a211c661e483c7078a1c6229ec0dd0779127606e88d688ef171c31643b991c256ea06ec3b90dba037400185790af6355423b849d0a7a2e3c36f86b50b8e21e236fc67b0cfa3d8229ec57b1aba15dc2af8d810a7a1914b3c84ff0d6914f62bd8d5d1ab234bca9b86de893b11dc1dc86dd00061274a9185a51a75127606e857b08ee35742bc8d5507721b7429e93131ab234bc24e849a8a7b03742bd8d2f000611dc1dc86dd0d6a15342ba85790af603746aa80030cfa19ec6da867908ee35741dc86dd13de22143228d59093b185429183e088ef15e42bd80dd1aaa000c2bb871110fa12742b4874f1a5e14f423b880d08da07940638d072cf24e04ab8906688ef15ec2bc8d551a5e126c2b48b8f00061d3c43e87111426285474784770cfa31c42a5811302da23e4a6a90668a7b15ec06e85791aaa000c43e849d1a5e15a45c7874f0a7a289c6388113025223e229ec5790af603746aa800307721b7443e849d0a7a34bc2b48b8f0e9e1c4457788f905320d2c66989df18e20d742278f4293bf15e42bd8d550856284c50a80030d5611dc4ef85ae95df15e42bd80dd1aaa000c43e849d0ad22d7c5c749df8af215ec6aa8d130bb6199c2398d59018e121c54c48f9889e388a24ec5790af635543888a13142a15dc24e842b1a5e23e45c7855d1e6e277c09794ab039a334c1ab83c319f1277e2bd941516be385a47cc7110eba171c0b48b050cfa50542d78e8f036207440e992b908e521f62bd80030ea61d4443cc8651a5d1276abf867d1701108e0b9871d06950ee606e857b07722c921f9c87911f221441dd43b981ba356c2bc857b1aaa000c2118b8f077231c4088849d1aba2c14a0a83f2893b15ec06e80031ab60ee4638849d06ea301224ec7210af603740018d5b077231c40888423171e15e46aa887d0d7a19ec33e849d1ec21914ae58d2f1ab2185471181a91e8521f6001857b0b8e3c146ac887d1c463d0ca0a81a91f3212f47e0487d8af6185c602449d8aee19ec33e96791ec235c40d48d7a877315ec2118b8f142628542bc8d550d1a1dac0e181bd0ece1ac435786a92cc635747478cf9093a0ee499b8cd310f223bc47c883910a20cdc46a828f06360c3c65748798e66156c69743b98d9e32bc697831b0ab636cc1dc449d8af635741b78c04884715ec346876b038606f43b3842318e21abc6ae894106f23012211c57b021a05d4346876b038606f43b382bd02520fcc6ae842186ee25021f9c57b142628542bc8d550aee1c44b429683195e0c5c6f940dd81ba077c06383f3084215e454d8d610846127468b44238d9a1474976442187e615e42108515164d10862bc83f30842345c1f480030d1a1db42bc81bd038e1d9c593887919620c7cad9952d18e604344448423172121e62c48a3d2611)))) (q (q (ReplayFast.packedGroup 6 0x5440f994348e5f128c833472581e25a2a38cce87083d1bb630084368dbf2bf4645831718a100260048d908d1755840f446578b52166c31a45df8efa14022eac451087640f22e6d009049a40b219ac44f066914f612f8ff88a6714cc5fb8359178914ce1b783551991052e0a5878a89f316dcae744cd896e133c83544a78062097454b443d887a41c421f9268894b304c608861b1ad5128e2d385990c5912765e98bf5064e2af224dcbe908fa2fca214c20904f1108612e820087c31b3c188437b854e0c32076c031041e1fec963823704d217cc2df87ff117e2084412880504063c9cabc81ed0f2a03b4112804507c21fda076c58d0baa0a8445780ed03950ca63cb87930651025e1bf809706f61c940fa932e87e731fc96387fb25e90f86339932e87972eec5e9831d17e9052e1d9814a866b1144226907685cf037c5344207a59250aa100c20121e2131493b420189a243a20e4c1f303ea290a0e3c5f30c4906fe1e8919d183d06f62e882fd0bd222d44128821044a002c15041b99cba171401c81bd037215fc2c1806b254a200c42e81bf07aa4d2c45541bf8802101c6568f5a837b372c01881b90b8a4a94401885d037e4bbc0de8f72837f06fc7e4946d1f22131402341bf89b6130c0e48e18837b238c9948fc2837306fc7ad954b0b3a06e47b98d9f29da372c1278ec2837306e40df8f5b00d6552c2e5859f1a3e3e9c0e185c5007210ec0de89e316520af442b86dd0f5e179c32e8fc30b224db416f8f38837f070c01c81b900d6047c02482011d8609440df8fc3186e071a100c11f009201ac0e1803929da071e7b9843b08c2278c40788628387103c03541b99f9206e47618251049a093c7e18f391b96070c15e82e5059e386498d8ee8838715fc7168f73037b16042c1843b2a9e100420192e71eb506e67e485c329da3dcc0e3803505ca06e46e584db27d64bba0dccfc9038e0b940dc81c3037a170c03a82011dd20cd41738206866b0b9401a85c31d3d080603a82e5006a06f42e18201067609242f782e70ff23a7a173cdeb00d507262568f90838f070c70c80471d9e372a0e1cfc90b863ce412c82e104b6372c7e1947b04ce3a5c0358deb081e3c4437380071d2106fe128824d0a663f0a0dcc0eb01d206e20dec6710cde06e677495071f2105763a7875120a5047608e90b7098642ba08ec4db098a47c208bc31905221b1438387930d26047441588dd11de3a7417394a90dda1ccc39884cd0b6606e441e929d066e0cd40e1815d04a21dc432b85cd006a4a9440187fd0faa1ebc08b85170bcd06e634987070f260a4418c811d11de1cc439986c511ba1bb44158e9d295213340df81b911aa20ccac08f79038e1dc432b8cf3050e2caa0dcc319052206e208ec82f107249b2043c55111d901762a9946b112e23b202bc8991119000e214857b0afa015c69e811d0a3a1b340438b8900061a343b581c3037a1d9c69c805d1cf61aa46a28c6908422c6a02ec57d00ae34e4214857b1a7a047428e86cd07e60fbc0438b8900ba27e44fb80030d1a1dac2bb81c3037a1d9c2d78b1b021a07246b88e1d079635149ab88db0bfa350432e8e228797346c4a041c9963634e45c4868d02521abc6a286ff12821e9c1b88cee823b15ec2be80571a7a10a40438b8900ba000c3b681bd038e1d9c6a18d39023a072458d857d1a72350c2bd8d3d0d1a1db40de81c70ece04341f0851507963844653829926110476346867f163604741f0417182e234b2245c03b1bfd10a602b857d1a1a15ec69e964d10de2c6c653831b19de0a141438f6887e7015c2be83f3094634321f9c0570afa021c5c4857b1a7a000c346876d037a071c3b383f30cfa19e42c484f91a72329c58d851d1a860c7c1f043f380ae15f40438b8900ba000c0e4841687c3043428a952c87970c7c18d8d4319de1b343d386fe839315ec2be8d3d0d1a1db40de81c70ece140c28e8d390d6a1aec6a18b1b021a54b418f8327194e33bc36c93091fae0e3c14c8ccb1bf20d845fc40878afa015c00185791a7e021c2b483cb094a34346918d450a9a1a343b58767089e114439788f70f9e07240308a90839306f40e480d6879715f402b8d231a720f841e58d0c87c3140c2be80570af234fc0438d230ad235142a6805d0af634f4001868d0eda1dac3b3851d1a863a2458d844f0e5e23d447086ef023b0c7c9848ca6810f000c02b857d0af234fc36f816900ba27e44fb857b1a7a15dc08e8d2310ca021c2ce86d5030a06cc95981d303ee2a447398487272e350428e9399085237dc35a41858ea218d208ec00300ae15f42bc8d3f0dbe05a402e857d00ae27e44fb85791a7e000c69188650876021c2ce9343110d021e38a83d90a910176043805d0802000c2e3859500ae15f49a1811d08a2348a08ecdd51b9e364c32e887a810f015c2be849b1a4501762c980570afa34349a684a280af061402e84a50006171c02b83f3015204740438d09089e0f846884087830a0174252805707e602a424d8d0880bb061402b877507e65514054811d00ba1ddc043848b274616bc215880d018e123678089d68917015c02e842900050fce1f9857b1426285408e805d00ae1ddc0018d2f0852356424384831532345406393d288531e943d086b487e715ec02b80030b8e04740c28d2f10ca1d1c6ae849b1a92122c1f0418580ae) (q (ReplayFast.packedGroup 6 0x313462d83551765003e1d783ab02950036022800d001e37040a282f1013d003e0078fad001a01143a88043057a5342021ce53001e3eb400694dd1d7a093c2e28039042e200c42e87c30ff64b3c0228043088a132ca8a847f07a9010e3a885c718563daa006c0451ca6010c77180390b8a003c7d68f33001a025c08a82c704b2085c3fd8821258e019c197823904624dc42c78f871ed60a8c33e853701ca12c2006ce5300863b8c79982c7001e3eb401c8c3b03c207940e981db07623704a3d8ebd065e09340068f08812f3e8c72980431dc60b1c02280390b8a1e0c0ed825908b2085c99c8f9b10063e1c70787c3296e11742a495131d79011672980431dc600e42e2800f1f5a35fc61d83a11f660b3c33880ed02363ccc12c88790ff6200496388211166210c02287210d3e0454338832f0fa24c0411a82a306fe0df418183050bee17e413480ef02ee366a022c25900863b8c1678045001e3eb404b8115a9ba3af204bc5c5007221e4401885d022a3e8c40088430f861fec41092c704b2010c7718671059e35fc61d83a100ce0cbc3e89301046a4dc41518303060a17dc2fc82691ed603bc04b88970ae5046e0218ee31f660b3c01c85c5001e3eb41d683ab29ba3af412782171006217408a8fa30eaa046c26d953d1c1d046e0078fad1f66010c77182cf29ba3af41278044822b135497240ed9ca6010c77182cf007217140078fad1b8205140768f330c2622047d18f6b0cb61354220878e81db003c7d683b128f63af40218ee30ce20b3c01c85c5049a229c19787fb100208c496388b31f0e4dc47b586011c5a3a6c44b872b1f45027e1d683ab29b101162288e808087010c116800f1f5a07840f2877b03a6076c1d787890756537475e8f090df6093c0a54043a9d23e1c11685c5075a0ebc34684b50cfe383c15a9543098a0bb47138f32801f0eb41d7811b1f66003c77194e9045a12d433f8e531f0e116c70782b504ba131415e8e80801f394c02192c70ff6003c75e85bd0072094402282168087394c0218085001e3af42de803904a2051402282171002210c04f8175034a069c7998fa3065e586204fc00f1d7a09442de8039008a085c3ff88bf008602140a2811b1f6631ac1288721013e3ccc197872d04624dc47d18f87166e3daa04fc3ad0756089a022c043010a05140078ebd04a200e408d8fb30b7a0eb41d582bd058e3ccc0d288d307323e8c39092a508ae28d2021c00f1d7a17cc2de8c3b1b82116c019825700ce394c021817529721ef43e192c7100631fc11b8115042d010e0078ebd1b82394c0218f3300ce095c019845b0be616f46bf8c3b03c207941d081d303b601149638c7f046e0cc4199826b022a4cac9e388030f86027c78482fd01d904561018297052a1fe410e87aa808b0eb41d587fb117a085c0e382bd0e420e62021ce79058e4b1c3fd932a801f003c01994e31b81003e0078f3307620eb4a888f6b0886046c7d985bd0086538c6e08e5300d2097c2f882c726564f1c3fd8803259e1f0c213809f0a560d94a5b82311f0d010e0078f3307620eb4a888f6b1c1e0b24a7184430b7a370412f806902f2027c3e18803042e394a007c3b1075a54447b5844302363ecc2de8c3b04060ebca718dc1006601a41958e0f01d2003c47887531f4605ec26b8b4916ba4bbc10c9372801f0ec41d695111ed630eca718dc10656383c0078d7f03c207941d081d303b605d478482fd07be010c12e8e5280870b0c17e80e900d200cc22185f10b7a080c04f87bd0f821f1441092cf0ff21eac3e9883711860a742138c150e1219cc0228043022a324c0b0863f028e0ca4997400f87620eb4a88832b1c1e03a4a718dc11876175c7a9800f043e08741ef400f87620eb4a888f6b00d200cc22185f10b7a30ec101800f10be21d475983d5084e30547c384010a56117c9e8824487bf0ebc1d88c1c86573dac08d8fb30f06076c46585491f4652dc7c3852d097a0caa08dc3ad0762046c2618f8729d23b8c1ef8e530a623af4a8894e31ed6129c6e045319ca600e408d84db1c1e13547d184c31f0e53a477183df0ce216f461d82031afe0e842f98251042e1fec40187ff10421fe43e188bf0ba614c464088a901de0ccc5708dc108b652e407686248a6330ec0f081e503a6076c17e8f0887bf0b3c729411b8b7a0eb41d783b111563af4a888f6b0be2110ca718dc10066238c034885510be216c96787d71166109c60a88991c1e046c15e82d105c63b8c79982b50b4a563a08dc87f0be230ec1018d7f0742232477194e91f0e19bc075849f28e614c41ef87f90d42046c36184e50e46174ca8748c99042080c33880e90ff21eac10f8c809133201472983ad075e4cac15e82cf113122ae2278e53075a0ebc1288e81057a0b941678e0f1133515c7714897898613547c385371f45223614891d8910f1604a064885a8120aea43ec095199921ee964812a867b0cf415d48798b863bc243bc4bd0b8a4b92438c03d1ec921be5958b1108f22c6a433c1d7069521963cb815b0ab2333242cc617037520f638b95bc905f1c4c9b1482b8b26167c35e411786be045a407c7a71bcd1fde0b495910ad206c408c81b28fab090c03c934e8fa319c4197829e8f171abc37e47718d9e1bfa253c5bf094d1dbea4695c48edb1144227907c8ed71dacaea8b148ed70c8c1938ad48ecf) (ReplayFast.packedGroup 6 0x15e4141898d0c7e22b44778c1b28c1092e50483c5078e11e444f40f181e2281a0c1c61b12e903c64f588e30b5616640c186b5065a28a401480250b4e0f141e383c90d22156c45482bb077203bc12580f11452238c4f5855b11520ee44e881830ad615d42a187732cb20f3a1dcc8f90f26235cad389b311ea0c741dc43cf93d6060c2ba88e314521a442d585990d6a23c21e6c5990b4e18d2078d26f24fa49848fd91d3234219dc07883cd079e175c2fd87b291e316642d383c713a600a41e481ab29aa49141af836312d122a64f588e30ab628a434885ab0b32060c35a802900320f2447889e51152049c9b449e5878a0f242c489eb11c628a434885ab0b32060c35a85750a46235c54181a7144d23c64f588e30ab628a434885ab0b32060c35a85a7078e23c493784430c6a4a3a478c1830ad5021e09b8057010d229e2a688a9114d238e0c18a2c8fc31f842b0855d141d1f864f9855f13c918ee220904c8307238c0c1863b11ca15343f081570b5616642d385a105120a1447889d106ae33344f5809512fd238e31d83c9160a25720c1c63b07922c144ae818313d522f64718922830718ec472854d0fc207641968a1311e222f40c14a1395de18ec3f081cd142657444e84aef80520f2431d8b050032049c50388e50a9a1f840ec832d11ae16ac2cc83c5078e1aec513962d08ea060e491808f0305284e1ab863b11ca15343f08157124616ac2cc85a70b4230444bf49df83e658d24eec3c70792499426290de916311ec4fa487994520f141e48878913f27d4b048487123518ee50d863b13d627bc514879b140e153c2d585990b4e168446f89f925b622c444f863f10a226444bf966f13b904de24a813690f31b0c36288788c7718ec4f58a25090e248a31dc9eb13be27e4478863b143622c61d28a2911f222c4503463b8c7628922a1c3c70792152c6e3854294230e0c5ae49fd8f52596247cc3c507921b0c36288f893b315ec2bc8a10926f02dc05a8936927b0f141e481350266284a49dc7971459224e26784b724450f4e44983d290eb02cc43a493793f2232c4c848d7926e235a397c3c70e5d24de49e89d9126e141449d49d98a1214344ec493d8a062bba46bc8d7127927761418922927b27f428185ab0b32169c2d0893d0a262bbc4ee4c2b8b5616642d385a112fd306e1b7897491af306c28188d71451306e4a18515140d30568a091bb049e4122399c7050f2e1cca609c3a3075203bc4c54c11811a33325f9c1dd0f212fa612e914682bf00e42e2815e91370974820415f8882057c44d4b818d9e0c3a5afc0ef13192d760b38346969b48d420392489693100c207925c964f171461c4b1588064542581c019004a02aa541c3c715052bb65768d5095df0f1420b4aed888211648304867854a0c3c186877d10cd2a5e21d954e950b06940534a83a0e611149354a358bae4efa513c3c9274e288687984c524f1285e37c877d0eb1284e4dc8589142d27be14389d093bf0f141e396088fc30f1c1e487e093af140cb1f49d38c6a419a46fc3c5078e2262469c8df145903be13e88d281db03bc07649cb878e250683389ea90b318c4833409f935226743ca861706f2027a2beca25145a286c3ca8858830707b44fc89c31286281c2be80b7074a056448a93d9030524561e283c9026604d447cc9b30b12285247bc1cd078523c651487991449234e13d88d291cb0f1c1e48ed891c711ec4fc48df92ba156450d48dd8a3a235e366954491a709fc46948d582261a6cacd48d3922a232c4e5848113a5232e32883c5078e034423a48c983ae073c0d848c3a4f6131487a48bd878a0f1c3228474915749d426192868ec31d8492891bf04a245223b0c8ab0ec245aa455c24d04b64742454c16928a5229e2ad854f14412266322846c90eb0f141e380b5016e21d244bc3c5079204cc09a887891031b3c152830e90f326bc2c489fc90eb27d4969898c908709fc1234837a5e64b8c07f812e82c7058c09081b089331b0c19394a709321bba0c5c18b05f11fe62af8b848faf171c31847d38fa60b8407647d38fa6424416590808fa70b24171912e8fa31e4429f811a8f8b1d2c3a087908a2f317428b8ad88f831ac437e47bd8626176c36c94c08f1f1d0caa047719f96116c6e6472d80fe10e2395c5db0d9a5302391c6452c811c262fe85ff0f2115c62e285708d470b6c169924c8d3f1e7c37f467d8d621722309c5952a41128608192ea885f10bc250831b062e315a2fcd15b098a42222fbc2d909a2087a09dc13b0655174e3c287770dfd089e06582268ae71a9c35685ae8ae300e498883d68a634594373916889c74f3494444cd8f4e1dc2250cadb062a2c0a22ec7a3183510be6218aed06423242213c4cd20d2130c83943df848e090c1d0c60b06950e662ed86cd07fd0dfe228803307a90df6228844f20f10cce019944286634ecc351432b8d9a13f2194d1db0ae10c1623d8cee854718042ea429789c6297a14ac451208909ae2288ff8847316dc2e89326846f44f43729140846b45a48a382f12111089e217880c843f17146d3421d8e9e11da10cd2e32611080e29b8a3c838f1c6c1a741778ba255620a3c0810c1a091a08dd67d0961045643f84a081df0b3c17082e5215903b607682cd05be47a2076d0d5058e42da04fc55925ed025e2ca85a50d79011618d94168087))) (q (ReplayFast.packedGroup 6 0x8c633b95550461220e1058b808d6f082c1048349068e1df4ac141cd850a07321afc9671306045c4b641cd8852082c2cd85a9041222b451581cd050e26d41af8a11135618bc4b5861706c608ac8e1435f945607344568287129a166c01185a90412005c31780a712d60de4af541cd8416073417a88831ad907364cf82870b5a082c013859b004616a4104801725461adc3d38de7078604940e683470c5e029c1af95eb15020c5c49748ad84160c3c18687751153073c1e148a792a20234488489fa61226c2441d6631105225e98485229107082c440c48f05e521f643e888112da0dcc4a8488186b60d744a3487d92ce265c1b0894886bf0d7c4b3899706c6269a1afc87d06be0dd44b6487d930e0d6c4e44879a11e0b0c8964875804e005c0954429931e09fc511827d08512196b3a839490b31e5cb3947e39382027c50c44299242263c214848113ed1f861ac896c8f6f1edc4af8a3110ca28723dbc79d0f6e258c50f815b19991ede30b894710ca25e21abc7b7128e0d5c4b647b786aa0db44a847b392de27541b189ba8e7327fc4ab8973139a283404688648e6f077c13c442981a21944214405780ae23b2043c6c7010d1cce3d093128e5f0a2431846f78ab21cca30ec20b0b3616a410482f3050e44c48d6861d04a218bc90646ef8f2a185c398461da8ee123a30ac20b21560b3c841409f82e6027a2f4c20b04120e249cf45ab8e721d8c39b41c1845618f40e086608b4f1df43ba838111ee0d2a2d0c39126c516661a583470c1636e22c5c6f30dea1e422a1c1a700ee4f6a251c58b0c390f362e885b90bd10f2636585dc878b4e9c4eb8a20815f07bc0f68a7c813f082c104871d069d00a60549312804b00941b5836917190096637837116a500666158943079a248c05783c913a20f341e2809f0052009400c89a1140e598c05386ef12b90f262cc83b3079a1954491828d1196128a1e3c5c107ad0f162d082bd013e00a400c83c5078e0f244a185a713c227e42a1846f08da28540958a0703b21dfc088854b1436125485f45a7857a027c0148019078a04ac50381110b4e118485d45a7813e0f1c85e45a1813e0f1490945998b32027c1e2921313c116662d585990b4e1684512806112461bdc13f861512fd1bde4f78a248ddf049c086808d1fc918fe3d286f68c2b07d404f88d711be250c49b899113f224540a987d90fbe1f7440d87cd109653cc06b8253076904de3638136813f027c4a1457d8e9e18d2248c7a50df1027e04f83cd81be0a242cc85a70c62272a04fc09f015e16ac014849113a20c6c4d98b81079a0ae22a1c8dd015d0f3605780ef1702077c05786cf08360a3c2d585990b4e16841e283c708de25fc4e1854304fe24ec0f983550776211c41c8a2d079a56622a1c923144a128e24089f88923027c05785ab00521e9c24886cf01de2e0437c81cf11060ae2248c09f005216ac15d849113420c5c4d94491850e02bc3d38029004a169c00c83c72cb2049c05382f705e612444a0441b8f3e57e21e6c22b132104763bf875a81e31e9c3d2828c813f027c18d89b3013e0c844d08881015d027e4e883cd015e1e9c0c1811d013e0f241e387db11a625641e181fb0b5616642d385a112460a1c2be897e81df1b3c189409f93a202bc3d38183023a25641e483c70fb60f1407789d1079a02bc3d38183023a0e0404f858913b200640128029024a0d440f5841b02160a1405384a302b603c449e8993131224ac1d480b5011a1edc3f18180894700942d382470b32247c4bd808d1fba3f8414382510c5e3fba078c1eb02b61564a3187e3112e03c448d88750f6d106e0f583c9078e1f6c1e2858913b227441c083cd01de26a44ce898b182625a44cd855902b604d420d82851219106e05a93d92ced027e20d89af03d60c5c4b48285050e24344d2808d013d106e4a58317129d060e1c18de6823b0f3405783c9078e1f6c36e802900320f14093811d057a060c2b7895d021a4364461930d211504761e680af13a21e9c2d585990d7a047436786f8823b16ac1e685990d7a00a400c812707920adc84c841b05fa047220dc5ab00520adc1e685990d7a006409389b9129e265434d810d216e0b0484843cd93a20e143d180ef0e2600942d383c3039a091c1a643b98d2e0c8ca4a418392ba154c50d40f187460ea45af40af93d6060c05783b90b56166435a80f1078e0f244e187db0ad610ec20d40af815e237c07883c707920f344e187db0ada504c45e80250b4e0a0c12343cd815e237c47284a3030603c401485990032270c1e689dd08360a64a3881268947060c2a6854f11ca286a20dc3c707924994261926e879f1b1418e86ee879b286c20d89f8815f289405785990b4e0f1c42c40af804a006405780f1079a2c0c1e283c72c1200942d383cf285e504a1e7c47913790f360c18a290b5616641e386b509460f343488615087649ca1e6c02500320f141e3872f08f227ecb0480aa87731f842ad88a712c90a2e90c904284971df43ad4183849625d4514828b0f36060c50783c9078e03c44df87db140200942d383b912b2210ca0943b982b6155c1b6887c85172744145891b11be22c20c1c3c7004a0064390824b0306274414583cd0156419a0c1c0f1137e21e451487930306092c46f89f5077211ec48d43b98746237c4fa83c9078e1f6c50085550e0a) (q (ReplayFast.packedGroup 6 0x99c146890504560f042cd80230b52005c34989171232029c7fc8889114e0e14317491982ae060c1c889c8922f239c48281570416008c00b824f059e0b948188a850c2924161058209234a4ccc88945eb9232249c492842904ce0824482832512d2245c48485eb2cfe1864b1b49199106243c48c809f12220a44214820b0412241418b91a50456242248cc9751106243c47382bd0b5a009c00b8905062e333c28e84b3123204ac3b7497983060a324bac8e70df925a648388e7057a009c00b8905024a042c30a90c892bb143c41d435f82ae0e441c1835e91cf239c4ae82bd11aa055c2d687a51b064c4a4b2c15706a216b42cd85a90b4624844bf82871456273c3d9879710b21c0c9f8495d857a16b42cd86ba92b710dc40649598416424485b82c12191235649089e908f627da2b9c133026a15ca382c70511aa25ca4abc96d013e25e2363c5ad0b3616a42d186c30d8e26144a7c88312d50d7e4c3835f12d5252e202905c929310a410489ed138a28c430d8091045640b24a1cbff15861424602494180a63c5a0ddc559037524f647281ae927724b40d748458ee6211249cc2b92545202e8a782d1224d17b6067802a8bd751e4319458582220c8428481352afa0ed22b9c80b146912662f685850bd512562ec92b8826f145424a849880af015c09b4019803215ca438c01910e1122e00c848a8e2b006438a4171803205c249bc019268d24b600c941892570064b304923803259aa48fc01927c5246e00c9684922b00649eb415580320552486c0192a11240e00c941a91fb0064b0248f980323a3a47bc0191f01030e00c80c291e3006499e48ed80324de2472c0192871238e00c93ac91bf00649cc48dd8032240a46bc01926ad234e00c88fc836f00640db40b1803202c2466c019257918de00c86368057006401545af803216ba3fac7f518ed232e1c78986918b103c1bf48c386fe00cc9b948bd84a2097480648b19fe6095c87f48ada2f2093c80c489f83e64462444c20917f52206019900490fb1b3428e8fc48fc3076c5f943a783ea0e9a0afc4bd02bd1f4e1a887d28f6f3c1cb4347b58a3a597a3d9cfb102ad1cd617893b8867b03fc19e44f98b8a13e2205c5b908151bde3d388cc86f704e41bd42278c92089a066c01904ce10a4066436586ca4f922bcc3b31551134e2ae90248977134c25d41cd83de577a0abc4290e6a25f411581570af20824144892113d259fc048901e82af25f42148735045608242bc820b234e45dc0ab91ad05fa26c20abc1cd0af216b410580270b364c2444186f70f6612cc0ab81a70f6a1aec2918939219e0f148f29147059a26623dac20b05e5055e2d4859b0c62055c1059411061d1ece0e6964f02ad1bde2bc859b0b52082431895eb12f915e62bc8735050a25f41aa89ce8d6f031c40645798e6a1ed43d9835506a61bdc2bc816103ea10a405a83a90416259c35b892f13061e6c19383a7109e072c099813512d64c244bb46f78e6a1ecc1a983550f6a07d40ab86f70f4207342d6820b004e25e49d28b050d1a259c35b8983270256b4444889e8f671ecc4e747b58f661cd4489835512111ece14386f68e6b082c1048157273e270237bc157039a51dc13446b782ae082c35782f4825b009c00b812c8c3b26ec0ac8952839b07344be41fb83f64e0a0e6c1cd041608240ab939f08520d5e11589c0839b07344be42698852099c14641cd841608240ab939f138208240e68361222a082c8d38027002e46b41608a61133d07360e6820b0412055c9cf826906aa21f4aeb895284d3082488a820b234e009c00b91ad058229844a441cd8046005c05381cd12b6082c104836122ee469c80f808d122622b448782fd0522187448541cd802e008c053820b0412055c9cf8357203e256c0468095122d055e0ab89c10d6e1bdc21482090456073432b91c2839b082437b962b2cfe1bdc134861b0c2e0a244f64157841608241a38167013e09a40ab87b512b5055e1058209068e059c3d980850e6a0734134879702ae0d24381809f0d6e33343f082890f6d1f869fa81f312591ece3d987358dee07341348797041608241a383490e06059c04f86b70046005c05387e12c562124462895b0e6a1ed62ac8a18839b07344e747b38d6e1bdc2cd85a904121ed4af546b784d21bdc0e6820b04120dbc1bc87b316ba254a134c6f7039a082c10489d504d20d541b689c916ba258a134c6f7085207344ea820b041222c411589c9013e0d1c35b8167143e055c4db89630af207bc44089a7062a09a442783b49103082c10484290dee22c411589c9068e059c44048b1839a2754105820922ee469c8d682fd136e220c5198327128922364d58883138d09a621483a90416082418a91d9230646b4181826903951f863cb8ce51faa241a37bc1cd041625bc4c387970fc222f44a381ef1faa2124462888d12ce0bcc17a81070d1a1bdc4bc809f12da1c1c0ac959b12e522360e6896f130e1f8445e89471faa2124462820b254622c43468b810dee25ac4bc888d013e25b245ec8bd12da07344c387e112de082c4618967116222345c0896a918707344c387e112de1e5c10582f305ea041c4978d6d03e62e041dd896b10960c6c0999464911b0c5444648bd841608245ae47e192de082c10487e106e20d1c0b38946916316b4105859b057a574a3f0c7e112dd) (ReplayFast.packedGroup 6 0xe76226857f1a622e14296817d1e610d7e0ee854d03aa06c42268e071e5605f45c24357872606c219bc0112ae50cc62bf830317162e142a78b90860715fc70f84d31a510c0605b940685ff1e143bb864d0c92061c37d426d8b4e29c41888773115109a6332868284c341f412791d683ff12046a741878d621aa42d7418183e61e6c970415b833e189a096c0f705de04aa05ec0eb098a127a05cc5c50072130c198409f85760adc17692c2802f04b40ab83510852098404f892912160e3c2f4839312262444483890903de056400b883f109e4e2c9f740178852056c05c80bd013e04b4485815704c224a41c989070bd224440ac890904560e3c48981ef0046005c0538351041607fc10487eb073a3fd480d8181020e00d4074964b0f5640b43fd8b4282b7027c096890b02ae09844948393120e17a44888159071e242428784290456244c0f783a9041608240ad890f030e45cc75391a50602072a0c3c429075208240c381cb06060bfc8ba4187841239d417e8eac82b7027c096890b02ae09844948393120e17a44888159071e2424287891303de10a41d4820b26120c3448e81310af6072a04fc12d133e04b41308429016a23540ab83510046005c04f838f0bd20e4c053815b030e09b44a3895104560cdc672884710364d844af87a112aa02441348814866f055c1c9820b004e005c3cd89610d5e53ba136c12d04c2055c04f838f0bd20e4c0118017014e061c0ad8429016a0d442d6859b0b52168c136896d02b20d5c40f883f109e33941da87630eca1e6c19b826f130a0bf44a7435782ae0e3c1c9815b06ae023c4b843578f9e10a405a80d684db04b41308157013e0e3c2f483930046005c053818702b609b41af8357109d0d7e0ab835119ca0ed43cd888d063624ca1abc429016a1f3c35f426d811a04b41308157013e0e3c2f483930046005c053818702b610a405a88d504ce205430887330519061e0ad8429016a0ea4105820906ae18744a989bb011a08ac2878d9d203640340e5830302620c344d6415b83ea07b44a9409f84c2055c04f81f503da27541c68962813f09840ab826d1392027c1c3838112c6261c21480b50d7e287c4b1815b130e02340ab83510f921f940c385530e7109b61308987085202d40ab822b06be05644b1838d13aa18543e387cd1036213413687652cdd185621480b501ae02444f8435f885202d4287800308520ea410581cb02620d7c18689b68a1f10a4115815706a2207c41f83f384da1da49f7435f826625121abc15712ce232c4b7426184c22482134c61126250986b3f89e904c21c8432b815706a210a4104897d06be273c30d902d03ea4fcc11587e284c30a1c3908487025a268c2cd85a90c5a10a41338157130259fc1468381129104b609685ad0b3616a42d1897e825b09841ab815707160af4096826911aa191433386111456259434d8a0486af10a41ab839d11ce59fc1058209203640bc1678ff484d31ea4134439d92420d7e4be809113d109a63b987a10f65098615e8157025a0a1c1cf83950b52008c46a809f0412082cb3a81d90c8a256a119cff920920b3c818412d86be09844738157041609a41e0812d03060e4411991e122820fcc166850f12b108ce130820b0466143c30a82d105ca4492119c59b0b5218bc4738261120a0d7c214820b03fe1b1c4b5896d130e0a44119868f0d324494818917b23be086ca5292f4825b055c1af826111ce008c00b80a7073a0e141f9812d12da229c48b8ff887e7082c10491e1182a25ac148896c873b008c00b80a711ce098448282bd02ae166c2d4862f073a0cb4382914124660fcc8244705857a055c1ce832d0b3616a43178023002e029c13087050d8f245c444412d920a0af4214820b045625ac148812d23c244942f5c2e521550d7e17d826106be239c21485ad0416166c2d485a30412220c4c28905061e0c34115877d03ae0d3c446426186be16b4105859b0b52168c10485eb05f62e04187830d145e1df40eb834f111a09844c245eb86be055c2cd80230b52005c2f58317064226b44b58793111a0e0c1c280a70c5e1b1a3c9c5eb062e25ac4da826191ce0af40ab84290416082411582610d2e21a416282dd214117ae47387930852082c104892f12620a44115869705b64442130c5eb11ce055c1a8842904561b1c9b086970c22207416d82608f271e4c382c4290bd6055c1a88267051a26044b6895707060e144a3898703da056c3ca87048f2710a41338157051a0f043c9818312651e4e2148267051a055c2cd80230b52005c05386c70f2618ba363c20b04121b1c16d82c51fee444412b912c8d8f239c34b86c7049e246612b91708d8f239c10586c720710d7e2f581570852082c104835f06460c641928935078224bc493869305b60b1416e9111210208ac287892512323fdc046894c924f0d7c192892f11ce10a434b822b124a0c641928930924b082c104830f061a1df4ae689328f270e1449946c791ce0b0c16090910a1e402a34bc20b041246ac16091228a1f055c011801715090d7e1af8697124a25ca1afc8e7124a17ac2148267041647848a082cd21920a3415e8027002e049436e815704160e441af898726120c3449789770d8e1e4c09881f10a1e54b2492c8e702ae082c0118209002e24948f09141182a0b3405381a52191249621488e702ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ba2d4c6cd0a3a1bfa017c02f1281125601784948b4f00bc49e4269805e09a22c5c02f0b15168601787088b3700bc3e8411b805e046a2c1c02f0f891606017868a8aff00bc43d4577805e1f522b7c02f1109081e01782068a5f00bc76a4073805e01ca296c02f2cf9143e017967889cf00bcb4144df805e4b7a062c02f018912b60178700893f00bc6f64443805e502220ec02f28fd0f760179490874b00bc47840fd805e03f21d1c02f11c90a4e017940a83df00bc99841e9805e236a0f3c02f11ad073601792c8838700bc47f41b9805e1e4208fc02f03d102ee086851516c101ae0f783692cda0732023c471286500be08f8047023e00bc2c081c30176363c9838dc5271a148436e840100d637aca6d8d948177047c05d81b90afe398c14941c3805e070c0f38c7d00d5079e0f385b700d5079e717806b081e079c1e888570f5e21549668d4d1c9637ac1d141c39b2a047c0e18d6f1bad070e01c85c5017606e408f8d8f095a36fc017857f089e4dbc740885b04b622cc6d6852f0352377497d9472823f070c01b80bb037215fc08f935d00d616dc4f1837f07ae10eca4b84db0ad635347bf874f1f09079e21d844f0afe160c735930f1c95047e42b87af10aa4b340f381c30afe160c0358deb0b6e179c32e8e6b023e4c3c72583a38bea391468f8e572ab238ea0f3c1c3005e196c401885d0b8a00dc9ae837f2a9e079c6eb843b1a9a3dfa0f3c5830afe02ec0dc930f005e087caa784db087654ec7c241e38cfe321a0eed4931a6902e633780b883ab097422d944a805f0e8c3c387790df200bc2c081e703c607540ee8add0a463c221d1c02f074a3b4c15e80bb0372078c2c087870afe160c33f806b06264ad415a82b7004200741d18e3b0ea60cec75794fb0b2616542e383ff08723c6c77f8f0308860944203944a874b0af41d282c9058e02ec0dc8293008e37f46ca43a5874a00bc1668e3a874b0e9414980bb037206a478543a5857a37ec05d81b9008e37f46d64283807a4b02017c78703c60c4c14183a3017606e41d2875328da0af42bf856f052605d40d582d9058636547288e37005e19fc46c82b51cd60cec71984c504ae0f721d2c3a51ce20b746f143a585b20b6c71542838f0e078c1898779083a1be49c6878703c60c4c20e8779074a1bec141441d817606e495a852f18b238dc15f8e3e874b3edc16d8e5687470e8c1d28df505a637ea1d2c2d905be3bea1d1ce3b1bc60b5471f439d82922db2148c5c505b20a421abc317191d0cc601e812484630cbc118430389be4cb2148c7f32ac50a0e2c08adc83ff196c2e293e92ac5072e0ff8d3882c334e46a781ff08fa2a540308d10826f224427341098026008409540bb889a02ec631850f06ae0cc2060c31b193d02ee2bf858102c2500c05d844d1a622fc409b858302124d2c50180c104a2096c141852d1e56072c75b42838afe1604a018f311d76072e19d807504fe090a0b0c0bb0a9a1e043bc81610eae143a0b0c57f0b02317c05d857f089a34c45f88161021304240e594ed163a39ac12b8e328397280c12e80c082c30cc405d857f089a34c45f885832696280c060825b02c214b47988ee1034a0b3470641619e563b740d282cd1c0d04266eb8d951b7e09442968c188177113409b80bb0b8e042419882830396058464f42838f020774a388ec1069d072e0f18787062105865f88cc706b60af41488ed70ea2043e1438396821302ec15e844d17e204dc3c081dd0cfe042408384b504fe043c24f8b850ea20dcc023834d28f636b2087c13704fe15340ea81dd0a1e360ca09947b0365042605d867f0afe1604a0182bd0a9a07540ee81091b0606c2084c0bb0afe160c987844d17e2127c5c2875106e637ec1ce8f2a8183392c2968e508177143c2268b110f021de42a6875b06a21c842bf844d1a62279c2c18d2317e2160469781370aee04d41d28303170a0e441c58ce9198e0e8c0f983210e1605840608c270506043c084841d02220a3c2b3933b114220fc05d81ca850715fc698816103e60e8c2c08d2f026a160c69185770f7602dc1418a8c874b16043c385030c7e3a62060c3a501821fc49f7457b8ed633ac57e832518a10d5e2a681d503ba15ec1ab459185121eda09bc1370a1f11342bf835f8a1e34c209bc3310a9a11341af81368af711342a687810ef216042bf858307261d743ad84ad261e1abc74c938d1f162c647b741378f021de42c0857f1a5e2fc46988d3319d21e74588857b18c60e4c3ad8d290d1a1abc09b8d348af72c440f985811a5e0d9c2c28d2886bf11342bf8d3106be143e69b85511a510d7e1af81070a9a1e043bc85830b420e443ad814f0b21127e226857f1a6e34c42ac8b8486bf15340ee81d506be06bc198435f889a15343c087790b0215fc2c1934b06be127c703850f0eae34c42968c5f1c19143e1af849f26a2389224fc44d09ae34a21afc57f0b064d2c226854d0f021de42c0863306be1d6c198839318c6127ca01850f0b3615ec7c282e51c95166e7d082e51ca115ee29684c11a4d143e2bf8e071632383224fc41d1c56378c1678dee883b276c77b82cd1ce10ea62d285970c610d7e319857f0a9a16040ea81dd0b8e1d4431881b10b3a1694a9395ef09664d542a681d503ba06c42bf8583269611341af83a91c023c947a8817d17050ea6230844d0839) (ReplayFast.packedGroup 6 0x238c058888693ff2b0c606832717ad27ee4f992b2924324840dc49ef976627bc5d0430797860c1a4f5c9eb1571278e4f18b3b17b51d763d0875c93cf279c5eb49f985ee0e2415d49f795da2fd45e98b3d179621ca4fac33f056901fe03f843293e7028c052802a926f14e42b5413f827e24da061c15701860be24f8cbff1586144c5f249ef86e22cd24bfc71312fd27b63bf875c93d72b241ac8ab693cf565460749e58242048c01549e386d60da45a343b78f360eda432c865073d278636985dc932324b44c849dd8c82190c0c3958c93b7064c07049d98a7615aa2c2c1f30b09030e09180c28367055c0d981b5007a24b22a2c1710a89275e80282532239275612c824d2051274e4be8b5106de2d5a4dfd4dd137d27461b08b50939f0d541b68b64939b12bc1e249cb9df23aac1268e3893930d541b68b4e938f46fc829824f22911ad62e386b4801300240a249c58e3a56824e1d6271386409c12690029387094c12c911a938310541e449ab8b8e26aa4dfce3d1b52093c75849bd82e21c024ddc0211c4126e621d9064936f417412791c4936b04cc44f49b3839a049a1a2c345073605a49b349b19a6234a42a98b84935f111ca3a89ad80360ffa4d5c50f0d6926a62068b4887a31f8c44880391ff102662db809907a1269e01b8fdc934b103497e49a38daa1772487c6d5121d2686228963a933b11342289042895312a409743398672096c19c82512381251e0d28947073d266e8d6913104a24832456c8ad221d26663ba8f0e932f0e6c1cf82a5069d265601c82389327094412e902a86730ce488f494785d6251a2e6d5eb0b9a094c12c91208ec7400c3b1905093231c141cd48b785b6087a230cd99239d01b62fd806d08c222dc2fa498fa3720934906498d8c16091239cd24b0e72459a4c5c259208d262612d825d2075261e8038257223d26162948e08930758dc4c1825724cd260e7fc82512039226e914889b227114ce2998cbb06c633b24c0c24504861674af3497f8f421d624bac97516162b9418e8afa92fb0d9c1b9837516ed25ee314862b016224ca4bbc6cd02850abe157839692eb322418d832719351b1ea6f86c72c662bf2363c6c71d2925ce19d82b50b4a39fa4b8c021048525be30785ae92db2b34b0d8c3292d717042e285bd22e11c6e1a787170e3525a626890f692cf042c861496580ee183a4b1c07529e2533a250c4a1261125563be895486830d042bb49619f7211047ba495f9eae11047a5495b8876418a4acc7510b8e168431749578e5611ca49bc0a3126d0d0e305834292ab183c36949538e3a52f24a8c40f0806454a4a7c62700ea0e0c12148db833e236a4a6c5c70c2618ba4a5c7a70b5122a600d88a88da312541fe86d111c50d0e1a18244929314b49c04947869e0e6a4a2c39301590fee36b878f07f5086610c92ea9283143c35d85930db524f60fb81ae8bd317a456849358c521e84315874312671b4c0dc42d1a2824494168908291ab44fc46a90c692631b3c20d492f8f3e139a31fc4d70c7d24a631f84db26d10d5e62a83571601249e53d8a41063629b2492c5ff0e2e16ba490c8870daa16ba48ec4111295245e208840522a5244eb3385289223142454c490f87de177227bcc8f09ee33fa485c0192b190ac6158834f0e371c6c2d7490985620d3c38e84aa89c731142714907898a136c835490581fa4e0247fcff109863fa2363c6c7063e322a478c4d709b648ba473c4d521851b5e24a83fa8da71b5c36985ae8a9305c42a448e58b4a0aea46dd57b0156050c03946098c1206e246bc8b3183d235616691de9197099c214833b047a061c17b48c18c0616ba454c0210285229e80181491fb9228613384290762092431b83408fe310740cd818f0fe10d061a0811e8e9b1d0c3a681b889ef0c7c580405380a613da439c8731142495c374924891431b9c375924c912300cc3f1488d880a104491b48898c6a1c342d7488592461be2061c121018521ee21d920290e7483c90586e5240d213e2d085830c69213631190668b3301d42cc8242907f07640d8c1d10361209e3be87730df1207e0d08195023d207640e836f06da2e3240eccf706f22dc2405d10b097a441a3f9c2d929991fc60a1811e8afb171c2be47eba41e0b9485c47e58e8a143a3f1c5b7264d1f862db8fbf06fd1f5616e914e8fa301cc05547cf8b6e10ec230887307a91f267e286fd0b8e248a3e2c0f70055038607080d9023d1eee0ec81df02091ece05887568f5750ec5ce8ba1063a31da3c0c78114b91e4e1cf951705ed145e28b8c768f2305c42a3478785b20b748b4420fa9ee083a3c0c8c117c91de62e18ecc8ed717c4413476988860ada3b2cc5d18d211f463a47338e661d9482f824f238d1d96128825d204115062a087e08ec7096c39cc25920e11cce7fe915504ae445a385d11d200a095c8b5470984a244ca382c16f02d600aa37dc6fb0d920ada27bc4f728611c0603f84368d8f0c6c1938ca28d7f0314af740ed81da202c842426d854a0e0413645ab8d22157c2d5469991da033606682788d1f07649a492b10c9211ca345c0e3023d1a0eb2684ae8cf711e45fc4657831a047a26fc03d09bd18fe31f84bd09aa43aa31fcb9921ed18b638983850eb5187603e811e8c2b07e40b38383035917a621a84330c12151a2d6c5c711b2025c33c867b04d2)) (q (ReplayFast.packedGroup 6 0xc6c67a4bb989d6166a569c5210dae140255dc01d01a62832485c6410959190e71c82c71da1190614480170c82190c4854a53832e15d24eec3eb07e2148246dc9dd0ccd02ae05680ab0036236a51bca53146d03060608ce886ab303c680835519b52956144801713ba3a82529ca5314a929165dc8aba813b1f0c04e4a15948a2b4c50a8c7695672ad456383191565239e47888e721912d6eafd8ce08af302342bc8b5b15560c7c5ba4a45948a338a65dc07b086d32d6226844f250932c698b83d498b701ec08f47e58fca1cec24a893e965b316c6588b2d160132c6192832119fd32be657845908b648b2657d04708ae410a03fd37f258601fa467cce9119e34d2656c5750669329eb26852285970b2c17190aa98b731dc62a832715b12cb61918b2c989b2c1c1928d048a6714cc5f844a387aa128c3f1406da266444c880806d2269266eaa7913a9317262c626899a95e7316c583836315e5328e1ba836719d927e64fc82f8993706a429e48618b7e218410b4c918a5a12aa647c2f52a5e0be2645c30519d12f16a2a8d1096ff31dc28a8ad8967b034c0e64a5985e24daa02eca5917da2cf45f78beb174a2f140f6805c949b2dfc04a809114992dfe5bf808d150d32269ef90448d47069c05642e18d460b824a0c9410371321e322828927424f6a11fc23f04f103f607e811e990306940564c7f8da60c4a1fbd64d07ee3d242ed831298fb3ae4adf827898d719446354053861e014c1864c2b985631f48e78253249531f612f8257237930ae813907104aa4142230cc2b08c2096c12891bc985730ac8b34c6b81a209e2633d3fd0b5d316e1b7835515f131660dc84950db5315e0088e4e98a3593456e43d387a6146a48cd00b1232448a626c25504b6444a621d32d24012fee26784d121911a0e34194e6931f56c42c380f501e603849ed498b931e44fa29ec53d17f6262c89f49899aa614546b4453d97f6262429e45058a0a2c820ddc6170f2a06ea61cc3e915b9070e06c81c2986f09ccaf94c2ba23609548a34c1b91f21ada60cc6cd1f89304e07f834c8d471a8c8a382d722d11fae3f5913098231ea46f342e1a272481c170922a9807283415c4bfba07644c412e920c97e7121c533437791f211b2012c02506ee314a5e5c40f1e752abe003948894db096483c4a61ac024952436c5a514c11d8e5578a6d10da33da206c40d2c851ce639c8bcb0ec52fa6925865d24912f6e8b390f1059a47da5c7c4872c2d2abea7f8a6c860b0c1453e44978b72174424b44d389a62e2a0b8c17100fd14265c78509155d2f5623c8c689797097c5f44bb3a2b619dc89445c38b864a425ccc79b0ecd1736b1585cc971b429484b90cb00da433259fc11302222ab240ec81d1a511f4e3e980ec937311444dc481d9a5e14245884371903a300c5ea8371167d2e0e268908496ef1d1439d893296e33854238495d83ae25725b6c4712bb9065e0d18197023d152e23783e30c923a0a158c1710a9505ae0b582b096cf0b7c1084193833e064c08f4b65aaba0aea4aac78512a92d8615c95d90a5d2d7e506802a96bb18dc27e84150a01283607d8a0c89eb13d42768416962b28cc3194929a5d610542c4477b921e02c237fc7890ef61bfa31fc63f1251245e48b8b1485174864145844120792d5e862913d059a4772317c5c70b421cec3174a85950a353a2a0c605086103f62a080fc969f181421b48d38f3e1be2304c8d30df918163028608969331d4b448a66968f100c86d4b3b879a16e4701433386660dfa59cd2e72982193435b4b35864e575258ec37906da316a585c50918e120d6237846d290a07440ef883496071d3c4a64aa99552051a57ec79f11092bee3cf875a92670ebc4994aefa0da05e48764aeb8142160a564c5690369080e29193090406162255bc53718bd02662c68098955352143114a85965614246ac4a83a1de136c94549a78066269a53dca8d1a4612046994a71897a49e2536cb67171a0d645b84a618b2e18ba520d2cb29950d9647c847283d707ac086855f06c928ce2e387450b4218c2283cce71a562c34692879b0a0d2826369891e93eb27d42208445200927d67ff845922ad25760e781ac8f9f10243e747e1881e1f8205dc1eb0175141e193895c83030c9c0c043b98a0e0ee21aec1f306b9278e63394209393272459c497d92fa278a403c5db100d27261b389c8879f1e6c1e7409f8cfe027a38bc71714111a1e34389f4946304e49ea462d8f4618b2517c039294528b602f805900c2005c015493f8c5618a414480170b5d06fe2e081be86bb141c49f405d86ba01721fcc56907f123de0ab88f682ab055c0aa4a2b8876485a514c55b172d289e2b08b8a944b17448c24a2385be0b848644a21889e11448384a1f889e10ec90d4969899225a208dc289002e046a4b4c4cf12d1256e226895a86ef33dc1bb8b70943b4e1c2a5491fab8e247a50dc32519e928661918321164528561908b0a89ef32d427b4a13881e482a1abc3571423284456c831515d5284618d8321188103060608b10941f0c6c6544a0d81fe047a504c2ad0691281e6f8940f263d15862ae85611aa5281677990cf228e0b348f24a03889a11448364117986a30746198c17022e30824b7c63709f9046e46f896e81fb03f408d495b88a2256a500c6cd0d3d238eacb8ac72baa2f62443c62b0f42) (q (ReplayFast.packedGroup 6 0x274e9e1938e8b0b2c744e9436786ce16125b1ca950ed32d8c69442b385661da22aacd530aaa352a5b7c0ad007e2dba092c18f0249331e03880d2998714b462c48a391462aaa64ac47b18d1304e18b8c9497871bac5944b91896e421a4e4d20b2076460c2e887e08d1f1a3c4e44b6d83ea4ed406b4b6b952a2d8e23d8d3896a3517c6b44b3d96a231da545c63f18d913861bf845109c11eee13c87bb01992876321892525460eb4221497b80f60d92093c587167a049a2add53708ee1bd437985a08a9f153c2ad8d6292130ebc4bd46bf8d7e0cda118c24d0461190ea3e82e282d72dac321407f8c4601fa013c02702d51f4e257890886bb0c9c1ae44a98fa62f0a0b6c16d0951268e32689a2847f1e5cb3840c9819208fa22ec38508b909de30382768f8b082c3e248c1841223024fbc6fd13ed1b463ba86d093af1c5450e48a19142091a4bdc7a112f50e76268839c84630b1c11849c582e627124dac31b13692516144894493ab2e446794909820224224e4ccc91715072e0e58a94938f1bac374907b04b245ba492c2e327f24a8a34cc925291d0fb61f686c48c6f27544eb89c683af075c0ef863682ff050c0bf817d1fc90ab615686989153412490782532375083e018820e86b70dcc4e4835b16c51cde39b8312902308ec51647ef80264b123e9c36706b60dd46614653856e304c15a4143a17248240bd903a824718cc3e9812311523f6c0a14123915200f4091929b0fa5050e01e929a82471fbc45487d3024604840a18b9f0ca60ea431982f52752105c02788dd0519194e319824b02463f5cb268add0ca6204453d4653817e4df44e141438fde2db4454819d0c6615a40c887410e961f4c09081230752005ca9c82f5191e504c3018e15082e013c54588dd03be050c40393c10ca52db645481a70c6615a41d487d302464a7c3f7953325d62b745cf89c3051a38545b649cf939e591a408c47105191fbe45487d30c6600f43f78fdb25351fbe454803d0c66005c3f7824b10222b2c291858716b9204631987ef04961054454803d0fa60ea40908523145a5934408938f0a024acc9ca8ba105e92046ac887111022323a3f7c8a9007a1f4c94d8633075222a401e929f0a461d0420a87d3024215a45168cc70fde29ea663d30f1022596a5a6cb4d14f5155e2ab8b4098b7096412684412045296e0478a5a974355ec056941305752dc65b88c6a973f2e7c5f848a985f21f4a3eac70111521bb23e9c7d50fa604a207fc2b7056a03fc9bf49d19392311c4e88ba0975b02345d24a478122291a5d5c21f1ff109de13b95a2944709d414647018e02316c37649b1936231b23e9ca230fa62ea601f957b0255015e6258c7318e2015c62047d38fa6288cabd83a90c660ae4a09805f27292e7e52e84871815288e3199477144527564ea89c696ff2e7c5d58ba517522eb46638b9c94471f541d4863314464acc125831327f24a8c6334a238faa18cc1d4856902121bb4511964d27f22b3c95185d518c5288e56e852305c2319a3e9c7d318cd1fae5bf8c6c8fab319c171c2e305af340416b87d521090b5e16b82d521210b8e3f58a2322820b8c8414c978eea325a270c03309c134161f585dc9a030b6416982db21a92d465a88327154d1a3eafb868e83cb07943c6880c82cb0fac326846c810705940414cffa91e576a67dc80d08de19341fe4ced99da31725a6c5ed11f22032551d4ad035d2a4e549848708f6351a549caa308f22a4a263d0ed250e131c93a488d911a2d3267bc19b031e07ba5a3c40f168d33d600a952881fb13b427580fc8d8b17b423941338d8a04cc96e4ced98ea122453342b3875a0aca4b7c587159625ba675c5db2839339e2ec94c0891717b4245846e8d1f34dc2ab8d62836311cc34781b09537203453d4551952a2a842a88a9a99cb111491d477b8ef624822aec8ab18ad134e2ae84d2952313a42574a7b952229ea671c1d903a206b266fc5151599336e03d8e208623042409588cd01ee0c425c7ca43163612045954a91971e2a4423c8a9c8bdb032c2f64cd588e6032c376411d8eee0472668ca0d0add092e3ba824a999f4eac98749a387e2268a4ddc4ab270226ecabf4ccd878e1704a4148ab833a064408f46538e82160c24a86528c6f020c31b434991560d22665c17920e91dee3bf877a998f153c02b4a718a5a4e1a342ca710d0932f6ac4914886a732f467b835319a129c626a84c914e126c66638c6289a7134c4d848ab899213549264347a58628f41a346859156133c25b927c8693491c2679252868f0d241a386852a692e46ab78ce88abb26c42a7855d172133265cb855117211a661558698944f289c6944cc78a9e31ca662ca3d25864b8a658d2d114692e265c98a4f09022e2264bc77d0f0a1e2449047018c021c02633cb7318c52fce376856d12b52c2e5858ad896e72fcc63a458982821b6407e858896df06643e8462199621882559cab3062e0c945e04b6b857e0b4c71a4907a4fe136c26190e691ff241c47f49cf939e2dac5b74a8f8f42055433349e793ce2a3c680837916e52a3e1b7836d172d1fe63fc8d36951700bc08f807900550c7664b8cdf063a342a544c437019611ca30ec0790c392a1eaa7806e85270a4c6334a73aae24a621a0d5a3068129ae39b80ee935b089c4d64087951e2a1c5398a6b1512021c5454cab9956) (ReplayFast.packedGroup 6 0x227415e8441050e427c86482e3146a0b0417d8315024a29dc99a8091088a18fa5a2c48d1652037c7f884511a112ca620790fa95e7265484f4445a7ce3fc2220d091219200e4200909f08823fc422290f3168a4384228944b2a9e093c17182c121523c740924445a1f6174484890c900721baca44873116520b8c160824f088a04948548f1d21c1110687d909f0ba2017c848806115e643f48648039080202fc8708b4521e61baca448b2905c611043dc90f6968b427c84890fb219210042dc841521ba012416585f495e7100484890fb089e3ef442b87af2192427c7c68af321e6105486e4af3a19200e42e283d510aa2094a25954f146a075412882bd05c60b0417d8ff1215225cc0924a87807602fa512c2c1024927ae5e7892093a30a2400b8d1092c316d424c85e72aa21b9c512495f913a16e43fe87af0bce55442e8919a88ff299c23f8c688f0707640e881ae80a331ac02889d08dff04f4186431986324a9c9174319a54e130c90f41a595e627aa0b5c8270a450466ab38085045a0a2408c8b4502d6538c08c878303b60eac18c82f48233538c1d792b50756046400686ff02d60bc4ad684f7139505aea7183ad075e0eac0d28acf1da23be475589cb02d62d6208ccbf900c2532432a8401082a04644af82bd1751257ea9f808500de196c54387fd0f5e1a8c4b0961512bd2fe601f80df2ae90696a7181db075606944324b91aaae3f2a183cc750512299a021c4a900861c84183836306de311a2fccb910bf12ed65f88a5d08f62fe25afd2b50df509de236827708dd2d163c4849129912b96572825d04b64042572d19504b2406254bc65d2279231e105951301022d7a140c28104891cc60188b3a8dc331141e646618e0a4dfa0e0c0030c2e1e6431e83630e0e198437081c08cc31c1c3cc94b3118e23bc33086e70e6129ce5da86d2938316bc47680c8928f1d4c46949458efe27049bb45fd8cde3b2a2bec74f0afa3e74aa085fd2a4622262e385a70b1521a69a689a88d2f335498745a78bfe222218cc945128d0886010801304760332092d1ff081e44bc01c8221207200ec89791ff024a16e405f91ed152e10ecaa68868844347842d3869723da46048ff85d1225e16e41bf84512896215442b824f104a1ebc8d5937b028e0c641104697a3fe478489785a7230217442dc837f10aa215c96687af0bea4dec0bb8a7323d5169e8ff912f0b722274401885d06fd04968c091ff0ba244bc2dc80d515ca47ac0248409024a169c44e87fb0ffa037c96687af20720f942fa85e708be47b423c8b450c4646aa2d3c5a7225d049689781250b4f00c406f9038824b0af48ff8ae523d610248c0804901aa44bc2dc8ef501b6037c071903923c24a8c16c82cb216e17d401e84df039a04948f681a923f6114c79391ab0d2e02042d34ae5a25e47fc8c085d1081e16e406f903908a20dfcaa788570f5e4dec8f086eb14e70c9418c91f9082a014c5724a1b880615c2434c2bd225e4784951840b10d242da0e1c1c314e521ae36788d28f734f9c3aa94268d17036c34542cb8ba221ac96687b9100a22d4112821506320f320dbc1b90b1650a40db40ed81da0b2cafe90c8877b140c1de8adc94332c846a38a191435351e63b832718a52f9e3d08666906b29ec1f48834836306c49a14bd18a22584252bcadd0a461eb2384d1af0e1248521dccbdf17c2295c5e883b917cd351600b8015003a55ec49d4aa3954606d23d9c59d0b2a50a43d944ed89da047a519c2490486167430383b103cd1e364138756827f055c09f92b2823b1e143c6811d146627b257fc0312a022bfa52dca5b17d51ba612791b6846f08dc37586e922dd27de4e189f69a874e043424d418b0a21ca69fc28d2af60332577c1b515de2d025c8c4d1172134ee32e840f0c4134e699a94ab28b92c669019205163248224bbc4e712ed34ce314862b18fd1f5e30087d69a63091c4324d2d839a04942c04d2b85fe11ca693d6070f5910960198425280134967f08fef04a23f724d3c039134d348e201873295670af45594d1f964e44ea61ec31b064230f268dd2b7243e12dc91249ed8eee27b268cc46d08e6077c3804d17ab462032688c9a3110d2f3e4d187148c17091c121860b179d2e9e6898be495df2e9ca4d8aee974f433c828817b248d10f6688843c8907318c2418c7488fb2ec45d3847d1745345635b89869a272fc42418c0a87bb25742bb895d07b9309e69194f3184d13b627689049a23051c7044cbd92b618dc65e4d0f84ce10a41e480c9030d27364e682f68743568c1d0857696f316fc5bc92f49a17459432e91668d7b1bf434f86bc981312541fe4bf38ada2fcc19a4bdd8e761d1462c4bd5a40a130c9074b43981e157c5a049efa36a44ec128922c92fb56bca2088f88e2f4b6438b458592fa16144f744058e66101470449d184f231acaff47b18b821ec24c9c27d028d18be3be87730c5d0d6e1ad89d091cb0cec472958e8b77264c8b685bb22dd264e2dc85b50b6645c24c3cc6317aa31d22abcc090aae2fc238bc7170b5d20b612f90068cf747544c3899323a9170e10a8b430b85126e5f8867b181507c624d8bdc8393072468581f114f90ed641683b49a1b09448174d0b83922c02683c1c501ad3406227845120ad332687c845b1fd92c7684e845b1fbd2786315862913c224224ddc9bb199d)))) (q (q (ReplayFast.packedGroup 6 0xe45e141e1887643320edcfe71ff60b6481d41d383a6076c8a7825d24b1076e12c825f22e1074e805907d04b641620ddc2d3057e0b5484041ad83da06243f387e90fba1f34683814c828b2c3c5898aad147e06ec58b411993ea18dc62d87b10c7503a65268a5b168102f692581d5228d02be11b85312271026e04d930b1641026e6558b2280df00243a7855a801f02bc52488a2801b013ca2d400b8b8a00cc95281d508b61ffc45f8aff1e4d0026004800b028a04646e6400b835a002472f8c3b0016386c54c8eeb1e260bf4160800d1f9609741d78b9d05e252fc007400d801230ec0058e1b1e2606b454c8eeb05fa397c160865b0ff6209451a8f5d009e200c42e87c3006654fc0f081d307620d047628067049e11441bf809b08020354a2d400b801206b472f81e1075a074c1d883ab00160d047898ec505b2019c12784511f36083c7dc81752421002e0198085001206b472f8d8506a230ec3b88fcb17220974a8d8fd100163bac16680e9042221847cd93c90ff61e5441086751e264dd417e88ef045e0a8414e863d0ce652ca004c00903b6002471c800d16723c62006c085001238e40d681e103a60ec41a08eab2ca2093cb0e400b875a0ebcab44009853e0af4004803318761744228800b001a39b437380bc801b0af40048033187617442288bc3001a16dc0d682f105da377c71a82fd045a01bc72084070e4e28d2037c41500de1492116cc3b0ba21b7405ec40f065d01be26e84e91c9a1c9433b88290179002e14f82bd00121144235400998761744116800900de051401c889d02321fec6ec8da1104a0bf4005432f8b6e50fa14fc3af07560d5a0d6c53329ba06b47898e39139600e472c880310ba23140edc145023236920d6d53f0a660eb40e981db075617cc79d8ec51cbe093401c92a50ff6200c410885d053e53a47c9822d10ee02140078fb9297e12d43a78e1b035a13143b1429f85a63b1461d8eeb1dde0bf4197858f053d17ce33880d50be652fc0048c3b0ba2532432a87e08be71ca42998611075e0eac56782f5001217cc0a547298a6618441d783ab045a17cc0a58085075a074c0ed83af07561b74a5f94d7256a1abc0d689e7187638f45e587308ce314cc30886710be61ca41d783ab146d1ca61d783ab00c2103c5224671875e0eac00494bf045a0bd456745f3810a26fc3b545338a6617cc0428671137e399a338c25f04ba38f22f9c06f028a04646d4825b1ba514ce61d85330ba217cc116800900de051401c8e5902321fec3ff8dd91b5236846e988bf0e5219c46498c012aa517ce01985330be6399c72c880310ba23162db88c48be714cc1d683b1165217bc2f982451c622ce620781d49653116c01985330c4b16dc69d4533875a0eac79d8fcb172216f472f803904b64a943ff88bf16521894390853296533f2c3b8845b165100260048b29823205124dfc259137e3d0257fc45b09124c721f6c5f307d92a661d683af05d6515a409cd2f153211ec69e4809857a0b941678fe527f240c22fdc5c70f92237c2c545f19f7a0f542db913c84ab095412d824d214d0956847825520fd17063d2864689b317ec9b888131e8d130626d85c1101105f6260817d02f64152260cccb249d12ee2f884bb09b2130493c4af389b625a426b92868f63116467243c78f620f1a211ce1508464df21eecce307b92b4e051818d119a03822f2c63d04dd002e2f2800b044928f624d8289176901ee03d85ed0869270617692f2910715a451e417f910605fa330c1570cc1008e01189c0889716fc225498f8b6e585200fc11916dd004600f801092f7018459c43a582320e92417c385105d25be06596568c9701f49ca40c98c96032203ec28900f9243601f80a70caf066408c8656838704640e147899b5e2b4a251c5b309451b463c486d0855b082c156448f891e25ba245c03b09150c4643a83108c432ee44a443ed8b7a1882149c1570525004600883ec8fcb1e843f248698232263a2a5c1d90a950a06658841e82ff1b3c47e40a1886e25ec218407d8c66180c03e81fb070a0a0203ec2090142243403e40a18c0609f4122407d80fa1fe475c95330c66037c37e806104fa051c0bf89a910d2530435b964d01422b3c5e8417f82fe2854ac2897482ff1754684407d84fa05fc4188603048e01f40a394dd00c21a2ca58827707e905fe03085290c06091c03e87f9004253743cf886b2d02578c345414382fe050c821817921850d0630194dd068127de0fb81b28ff3171c75c476b8b9a26fc03782531c611ba6374840f0b451ba6374824d04b2103c81546e9881e58f22d1d007223e094cb1e451f8dd244f21fac06105120aa21f8cb4317fd0c7620790d083cb1fe4513416583ca0594326846d0bb61adc4ee8fc509190796238876b0c9a203406581df03a211b41f885db07ea1adc0b281e50b46167c2ce859318fe4c8418e86310c6a0a1c2c1874d15e612b428f850b036627da18ed067091a0a1c5f889830cf6103c18e4af396ee2f7253bd45b05f11dae326859d028e345a2f8c4bb098d156617b818b29cd110622284411689112e225806925ea1dac2f8844b04ba2bfc2ac8b78888b110422286551652424457990fa888b111486e8a7708a23fc253bc04f051229a2222d091007243ec2dc82890caa101c2e796150fc622d445c88bb104a21744028a2f1cb2) (ReplayFast.packedGroup 6 0xd5c5548289150e1dbc636880905f6027a101c4e70405065e4ec86010c6a55047ce86630aea15ac29b81a90c0206141e284170dfa0a1c02f81a905122a1c3008185002e1994134827f028e065c50c87ad2b5a1fac4a088ab04d5065e0d181a90c020e1c17b83cb06160dec03d819687971b6c3b183e919b505b6331816c867b1f9c987416d8c560a2400b86010b42248c3a1859b0f621d443aa8351050e0cf424a87d10d7e333c1e5842d02da0fb651694c08797180499f843700361f9420a868506ff2b745018506867b16843aa8601067a1a04667847303b204bc65d433d8512005c300862b0e861d543d885a1067a09fc143859b030a02844dd896f08e607640e8812f0ef619dc6a282f71a610cf6491859b088633ac257833d0a8e02820c2c5c70309081633386010caa00c4102828705122a1c554866705f60dfc544930e86ff4a8c15e8289002e19544a98397072a18ac3a185a1160a2bf42cd85050db6172c3f042fb857a110c99a93f905f6111416c84511156512a17dc2db05ca42ec3b788ab143508162dc821512be1ff43d78960813f195404f840f08a200cc3f082390b9e441204fc289150e1954554828712a2114401982050c02027a102d11f0cf60fb48b6409fa2a644340248451223e019c102913d0cca198c1e5837f1186215407292cd104a107c51a845f05f60bf4218912b08860adc15d809f25860bac44343cb8512005c2d884f90c6a13b41ec89e10ea20f242d183ca9397007c3d28289002e1a9c35688df0ccd007e1448017003e272c35386290bf71cec2fd49cb93963f142e986cb0d9a12acaee831c9397007c2e387a50de615bc31a401f8cc61e94144827f28f6007c22180ad2af61be441386cf16ca0ada00fc8270cc61e9414482690d921b2c49f801f09574e84990401faaf60cdc05686cd0d92139c00b952b007624b4ad084ab12ee02ac6dd801f05ea4a8c54540bf8c021cbc05f49bf8cae516a4d9c25b16cd13ae27581b88a671b3437a85330a0126ae3a785770d69263e3a7863292b310442db83d68caf0134025865692931ebc4c745398a0a1dec9c784eb0a7206e24a0c81d10fa581a49ac63307521abc1c98c8e924318cc2f988d2920b278c5d88c650c3631ea477c44f24e1116e22d913e918b171c2bf8745036d1b4e00b8be714f62e7c2f6880d1d2617321acc6d304d10d4e1a98c5318920d6463748bfa90a0a32380c3350e02256a44ec25b049a54922b1cb210ac62e2a327c64f15d20c5456b464f86420c6c61f4541941e2c8225fc1b90e22150225dcae51fe512e625f84bb097211022bcc5791475095e692825704ba41fa2e1c89d0b8517ae8788feb04ba4222168cbcd08350b3e327828c859b0b441678441059a0492167c2cf0bd5136685190c3217e3f9426c90bc9157305417288a3a146093c7f2464f8c9e09e2404d04910123fe2263c737051912fe25d84c7088212fc871489186e6042c0f0488982ca530444c4887a11a45bc26d8d2890ef1d443e1486188a2113c80c484f806e4232414ca4b16fa12045c3400980122b4a2fdc0090bf5208600489ea903f00244d947ff801227423fcc00919ed1876004861c836f00240db47f1801234b2345c0090d1515f6004857c8fd30024444413f801204fa1eec00907b91f9e0048d188fcb002460447d5801225023e8c00919851f0e00489aa8f63002449a40ab801202aa2adc0090ab5049e00481268e030024380478980121f5207ec00901f91dee0048a708abb00242ae4589801216223b8c00914a51dae00488aa8ec700246684621801218823a6c0090ef51cc60048c908e5300243f247278012207a392c0090f111b5e00487d08d7f002462c46778012252233ac009180519ce0048b4e8ce3002450641978012065a317c0090c5d192e0048904832700240c946058012181231ec00915d5150600485408c7700244ac45f380122c522d6c009110d1686004874c8b37002449045918012276a2c7c0090fe10fee00483fa8b17002436b45838012213a2c0c0090d7d038600480e08aff00242d644df8012137a017c009005d1256004849484d3002413445778012162a2b7c0090b4114ce004859a8a6300242c1452f80121602296c0090afd144e00485768a1f00242b742078012081a286c0090a5d01ce00480728a0b002429644ed8012143a062c0090189127e004849e88870024221441d801210721d1c009074507be00481ee83d300240f441e78012079a0e6c009039906e600481b8823f002408f44d5978a1354289850d1a9113562828b2489230024276446b801206344f28199005d083e26b820e87632b1c2f08ac4875f0b0416c90b2875b0b6c22043ab80122d840108aba87432f7c5f08ea917c503fe07f939e868310442fb404583e6011218ec59105510b5e00481d904e20e82150c0091f8a2224248429f95aa0c54573429d987a1b7a13bc17504ee2c3459f8ad484ef042c0868c60846f133c2688440845f12dc10f422da90a051c13b4211889e08420f0c31d210a425c0f090d3089e4344108c65d1329083e26a844083c3083c108890103c1084610784511fcd083e10890d1210a42e41078fe70802425c2e8822d049e4294aa7889105ae19543fc422d8802512a108c31d1a11083e06f89010076421486893210c964e242009097171a42e42e88415219e)) (q (ReplayFast.packedGroup 6 0x36e412387a10eba2b24010938911060adc9898929077a148c39c8a3c810719fc105808311be2f9a041c10f0e8e020a087c019021e0a640da410f821e3484a09410fa82219fc25a88c9021e4e5400a83130575043e4f694110cfe51dc2638ba0810702849a080830e7a06e4a3b828d027e06c408785cd173d043e00c9477051a04fc0508e93021e19fc15d801500420074124859d0db620d403141b180320a64671867f0d761cf40dc820b2826572411e8e93192e1afc23a8a7a827f19fc00c86bb0e7a0284abd8337027e00ec46e413f841629cc18580c90e4e09c4068843312a9043e36c83bd0a461ce45cf40838cfe1ddc017808281431d1439d85c7001206e413495be810706446f3828c801302843a8874f0012020c95587850fae2a6a041c0090ea21d3c0da807d036252dc959810f01421e140ab85c70e7600643eb8631010604fc11888c511ee4392118c04f09f504fe3eb87510e9e148c06cc9c315da2fc2004c0a10cf21d440ab874f003208c40cc818d007e0afc06c80e1001204fca9986da857f08c401f81b11c5a028433c875102ae171cabd8b4c8463037c05085c70ea21d3c41f87451bce31f414641b18cf21e143a881570e9e564458283d90c02176c36a9415036206d2041d2ab010606d40ab89e52851043e3a787510b8e028475c878500321f5cb0395ad0232037c01d94771a7d028633c87850ea2055c2e386290e52325c3a881570c520a242e3873b0e9e006429180a102ae56443fb89bb03a20d92050c2890142226420b87b680331ab400c873b0ea2055c0878629124609a2087c0190ea2055c39d874f0d4e1ab4357879f0e4205d408781b9036e139ca3b8a010d96248c46083d90bde504c329959118be08c4167881d2c422f1c68d84b723de472c8ae82bf17f90b3e4d889d525762c6418a84c9195108c610789b1257648fc91c856523c9083e9239163250649d48f991cd0b6e08c2087c0190d5a56fa017c289002e237a00cc6ad0d4e00643c2810f0d5e1af200cc6af00321cfc107819b031e547c3cf833d09ce0e2c356802f0d9a21d4297892303be183c1388512805f00641c8873f067a083c3cf86cd07f21abc4cc84e7005e0424219402f831e066c366827308ce00bc2c7427387c622fa107c20f0d5e006419e899907160e4413980612cb62d22139cced0eca031c4ab420f841e043c00c873f0f3e1abc19e89990716139ca6b86cd072209cc4a18a8506ae322432e88d484e70e2ca6b839123ea2f6c32e842f1081083e00c86a70d5a083c0c8833d0d96008c990420f9396037ca3c410f80321cfc35386ad0aee19040c8947901be043a0c8c267085223b2087c01907161cfc2bb81050c821abca3c819110ea246c51e8061021d064600c875303220cd44f4419180321cfc2bb864128f21d4c481893c820b09ccaf240198d4e1ab4357879f02ae00643899413020a1bcc0db890b11da30dca8e9479021207dc1ee41058032504c690801928e21abca098713020a4ad40848c37125d046e47688df0519041600c816726b21e7ca0981570d5a1a7c2e98923047a199ca3c4019859e1e7c35780190236083c9a08a0101de535c16b873909aa0b3c357879f2682006408d820f036a064450080ef29ae317c2e9815700be016449681050da50b5e4a18a0516fd064600c811b02ae0642167c79f0d5e1ab435394770032046c0da873d02ae06dc47688df051a064648193588237046c00c879f2682055c35686af021228cc2e6819113da4aac35781090f3e19cc4068a3c83230064356815702361abc0848a330b9a1e7c39e81b9123628f208dc4b500321e7c9a081570d5a1abc3be87850d9a248ca0886cf03220674a8f81090a5e077c16b85cd0c1e10cc4cc80c7173d006669086a70d5a046c0ab801901be51dc990807113960b3a08dc0df0b3a1c3c9908a870192046ca3c4003800622ba19ec7490e7e06e217dc9f10b52250a107c95d0ea63d12102c6ab0d6623e2101c79f0f1906be52e8be50912302a0d1c7132b49065e026945a82d7048c294414182820e4c125841b0a4505a64138afa821f04a40b4818d021d05a609485cd031e043ea8f803d2856018c079868a81fb25a4579820f21d9027e28186fd0a2101ee144860100f6105c027809f030a2a1c31a9541002e0a1c02f80fd08620ffc08781690a7e13cc1344169a7f61e42087c6fd028213d4342809b0346349a07ec601082e061437e8a870c6a55047ce835108ce0fa408786ed01fa0e6c0fe864b2955043e0108d4306fd03f61a883ed083a2b7450187ad0a0e27342bd407b813e0a245438663002e105434b807b02d203f4a12842d08e607440d7887113ca52ac08740fd8c020a243318435150e105434b807b013e336c14380210036004c7ce8185002e199407e81cf032e18840b541978042006c00986210bbe1e4207ec1690512005c0d7819710fa162407e81a30d8e0c645b141a389ee26720cbd38702d705ac3c8407b8512027c3318017050e07f402c860100be26f41cd841515523e7419e89532956040c03d8490813f15d43318197082a068c19e85370352276414486011f3a06142008665050e080c17d82bd040a34a454a820505122a1c1e5809f175508161448a8722c2241c10288fe87970a1c1448a87013e23fc2a08cf2813f027c0488205120e2ffa17dcaa91f56) (q (ReplayFast.packedGroup 6 0x1e8408e81b90e1a020c0508d332c9a0dec0a08d4319e620641938b20810700243af8083061d047633181548187002495f827f023a030a004d4110012092a061c3130e6e073c0ef92b3074a2322052d4771659028ea3b8b2d014602841c9830906f60294125813c814b028c18480a1072618f417a830b01864ab4b2440a38726055c184833d0ad20ef415393090a46028c18786ff061a29cc4ae89e50e720a24510822700c207c2051c195014a028c46680e086d31cf43a381b8854f0c241c98157067a0a9c1b48569077a0a24b2685230e7201845d34369832a029405189f3119a160219ec39303ee058ca08813d8626055c09e89fa861351dc27b42e98142048a0acc15904560fca16bd34510b10b3e18493dd0ba21b8c02492cb07c90afe49586290c56167c2fd8afc857712bcb269334856b1bf4591428f809601342ae4283927e1d5a13ad08909b645a2124c1b90e2a19ca123d6130de108ee0fe84de846326fc6f2420b85ee0e1c28741efa71200ec53493af10a607ba100c2d9075906c64eb92fe825f11fc62e411b820a1434010813f0ce1043e29e898b00d701d4a33405182160da40f0400f80a2003c33f82ed02361aec0358061021e0e14ac584a1048e295a087c2ed0ea219fc0078051023601ac03080d329fa043c35d964d14ae2b7470488e2821f01443a88061021d01ae17687530e921d4408d8051001e19fca56873f270a535c1c2823b05da19fc15b80211a724cd49c286bb00c201ac3ea84fb07d206c2035c785264a13f4568806a82371ab402882ed0cfe082c030812f29ae0e1408d867f05da1d24007805100c204bc15b875129ae00741c287531a720cf420b839926262dc4146412f8d5a003c176867f025e1aea035ce990af60802028c67f05da003c02886ad00d604be36786bc80d7014400c87530e7e1d44007867f05da52b43a492b5270a535c15b93351a720cac19d801d0fca01ac67a812f16822a9486b83a0825f0384704406b80a21d4c39f87510cfe0bb415b94d70e9200740079335270a0cac3f2833b256a52b494b8ac100d62f14070840480d70bb433f8cf5056d014600782ed0cfe0144a6b83850a22580c35d4051801e19fc17694ad0ea61d440358051067a0c2c11884af025e1a2c069810f0f7a0a0c28584af0b2a1eb4124827516822f7c5d18113074109d6704833b29fa4ec41df86748493245c82d925b21ae0b640bd8b5308422d020dbd44b22c501463a881b7021e034c035800f0cfe0bb4a56875304621654257812f00a20ae4010932515a2092402e959f1c11014619d838504ea0a3432880510a1604a4704847d154a435c1dc42758c8a142c7048bb4836f0a140db800f05da19fc10583f511f22f444d48a14836f339c035c6d9067a003c7bd82ed25d64b8c3a9867f020612c49e184650e7e1d242c5801b2be9003e0078529001e01aca988520801f0184035800f036e091e3a982ed0ea2034c1ca810f066a091c1438c6728de0c94588424784f60bb43a4873f0cfe082c35684e7050e23e41df83aa836f1d4c176875101a6003c33f82b9004220dc25a810f0e921cfc10582470492165430381b6848f0cd44c18b41157a2e942ab8966801f003c1c287510ea6043c19a806b05da1d2439f867f041615ec356811b09cd003e3a88753021e034c176868d066a0e1419d8351051e003c4c18b41157a2e945e9810b076a0ba2035c75100d60ad417694d70cfe0adc1238751067609d44c187490ea600841c5832d1a724cd495a820b0f662a9421b84d8856b0bb4a6b867f056e091c3a8833b04ea260c010838b065a1d4c69c9335256a1cfc2bb8aa5264a136213ac2ed29ae0e143a4867f056e007499a93850e7e082c56786ad0aee23e40308724848f19fc1769385295a1d4411dc0e1021d01ae176823b0e921cfc105806b036e06c627f8a7a80d719fc17694ad021e1d4c15b8021266a08ec2f494d7070a0cec69c92b501a61c8412386552bda1ab4035867b134e103c0d842478cfe0bb4a56810f0ea60adc0109335047617a4a6b8385067634e495a80d304160a3447686ad00d620a413b8acf04ae431a035c7ab16822f4c5f78ba500d62faa11dc67f05da0adc01094d7070a1d4c69c87490e7e082c11d848d051a11c4a4296550ca219cc2bb8cea8477191427f81b6846319fc17686ba840344e491292292082112c90b419395622aac1918aa6821f02b4069c67f04160064041839107261d243a9838b106e0ae415a8021003a04e408782010326034c19e89992cb608c2100c0830716043c33f8393057200843a988370e920064105820104631ecc21c420181060e441c584b50cfe0e4c3a98aa303a220dc15c8021021e4c949be8279051a1d2498941b1894608e445640d384ea034c511410f81060e2c33f8393057255ec087413f84e2090a087c08307160e4c3a987490722006433f82b5057204e401092e304161aec3d9824915a215ec5e88a57130604fa041c0190cfe020c2ca86b3021e4b8c15c82b5004204e4a4582492af617344718bd114ae04fe36c961f1479034e32280d2821f1c4ca0980830d66165400c867f041651dca34942d021e09fc11d813f270a0adc99a8acf002a33d452b8b5d28221c9c29e8b9e827f164c518964d145a4e0429183ed17a2238c50a8a19111a245c12d8200821f51dc3899413051a) (ReplayFast.packedGroup 6 0x7820acc81b10720562170d59f00cd0ae6367891e8533123444c87b684b314a40334253883636bc3c5424dac7a168c12682592055084e4cc8fc483f70b8c17c8cec83b72aa42e6419982ae4e4403a818d03321f14015859904e207320d0c5d30791066e94d812882bb1b7482a903b1ff600e40cd815d20b20b6c45b813d1d22130c82585cb1e7a413a0cdc40f20a9057682a8157081e076c0ae86dd03423fec01c905503360cba0edc40f1ff600e482b8d010cba066c3f1415da0aa103c81d8ffb03f6171c7fd81e103b6087c26b939302ba53aa0fdc5c702ae0a6481982c12a9e0686226857d20a5066e2e8901082f3078454082d90586449a0bbca6102ee29b48b6417784b620b20b5c1490fe504f616d86e72ad904562088177287a2562047c08f01222d02076c75502ae1d04076862b0c520d62076c0a30eaa1d3c0768123091903b63a7886a8187008411082b88173198c48440a380c2030c3a786fd0146180403085a50b2a1d540ab8c1b0639028e03080050eaa07ec3a7872f0b26028c31e8b2c81470a2427b86d90a160b8405c80a305e902e62418a1481471b64185868b2982152c18e40938a22019a002c0930e9e001404fc09f00cd024e3a780050dfa0ba43aa807380c2048a002c74b0e9e244c03080050ad2024c174819b0eaa1d2c3a0874f0e42048cac688d310d65a0439880a3066e55ec0d0897700e64c82051c1232b1a40fc05c8a1d18cd00163a780930146412482285b501860ba40cd87550e4203b481f866f0986018409186dd0d3a33342b688d1000a14ac08a40ed8146024c06182e903361d543a5874f01da04f409140eda0764124ac696810a7212bc0ad903101da00dc260413d8ada14dc3aa8093014640ec03e81fb068e17544e740a38186018405640938e9e1d2c04996810146018448940a385d21d543a7816a8127024c3a7852310d6563417480a302f2084c03e9479027a24d2109c74f2b1a21ac0bc82e9282624d20bcc56905d21d543a5874f143a318c5d7809114ce07dc3c48d1481271d3c291886b2b1a066c3aa874b0e42024c50e812902b61b741d0817916a9030e3a5874f1225024e291874f2b1a066c3aa874b0e420af4b2485390126483c9028bd50cde00cc1e340938e961d3c291958d2c9214e415e82e901262e7c0618b850122293a061c08d012a2a32049c08503361d543a7872100fa07ec04980c3012a22a41299629098646c2049c085170a2d0404988a904a646c4337821287431a949074333970a291c5a040b99ff20af405c904885d30ba4314862b0eaa055c3a08269192e0afc29142e980ce18a4315875502ae1d041348c97057e2b72109c4c3078d066e4d2851908021d3c469872b2425030e061874f2b1a14c4366879f0e82139c3aa874100fa33fc3a7819b03ee15a43c4821283370a241d48c8f0335030e3a7875505120ea4ac6879f0e82139c03e80c30ada4b0c6478643175d084e35b8a3c83372a94094815a817f18cc36785f310d5019e91383a1244e461c174806725fa0ccc3d691391f7a265442f8481100a02fc82082131d7246ca05fc06725fa3ef442a92cf0f5a00ec05f819b242e132c8d942e98caa019c91392fd05d244e21d0d229227205bc8c343338666019e0338a2b08a22a1c820433380ce2a32174c995230d066eb32806700d600ec3d680bf25fa00e42f88855259e0e8442b87af244e461c4ca83cd0caa1b7458f8f6907160ba2033d22701aa037c89c9041033616e403e91b3049e019c97e84510665066e89c80df208200c406a9227245216cc32e95b51136281c90b827d1e4e066a1d0d21708be11c4265947b2365066e0a391b2823f063c0cd811e87331e6c37888e910a20e9a0a0ccbf02821c5c475870507bd05160a28abc84af095c692908f049e429a080c1012b510d561b7835486ff164419ec19f0dad0c262c994c082870a2c0a142c785b62892153c2bd1271092e17182f91a8231da120c7db09e64cda108c3d10a3d0826319898f0eaa048a0e5c1cb0a2a521a0f8c8bd1159073e8338b84832b101c11c415ba18a056c8639083212a05be207821082b743140ca90a32106056c207944b049e09347f290b901be07bc0b79094832b420c104807d0c06056c0ca90b9218a103caa7944b057a0b8c16382590b8e42ac7f2803b00ea282484a960b02de33d20cad0952106056c0ca954f00fa00e4862816f047219543df82cd27123b9a0cac40f218905be862908300721744200815b1f7a1f8caa7944b065e215442d8655259a2094452816f2182105485d85f5044642f41338901028e228a0b7c6dd057a1b942208b0307ce253486190b90e4213241b9856682b710ec22890bd12023f9209cc33b059903863328876802b0cec73f807512e6169409f82b9295a19d400a813901c2056a0aac93f00f5050e0a18b84828332fc2c2816f107a16bc12093fc823b0c9c66e40a5862a2ad2004c00900320294144801711a60afc4cc40a580120064052886b11a61b240619479023a0e4c647813da82651c41558810823b0024a3b801910d60d5a061c061014b002400c86fd01470064b34408387c60fd2004d47700120e4c596400981460c24052800928ee39dcb2d8a7a8013002405280a3002e0c243d0811d01061d04314862b1265020e54780a4801351dc1848009014a028c00b80c3051a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c02482e68037006c22080352346013c93180410576012491982010bae4a441da840905963a445de932c8037012c026801d051e4a3c00d907d08b2079425e942b18ae0d2c94082f50d120404062801b051e4a3c1a5804f24c6074c19b929083cb2c9c0f281fe8037012c026801b01be243219bc049080e512c22c823120f90aee8b8928d00920aec06f8337046211042fb9232866f4a34208929085774a443b6928d082245c401c896b07aa215c3d791a31f1a48ca024d171252201242e891a2809348cc4b584010092110410085f708160cdcaa7928d0ff611e420a92cd24c6107c8d14049807248cc20091a30092498c20a928d074a04547488d8b057a0aec1634049a34648cc01c896b0802012416588630772200c3fe885d0f5e0f5423c86e2877348cc01e861f057a3b2416341e583a60af40f243b58b7e556a199c51d0df90b3649b84ea828706d40a142c595ba019a0f2c11f25ad04ce1c38866812b0c7c09940058eb200143ad408f8666023c04a4123824618ca092c125059904f6056895a824711b4091875508de07649ce81df03a252141469477071e04f2092c12505b60b1209ec401015a1c042698b8500c609dc094829d0882422c87a813d21b1048eac68122828305040f243ad8b3a26b21d5c5151859001e2e88007065d03d638580f504a2097481443a7885a15aa05ec0bd20a10e9662284e300cd0e2e207844f04710b3e1a8948f095109060098240827f0e2c167407980f204fa069c0a101a5004600e801087430c5c588412798ae049a1ccc77d0da10d960ab869886bb0af449243599642227c67942a5854a0c3209cc13905c50cfe1cf839b067e0bda162c2c505ba42021a5c7f918ad0496220812505860b3219bd50b08150c8e3a7886d0c5e26aa185c55b0512005c2e395410c6a1fa447942ff952e44fa119c4ed07b1022611982c70112402a04acbad14c5023e199808f012a2942174c2e917090a765c2812905390ba609482e8859f51c414480d312fd0ac6b038066853f2cb4033429d84ee056a139c66304d217742d3424997a62fd45f68beb06ba2af2120c02100ea0332048c655060e318c04886110cc619941438c5503ea09cc63c823f06de21249f9881718e6098c1148c9504fe305c1158249189611b44a987db048212ba139c2870cca198c63186110c5618a413f8655060e31540fa8091133e305c05a881518da312c38984ad0b3624cc360892318e21fd46208c77159e52541cc84630d2a212c23d8485111e20cc1674249883219541838c6301221c8430880b503ea205429a8485189631cc62e807b2585089e59a8b3306462b7a107c571038f019c268815a836f056c16f920c83670b6416981e083330b7416d908e831f00ec035888b0cae066208ac5b70229057648e905a828b340c59a8adb06462cc20a0c5611452289a09dc6df053a0a7a095cab106422dd207ad077049e4742078c1c712a610da067c4ed11b102261628ff6810f2fec033406380722202016c15d00c604ec4d3802d00c2005c20a812b019e0484a4280f301ee0f840a0847303a219f4750818f0aea0cd407c80f5004214742818107045a2e1423981d108da521400b80f104e60f241e182490e360d443be85470d1e05140438089035905760678063027610540308017028211cc0e8948502ba0afc0c7c6f705190576031813b082a018401689a7002e04ac0a0846d019e03dc319860100c2005c1e4818700f60bd2067c06302761054030802d134e005c095814108da03dc07a8021290a04a40678827031e51d41a781b30c660a1c03d8043006605720d9c017057e51e20c7c0630276018420a802d134e005c09581411d42033c23680f701f22aa463392a3277206ca067c9a700c604ec094841500c200b400b812b028211b407c8021290a1bd400c8577019e13b441585af11b213fc0c7871d0a764ffc0d9c3350802117c6338d2916222e7c4c18733041a0c5c140880a831f01840948415290a25e438f4141934e00b400b812b01f200743bf86450c921934ac6891b08ee061c094814108d20ac4833835f1b76319c1168b9f041a1c2a0a0c77f01e603e407a802108de1dac2a3932482570cdc095413b8dfa018c02c8061002e10044d3802d0282063c0948e7d1d9204ac00c892d0276174c9bb857f1d4206cc9dc841d0a8e4ec419a881d06be38240db41b3901e0d2cb2d418f8282018c03080170f82061c17f89231a090506031805900c2005c4d3802d044e28b43e2887101ea033c4f282f126ee0d2c3c582bd044e28b432487b50b4a16542ce805900c2005c200818f0282596c20b87a50cce09fc1ec89af0aea476c3478cbc831f19243da82270bde1e9c13d83c307be0744406842b0aea2fcc347881d041d033e0948019012d018e4d3802d031e06cc067951f00c507de2c9859f0d961af2067c1f7019e516a0fbc017001a34aa0d9c18f134e00b406383650f160c2c2e986fd009e203417881b301c6207a0d9c15713ca07dc216856b0365063e4d3802d06b2031c0c78365825207dc296418f86b2031c4d3802d0616013c39583650a4213c41d080e30d16063c40f43a1a5361dac4fb43658dea1aa435882f102ae306c30289dd030d0c2e063830b0d521ac4178815706c90d664d3802d002e018c67a804f2a3e0cde4be86c4861756341f142e984ee) (ReplayFast.packedGroup 6 0x550460880b9002e19940478ce31046180411987c905f20b8c3fa829e811f001404380930512198c03180e1284a3e74aa080b9002e023c2ca85c70f92027a070d3a126b5027e01e8c110162038407c8add013d0386233819d039a0e9c1f640b1904603c40ef80cb0f8a0c32047c0050126018ca128289002e00f44968f9d2a8202e404386350b4e18041d6882303624c846dd92aa80c7550405c829a800b02e40029541053600147ce9541051202b405c8087002e018c9bb85a70b8e03840474063817200147ce80870512005c03185950b8e1f2405880e18aea03e4143837081630a24056808f90e62d442ba80e880c7024c05c8665000a550414480ad0cc6100404386551d8218d430083ad104607640e881df05260f0c65f8a2d23b60ca434787012322018c11c924e800b024c14480ad0cc6100404380170e4218ac3d082bf0e5203841f5893f016219a42828443000a0bd49518c77011e21cc0578427283e00e41e389c720e5038633187290f4202e4144804f07fe167c2ed8531097e03e407040b981260a2400b83ef0172198c2d640b981260fa460c808705123e7435a80b9015a15d40a0813d050e092a09ecf9d05120a1c0748371197e04f43428623068d03a61a480e920a504f61b88cbf13a61a12070c13d1a5102e60498c19010e0a2460883e903ba3e7460c86b5051221cc51e8b63191659341b784f7165e1454033409381260c2497386650cc65304444824f0b3e176caa0890126ee160c39480f90a16027e5018d288127021c14382891832593402780930b2e171c1ae8a7707bd024e043804f2c9a306413f82870512027c534809302961ba44ba409f8cc60a2400b8603088e26047608c970959021e1448017010e017c04f87a1057e1d443a1875502da12541418663050e02e42d6850501561a1404d80e0813f021c02f8289002e01ec7ce809f18320fa4b268185100e13d40dd81d704fe0d0c13441bb9f3a0a243dc86b50d0a2d8a0c2c08700be0a240c2833d01590616143809f2c9a306427b809f1832021c03d85d50561027e043954100f6017c200804f0512005c32a83ff10460a1c0e881df0bda1b5c04f80f1005a06142ea894100cd061636e80c1134226e42dc84991176201410a82bd06ad03c627b80e18baa3a64033409f86f60abca2c40878512013c53480f12c9a30643328723050e21dc0438acf013d021e07880e118321c8c027828928b6021a078c665009e1f943c794c081c313cc078954101c103c639185a081c359342798fc50512005c0278723269a199413f828704d2111c282856f0b5e06141a28cf5271229a4a2d833f04160e5c567868705c203c42ea4087a5d60a2467a80870cca21dc10583c501d1021e14382bd010e4bac0dd80e10789021e14382bd09e61684b2681bb1f3a1ad427b80868377026c4d28baa813f14a404f4091812228f208ec1c903ba322c51e82972c260eec19382071092205c131822b023a4fcc57a417982f206ec0ad82df0592449220cc44f22b21134a69916b0a86423a1a9cb81112d08de11b8a8284eb08dc13a411fa0ce3424833804d16220a2498c8af7063a031c40686490bb20d4cac685d3030e52c4694848302220c840ad811f14250d4e588959f1a6a0c9c20389b52c9a327a012c35106a64edc012440b8252056c204c3c90ac5101e285852700cd10165d783211585100e30b8ca083170bdc0c5897111c907c645681f11161047e08f829c87f3034c17786b885c315ec17043f3850a0cda0c7c0df031d0f9e1758ec8876f0edc42588e1079d0f96ac696810ef50f8e6158aee87c314f4375817687bf145cb0143dd8ef2056a1ecc879227d0f5616c82c12169064e17c82f70702539a095cb3d03260c94095411d823a2be21e8c45b1ff10f2e50f80772c890f26af8810d02222d521ded18f096e46321dcc4611b721ce21dac461299e1ce212ac25503c103f65498b8f08f2121c1938a7881f3350c34280f901f90dde1c4897e869728c45164337952a353c2438d28832351040c843318d0618fa197d06f2006125c80b42e787d2048a165c633014202b215dc70506990a3e2e8832e849f013c3f24207887e114c8e4824f22ad07ee3cf8a1683cb154c63941d38f524c4a035c0df00d506be2af808d2b25058e147945a829f16542d2860106ed013620089a902020134a428cf503a6191423981df1132031624f85210a5214cc413404d829e09fc0a78163009a04044d48401242606bc9c49475186e213475080c50a4d06be200810112a201343c08403035d074e0b18101051906be20789b682c70a1c026810108023cfc0d7822d1a461ba41e089a9080236bc31d86f90a510136080840104622d1c02684010202058c14694850551058e20089a90202013411893890076029c00b81f9035e3cfc116895103a633b4b2c838d0eee4d7c0fd86c5113a0c8c0b1404d880204041188b4703a601343d2801f2626295409741d3820210040e981ef26bd074e16f89508203100414482a905120f8c3c28101009a17ccac6410181be08b469182891a250316b2686c6809b100429489a880971ce473f84608093246412e8d0c808333d4a2d87f9066100762e885cf2335006e8b8801b081e4a4200dc01d0eda006c024804128b6553c100923280834a4400e876d081e553c15e80e301b648cc1038200803b)) (q (ReplayFast.packedGroup 6 0x29e0f4839a811f00144c14041811e144404782870082029c05cc9ff00cd029e047852880830a240538231011e00144c28289014e08c40cb808f04fe0a1c9c48005048614a4033873900820a9427b40a7811e0a241439389000a195405381ef017203045ad84f72c9a149c28594e1134e27fc70488430b3a530448b815d042a09743fe925f12924a22060c08f04b20a2405381ef011e09fc002949d1306051c957959e81730a2405381ef011e09fc1438cf52712001415e80b9018252744c18c371086090c09c8be70c250306144808f000a33d414380a703de096405cc2bd159e238cb2685270a1638242f5878705b20b0c0f19128814f023c144827f050e33d49c480050172030415e82e32c165934293850b080e238c39c83b90076029c00486128183023c2888289050e023c0628b5b271233d405c80c105f209fc00b8005133213dc47e964d10ce0c4c01d852704862574026840d07c61c8c1b48cbe818b02e4144938919ea023c06082f9018a527412c40c5811e0a249c48005131630dc4218be711e503061438005165a101c5d7964d13160adc2d288428173023c14382f302f22cb4144827f271200145d7810f0c16262a04fc0050425026e002884481230014048867a8127103c33d408f8f4a023a048c0050caa1ccc0ca81f0811f0014989831c810f001414486a3193501ee002931280db062c17c40638cf638240f8825709a20452021c0170a924f2c6cb4025800a18ca00fc393151d00760268d09000a56fc3eb846d00c229ec002c663003a00940028417061600940028417003a0a2400b85c704e61bcc03d401d803e01b40318043004a10040028289002e195420b84f90126140c14381c904e601ec36095410c6a18040a785d5147a322c0ee80ad0f36118c47d884b11c2091c00e88bb100a021c1a8836506a9021e22885d50512184443d826519020f7200fc06d00c6010c3328289002e007c151888480db018c02186650cc6009420080050512005c58884170a060a1c139877d010e0afc43e888509ce3b04300814f193a01b451e8c8b113e328caa740878512001401282870392005c02182730d82105c2818b1100c6100403d86351d8218040a7806d191607743cd88fb0ece0b94aa7407b8cca198c0128289002e18a43a6852280c70014012807b050e105c02186650cc60a2400b8091029e018c41088850a4501ee143802500f6001404f407b808619940128401000a0a2400b8655003e0afc43e88851f3a5504300895b1b8e15ac27c89a1010e275c10040438cca198c0128401000a0a2400b86550b6216542cb805f050e0164021808f00f6026c05c801f104e139c0438aa9137a0d3464783568173010c0128005050e027e20b8ca709ed026e03d8043004a0014143805f0b2e19943318289002e0244239822d00c61b140ef92c3013603bc1bd8b2c8137323c09d40919622026c645407b8086009400282870c561994331828900f6226464580911622026e19381dd104e139c06040918512009400282870c5601ec44c8c8b06a2023c0e4804300b209fc02f84170a0616c433286630802005c32a86110122021c4b1801f015a331c9f3837f09ee07740cf838702621624b09811d0776204c2a2884b0d86124a047c043050e199433182bd165a209c2738356810f26844dc8087003b179c4b0801c810f22ec402861e808700940028059050e18ac2cb85930cc60a2400b8655010e2264239822d00c603840aa80cb258627240218cbf13ca0be2043c025000a0a1c20b85030c56199433182891916021c1998b6303ba584c0478b110ece523416688f0811f0a245b18287191628f431580930136175404f887b06aa0d1c961808e813f4f9c64088e681370a240128005050e322c51e862b0b2e164c33186552a561a5c0aa92c306aa2722043c025000a165c2c9866308021954043809301361754135829508a21a5c71081550072403c01092c3054e125a04dc025000a105c00f8522812709fca3d81470ba9021e13f82890c56165c2ca80871086051c9fb8021138a12cc5b1808f8ad60c62043c025000a0a2420b8087280a0772043c025000a2c441448287191628f420b85030cca198c00f882709ce30545b18c9d09b6227c0ad83e5200100960128289002e021c3e480050a22013401280670512005c04387c9050e2d6a043c0050512005c0a7831c80c700143228697113100960028289063a0a64322847303be33d40624005804a10540024025804a4d340319540804b009400284150a4100960478005134659343228665010e17fc3be82870512013c6f08063002e009404988230bda00ec4ad87830c6a0a8436381430b8e0cfa049c0050cca268c2748645010e1df414480170466209c06e4025800a191404385ff082a0a240128823271214ec21b40258a9a00142748645010e0a1c144804f1bc21054031801703a217b401d85ff0efa005c01286f9030e033a012c7030c221f0c04982b3159e04943b7802518a6299463781f527e9024e53b820b067d023e0028289082a33d2043c415037213bc127406380c619140028289002e105415f87ff0a49018e00287a10512005c02784152aee0afc6f083fb0732162c79083f725ce0a1c3a0873b097e13a40a1863f0135001614480170172001403182bf00120b12031c005010e0a24331806301c2) (q (ReplayFast.packedGroup 6 0x37c0188289001a0184395892107ea2e9c2e68147286625ec35b861d09e2174a018c289001a0184395892101be00c4030800d06a20a1408f872b04fa0cd40a380db128e011429084f10ee101160309645066a003414486fd0e6a269c0318ba680630d440308285023e264c0308289174e024c684400d808a003401880df00a62674051964480a7018468440458062018429489a480630a1413e80df00c22d6c0808055051213dc4ff964d0a16149c4bd83fd028e54cc704400d87ea0184144800d009a08b406f828516b62f943198982801b018406f828500a600345f2828500c22c246708d1d19320dbc28889b4801b13dc144800d0062302a006c40f001900c627b89a50a0601140184053850a037c071805500b60fd406380610512593402984070a16149c67d83fd118e2d6c4188e091a2501162f08bd905120ec44ef884b0fba07cc2f08413008a4f3c5e0964d180d00c65df8bd715860604606400da08a147c03e8c88801700c492a914b011e41540ea920b0016023c043800d036a00c40bb925520aa452c0d984a7013d00c6047905508a2452c905803103c2022c0d99257013a023c82a800b006206d400284510116495c3a785c729ca48f40348175229617142708b1f049900c6047905508a2452c043800d0062512a005c087001602dc0068094816f002c9058005011e41542288b852296078404581b302fa495c10e806f0c06103412695888017023c82a8451170a452c92a8177001607840be80b7094e562404fc09f247902de047905508a2002c5c281e1022634a2005c08f0015027e047905508a2452c043840d009a00340f0808b24160b6492b8e81098a49042748ab6813b0014047905508a2452c206804d03fe131426b9241249e3cf42ec8322812b023c018905508a2512c8a5408f810e02b40479255241602540048632811f023c01d8087272a0ce204ac08f0076021c00292550672007c313408f8076021c04784012ad60132047d14b289610ec480923c8117482c0f084db0522452a043c08724aa16f406f905508a22c4490580d5229605dc005803303c206cc10b8e811006043404e408781be415422880d500fa470455f914a8063021c126400ba29649540bb90550062002c8e04031a326063c82a914b24aa4bd43fd88250b7e05dc0188f2d247a051c1338223246e022c0ea840104fa058a045d37d0c1a020492a9055086e075421194ab15221032043d14b031e01f482a8451010e553c006c401001a0132043c03d000a180c9058157057a0b0416d91e724ae4ad42e38633141200243f74085802e00ec31382ba808700145f3401f850e021c04f8087003e023c14481c900ce0104045804319160774231884b108e20cc40d828903ba1e6c13f8297147a0104200865501c22c4464f8a8d1852309ca508b6d0452086c0428210811f019cb26808b81c23a6200fc087003e027c1438b2c810f0a1c0438041000a266420a808b1dbe023a045c2890392021c04a80b7047e212c3ee808b003e00144cc8503165a0384588804502a604c41898c9e816f025404582890392021c020801f082a140c200800503ba2cb423180e11096211c58887dd1036054c0e28d370f422f9c09f86470c72579414b826f0ae61c2204ac2891915022e14481c9010e010400f84150a0600143d285a90b8202541828b0119f233cc09a808b029a044462a408b85121f643ef881b0f9a33bc53e8c23016e53cc06b8229010a022c04840958082001475086410f4a16a4043801f012a31e45978d5d06ce354a04ac04100be00142e087a50b52021c4cc84150a06007c144836f047e1e5c42588470fba206c04a810f14220c4408e832114862b340678b1a823b195460b8c69060e033e05b847b060232141148085019d043e02087a50b52140c0708b1102a204449e78c70812b31b45908d4906424f3a043c0410a06007c00280870f4a16a47508641181e0a1c5eb809506d62eba04ac797080a301441d8ac2810f01040028999108a1054281801f147a19140e98473045a2f9c47181df01c20c4c5d28bd317ea2fdc5dd82cf0d260eda021c0050051007e02180f113fa007c036d5ad0171007e281801f13fa0a240e4804301e2148cb26814b17ae30345ff8c0f08c6212c470806c803f001400f406d8d220f3c5df404393fa010c078810f2c9a13da021c0e10082010c03380051332105407889fd051201b4083808f03ba322c5cc8b1080db27f41448041021e010c03381c9000a266420a964d01e201b4346808f03ba322c588879b012a327a036c9fd05f20bdc1a8838729ce14043b7813106b1010e087964d01e227f427b89fd04fe010402f8503021e001401480f1051201b49ca8a8713160e4c0d589ef010a00141448845052e077464580430f36154405a8b6c80db09fc07880051306051c043827f000a260c29e8387048a0e4c087964d01e223cc0364087810e0a2cb0340e1800a0a241e5935b2c89023e144864508e608b407081df011e0c4c27b410f81e227f400282890a462b740338999023a13dc099837b061e1a0c08789c105d604e45b584b904fe06ac21e4139800a0a2432280e11441043e002810e823b03c42918add00ce27f4467410f84fe0ed2078c7a50512005c00288da81d344ac81b825d23f9029e0538244819f269c04840c58676046a060c00f0d71) (ReplayFast.packedGroup 6 0x17bc5008019030e005c19a8b852bba04a413b881d005a43bc2f58069012501160288753008a1abc00c812907920782028c0970d4e1ab4028802f026a00640b14097812e1a9c3568051005e04d41b9849a812f1a9c3568051005e04d4357898680a31cf402286af00321e7c0dc85770d9a04a4028806702b62c2c089850880a31cf43cf81b90d9a0114357801900a22c2c284837312850146357801900a204a439e82870aee05f416a82d32111014600c86af0e7a1e7c273840b0d5e0d5a022c0510f3e025c357809109ce0064022840a812f1ab43538135005e0582028c6af18da1cfc04886af00320142048c28707e501466798b8b025201445904087810e0d7a039c00506ed018600b81a280bb00143ae4029800a4872012c0f716bd00761b08158802f00140c38017000a105401285c700c202443eb895b0039009600b8005004a01cc02e816b0052004c08094770c5a0e3c094817d06620492039c017082a01cc5548005075200943aa874101da33fc1ae8c8f02f901ce00b8415000a048c0b5405d800a05a40394017800a54cc0508595002e0ea402e818702d6072420b83e9012d028600283a900ba18c4300818702d61bf40e481d1012f03e40144091800a073202ec0050b8e3ae431987d7131e0ea431781cd01421d4404880bf14021e2c07f957f09a618dc02e894315d9024600286330ea207344c787d70b8e3ae406c95ad0232581a015c127064e21ba014c00503ad004e20a94848023004c00281d3133219145f380111dbe100400f802900ce00ac01f89a7093a0216033801f000a195470487390f260e7c17682bd061e06d4197403fa742391a015c4ab144100a60028edf002600a456e4013803e004c002864517ce15d2009c00503a626643228be700223b7c02f8415003e061411680212a4e247c19a89a70d8e2c440488b8502b604341f88d1e802301ec3ba80051dbe1914008802b0026053406e4013802601ec3d08575028200fc04287a9000a3b7c0548add248e41b4942825f08aa0922015c587002700fc042807b0f52001476f86450056004c01080cb030a208c1f48081000a2b742918c2b017100ae03d87a9000a3b7c322801103562cb401e8645002206ac03d8775000a3b7c0158e7d01e6587c06e82c4807f19149d0803f2629021603d87a90f421dcc0028edf0c8a004401e815d003e09fc1cf839b190e0bac1a78147045a10541f480b0806700cc01c9008809b0a1c02689a704f60e443088383012e091433d803103e1013601e81a9070612d43fc8391120a184404281df00f20c344c180f508ae0e84026408583f214b40aa400d801a02120eec00d0831076600683f8802f005c30440fd801a03f20ebc00d066d074600682e6839b00341654123801a048a0e5c00d039507260068208838b003411d41bb801a07ba069c00d01a504be006812e836b00342bc41b1802e08120d5c01713c9067e00b846a833b005c38240ab801a02aa0cbc00d173d06560068cec831700344884187801a12320c2c0170d89060600b848a82fb0034633417b801a2dca02ec00d00b905c600681dc82db005c0b8416b801a29ea0b1c00d1711057e0068c8a82bb005c4c84157801a249a0aac0171275054e006894e82a3005c0c3414f801a4e520a6c01710e1052e006957a8287005c491413f801a596a09ec017122904ee0068e8c8273003451c4135802e23e2099c00d271104c60069492825b0034a374127801a521a08fc0170745047600b81e682230034313410f802e2332080c00d051903ae00681fc81c70034533402b802e00aa070c00d14e9037e0068a5e81b7003454f40d5801a2a72067c00d14fd031e0068a8c816f003453740ad801a2a52051c00d1485027e0068a4e813b003453e4095801a2a8200bc00d002d024e878907102f64a12047c3832552060a045c8d507aa0f62043c54f0aa9020e006803d024d01f626880370229013e281808300fa002c20882bd007a021c00285c7011648148c184b7145e215442b862f259a21fc3d78303079a480436e804f160625349048745092a023c8ec867f096a2304330408f82ae53140af84dd24060ffc232823281170af41608039285a478c8be84b70229021e9219195007212dc08a920c810701f4041800b0826021c1179204810f1bac01c8e1329120ef2041c00b001a45348a29103000a12dc898811500660b2c7fd407d801601f4a6182bd0106483401c84110dd652248ca4083a9860af4a0a800b0826001426e800d0cb6384c3fd88030ffa1324966885d0f5e17cc165808309e63e3462140838b8e0014808919108921d3ca72918a80fb505401e800b226245340029103025a3e3489388b505fa209451a914309e617ca037c00b03c201bc03e91311706021a03ec1e1001601f40f0800b082213442e38005043e0af40bc8eb9198901f61a0920c80df0784005806f00fa002c0f084d101d6020c043c037022a440a041c5b902d501f60f084d11a52114443d8901207501be8a28341240901a6227862480c30014037404992320124130405b8512007c0564055800a2662029c14710c901362018ca4808b193c5908c8d062e314a018c65d0715003606f8031001a0a14030828907ea020c5d38af72746117c026822d2c12174cac6897d12362c243eb8503189e26d40f882810e6500c613e80e301b6)))) (q (q (ReplayFast.packedGroup 6 0x9d4001804101e600d2001c013082e0f6c0188017015e0054200806504ea000c220908f03ba197404c81be8007019413a85bb000603cc8b84003806e0f5c42b87af10b6225445985fd0d4203e4335866d1a16197432c865f073a0524732800301ce04dc28d406584ea16ec8b2916d211a45bc427844f073a2f240a495b907a60394334954722bd00d684682dd22dd00c600a8013002e00c41d284010402113caa74031802a08040098017080200c401a8237043d00d601c82011d2252242e1858d1002426c46b919e806300c422080150402100410f8013002e172400a82010dfa31dc17b93a7139a017cb268683032615641568082806300541008013080200d401882372912426a018c0150292004c15a4015880201940188a2f10ae1ebc040815b002e00549188097057a06dc04582e50036003c8c483cd0dba1ae204bc03100ca100410f40158802005c07a809701ea00c42008065145e217c402808102b626cc07f821f00160af400a8b5681ff03d401884010102004cb1c820e81eb0194079c65d01e500c6040815b006e005c89f9101006244f2040c065002e03cc17f806501e6020400b84010ae2087c12d82bd0cba4a847528c88810300f40328017080244fc51788570f5e020410f82bd246246241e686dd1d9204a435c947728e2032e05880c6810310040328013002e44fc0338a2f10ae1ebc8c486e1246101960098067002e10040e384cf099201949198893228248bc57081d5209101960098067096e13240e380170802032c15e805900ca44fc91692212a9e2b8459b92ae80cb0bc415e8065089e266caa78ae1226d01962de853d00ca56240ea92af195e2cdc81f4065807a44dc1e88ff9029a2b2c03280808197004c0e38067096e005c20094c32442346c89b94c30252069c0ea903e80ff305c5668317183900b64c182d904ad004e03f8401002e031c00981012c8a00b415e80fe805b005c19a80c70196419ca6982d905b60b4c3b68d0126d61cd436e802d028e095c07a4101962201fc20a8401018e117c00b80dd045a260c33d873303e20a0420f831f148103fe03f8861082a534c200845f08a2113c32d871920bd03d61be94d31676218203fc0c7082a01640a5818080bb03d403f847b00b903f65d78bbf062e2b0a07cc2dd183e1b9c2f14005800a057a015c26701050016002802a80d3001403440f5800a03f2079c0051a9d03c60028c0a81db00140a240e3800a072a070c005174d0376002819681b300140c340d5800a05f2067c00510dd032e002817a818f00140b540bf800a10ba05cc005094902c6002813e81530014b1740a7800a5832050c0051971027600294ba81370014a7c4087800a4d42042c0050259020e002810080ff0014678407b800a2e4a039c0051965018e0028b2a80c3001406a405d800a033a02dc00519f901560028cd680a700146184051800a3592024c0051acd010e087830c808308040cc917080530af40288056803f09c47d5401182824f2c0434005850e09fc01480410092007c02d80eb00aa3f140088401000a020c4d380532bd256b40318229109a010a029cfc5010a02e2024c05b008210040308655082a012402985cf0fc1014e03080050caa1f842e8910503aa4662024c041082a018400280491ffa404c0b7905e8093001402094e1003e140c008840100c21954aa888b511724b34412885d0092419c0e78b11147a057c1b689b5146a1f3c80a40498082007c20a805900be0044014809b000a09fc0a38a3d03b605b44c1839f132e03c427b40439a6e031c16b8c2680531e8403d8a3d0086190402487a100f601540f4805b013609fc039802900ba003c00f805312b615ec14e4073803e01243d0807b00b60014039835106b6173403f884d039e0db4674407380921e8403d805b000a01cc2e6884d05d101ce02487a100f601540f4805b000a1d4c59689830c464ec4a7e8a1f038a049463140498f4201ec51e8043027a01cc082805508361e8403d805b00c200144c180490dce05c2029c053072a05cc396406180c2001400f8d73008223bc0088623000a19ec51e4061803e02740208b11000a35cc030827f00aa0a1c04b81770cf633a4467831b014e3f1464f833b06a502762008040812f44f491881d52089018e4c189a700c5024e23082550292262a040c175084901a632880d104f211c409f8081069501860088a3c80af006437e40458f3e0114028819500f604ba028c253008b0114078805101e2065a028c02f008a0e241c9838f002e015c0eb80510a9a03540178351013a027c05180e1277a0434ae0405783ae00bc022839300ae2e4c2438b8480af023400b804500a21534017838f0a060d440808057020e004c0d6886e80af00bc3cf80190df21b244988393071227e417b952729ce23fa028c01905a10116281802f008a0e4414383f3175e038c0288b5506a2023420481ad15b1014600b80190f3e15343ab871103ca2d52022c01910d601141ab840a808b147428180190f3e018400b886b040615342b4805718d900be00c801703f5006601780430d5a0064379802f023a15dc4a282a9003200bc2bb87110d5a1bcc08e879f02ca04cc339402f8d5a1a9c09a802f02d500662e986af002e1a9c35686bd02864ddc00c80450076391c0888964808b1abc35386ad0d7a07dc02180450286) (q (ReplayFast.packedGroup 6 0x174c01d4007802e100437e88730036465c05c8006804b036400a801d01aa007c0d982d305820b6c0098017080202f4014804f285a0092014c017080241640ea801a804b0754819401f803a0094752803d003e035406c80150582004c00b802900ba00b41638a59006a083405780e9006e00c404d4037807a59340218ea30fde0454026917e806b007406a80150026005c2008ab32c9a512ca4c9292805b00f41f3402981aa2b8c1f381090085009606c8015003a0354100801f05b20b0400b840100be009413d805d064a00a40a980c1011600d4849807100722cea014c0d9002a007406a802507820efc16c82c10026005c2008029005a0314072402581b2005400e80d50402007c16c82c10026005c20080ed11c60834060808b006a42c484986190dd60a3a00fc01d01b2004c37e80371d4a00f42e9805726ee035400a82c1002e016400f87a712960efc266827b004a1fc4020805d03be0c5c0248129070601342898c83045646a2024c01d01f9007e02c803d01060e7c1cb8221145a1f1400f841c806f036400985d3003a005402f80370092252c26680aa8093020c120803f85720d5a01bc0d90026015c00e80d5002a0b641608017080200a401680e52a1a0cec3d383bf023500a64d394e1254a1ff43d7944b005256aa01ac3af16ad0016002801480671bf42e98d0e801f1e9c007402999923e3458e401d81b2017c02e8013002e100415e8417003a553c014807f144232d40a78d8d08c20372014c0292cc635cc656401d8026005c00a84010106553c00e84f700d200da00ec26729c21b742e9803b10c22abc1be400facc602444a5818b05f61424001c0c7011a07b4001832d2902010405a801d01ad000e06c8175001e02340018035090e01241f483db0026100400b81ed04f601740208015016a035c3e587c7111e206c9b085e5045200cc006803f19a6174c2728cd8806719ec70486eb0cba00cc14740498026105a01ac017009201541bc800d006a0e0425d8ffb20ae05bc0bb40358026035401a8051022e017201ac4cd006a01ca007c08301b205d40098015000a1bf4001808d03da279c007815f1602016c0688c6b016201a46608031047a0542007c0130ba60054041800f27761e744248c85102e02cc13c8229010e098a007c0a900d2031a001c0d90026003c00180150dfa001200cc00f01b205d402f819b012d000e00780d9011a005c0ba87a308ba000c3ac80970022173413d898c8007000c1c780d5002200f49608088801f006406c8015000a03640098015011a01dc00b806f001e1d4c417838f077e020403c80d502ea137c02e810b114e0b047f1408181aa05d402e810b0252095a03bc1751ae501be03b80d90026005c0ba808f019e018c04080d503860dcc0058be90cba01ba047c175018e020406a81c3112102060d8803e80ef006406c8013002e173439c8077010208b407140818032005c2e680130e7201dc03fcadd07d2038a03bc0cf187208b2029c27b0081007600e87c6806b00d406a4041802e01040298c2300fe30b403b80f7186a30cc22e8799159a1a340408515169602ec60e826d020901de0888c2d0082308c03f8053002e2e6c30b80df06f20dd45a580d5101e01dc1368c33011e30743488acd03b20c7c91940df822230b40208c2300fe037c02980170c2e003482b808d169603cc407924b19be30ca088cc2d0082308c03f80df00a60d441c1838507022d2c61a80d5173602342af81130d3606243f6930480ff2b3403f8c351736014c06f811109123092088c07f01ee30cc088838f01aa045e192801482233084a3b8b4b06c2004c03f80f71866014c1d5801717d103de61a801901b2004c37e407f98422e6c1b180530e0e03dc06c894b00261bf42668c2f0d1a307437788f5106604445a5966301aa01fca2841118c2e1e540f58c2c81ef037c5cd80530c2e30cc0888b4b01ee30b2088c721186630845cd836300a6185c00b80f302220e34925920d12da0c7cb268c1c822330cc06a8111064a586c03341118432045a082c10501a9041e1c680d4820b0c9407980668203598c06a40ff971614545ca40f9976e2ae2017c0db005e025207bc3790b561fb40d740f5ab5e0642079c01301b1001604180d9000a01a427b40af815e44a2073c01707c21ce2072c017216a420412e8fe281a70e3c06a40af802e47dc12e903480c3025430b806081330e0406a4077801a185201dc03b04824c52038c25105820b64850406b85e605e406a405d80ba2c42008c01101aa3a940e1880f28ee01ac07b86b9254501ae6e8801190d200340fc838d1bce063409093830ee61ddc13d801100e2047a008d4cf0022067c23980c68023005c0d3807700221d8406e400d801a0e0c1c095272bde02643d380af26ee034c035834f099a582c37d40d380760672057c00d002606ea04cc00d070202641c1952725f1026604c800d000606ea04cc00d07020e1435c400d9ae6059c0c18773069a063c6b9827b02ce060c3b9834d1b72203c00688f3012f0b8c17c80d4801b1e8c1c28713002e1d64006808181a651c2006c713070a57bc006405d80ba018a032cfdb01a9017624380a2808b011402b40418766020a01bc0cf02620c9c02e4031802a03540188317090e02da01ac015062e018c0518487006303541d08c9e8007005400980170062) (ReplayFast.packedGroup 5 0x4341bc80708013001400380f300a6002c004800500360174001801100ca03fa008c005003601740018015003a021400c801101cd00760028107013201ec5cb8b9503822da200dc003000a005c00d80d30019006e0028017004e00340838b970c2e01ea004c00b0a220014003805301e6001400b8009020e0036002800d0115002e0028007000603cc02287a7020203642d4800b172d003600687388017001400180910a12005c03d8617004d001e00395ad001500660148014801703cc07880170035001e00280e100ba100407980170dba1bf4080894b0122003c5a0810d00ce00e40138a0b000d00260018b7b091201ea002c00b01e6005c00f80d9000a01b400a8055010e007401080090032020a010c0891899007e00580f3002e1bf402b85d301b20014011801500de008400f801d8c2e0dd400e402380562e04077867f0102017c087402181f2013c052400b8016036400a84f701b2004c00b8005001600acb26805b00d228b403b802115ba012a010c017002603c4a4c801a801700ac06c805f0026005400b80050dfa00b4021808f012e1b7402c8401001653840108007004a00cc01183eb018d0096015807f1c8e03ac2e6803d103d0086366848f121e008c03f4007804a50544a18007007600fc0de80348017010c02b9377002e001400a802b00d6002c02680210206012407d832b034a0104049803d26fa011c0634041802e03c44a1801a805b015c04b8079170203bc020806900ea00944ae8cbf0015007e00f83211825007e583831515e1002e00f81e1001601f4016402982921bac014404194d6010204bc04101ea0352007c00f01a900ce06a8033008100c615e8030811f1f0406a408d857a102a045c2670769022615e8226810f0af40764083857a04aa040c2bd0186010203fc1ab01a901e60bf80d48047008c020407781920102003c007176501c606a8007046901be15e80be80d3219c06a405b86f6035202ac2bd0271013e15e9548809b2374020404985560352021c6a901a900fe0039108807b09c4020403b800e459201cc007211100de003913e806b001c894402d800e440a014c0072119009e0039166804b0bbc06a401f800e451a00ec0072299001600a80130106017c00e800500ae174c1cb8221007d0076002801d070e032a00ec00700261bf41768b8105e21aa43e085d300ae017c0418015073603ac00e8221119609c411e88a103420fac32585f90ed2055a00ec0cd0f76009c48787d28037342c003c01d01aa036400a801f03660b4c16d8013002e5384005802503860044004808304ce001c35c801d01aa036400a801f0366009400880830026))) (q (ReplayFast.packedGroup 3 0xe00280dd000600040058d6928ee2e52005c00501b2000400984cd00ae32da000c0d900160004009800700c60c9404e80668003002c03180dd01b2004c00b80070002186c0288037062e0032000c0630026001c00a831700020034053964d0141003600284cd00e50006200803f007612642e888b5104a0894000828e8017001406e80d90026185c02e800b000e00c42668c508017005c013400993122cba003c00500a603cc0038009000a002c39080d3005e028c00685150159003600280d3002e0032005c017012a018400580db00ba009c09d964d016e0c7c01b400b800a1bf408080d901460244007868d013e) (q (ReplayFast.packedGroup 1 0x406d84cd016d000e0008007064a028a000c0050006000406c800700ba0c9400494770119002600980670dba0022001c0d9000e017400183170029) (ReplayFast.packedGroup 0 0xd90002000c00a400181b20054000800701460c5c00280d90026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35414 : (runProg 6 (evenMask 217) (s35414,get4 s35414 0) p35414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h68 h76 h84 h86 h88 h102 h104 h106 h112 h116
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z6911 u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4656 u106 106),(R Z7634 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1818,(R (R Z5401 u86 86) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2732 113),Z6136,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3699,(R Z7040 u82 82),(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),Z4857,Z7842,(R u88 Z1216 88)⟩,⟨(R u40 Z2040 40),(R Z5591 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2952 113),(R Z6250 u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u65 Z450 65)⟩,⟨Z1349,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1349,Z1349⟩,⟨Z2241,(R (R Z5749 u48 48) u112 112),Z2241,Z2241⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6462 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z692,(R Z4302 u86 86),(R Z7331 u83 83),Z692⟩,⟨Z1527,(R Z5159 u102 102),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5939,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z6626,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z6937,(R u65 Z28 65)⟩,⟨(R Z939 u20 20),Z4708,(R Z7676 u92 92),(R Z939 u20 20)⟩,⟨(R Z1892 u33 33),(R (R Z5450 u48 48) u112 112),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2776,Z6162,Z2776,Z2776⟩⟩,⟨⟨Z273,Z3742,Z7069,Z273⟩,⟨Z1259,(R (R Z4900 u48 48) u112 112),Z1259,Z1259⟩,⟨(R Z2108 u33 33),(R Z5622 u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2989,(R Z6291 u83 83),Z2989,Z2989⟩⟩,⟨⟨Z491,(R (R Z4034 u48 48) u112 112),(R Z7200 u82 82),Z491⟩,⟨Z1406,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1406,Z1406⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5791 u102 102),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3177,(R Z6492 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z712,(R (R Z4408 u48 48) u112 112),(R Z7394 u83 83),Z712⟩,⟨Z1553,(R Z5329 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2532 113),Z6050,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z6672,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3596,(R Z6977 u92 92),Z88⟩,⟨Z1069,(R (R Z4744 u76 76) u106 106),(R Z7720 u116 116),Z1069⟩,⟨(R u34 Z1929 34),(R (R Z5517 u48 48) u112 112),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u127 Z2834 127),(R Z6198 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3816,(R Z7113 u92 92),(R u15 Z320 15)⟩,⟨Z1290,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1290,Z1290⟩,⟨Z2143,Z5661,Z2143,Z2143⟩,⟨Z3018,Z6334,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4106 u48 48) u76 76) u112 112),(R (R Z7237 u82 82) u92 92),(R u79 Z557 79)⟩,⟨Z1481,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1481,Z1481⟩,⟨Z2340,(R (R Z5832 u48 48) u112 112),Z2340,Z2340⟩,⟨Z3211,Z6526,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4498 u48 48) u112 112),(R Z7441 u116 116),(R u15 Z732 15)⟩,⟨(R u88 Z1647 88),(R Z5350 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6082,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3376,Z6695,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3642,Z7011,(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1098 u24 24),Z4815,Z7793,(R Z1098 u24 24)⟩,⟨(R u40 Z1978 40),(R (R Z5552 u102 102) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),(R (R Z6223 u82 82) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z393 88),Z3860,Z7151,(R u88 Z393 88)⟩,⟨Z1306,(R Z4979 u76 76),Z1306,Z1306⟩,⟨Z2210,(R (R Z5713 u48 48) u112 112),Z2210,Z2210⟩,⟨Z3080,Z6428,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z634 15),Z4182,(R Z7282 u82 82),(R u15 Z634 15)⟩,⟨Z1508,Z5125,Z1508,Z1508⟩,⟨Z2368,(R (R Z5864 u48 48) u112 112),Z2368,Z2368⟩,⟨Z3229,(R Z6592 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4576 u48 48) u112 112),(R Z7577 u92 92),(R u79 Z752 79)⟩,⟨(R Z1786 u33 33),(R Z5376 u86 86),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2664,(R Z6103 u82 82),Z2664,Z2664⟩,⟨Z3437,Z6886,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z6915 u82 82),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4664 u106 106),(R Z7639 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1824 40),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2743 113),Z6146,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3706,(R Z7048 u82 82),Z258⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4870 u102 102),(R Z7846 u116 116),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z2049 40),Z5598,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2958 113),(R Z6262 u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z462,(R Z3986 u86 86),(R (R Z7183 u82 82) u83 83),Z462⟩,⟨Z1366,(R (R (R Z5017 u48 48) u76 76) u112 112),Z1366,Z1366⟩,⟨Z2246,(R (R (R Z5757 u48 48) u102 102) u112 112),Z2246,Z2246⟩,⟨(R u63 Z3136 63),(R Z6474 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z696,(R Z4312 u86 86),(R (R Z7341 u83 83) u92 92),Z696⟩,⟨Z1533,(R (R Z5168 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u49 Z2511 49),Z5951,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6655,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,Z6942,(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4716 u48 48) u112 112),(R Z7680 u92 92),Z1023⟩,⟨(R Z1897 u33 33),(R (R Z5484 u48 48) u112 112),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2781,Z6167,Z2781,Z2781⟩⟩,⟨⟨(R Z295 u102 102),Z3763,Z7081,(R Z295 u102 102)⟩,⟨Z1265,(R Z4908 u76 76),Z1265,Z1265⟩,⟨Z2128,(R (R (R Z5634 u48 48) u106 106) u112 112),Z2128,Z2128⟩,⟨Z2995,Z6300,Z2995,Z2995⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4046,(R Z7222 u82 82),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1416 u20 20),(R Z5050 u76 76),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3195,Z6503,Z3195,Z3195⟩⟩,⟨⟨Z716,Z4420,Z7421,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5333 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6058,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R Z6679 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z6981 u92 92),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),Z4757,(R Z7724 u116 116),(R Z1074 u86 86)⟩,⟨Z1933,(R Z5525 u106 106),Z1933,Z1933⟩,⟨(R u127 Z2846 127),(R Z6203 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R Z7117 u92 92),(R u79 Z340 79)⟩,⟨Z1294,(R (R Z4951 u76 76) u86 86),Z1294,Z1294⟩,⟨(R u34 Z2147 34),(R Z5679 u102 102),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3045 127),(R Z6340 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z581,Z4134,(R Z7244 u82 82),Z581⟩,⟨Z1495,(R Z5093 u102 102),Z1495,Z1495⟩,⟨Z2345,(R (R (R Z5839 u48 48) u106 106) u112 112),Z2345,Z2345⟩,⟨Z3216,Z6532,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z739 15),Z4510,Z7464,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6087,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3393,Z6700,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3649,Z7022,(R u1 Z201 1)⟩,⟨Z1141,Z4827,Z7810,Z1141⟩,⟨Z2019,(R (R Z5562 u48 48) u112 112),Z2019,Z2019⟩,⟨Z2912,(R Z6227 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3864,Z7161,(R u1 Z414 1)⟩,⟨Z1311,(R (R Z4984 u76 76) u106 106),Z1311,Z1311⟩,⟨Z2217,(R (R (R Z5721 u48 48) u102 102) u112 112),Z2217,Z2217⟩,⟨Z3087,Z6436,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),(R Z4260 u86 86),(R Z7286 u82 82),(R u79 Z648 79)⟩,⟨Z1512,(R (R Z5134 u48 48) u112 112),Z1512,Z1512⟩,⟨Z2384,(R (R Z5871 u48 48) u112 112),Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z6608,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4606 u48 48) u102 102) u112 112),Z7587,(R u79 Z757 79)⟩,⟨Z1796,(R (R Z5382 u86 86) u102 102),Z1796,Z1796⟩,⟨(R Z2671 u20 20),Z6110,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3455,Z6895,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z6921 u83 83),(R u65 Z19 65)⟩,⟨(R Z886 u20 20),Z4676,(R Z7655 u92 92),(R Z886 u20 20)⟩,⟨(R u34 Z1832 34),(R Z5415 u86 86),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2753,Z6151,Z2753,Z2753⟩⟩,⟨⟨Z263,Z3722,(R Z7052 u82 82),Z263⟩,⟨Z1236,(R (R Z4879 u48 48) u112 112),(R Z7852 u116 116),Z1236⟩,⟨(R (R u40 Z2056 40) u48 48),Z5605,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z2977,(R Z6274 u83 83),Z2977,Z2977⟩⟩,⟨⟨Z475,Z4002,(R Z7189 u82 82),Z475⟩,⟨(R Z1390 u92 92),(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2256,(R (R (R Z5770 u48 48) u106 106) u112 112),Z2256,Z2256⟩,⟨(R u127 Z3153 127),(R Z6480 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,(R (R Z4356 u48 48) u112 112),(R Z7349 u83 83),Z704⟩,⟨Z1542,(R (R Z5183 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6034 u82 82),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3263 127),Z6660,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z6959 u92 92),(R u1 Z41 1)⟩,⟨Z1037,Z4726,(R (R Z7685 u92 92) u116 116),Z1037⟩,⟨(R Z1918 u102 102),(R (R Z5503 u48 48) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6174 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3773,Z7102,(R (R Z299 u86 86) u102 102)⟩,⟨Z1280,(R Z4919 u76 76),Z1280,Z1280⟩,⟨(R Z2134 u106 106),(R (R Z5643 u48 48) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3006,Z6306,Z3006,Z3006⟩⟩,⟨⟨Z512,(R Z4070 u76 76),(R (R Z7227 u82 82) u92 92),Z512⟩,⟨Z1464,(R Z5054 u76 76),Z1464,Z1464⟩,⟨Z2312,(R (R (R Z5807 u48 48) u102 102) u112 112),Z2312,Z2312⟩,⟨Z3199,Z6512,Z3199,Z3199⟩⟩,⟨⟨Z720,(R (R Z4454 u48 48) u112 112),(R Z7428 u92 92),Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5337 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6067,Z2541,Z2541⟩,⟨Z3324,Z6684,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z6987,(R u65 Z127 65)⟩,⟨Z1083,(R Z4785 u86 86),Z7728,Z1083⟩,⟨(R u40 (R u34 Z1937 34) 40),(R Z5533 u102 102),(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨(R u127 Z2852 127),(R Z6212 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R Z7125 u116 116),(R u79 Z346 79)⟩,⟨Z1298,(R Z4968 u76 76),Z1298,Z1298⟩,⟨(R u34 Z2151 34),(R Z5692 u106 106),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3056 127),(R Z6402 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u4 4),Z4142,(R Z7260 u82 82),(R Z589 u4 4)⟩,⟨Z1500,Z5104,Z1500,Z1500⟩,⟨Z2354,(R (R (R Z5848 u48 48) u106 106) u112 112),Z2354,Z2354⟩,⟨Z3221,Z6580,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4540 u48 48) u112 112),Z7484,(R u79 Z744 79)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5363 u86 86),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2598 49),(R Z6092 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z6706 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3665,Z7029,(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),Z4836,(R Z7815 u116 116),(R u88 Z1158 88)⟩,⟨(R Z2027 u104 104),(R (R Z5573 u48 48) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6232 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7165,(R u1 Z426 1)⟩,⟨Z1333,(R Z4990 u76 76),Z1333,Z1333⟩,⟨Z2224,Z5729,Z2224,Z2224⟩,⟨Z3096,Z6442,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4278 u86 86) u102 102),(R Z7292 u82 82),(R u79 Z659 79)⟩,⟨Z1516,(R Z5141 u106 106),Z1516,Z1516⟩,⟨(R (R Z2398 u102 102) u112 112),Z5883,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3247 63),Z6615,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4618 u102 102),Z7622,(R u15 Z763 15)⟩,⟨Z1808,(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R Z6122 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,Z6900,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z6930 u83 83),(R u65 Z23 65)⟩,⟨Z934,(R (R Z4694 u48 48) u112 112),(R Z7663 u92 92),Z934⟩,⟨Z1871,Z5432,Z1871,Z1871⟩,⟨Z2769,Z6156,Z2769,Z2769⟩⟩,⟨⟨Z269,Z3735,(R Z7062 u83 83),Z269⟩,⟨Z1247,(R (R Z4890 u48 48) u112 112),Z1247,Z1247⟩,⟨Z2096,(R (R Z5613 u48 48) u112 112),Z2096,Z2096⟩,⟨Z2983,(R (R Z6282 u83 83) u116 116),Z2983,Z2983⟩⟩,⟨⟨Z482,(R Z4022 u106 106),(R Z7196 u82 82),Z482⟩,⟨Z1398,(R (R Z5029 u76 76) u106 106),Z1398,Z1398⟩,⟨(R Z2263 u48 48),(R (R Z5783 u48 48) u112 112),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3164 127),(R Z6486 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,(R Z4394 u106 106),(R Z7368 u83 83),Z708⟩,⟨Z1549,Z5190,Z1549,Z1549⟩,⟨(R u113 Z2528 113),(R Z6040 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6667,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3589,Z6970,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1048,(R Z4737 u76 76),Z7707,Z1048⟩,⟨Z1923,Z5510,Z1923,Z1923⟩,⟨Z2806,(R (R Z6186 u82 82) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z314 15),Z3799,(R Z7107 u92 92),(R u15 Z314 15)⟩,⟨Z1286,(R (R Z4941 u76 76) u86 86),Z1286,Z1286⟩,⟨Z2139,Z5650,Z2139,Z2139⟩,⟨(R Z3014 u106 106),Z6326,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4094 u76 76) u106 106),(R (R Z7233 u82 82) u92 92),(R u79 Z550 79)⟩,⟨Z1471,(R Z5076 u86 86),Z1471,Z1471⟩,⟨Z2327,(R (R (R Z5819 u48 48) u106 106) u112 112),Z2327,Z2327⟩,⟨Z3203,Z6520,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R Z7432 u92 92),(R u15 Z726 15)⟩,⟨Z1629,(R Z5342 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2545 49),Z6072,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z6690 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3635,Z6991,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1093,(R (R Z4790 u86 86) u102 102),Z7732,Z1093⟩,⟨(R u34 Z1942 34),Z5540,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u40 Z2865 40),(R Z6218 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3849,Z7141,(R u88 Z382 88)⟩,⟨Z1302,(R (R (R Z4975 u48 48) u76 76) u112 112),Z1302,Z1302⟩,⟨Z2155,(R (R Z5703 u48 48) u112 112),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6418,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4164 u106 106),(R Z7270 u82 82),(R u15 Z621 15)⟩,⟨Z1504,Z5115,Z1504,Z1504⟩,⟨Z2358,(R (R Z5857 u48 48) u112 112),Z2358,Z2358⟩,⟨Z3225,Z6587,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z748 79),(R Z4564 u106 106),(R Z7567 u92 92),(R u79 Z748 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5371 u86 86),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2632 113),Z6098,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,Z6711,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3690,(R Z7034 u116 116),(R u65 Z232 65)⟩,⟨(R Z1181 u83 83),Z4851,Z7836,(R Z1181 u83 83)⟩,⟨(R u40 Z2033 40),(R (R Z5583 u48 48) u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2940 113),(R Z6242 u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R Z7170 u116 116),(R u65 Z441 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5001 u76 76),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2236,(R (R Z5739 u48 48) u112 112),Z2236,Z2236⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6450 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z688,(R Z4294 u86 86),(R Z7305 u83 83),Z688⟩,⟨Z1520,(R Z5148 u102 102),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5907 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6620 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4636 u48 48) u112 112),Z7626,(R u79 Z787 79)⟩,⟨Z1813,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1813,Z1813⟩,⟨(R u49 Z2718 49),Z6127,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3467,(R (R Z6905 u82 82) u92 92),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z6912 u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z7635 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u34 Z1819 34) 40),(R (R Z5402 u86 86) u106 106),(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,⟨(R u113 Z2733 113),Z6138,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3701,(R (R Z7041 u82 82) u92 92),Z244⟩,⟨(R u88 Z1218 88),(R Z4859 u102 102),(R Z7843 u116 116),(R u88 Z1218 88)⟩,⟨(R u40 Z2042 40),(R (R Z5594 u48 48) u112 112),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2953 113),(R Z6252 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R (R Z7177 u82 82) u83 83),(R u65 Z452 65)⟩,⟨Z1355,(R Z5009 u76 76),Z1355,Z1355⟩,⟨Z2242,Z5750,Z2242,Z2242⟩,⟨Z3124,(R Z6464 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z693,(R Z4306 u86 86),(R (R Z7332 u83 83) u92 92),Z693⟩,⟨Z1529,(R Z5160 u102 102),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5942 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6627,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z6938,(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z4710 u48 48) u112 112),(R Z7677 u92 92),(R Z940 u20 20)⟩,⟨(R Z1893 u33 33),(R (R Z5460 u48 48) u112 112),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2777,Z6163,Z2777,Z2777⟩⟩,⟨⟨Z275,Z3745,(R Z7070 u92 92),Z275⟩,⟨Z1260,Z4901,Z1260,Z1260⟩,⟨(R Z2109 u33 33),(R Z5623 u102 102),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2990,(R Z6292 u83 83),Z2990,Z2990⟩⟩,⟨⟨Z502,(R (R Z4036 u48 48) u112 112),(R Z7201 u82 82),Z502⟩,⟨Z1407,(R (R Z5040 u76 76) u106 106),Z1407,Z1407⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z5792 u48 48) u102 102) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3188,Z6499,Z3188,Z3188⟩⟩,⟨⟨Z713,Z4410,(R Z7397 u83 83),Z713⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5330 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6051,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),Z6674,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,(R Z6978 u92 92),(R u1 Z100 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z4747 u48 48) u76 76) u112 112),Z7721,(R Z1070 u86 86)⟩,⟨(R u34 Z1930 34),Z5518,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u127 Z2837 127),(R Z6199 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3817,(R Z7114 u92 92),(R u79 Z328 79)⟩,⟨Z1291,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z1291,Z1291⟩,⟨(R u34 Z2144 34),Z5662,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u63 Z3024 63),Z6336,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7239 u82 82),(R Z562 u76 76)⟩,⟨Z1482,(R Z5085 u86 86),Z1482,Z1482⟩,⟨Z2342,(R (R Z5833 u48 48) u112 112),Z2342,Z2342⟩,⟨Z3212,Z6527,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4500 u48 48) u112 112),Z7442,(R u15 Z734 15)⟩,⟨(R Z1655 u92 92),(R Z5352 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2550 49),Z6083,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z6696,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3644,Z7012,(R (R u68 Z189 68) u76 76)⟩,⟨(R Z1100 u24 24),(R Z4817 u102 102),Z7796,(R Z1100 u24 24)⟩,⟨(R u40 Z1984 40),(R (R (R Z5555 u48 48) u102 102) u112 112),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u88 Z2889 88),(R (R Z6224 u82 82) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z3861,Z7158,(R u88 (R u68 Z396 68) 88)⟩,⟨Z1307,(R Z4980 u76 76),Z1307,Z1307⟩,⟨Z2212,Z5715,Z2212,Z2212⟩,⟨Z3082,Z6430,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z645 79),Z4186,(R Z7283 u82 82),(R u79 Z645 79)⟩,⟨Z1509,Z5127,Z1509,Z1509⟩,⟨(R Z2370 u48 48),(R (R Z5865 u48 48) u112 112),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3232 63),Z6595,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4593 u102 102) u106 106),Z7582,(R u79 Z753 79)⟩,⟨(R Z1787 u33 33),(R Z5377 u86 86),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2668,(R Z6104 u82 82),Z2668,Z2668⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z6916 u82 82),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4666 u106 106),(R (R Z7640 u92 92) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1826,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1826,Z1826⟩,⟨(R u113 Z2744 113),Z6147,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z259,Z3716,(R Z7049 u82 82),Z259⟩,⟨(R u88 Z1228 88),(R Z4871 u102 102),(R Z7847 u116 116),(R u88 Z1228 88)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z5599 u102 102),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z2961,(R Z6264 u83 83),Z2961,Z2961⟩⟩,⟨⟨Z471,Z3994,(R (R Z7184 u82 82) u83 83),Z471⟩,⟨Z1383,(R Z5019 u76 76),Z1383,Z1383⟩,⟨Z2250,(R Z5759 u102 102),Z2250,Z2250⟩,⟨(R u63 Z3140 63),(R Z6475 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z697,Z4316,(R Z7345 u83 83),Z697⟩,⟨Z1536,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6030,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z6656,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z6943 u116 116),(R u65 Z34 65)⟩,⟨Z1025,(R (R Z4718 u48 48) u112 112),(R Z7681 u92 92),Z1025⟩,⟨Z1911,(R Z5489 u106 106),Z1911,Z1911⟩,⟨Z2790,Z6168,Z2790,Z2790⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3765,(R Z7095 u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨Z1267,(R Z4910 u76 76),Z1267,Z1267⟩,⟨(R Z2130 u106 106),(R Z5636 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2998,(R Z6302 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4048,(R (R Z7224 u82 82) u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1418 u20 20),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2295,(R (R Z5800 u102 102) u106 106),Z2295,Z2295⟩,⟨Z3196,Z6504,Z3196,Z3196⟩⟩,⟨⟨Z717,Z4422,Z7422,Z717⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5334 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6059,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z6680 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3616,Z6983,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1075,(R Z4759 u102 102),Z7725,Z1075⟩,⟨Z1934,(R (R Z5528 u48 48) u112 112),Z1934,Z1934⟩,⟨(R u127 Z2847 127),(R Z6204 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7119,(R u79 Z341 79)⟩,⟨Z1295,(R Z4955 u76 76),Z1295,Z1295⟩,⟨Z2148,(R (R Z5683 u48 48) u112 112),Z2148,Z2148⟩,⟨(R u127 Z3049 127),Z6344,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z586 u4 4),Z4136,(R (R Z7245 u82 82) u116 116),(R Z586 u4 4)⟩,⟨Z1496,(R (R Z5098 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2347,(R (R (R Z5843 u48 48) u106 106) u112 112),Z2347,Z2347⟩,⟨Z3217,Z6570,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z741 15),Z4524,Z7475,(R u15 Z741 15)⟩,⟨(R u34 Z1723 34),(R Z5360 u86 86),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2594,Z6088,Z2594,Z2594⟩,⟨Z3394,(R Z6702 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3651,Z7026,(R u1 Z206 1)⟩,⟨Z1142,(R Z4829 u102 102),Z7811,Z1142⟩,⟨Z2022,(R Z5567 u106 106),Z2022,Z2022⟩,⟨(R u49 Z2914 49),(R Z6228 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7162,(R u1 Z415 1)⟩,⟨Z1320,(R (R (R Z4987 u48 48) u76 76) u112 112),Z1320,Z1320⟩,⟨Z2218,(R Z5723 u102 102),Z2218,Z2218⟩,⟨Z3091,(R Z6438 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),(R Z4262 u86 86),(R Z7288 u82 82),(R u79 Z656 79)⟩,⟨Z1513,Z5135,Z1513,Z1513⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5872,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3239 63),Z6610,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4608 u48 48) u102 102) u112 112),Z7604,(R u15 Z759 15)⟩,⟨Z1797,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1797,Z1797⟩,⟨(R Z2672 u20 20),Z6112,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z6923 u83 83),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R Z4678 u48 48) u112 112),(R (R Z7657 u92 92) u116 116),(R Z887 u20 20)⟩,⟨(R u40 Z1835 40),(R Z5417 u86 86),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2756,Z6152,Z2756,Z2756⟩⟩,⟨⟨Z266,Z3726,(R Z7055 u83 83),Z266⟩,⟨Z1239,Z4881,Z1239,Z1239⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨Z2978,(R Z6276 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z478,Z4006,(R (R Z7190 u82 82) u92 92),Z478⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5026 u76 76) u102 102),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2257,Z5774,Z2257,Z2257⟩,⟨(R u127 Z3154 127),(R (R Z6482 u92 92) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,Z4368,(R (R Z7350 u83 83) u116 116),Z705⟩,⟨Z1545,(R (R Z5187 u48 48) u112 112),Z1545,Z1545⟩,⟨(R u113 Z2525 113),(R Z6035 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6662 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3575,Z6960,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1038,Z4730,(R Z7687 u92 92),Z1038⟩,⟨(R Z1919 u102 102),(R (R Z5504 u48 48) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6176 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z3774,(R Z7104 u116 116),Z300⟩,⟨Z1282,(R (R Z4938 u76 76) u86 86),Z1282,Z1282⟩,⟨Z2135,(R (R Z5647 u48 48) u112 112),Z2135,Z2135⟩,⟨Z3009,Z6308,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z518 15),(R Z4074 u76 76),(R (R Z7229 u82 82) u92 92),(R u15 Z518 15)⟩,⟨Z1465,(R Z5056 u76 76),Z1465,Z1465⟩,⟨Z2318,(R (R (R Z5811 u48 48) u102 102) u112 112),Z2318,Z2318⟩,⟨Z3200,Z6514,Z3200,Z3200⟩⟩,⟨⟨Z721,(R (R Z4456 u48 48) u112 112),(R Z7429 u92 92),Z721⟩,⟨Z1606,(R Z5339 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6068,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z6686,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z6988,(R u65 Z129 65)⟩,⟨Z1084,(R Z4786 u86 86),Z7729,Z1084⟩,⟨(R u40 Z1939 40),(R Z5535 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2855,(R Z6214 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z349,Z3845,Z7126,Z349⟩,⟨Z1299,(R Z4969 u76 76),Z1299,Z1299⟩,⟨Z2152,(R (R Z5694 u48 48) u112 112),Z2152,Z2152⟩,⟨(R u127 Z3057 127),(R Z6404 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u4 4),Z4146,(R (R Z7262 u82 82) u116 116),(R Z590 u4 4)⟩,⟨Z1501,(R Z5108 u106 106),Z1501,Z1501⟩,⟨Z2355,(R (R (R Z5849 u48 48) u106 106) u112 112),Z2355,Z2355⟩,⟨Z3222,Z6582,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z745 79),Z4544,Z7485,(R u79 Z745 79)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5364 u86 86) u102 102),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2607 49),Z6094,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3417,(R Z6707 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3668,Z7030,(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R Z4840 u102 102),Z7817,(R u88 Z1159 88)⟩,⟨(R Z2028 u104 104),(R (R Z5577 u48 48) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6234 u83 83),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,Z7166,(R u65 Z434 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4991 u76 76),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2229,(R (R (R Z5734 u48 48) u106 106) u112 112),Z2229,Z2229⟩,⟨Z3100,Z6444,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4286 u86 86) u106 106),(R Z7294 u83 83),(R u79 Z660 79)⟩,⟨Z1517,(R (R Z5144 u48 48) u112 112),Z1517,Z1517⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5887 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),Z6616,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4620 u102 102),Z7623,(R u15 Z764 15)⟩,⟨Z1809,(R (R Z5387 u86 86) u102 102),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z6123 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,(R (R Z6901 u82 82) u83 83),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6933,(R u65 Z24 65)⟩,⟨Z935,(R (R Z4696 u48 48) u112 112),(R Z7665 u92 92),Z935⟩,⟨Z1873,(R Z5436 u106 106),Z1873,Z1873⟩,⟨Z2773,(R Z6158 u116 116),Z2773,Z2773⟩⟩,⟨⟨Z270,Z3737,(R Z7063 u83 83),Z270⟩,⟨Z1248,(R (R Z4894 u48 48) u112 112),Z1248,Z1248⟩,⟨(R Z2104 u33 33),Z5615,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2984,(R Z6286 u83 83),Z2984,Z2984⟩⟩,⟨⟨Z483,(R Z4024 u106 106),(R Z7197 u82 82),Z483⟩,⟨Z1400,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1400,Z1400⟩,⟨Z2266,(R (R Z5784 u48 48) u112 112),Z2266,Z2266⟩,⟨(R u127 Z3165 127),(R Z6488 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,Z4400,(R Z7369 u83 83),Z709⟩,⟨(R Z1550 u86 86),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2529 113),Z6042,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z6668,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R Z6971 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1063,(R Z4738 u76 76),Z7708,Z1063⟩,⟨(R u40 (R u34 Z1925 34) 40),Z5511,(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,⟨(R u63 Z2814 63),(R (R Z6188 u82 82) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3800,(R Z7109 u92 92),(R u15 Z315 15)⟩,⟨Z1287,(R (R Z4942 u76 76) u86 86),Z1287,Z1287⟩,⟨Z2140,(R Z5654 u102 102),Z2140,Z2140⟩,⟨(R Z3015 u106 106),Z6328,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4096 u76 76) u106 106),(R (R Z7234 u82 82) u92 92),(R u79 Z551 79)⟩,⟨Z1478,(R Z5077 u86 86),Z1478,Z1478⟩,⟨Z2329,Z5823,Z2329,Z2329⟩,⟨Z3208,(R Z6522 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),Z4470,(R Z7433 u92 92),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R (R Z5343 u86 86) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),Z6078,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3366,(R Z6691 u116 116),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3637,Z7004,(R u84 (R u68 Z179 68) 84)⟩,⟨Z1094,(R (R Z4792 u86 86) u106 106),Z7787,Z1094⟩,⟨(R u34 Z1943 34),Z5541,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2870,(R Z6219 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z3854,(R Z7142 u116 116),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1303,(R Z4976 u76 76),Z1303,Z1303⟩,⟨(R u34 Z2156 34),(R (R Z5704 u48 48) u112 112),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3068,Z6419,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4174 u48 48) u112 112),(R Z7278 u82 82),(R u15 Z622 15)⟩,⟨Z1505,Z5116,Z1505,Z1505⟩,⟨Z2365,(R (R Z5858 u48 48) u112 112),Z2365,Z2365⟩,⟨Z3226,Z6588,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z749 79),Z4566,(R Z7573 u92 92),(R u79 Z749 79)⟩,⟨Z1765,(R Z5372 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6099,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,Z6712,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3691,(R Z7035 u116 116),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4852 u106 106),(R Z7837 u116 116),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2034 40),Z5585,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2943 113),(R Z6244 u83 83),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R Z7171 u116 116),(R u65 Z446 65)⟩,⟨Z1341,(R Z5002 u76 76),Z1341,Z1341⟩,⟨Z2237,(R (R Z5743 u48 48) u112 112),Z2237,Z2237⟩,⟨(R Z3120 u92 92),(R Z6452 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z689,(R Z4296 u86 86),(R (R Z7320 u83 83) u92 92),Z689⟩,⟨Z1521,(R (R Z5153 u48 48) u112 112),Z1521,Z1521⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5911,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6622,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4648,Z7629,(R u79 Z792 79)⟩,⟨Z1814,(R (R Z5397 u86 86) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2719 49),Z6128,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R Z6906 u82 82),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z6913 u82 82),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z7637 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1820 34),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2738 113),Z6139,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3703,(R Z7042 u82 82),Z247⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4864 u48 48) u112 112),Z7844,(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2043 40),Z5596,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2955 113),(R Z6258 u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,(R Z3974 u76 76),(R (R Z7179 u82 82) u83 83),Z455⟩,⟨Z1356,(R Z5010 u76 76),Z1356,Z1356⟩,⟨Z2244,Z5752,Z2244,Z2244⟩,⟨(R u63 Z3127 63),(R Z6471 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,(R Z4308 u86 86),(R (R Z7334 u83 83) u92 92),Z694⟩,⟨Z1530,(R (R (R Z5161 u48 48) u102 102) u112 112),Z1530,Z1530⟩,⟨(R u49 Z2509 49),(R Z5943 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6628,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,Z6940,(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R (R Z4712 u48 48) u112 112),(R Z7678 u92 92),(R Z941 u20 20)⟩,⟨(R Z1894 u33 33),(R (R Z5469 u48 48) u112 112),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2778,Z6164,Z2778,Z2778⟩⟩,⟨⟨Z284,Z3746,Z7071,Z284⟩,⟨Z1262,(R (R Z4905 u76 76) u86 86),Z1262,Z1262⟩,⟨Z2121,(R Z5624 u102 102),Z2121,Z2121⟩,⟨Z2991,Z6298,Z2991,Z2991⟩⟩,⟨⟨(R Z506 u76 76),Z4038,(R (R Z7215 u82 82) u92 92),(R Z506 u76 76)⟩,⟨Z1410,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1410,Z1410⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5796 u102 102) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3190,Z6500,Z3190,Z3190⟩⟩,⟨⟨Z714,Z4412,(R Z7411 u92 92),Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5331 u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6054 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z6675,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R (R Z6979 u92 92) u116 116),(R u1 Z102 1)⟩,⟨(R Z1071 u86 86),(R Z4749 u76 76),Z7722,(R Z1071 u86 86)⟩,⟨(R u34 Z1931 34),Z5519,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z2840 127),(R Z6200 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R (R Z7115 u92 92) u116 116),(R u79 Z331 79)⟩,⟨Z1292,(R (R Z4949 u76 76) u86 86),Z1292,Z1292⟩,⟨(R u34 Z2145 34),(R (R Z5668 u48 48) u112 112),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u63 Z3025 63),(R Z6338 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z568,(R Z4118 u76 76),(R Z7242 u82 82),Z568⟩,⟨Z1483,(R Z5086 u86 86),Z1483,Z1483⟩,⟨Z2343,(R (R Z5834 u48 48) u112 112),Z2343,Z2343⟩,⟨Z3214,Z6528,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z735 15),Z4502,(R Z7458 u116 116),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5354 u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6084,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3380,Z6698,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3645,(R Z7013 u116 116),Z194⟩,⟨(R Z1102 u24 24),(R Z4819 u106 106),Z7804,(R Z1102 u24 24)⟩,⟨Z2015,(R Z5556 u102 102),Z2015,Z2015⟩,⟨(R u88 Z2900 88),(R Z6225 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z406,Z3862,Z7159,Z406⟩,⟨Z1308,(R Z4981 u76 76),Z1308,Z1308⟩,⟨Z2214,Z5716,Z2214,Z2214⟩,⟨Z3085,Z6431,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),Z4188,(R (R Z7284 u82 82) u116 116),(R u79 Z646 79)⟩,⟨Z1510,(R Z5129 u102 102),Z1510,Z1510⟩,⟨Z2373,(R (R Z5869 u48 48) u112 112),Z2373,Z2373⟩,⟨(R u63 Z3234 63),Z6599,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4596 u102 102) u106 106),Z7583,(R u79 Z754 79)⟩,⟨(R Z1788 u33 33),(R (R (R Z5378 u48 48) u86 86) u112 112),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2669 u20 20),(R Z6106 u83 83),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3452,(R Z6889 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z6917 u83 83),(R u1 Z12 1)⟩,⟨Z881,(R Z4670 u106 106),(R Z7641 u92 92),Z881⟩,⟨(R u40 (R u34 Z1829 34) 40),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u40 (R u34 Z1829 34) 40),(R u40 (R u34 Z1829 34) 40)⟩,⟨(R u113 Z2745 113),Z6148,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3718,(R (R Z7050 u82 82) u116 116),Z261⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4872 u48 48) u102 102) u112 112),Z7848,(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5601 u106 106),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z2965,(R Z6270 u83 83),Z2965,Z2965⟩⟩,⟨⟨Z472,Z3996,(R (R (R Z7185 u82 82) u83 83) u116 116),Z472⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z5022 u76 76) u102 102) u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2251,(R (R Z5764 u48 48) u112 112),Z2251,Z2251⟩,⟨(R u127 Z3151 127),(R Z6476 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,(R Z4344 u106 106),(R Z7347 u83 83),Z702⟩,⟨Z1538,(R Z5177 u106 106),Z1538,Z1538⟩,⟨(R u49 Z2515 49),Z6031,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6658,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z6944,Z35⟩,⟨Z1027,(R (R Z4720 u48 48) u112 112),(R Z7683 u92 92),Z1027⟩,⟨Z1912,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1912,Z1912⟩,⟨(R Z2800 u102 102),(R (R Z6170 u82 82) u83 83),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3767,Z7096,(R (R Z297 u86 86) u102 102)⟩,⟨Z1268,(R (R Z4912 u76 76) u102 102),Z1268,Z1268⟩,⟨(R Z2131 u106 106),(R Z5637 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,(R Z6303 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R Z510 u106 106),(R Z4050 u76 76),(R Z7225 u82 82),(R Z510 u106 106)⟩,⟨Z1447,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1447,Z1447⟩,⟨Z2300,(R Z5802 u102 102),Z2300,Z2300⟩,⟨Z3197,Z6510,Z3197,Z3197⟩⟩,⟨⟨Z718,Z4426,(R Z7423 u92 92),Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5335 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6060,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z6682,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,Z6984,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,(R Z4761 u106 106),Z7726,Z1081⟩,⟨(R u40 (R u34 Z1935 34) 40),Z5531,(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,⟨(R u127 Z2849 127),(R Z6210 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7120,(R u79 Z343 79)⟩,⟨Z1296,(R (R (R Z4962 u48 48) u76 76) u112 112),Z1296,Z1296⟩,⟨Z2149,(R Z5688 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3050 127),Z6346,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u4 4),Z4138,(R Z7246 u82 82),(R Z587 u4 4)⟩,⟨Z1497,Z5102,Z1497,Z1497⟩,⟨Z2348,(R Z5845 u106 106),Z2348,Z2348⟩,⟨Z3218,Z6571,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z742 79),(R Z4526 u106 106),Z7479,(R u79 Z742 79)⟩,⟨(R u34 Z1729 34),(R Z5361 u86 86),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u49 Z2595 49),(R Z6090 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R Z6703 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3661,Z7027,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z4831 u106 106),Z7813,(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),(R (R (R Z5568 u48 48) u106 106) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),(R Z6230 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3868,Z7163,(R u1 Z420 1)⟩,⟨Z1321,(R Z4988 u76 76),Z1321,Z1321⟩,⟨Z2219,(R Z5724 u102 102),Z2219,Z2219⟩,⟨Z3093,(R Z6439 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z657 79),(R Z4266 u86 86),(R (R Z7290 u82 82) u116 116),(R u79 Z657 79)⟩,⟨Z1514,Z5136,Z1514,Z1514⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z5879,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3242 63),Z6611,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4610 u102 102),Z7611,(R u15 Z760 15)⟩,⟨Z1798,(R (R Z5384 u86 86) u102 102),Z1798,Z1798⟩,⟨(R Z2673 u20 20),Z6118,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3458,(R Z6898 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z6924 u83 83),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R (R Z4680 u48 48) u112 112),(R Z7658 u92 92),(R Z888 u20 20)⟩,⟨(R u68 Z1853 68),(R Z5424 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2767,Z6154,Z2767,Z2767⟩⟩,⟨⟨Z267,Z3729,(R (R Z7056 u83 83) u92 92),Z267⟩,⟨Z1241,(R (R (R Z4885 u48 48) u106 106) u112 112),Z1241,Z1241⟩,⟨Z2084,Z5607,Z2084,Z2084⟩,⟨Z2979,(R Z6278 u83 83),Z2979,Z2979⟩⟩,⟨⟨Z480,Z4008,(R Z7191 u82 82),Z480⟩,⟨Z1395,(R (R Z5027 u76 76) u102 102),Z1395,Z1395⟩,⟨Z2258,(R (R Z5775 u48 48) u112 112),Z2258,Z2258⟩,⟨(R u127 Z3162 127),(R (R Z6483 u92 92) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4372,(R Z7351 u83 83),Z706⟩,⟨(R Z1547 u86 86),(R (R Z5188 u48 48) u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2526 113),(R Z6036 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6663 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z6966,(R u1 Z43 1)⟩,⟨Z1044,(R Z4733 u76 76),Z7700,Z1044⟩,⟨(R Z1920 u102 102),(R (R Z5505 u48 48) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6182 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,Z7105,(R u15 Z308 15)⟩,⟨Z1283,(R (R Z4939 u76 76) u86 86),Z1283,Z1283⟩,⟨Z2137,(R (R Z5648 u48 48) u112 112),Z2137,Z2137⟩,⟨(R Z3012 u106 106),Z6319,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4078 u76 76),(R (R Z7230 u82 82) u92 92),(R u15 Z519 15)⟩,⟨Z1469,(R Z5074 u86 86),Z1469,Z1469⟩,⟨Z2319,(R (R (R Z5812 u48 48) u102 102) u112 112),Z2319,Z2319⟩,⟨Z3201,Z6518,Z3201,Z3201⟩⟩,⟨⟨Z722,Z4458,(R Z7430 u92 92),Z722⟩,⟨(R Z1627 u24 24),(R Z5340 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z6070,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z6687,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3632,(R Z6989 u116 116),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1085,(R Z4788 u86 86),(R Z7730 u116 116),Z1085⟩,⟨(R u40 Z1940 40),(R (R Z5538 u48 48) u112 112),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2859,(R Z6215 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z353,Z3847,Z7127,Z353⟩,⟨Z1300,(R (R Z4970 u76 76) u102 102),Z1300,Z1300⟩,⟨(R u34 Z2153 34),(R (R Z5698 u48 48) u112 112),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3061 127),Z6406,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4154 u102 102),(R Z7263 u82 82),(R Z591 u4 4)⟩,⟨Z1502,(R (R Z5111 u48 48) u112 112),Z1502,Z1502⟩,⟨Z2356,(R (R Z5853 u48 48) u112 112),Z2356,Z2356⟩,⟨Z3223,Z6583,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z746 79),Z4550,(R Z7486 u116 116),(R u79 Z746 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5366 u86 86) u106 106),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2609 49),Z6095,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,(R Z6708 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3670,(R Z7031 u116 116),(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),(R (R Z4845 u48 48) u112 112),Z7833,(R u88 Z1165 88)⟩,⟨Z2029,(R (R Z5581 u48 48) u112 112),Z2029,Z2029⟩,⟨(R u49 Z2930 49),(R Z6235 u83 83),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3876,(R Z7167 u116 116),(R u65 Z437 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4997 u76 76),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2230,(R Z5736 u106 106),Z2230,Z2230⟩,⟨Z3109,Z6446,Z3109,Z3109⟩⟩,⟨⟨Z671,(R (R Z4288 u86 86) u106 106),(R (R Z7295 u83 83) u92 92),Z671⟩,⟨Z1518,Z5146,Z1518,Z1518⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5895,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R Z6618 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4624 u106 106),(R Z7624 u116 116),(R u15 Z766 15)⟩,⟨Z1810,(R (R Z5388 u86 86) u102 102),Z1810,Z1810⟩,⟨(R u49 Z2712 49),(R Z6124 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3464,(R Z6902 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R Z6934 u92 92),(R u65 Z25 65)⟩,⟨Z936,Z4698,(R Z7673 u92 92),Z936⟩,⟨Z1885,(R (R Z5439 u48 48) u112 112),Z1885,Z1885⟩,⟨Z2774,(R Z6159 u116 116),Z2774,Z2774⟩⟩,⟨⟨Z271,Z3739,(R Z7066 u83 83),Z271⟩,⟨Z1256,(R (R Z4898 u48 48) u112 112),Z1256,Z1256⟩,⟨(R Z2105 u33 33),(R Z5619 u102 102),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2986,(R Z6288 u83 83),Z2986,Z2986⟩⟩,⟨⟨Z484,Z4026,(R Z7198 u82 82),Z484⟩,⟨Z1401,(R Z5035 u76 76),Z1401,Z1401⟩,⟨Z2276,(R (R Z5785 u48 48) u112 112),Z2276,Z2276⟩,⟨(R u127 Z3166 127),(R Z6490 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,Z4404,(R Z7387 u83 83),Z710⟩,⟨(R Z1551 u86 86),(R Z5327 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2530 113),Z6043,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6670,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R Z6974 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1064,(R Z4740 u76 76),(R Z7709 u116 116),Z1064⟩,⟨(R u40 Z1927 40),(R Z5512 u102 102),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z2815 63),(R Z6190 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3810,(R Z7110 u92 92),(R u15 Z317 15)⟩,⟨Z1288,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1288,Z1288⟩,⟨(R u34 Z2141 34),(R Z5656 u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3016 u106 106),Z6330,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4098 u76 76),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u79 Z555 79)⟩,⟨Z1479,(R (R Z5079 u86 86) u102 102),Z1479,Z1479⟩,⟨Z2330,(R (R Z5824 u48 48) u112 112),Z2330,Z2330⟩,⟨Z3209,(R Z6523 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),Z4484,Z7439,(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),(R (R Z5345 u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6079,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3372,(R Z6692 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3639,(R Z7006 u116 116),(R u68 Z180 68)⟩,⟨Z1095,(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z7788 u116 116),Z1095⟩,⟨Z1944,(R (R Z5547 u48 48) u112 112),Z1944,Z1944⟩,⟨(R u40 Z2871 40),(R Z6220 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u68 Z390 68),Z3858,Z7144,(R u68 Z390 68)⟩,⟨Z1304,(R Z4977 u76 76),Z1304,Z1304⟩,⟨Z2189,Z5707,Z2189,Z2189⟩,⟨Z3071,Z6420,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4176 u48 48) u112 112),(R Z7279 u82 82),(R u15 Z630 15)⟩,⟨Z1506,(R Z5118 u102 102),Z1506,Z1506⟩,⟨Z2366,(R (R Z5859 u48 48) u112 112),Z2366,Z2366⟩,⟨Z3227,(R Z6590 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z750 79),Z4568,(R (R Z7575 u92 92) u116 116),(R u79 Z750 79)⟩,⟨Z1782,(R (R Z5373 u86 86) u102 102),Z1782,Z1782⟩,⟨(R (R Z2645 u83 83) u116 116),Z6100,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3434,(R Z6884 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3692,Z7036,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4855 u48 48) u112 112),Z7839,(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z2036 40),Z5587,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2946 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7172,(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5003 u76 76) u102 102),Z1343,Z1343⟩,⟨Z2238,(R (R Z5747 u48 48) u112 112),Z2238,Z2238⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6459 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z690,(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z7321 u83 83),Z690⟩,⟨Z1522,(R Z5157 u102 102),Z1522,Z1522⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5923,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6623,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4652 u106 106),(R Z7630 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1815,(R (R Z5398 u86 86) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2727 113),Z6134,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,(R Z6908 u82 82),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R (R Z6914 u82 82) u116 116),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z7638 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1821 34),(R Z5406 u86 86),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2739 113),Z6140,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z250,Z3704,(R Z7047 u82 82),Z250⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4869 u102 102) u106 106),Z7845,(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2046 40),Z5597,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2956 113),(R Z6260 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z3978,(R (R Z7182 u82 82) u83 83),Z459⟩,⟨Z1364,(R Z5011 u76 76),Z1364,Z1364⟩,⟨Z2245,(R Z5756 u102 102),Z2245,Z2245⟩,⟨(R u63 Z3128 63),(R Z6472 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,(R Z4310 u86 86),(R (R Z7338 u83 83) u92 92),Z695⟩,⟨Z1532,(R Z5162 u102 102),Z1532,Z1532⟩,⟨(R u49 Z2510 49),Z5947,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6654,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,Z6941,(R u65 Z31 65)⟩,⟨Z943,(R (R Z4714 u48 48) u112 112),(R (R Z7679 u92 92) u116 116),Z943⟩,⟨(R Z1896 u33 33),(R (R (R Z5477 u48 48) u102 102) u112 112),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2779,Z6166,Z2779,Z2779⟩⟩,⟨⟨(R Z294 u86 86),Z3756,Z7080,(R Z294 u86 86)⟩,⟨Z1264,(R Z4907 u76 76),Z1264,Z1264⟩,⟨Z2122,(R (R Z5628 u48 48) u112 112),Z2122,Z2122⟩,⟨Z2992,Z6299,Z2992,Z2992⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4042,(R Z7216 u82 82),(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1413,Z1413⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5797 u102 102) u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3194,Z6502,Z3194,Z3194⟩⟩,⟨⟨Z715,Z4418,Z7412,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5332 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6056 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),Z6676,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R Z6980 u92 92),(R u1 Z103 1)⟩,⟨(R Z1072 u86 86),Z4754,Z7723,(R Z1072 u86 86)⟩,⟨Z1932,Z5521,Z1932,Z1932⟩,⟨(R u127 Z2841 127),(R Z6202 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3826,(R Z7116 u92 92),(R u79 Z335 79)⟩,⟨Z1293,(R (R Z4950 u76 76) u86 86),Z1293,Z1293⟩,⟨Z2146,(R (R (R Z5676 u48 48) u102 102) u112 112),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z6339 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z577,(R Z4126 u86 86),(R Z7243 u82 82),Z577⟩,⟨Z1494,(R Z5087 u86 86),Z1494,Z1494⟩,⟨Z2344,Z5835,Z2344,Z2344⟩,⟨Z3215,Z6530,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z737 15),Z4506,Z7459,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5356 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z6086,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,Z6699,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3647,Z7014,(R u1 Z200 1)⟩,⟨Z1129,(R (R Z4822 u48 48) u112 112),Z7808,Z1129⟩,⟨Z2016,(R Z5558 u102 102),Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6226 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3863,(R Z7160 u116 116),(R u1 Z408 1)⟩,⟨Z1310,(R (R Z4982 u76 76) u102 102),Z1310,Z1310⟩,⟨Z2215,(R (R Z5718 u102 102) u106 106),Z2215,Z2215⟩,⟨Z3086,Z6434,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),(R Z4258 u86 86),(R Z7285 u82 82),(R u79 Z647 79)⟩,⟨Z1511,(R Z5131 u106 106),Z1511,Z1511⟩,⟨(R Z2374 u48 48),(R (R Z5870 u48 48) u112 112),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3235 63),Z6607,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4605 u48 48) u102 102) u112 112),(R Z7585 u116 116),(R u79 Z755 79)⟩,⟨(R Z1789 u33 33),(R Z5380 u86 86),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2670 u20 20),(R Z6108 u83 83),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3454,Z6890,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3517,(R (R Z6920 u83 83) u92 92),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z885 u20 20),(R Z4672 u106 106),(R Z7642 u92 92),(R Z885 u20 20)⟩,⟨(R u40 (R u34 Z1830 34) 40),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,⟨Z2750,Z6150,Z2750,Z2750⟩⟩,⟨⟨Z262,Z3719,(R Z7051 u82 82),Z262⟩,⟨Z1235,(R Z4875 u102 102),Z7851,Z1235⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z5604 u48 48) u112 112),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z2972,(R Z6272 u83 83),Z2972,Z2972⟩⟩,⟨⟨Z473,Z3998,(R (R Z7186 u82 82) u83 83),Z473⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5024 u76 76) u102 102),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2252,(R Z5768 u106 106),Z2252,Z2252⟩,⟨(R u127 Z3152 127),(R Z6478 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,(R (R Z4354 u48 48) u112 112),(R Z7348 u83 83),Z703⟩,⟨Z1539,(R (R Z5179 u48 48) u112 112),Z1539,Z1539⟩,⟨(R u49 Z2518 49),Z6032,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),Z6659,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z6945,(R u1 Z40 1)⟩,⟨Z1032,Z4722,(R Z7684 u92 92),Z1032⟩,⟨Z1913,(R (R Z5495 u48 48) u112 112),Z1913,Z1913⟩,⟨(R Z2801 u86 86),(R (R Z6172 u82 82) u83 83),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3769,Z7101,(R (R Z298 u86 86) u102 102)⟩,⟨Z1273,(R (R (R Z4917 u48 48) u76 76) u112 112),Z1273,Z1273⟩,⟨(R Z2133 u106 106),(R (R Z5639 u48 48) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3004,(R Z6304 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4058 u76 76) u86 86),(R Z7226 u82 82),(R (R Z511 u76 76) u106 106)⟩,⟨Z1452,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1452,Z1452⟩,⟨Z2303,(R (R (R Z5803 u48 48) u102 102) u112 112),Z2303,Z2303⟩,⟨Z3198,Z6511,Z3198,Z3198⟩⟩,⟨⟨Z719,(R Z4444 u106 106),(R Z7425 u92 92),Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6066,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z6683,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3618,Z6986,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,(R (R Z4764 u48 48) u112 112),(R Z7727 u116 116),Z1082⟩,⟨(R u40 (R u34 Z1936 34) 40),Z5532,(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,⟨(R u127 Z2850 127),(R Z6211 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,Z7123,(R u79 Z344 79)⟩,⟨Z1297,(R Z4966 u76 76),Z1297,Z1297⟩,⟨(R u34 Z2150 34),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3051 127),Z6348,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z588,Z4140,(R Z7247 u82 82),Z588⟩,⟨Z1499,Z5103,Z1499,Z1499⟩,⟨Z2353,(R (R (R Z5847 u48 48) u106 106) u112 112),Z2353,Z2353⟩,⟨Z3220,Z6579,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4538 u48 48) u112 112),Z7481,(R u79 Z743 79)⟩,⟨(R u34 Z1730 34),(R Z5362 u86 86),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u49 Z2597 49),(R Z6091 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z6704 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z218,Z3663,(R Z7028 u116 116),Z218⟩,⟨(R Z1154 u24 24),(R (R Z4834 u48 48) u112 112),Z7814,(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5571 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6231 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3873,(R Z7164 u116 116),(R u1 Z423 1)⟩,⟨Z1324,(R Z4989 u76 76),Z1324,Z1324⟩,⟨Z2223,(R (R Z5728 u48 48) u112 112),Z2223,Z2223⟩,⟨Z3094,(R Z6440 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z658 79),(R Z4270 u86 86),(R (R Z7291 u82 82) u116 116),(R u79 Z658 79)⟩,⟨Z1515,(R Z5139 u102 102),Z1515,Z1515⟩,⟨(R (R Z2397 u106 106) u112 112),Z5882,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3244 63),Z6612,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4614 u102 102),Z7619,(R u15 Z761 15)⟩,⟨Z1799,(R (R Z5385 u86 86) u102 102),Z1799,Z1799⟩,⟨Z2700,Z6120,Z2700,Z2700⟩,⟨Z3460,Z6899,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R Z6927 u83 83),(R u65 Z22 65)⟩,⟨Z889,Z4692,(R Z7662 u92 92),Z889⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5427 u48 48) u112 112),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2768,Z6155,Z2768,Z2768⟩⟩,⟨⟨Z268,Z3733,(R Z7057 u83 83),Z268⟩,⟨Z1242,Z4889,Z1242,Z1242⟩,⟨Z2095,(R Z5608 u102 102),Z2095,Z2095⟩,⟨Z2981,(R Z6280 u83 83),Z2981,Z2981⟩⟩,⟨⟨Z481,(R Z4014 u102 102),(R Z7193 u82 82),Z481⟩,⟨Z1397,(R (R Z5028 u76 76) u102 102),Z1397,Z1397⟩,⟨Z2262,(R (R Z5779 u48 48) u112 112),Z2262,Z2262⟩,⟨(R u127 Z3163 127),(R (R Z6484 u92 92) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,Z4374,(R Z7352 u83 83),Z707⟩,⟨(R Z1548 u86 86),(R (R Z5189 u48 48) u112 112),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2527 113),(R Z6038 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z6664 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3585,(R Z6968 u116 116),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1046,(R (R Z4735 u76 76) u86 86),(R Z7702 u116 116),Z1046⟩,⟨(R Z1922 u102 102),Z5509,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6184 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7106,(R u15 Z309 15)⟩,⟨Z1285,(R (R Z4940 u76 76) u86 86),Z1285,Z1285⟩,⟨(R u34 Z2138 34),(R (R Z5649 u48 48) u112 112),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3013,Z6320,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z531 15),(R Z4084 u76 76),(R (R Z7232 u82 82) u92 92),(R u15 Z531 15)⟩,⟨Z1470,(R Z5075 u86 86),Z1470,Z1470⟩,⟨Z2326,(R (R (R Z5813 u48 48) u102 102) u112 112),Z2326,Z2326⟩,⟨Z3202,Z6519,Z3202,Z3202⟩⟩,⟨⟨Z723,Z4466,(R (R Z7431 u92 92) u116 116),Z723⟩,⟨(R Z1628 u24 24),(R Z5341 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6071,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3327,Z6688,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3633,Z6990,(R u68 Z174 68)⟩,⟨Z1086,(R Z4789 u86 86),(R Z7731 u116 116),Z1086⟩,⟨(R u34 Z1941 34),Z5539,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2860,(R Z6216 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3848,Z7140,(R (R Z374 u4 4) u24 24)⟩,⟨Z1301,(R (R Z4972 u76 76) u106 106),Z1301,Z1301⟩,⟨(R u34 Z2154 34),(R (R Z5702 u48 48) u112 112),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3062 127),Z6408,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R Z4162 u106 106),(R Z7268 u82 82),Z618⟩,⟨Z1503,Z5114,Z1503,Z1503⟩,⟨Z2357,Z5854,Z2357,Z2357⟩,⟨Z3224,Z6586,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z747 79),Z4558,Z7488,(R u79 Z747 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2610 49),Z6096,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z6710,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3689,Z7032,(R u65 Z227 65)⟩,⟨Z1171,Z4849,Z7835,Z1171⟩,⟨(R u40 Z2031 40),(R (R Z5582 u48 48) u112 112),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u49 Z2932 49),(R Z6236 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,Z7169,(R u65 Z440 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R (R Z4998 u48 48) u76 76) u112 112),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2235,(R Z5737 u106 106),Z2235,Z2235⟩,⟨(R Z3118 u116 116),Z6448,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z685,(R Z4290 u86 86),(R Z7296 u83 83),Z685⟩,⟨Z1519,Z5147,Z1519,Z1519⟩,⟨Z2401,Z5903,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z6619 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4634 u48 48) u112 112),Z7625,(R u79 Z786 79)⟩,⟨Z1812,(R (R Z5389 u86 86) u102 102),Z1812,Z1812⟩,⟨(R u49 Z2713 49),Z6126,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3465,(R Z6904 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,Z6935,(R u65 Z26 65)⟩,⟨Z937,Z4706,(R Z7674 u92 92),Z937⟩,⟨Z1886,(R Z5447 u106 106),Z1886,Z1886⟩,⟨Z2775,(R Z6160 u116 116),Z2775,Z2775⟩⟩,⟨⟨Z272,Z3741,(R Z7067 u83 83),Z272⟩,⟨Z1257,(R (R Z4899 u48 48) u112 112),Z1257,Z1257⟩,⟨(R Z2107 u33 33),(R (R (R Z5621 u48 48) u102 102) u112 112),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2987,(R Z6290 u83 83),Z2987,Z2987⟩⟩,⟨⟨Z485,Z4032,(R (R Z7199 u82 82) u116 116),Z485⟩,⟨Z1404,(R (R Z5037 u76 76) u106 106),Z1404,Z1404⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5789 u102 102) u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3175,(R Z6491 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z711,(R (R Z4406 u48 48) u112 112),(R Z7391 u83 83),Z711⟩,⟨(R Z1552 u86 86),(R Z5328 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2531 113),Z6044,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z6671,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R Z6976 u92 92),(R u65 Z66 65)⟩,⟨Z1065,(R (R Z4742 u76 76) u102 102),Z7718,Z1065⟩,⟨(R u40 Z1928 40),(R Z5514 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z2826 63),(R Z6192 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,(R Z7112 u92 92),(R u15 Z318 15)⟩,⟨Z1289,(R (R Z4944 u76 76) u86 86),Z1289,Z1289⟩,⟨Z2142,(R (R Z5659 u48 48) u112 112),Z2142,Z2142⟩,⟨(R Z3017 u106 106),Z6331,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4100 u76 76),(R (R Z7236 u82 82) u92 92),(R u79 Z556 79)⟩,⟨Z1480,(R (R Z5081 u86 86) u106 106),Z1480,Z1480⟩,⟨Z2338,(R (R Z5828 u48 48) u112 112),Z2338,Z2338⟩,⟨Z3210,(R Z6524 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),(R Z4488 u106 106),Z7440,(R u15 Z731 15)⟩,⟨(R u88 Z1646 88),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2548 49),Z6080,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z6694,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3641,Z7007,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1096,(R (R Z4809 u48 48) u112 112),Z7789,Z1096⟩,⟨Z1977,Z5550,Z1977,Z1977⟩,⟨(R u40 Z2876 40),(R (R Z6222 u82 82) u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z3859,Z7148,(R u88 (R u68 Z391 68) 88)⟩,⟨Z1305,(R Z4978 u76 76),Z1305,Z1305⟩,⟨Z2191,(R Z5708 u102 102),Z2191,Z2191⟩,⟨Z3073,Z6426,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z632 15),Z4178,(R (R Z7280 u82 82) u116 116),(R u15 Z632 15)⟩,⟨Z1507,(R (R Z5123 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2367,(R (R Z5863 u48 48) u112 112),Z2367,Z2367⟩,⟨Z3228,(R Z6591 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4574 u48 48) u112 112),(R Z7576 u92 92),(R u79 Z751 79)⟩,⟨Z1783,(R (R Z5375 u86 86) u106 106),Z1783,Z1783⟩,⟨Z2655,(R Z6102 u82 82),Z2655,Z2655⟩,⟨Z3436,(R Z6885 u83 83),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3697,(R Z7038 u82 82),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4856,(R Z7841 u116 116),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2037 40),(R Z5589 u102 102),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2947 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R (R Z7173 u82 82) u83 83),(R u65 Z449 65)⟩,⟨Z1344,(R Z5007 u76 76),Z1344,Z1344⟩,⟨Z2240,(R (R Z5748 u48 48) u112 112),Z2240,Z2240⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6460 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z691,(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7330 u83 83),Z691⟩,⟨Z1525,(R (R Z5158 u102 102) u106 106),Z1525,Z1525⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5935,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6624,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z811,(R Z4654 u106 106),(R Z7631 u116 116),Z811⟩,⟨Z1817,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2731 113),Z6135,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,(R Z6909 u82 82),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35414 ok35414)
