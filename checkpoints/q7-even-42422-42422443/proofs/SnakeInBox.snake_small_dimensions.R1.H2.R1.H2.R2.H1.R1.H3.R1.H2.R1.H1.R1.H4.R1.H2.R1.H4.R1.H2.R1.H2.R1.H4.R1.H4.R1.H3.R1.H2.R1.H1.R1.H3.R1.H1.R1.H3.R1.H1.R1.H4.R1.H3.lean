import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s23584 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1117009268907638868) (lf 90119) (lf 90119)) (node (lf 59927477723179) (lf 123159664394326) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134471) (lf 8117459179931387346952) (lf 14430134471) (lf 14430134471)) (node (lf 2105583) (lf 8117459208518689669180) (lf 2105583) (lf 2105583))) (node (node (lf 13624254603) (lf 8265123215508996046876) (lf 13624254603) (lf 13624254603)) (node (lf 7852204053) (lf 882810540257738772) (lf 7852204053) (lf 7852204053)) (node (lf 12987084341976450695248) (lf 7674692292762348781588) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3424565)) (node (node (lf 14429905047) (lf 100067101294636) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 860290894866645042) (lf 8389107757) (lf 8389107757)) (node (lf 16040943787) (lf 107759387836452) (lf 16040943787) (lf 16040943787)) (lf 3506553)) (node (node (lf 794657) (lf 131953073193006) (lf 794657) (lf 794657)) (node (lf 61028197556295) (lf 9002677715489687502856) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 882803388063301680) (lf 16712130791) (lf 16712130791)) (lf 878301994572759086))) (node (node (node (lf 7158066364012550996100) (lf 6420223628153316507676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365704237196) (lf 8855446079352376918102) (lf 103365704237196) (lf 103365704237196)) (node (lf 67626206978131) (lf 891789696731217932) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056893) (lf 8117513256112264724548) (lf 1056893) (lf 1056893))) (node (node (lf 1171595) (lf 9150359772062875484200) (lf 1171595) (lf 1171595)) (node (lf 7010591510958326464662) (lf 12818186276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 1098959680724369428) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 10537361547) (lf 1080958476085690412) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 1004418177973239864) (lf 1564855) (lf 1564855)) (node (lf 16175194343) (lf 891803990382477350) (lf 16175194343) (lf 16175194343)) (lf 878297595318222876)) (node (node (lf 100616656707719) (lf 8855392018564662329398) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271052884099144) (lf 7231871349203642138632) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16712130805) (lf 990899676335603760) (lf 16712130805) (lf 16712130805)) (lf 927848737836482614))) (node (node (node (lf 1105927) (lf 8264925057125391384604) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 1004410478170505224) (lf 3288719401) (lf 3288719401)) (node (lf 53332555816989) (lf 801722100888141844) (lf 53332555816989) (lf 53332555816989)) (node (lf 3350935) (lf 9003002015344788996178) (lf 3350935) (lf 3350935))) (node (node (lf 13959790728) (lf 9150404808059149271080) (lf 13959790728) (lf 13959790728)) (node (lf 16711622825) (lf 12818677796) (lf 16711622825) (lf 16711622825)) (node (lf 7852564517) (lf 103358119936036) (lf 7852564517) (lf 7852564517)) (lf 3244369)) (node (node (lf 85837127663781805736280076) (lf 7896161321232462676012) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 945863686705791044) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 882796793678037030) (lf 1990771) (lf 1990771)) (lf 819747502097350696)) (node (node (lf 31338833158153) (lf 13825065032) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929188018558074372242) (lf 891787497708060680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980598971) (lf 7674674294856513683506) (lf 16980598971) (lf 16980598971)) (lf 1597512))) (node (node (node (lf 1188989884648439812) (lf 1134992876326420508) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8929061901273685835922) (lf 1004417075508805644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008927827197329564) (lf 882786895388868628) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490079)) (node (node (lf 10537312403) (lf 136350717116456) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 122606955888682) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16175128745) (lf 891813885987192868) (lf 16175128745) (lf 16175128745)) (lf 3514795)) (node (node (lf 270359) (lf 100067235512366) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 122609506025552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389566549) (lf 7305739408983605051434) (lf 8389566549) (lf 8389566549)) (lf 878297596391964716)) (node (node (lf 129205167038635) (lf 1117024657037197384) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916693) (lf 9002839845076273135624) (lf 14295916693) (lf 14295916693)) (node (lf 139105067049149) (lf 7748515317645549535288) (lf 139105067049149) (lf 139105067049149)) (lf 14631329882)))) (node (node (node (node (lf 1204357) (lf 1008923977362178134) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 138553095848026) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798001593970114710) (lf 8117504215927661133832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 8117504244514963456060) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 9150666010240467468316) (lf 13624369291) (lf 13624369291)) (node (lf 7852040213) (lf 1004417076045676564) (lf 7852040213) (lf 7852040213)) (node (lf 12987084341976450596896) (lf 7674728321559367811092) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3506487)) (node (node (lf 1237129) (lf 9150404810258172526636) (lf 1237129) (lf 1237129)) (node (lf 8389107741) (lf 1004418177570586674) (lf 8389107741) (lf 8389107741)) (node (lf 1126030764498567338) (lf 108858899480612) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375485)) (node (node (lf 1368227) (lf 9150548926545760272430) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 801715503818375176) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880247) (lf 936849882931986480) (lf 16577880247) (lf 16577880247)) (lf 13087653934))) (node (node (node (lf 4630585349) (lf 6420241642551826022428) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060971) (lf 9298276029010826690656) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510733439131) (lf 765688905688498188) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969249) (lf 7748542346939895201862) (lf 8657969249) (lf 8657969249))) (node (node (lf 11745222795) (lf 783718698971414568) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 122607894986788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 936839987327189028) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 14698111123) (lf 116559775957036) (lf 14698111123) (lf 14698111123)) (node (lf 8657510449) (lf 122607895412792) (lf 8657510449) (lf 8657510449)) (node (lf 16040943791) (lf 6789203551122010554406) (lf 16040943791) (lf 16040943791)) (lf 13087506460)) (node (node (lf 8486285992611741450374) (lf 9150593966940080570422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948559) (lf 747672312182259720) (lf 16174948559) (lf 16174948559)) (node (lf 16712114361) (lf 945864778902454320) (lf 16712114361) (lf 16712114361)) (lf 1080971125167358006))) (node (node (node (lf 9597689991) (lf 8264961085922410414108) (lf 9597689991) (lf 9597689991)) (node (lf 7583703081) (lf 860268902083624972) (lf 7583703081) (lf 7583703081)) (node (lf 68725987057749) (lf 891794094777729044) (lf 68725987057749) (lf 68725987057749)) (lf 3293449)) (node (node (lf 10134659219) (lf 927833887450136616) (lf 10134659219) (lf 10134659219)) (node (lf 11585104750433446281242) (lf 860285396503117862) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16443547845) (lf 114354578391076) (lf 16443547845) (lf 16443547845)) (lf 3490135)) (node (node (lf 103914386186381) (lf 9298113870836938735660) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940565910645915652) (lf 1098986074036666436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662547) (lf 8117504232420335550502) (lf 16443662547) (lf 16443662547)) (lf 11275624488)) (node (node (lf 12416524455) (lf 15033172040) (lf 12416524455) (lf 12416524455)) (node (lf 51132995625029) (lf 74774038839304) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250171) (lf 846774593728774194) (lf 16846250171) (lf 16846250171)) (lf 117660831105096))) (node (node (node (lf 1188989886728839172) (lf 119857237147676) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 7852204083) (lf 105013292859412) (lf 7852204083) (lf 7852204083)) (node (lf 1135030266232471708) (lf 6936777493816350752788) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3309861)) (node (node (lf 14295408773) (lf 9298167911833444024360) (lf 14295408773) (lf 14295408773)) (node (lf 1548349) (lf 105015977410608) (lf 1548349) (lf 1548349)) (node (lf 16711983273) (lf 882808885621522468) (lf 16711983273) (lf 16711983273)) (lf 3309933)) (node (node (lf 1269911) (lf 9150404811357684154414) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 122610311331932) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664461525) (lf 9002857878166480322602) (lf 139104664461525) (lf 139104664461525)) (lf 94568939323436)) (node (node (lf 8633913991695816810658) (lf 119860592590926) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832804037) (lf 8117414143935113560072) (lf 14832804037) (lf 14832804037)) (node (lf 1153060609606975708) (lf 7748524324844804292664) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 16644595832)))) (node (node (node (node (lf 1204359) (lf 1008926176385433690) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 136355548954736) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711950551) (lf 9003001974662858768392) (lf 16711950551) (lf 16711950551)) (node (lf 2023647) (lf 7453376426261984362564) (lf 2023647) (lf 2023647))) (node (node (lf 10537246859) (lf 6862963506918730334248) (lf 10537246859) (lf 10537246859)) (node (lf 11437512781245968695318) (lf 1004423673115541524) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1153045214564942032) (lf 7674737328758622568468) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440955)) (node (node (lf 1515669) (lf 7822257251347178405932) (lf 1515669) (lf 1515669)) (node (lf 139100905906333) (lf 1098983324385181746) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314407980) (lf 1098992666072973348) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539325)) (node (node (lf 88255274378863047984037892) (lf 12214403126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125297806) (lf 891787497707962376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150697582724241866934) (lf 891816085010481200) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981891932828155950))) (node (node (node (lf 4630814725) (lf 7822194192156302082076) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 105012487553032) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 76973062094860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050865) (lf 8117513257211776352326) (lf 17249050865) (lf 17249050865))) (node (node (lf 9597722761) (lf 7895990182247599030312) (lf 9597722761) (lf 9597722761)) (node (lf 8120639543) (lf 122608700391460) (lf 8120639543) (lf 8120639543)) (node (lf 1990819) (lf 846770192460890148) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 8043618171440365453450) (lf 131952938975276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253529661472) (lf 1004411581171810364) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 8855513644349823500462) (lf 7674674288259443916838) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1008913529384468508)) (node (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033618231379) (lf 7231889363602151653384) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039993) (lf 1098989367538040880) (lf 2039993) (lf 2039993)) (lf 102265520717882))) (node (node (node (lf 11208351879) (lf 8855274910680699322396) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 1004396184787566604) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103322218715) (lf 1098959680723779604) (lf 139103322218715) (lf 139103322218715)) (lf 3293453)) (node (node (lf 12013723795) (lf 1116985074618269736) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 105014769352746) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892551) (lf 846774590507466788) (lf 1892551) (lf 1892551)) (lf 3490139)) (node (node (lf 121506572181645) (lf 8265123224305089069100) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 1099000917913403462) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846315731) (lf 882798990016774186) (lf 16846315731) (lf 16846315731)) (lf 954870334661230632)) (node (node (lf 1400875) (lf 1117005965339246664) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 8117369107938839773192) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926889492541) (lf 9002893911361545863218) (lf 70926889492541) (lf 70926889492541)) (lf 131954482479176))) (node (node (node (lf 11342520453) (lf 138548935098396) (lf 11342520453) (lf 11342520453)) (node (lf 3422855189) (lf 105013292957716) (lf 3422855189) (lf 3422855189)) (node (lf 778327) (lf 801722104780570644) (lf 778327) (lf 778327)) (lf 3424553)) (node (node (lf 1237139) (lf 95669054717996) (lf 1237139) (lf 1237139)) (node (lf 8389107771) (lf 122609103093808) (lf 8389107771) (lf 8389107771)) (node (lf 131956832239784) (lf 945859281344233508) (lf 131956832239784) (lf 131956832239784)) (lf 3482023)) (node (node (lf 1237135) (lf 1008901980485648430) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 630578717038575624) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117027414004498644) (lf 7453376411968333201450) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 963864889196724268)) (node (node (lf 1417261) (lf 138552290541646) (lf 1417261) (lf 1417261)) (node (lf 14295802005) (lf 7453367386077380771848) (lf 14295802005) (lf 14295802005)) (node (lf 1139548161054572732) (lf 9002956965054864048184) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1008919577168183374)))) (node (node (node (node (lf 1335435) (lf 1117015865977405536) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 8855446074954330406990) (lf 103915460059277) (lf 103915460059277)) (node (lf 2040021) (lf 76969035464716) (lf 2040021) (lf 2040021)) (node (lf 9445859000902036996286) (lf 9002902928456405270596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11611119757) (lf 7822194198753371848744) (lf 11611119757) (lf 11611119757)) (node (lf 101717107859607) (lf 1099000914557960212) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 9002947938064399990804) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 3959660571) (lf 954857684640268332) (lf 3959660571) (lf 3959660571)) (node (lf 1135011022429847708) (lf 1004410481391730744) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584211023) (lf 134148204101668) (lf 7584211023) (lf 7584211023)) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 113261912113206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412361) (lf 74774038741000) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872528070710259515448) (lf 1098981670956531760) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014320159031342))) (node (node (node (lf 10000375941) (lf 9297933718055750565916) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 860285394489851912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 882782500026875916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1157563659344281824) (lf 1098987168515063878) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 9530605704) (lf 819747495990444072) (lf 9530605704) (lf 9530605704)) (node (lf 991289) (lf 115461539381284) (lf 991289) (lf 991289)) (node (lf 7852630117) (lf 93465736462372) (lf 7852630117) (lf 7852630117)) (lf 3440975)) (node (node (lf 51131384569877) (lf 7896134299634698403884) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 105015977803836) (lf 614467) (lf 614467)) (node (lf 13577380161132323012656) (lf 7453367402570055188518) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 1135014318951071772)) (node (node (lf 26940786663433) (lf 9150548933142830039098) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092909203) (lf 801715503818473480) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 1098999263142838320) (lf 8255135803) (lf 8255135803)) (lf 1008908582051905594))) (node (node (node (lf 13356032135) (lf 954848888547246108) (lf 13356032135) (lf 13356032135)) (node (lf 837769598262853778) (lf 860288693293219852) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103322218709) (lf 765693307761541140) (lf 139103322218709) (lf 139103322218709)) (lf 3440925)) (node (node (lf 14161436819) (lf 117659019165736) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 882810541734133802) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 97863783039012) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 990878240020267148) (lf 9150666019036560490540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 122609103372362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007157) (lf 93465736511530) (lf 2007157) (lf 2007157)) (lf 1008913530189774888)) (node (node (lf 90068884532266470469812234) (lf 1117010363385823304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 7453313342881852227592) (lf 64327672045589) (lf 64327672045589)) (node (lf 68726792364093) (lf 846777892263657528) (lf 68726792364093) (lf 68726792364093)) (lf 13825761358))) (node (node (node (lf 5033517067) (lf 9298113862040845713436) (lf 5033517067) (lf 5033517067)) (node (lf 4094107669) (lf 860288693830090772) (lf 4094107669) (lf 4094107669)) (node (lf 1827031) (lf 7674674278363839266836) (lf 1827031) (lf 1827031)) (lf 3359023)) (node (node (lf 12282159251) (lf 9150368781461153497132) (lf 12282159251) (lf 12282159251)) (node (lf 499757) (lf 134153237332016) (lf 499757) (lf 499757)) (node (lf 7315742795) (lf 891820483057057828) (lf 7315742795) (lf 7315742795)) (lf 3375481)) (node (node (lf 1826959) (lf 113261375242286) (lf 1826959) (lf 1826959)) (node (lf 1053962173196812426) (lf 6567707497755597504520) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147479) (lf 936842188229836842) (lf 8121147479) (lf 8121147479)) (lf 1080971124496269356)) (node (node (lf 59926672416811) (lf 131955623329876) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470204565) (lf 882780301003620360) (lf 134704470204565) (lf 134704470204565)) (node (lf 1056863) (lf 882808888305942588) (lf 1056863) (lf 1056863)) (lf 1135020368882270286))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135023667417153620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 123159932829786) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650899) (lf 891787500258377736) (lf 16577650899) (lf 16577650899)) (node (lf 2105567) (lf 891816087560699964) (lf 2105567) (lf 2105567))) (node (node (lf 11476787339) (lf 8855446047466539712540) (lf 11476787339) (lf 11476787339)) (node (lf 4093943829) (lf 1004410478975811604) (lf 4093943829) (lf 4093943829)) (node (lf 12986944728738600452128) (lf 846758101054357524) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359031)) (node (node (lf 12416376981) (lf 7822239236948668891180) (lf 12416376981) (lf 12416376981)) (node (lf 8389107741) (lf 882810542271004722) (lf 8389107741) (lf 8389107741)) (node (lf 16846250187) (lf 1098986069003108388) (lf 16846250187) (lf 16846250187)) (lf 3539321)) (node (node (lf 303139) (lf 136351119769646) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 747672307484622856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130775) (lf 1098976173398310960) (lf 16712130775) (lf 16712130775)) (lf 878304193596047406))) (node (node (node (lf 1089541) (lf 756690504137375772) (lf 1089541) (lf 1089541)) (node (lf 12617883788) (lf 9150593984532266614870) (lf 12617883788) (lf 12617883788)) (node (lf 67626206978123) (lf 936825693676011532) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034801) (lf 9002956971651933814852) (lf 8658034801) (lf 8658034801))) (node (node (lf 1171591) (lf 9297933724652820332584) (lf 1171591) (lf 1171591)) (node (lf 9076653869361651925158) (lf 105015306240036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 91262686642212) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 12550643867) (lf 1116987273641525292) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 990896933730746424) (lf 1564847) (lf 1564847)) (node (lf 16175194319) (lf 909818389160394790) (lf 16175194319) (lf 16175194319)) (lf 819744752848519196)) (node (node (lf 100617059360903) (lf 8265105215404137693238) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890756680) (lf 7453232278088559411208) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2040055) (lf 107759387836464) (lf 2040055) (lf 2040055)) (lf 981884785264377910))) (node (node (node (lf 2617319431) (lf 9150368772665060474908) (lf 2617319431) (lf 2617319431)) (node (lf 7583703087) (lf 1004423672310235144) (lf 7583703087) (lf 7583703087)) (node (lf 68725718605909) (lf 828743699055018004) (lf 68725718605909) (lf 68725718605909)) (lf 3178761)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (node (lf 136351858475176) (lf 14966161444) (lf 136351858475176) (lf 136351858475176)) (node (lf 6778560549) (lf 107756703318052) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 85837127663781805736230924) (lf 8265096202707324796972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953868501719538221060) (lf 1004418178778546244) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852679219) (lf 9002893904764476096550) (lf 7852679219) (lf 7852679219)) (lf 878301994170105896)) (node (node (lf 31339370061833) (lf 14227767368) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206032956583854226) (lf 909801896485978120) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315739) (lf 828760195219259442) (lf 16846315739) (lf 16846315739)) (lf 113262784528456))) (node (node (node (lf 9740205152082650513412) (lf 113260167282716) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094107699) (lf 1004418175020449804) (lf 4094107699) (lf 4094107699)) (node (lf 9298167940976811344028) (lf 945837291111579668) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178789)) (node (node (lf 14295408787) (lf 138549740404776) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 105015306240048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711999657) (lf 936849882931986468) (lf 16711999657) (lf 16711999657)) (lf 3539297)) (node (node (lf 221207) (lf 7822239238048180518958) (lf 221207) (lf 221207)) (node (lf 1035945575395639430) (lf 1004423677276291154) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 112434676557187077582389332) (lf 828755797172748330) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 819749701120606252)) (node (node (lf 102816082649227) (lf 1135039055815114824) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206611) (lf 7231970428395444469768) (lf 134705007206611) (lf 134705007206611)) (node (lf 141304224719037) (lf 8117450199120411656248) (lf 141304224719037) (lf 141304224719037)) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 1080981571400237142) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 131956428636256) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101255893) (lf 9002947931467330224136) (lf 15101255893) (lf 15101255893)) (node (lf 2056415) (lf 936852083834486844) (lf 2056415) (lf 2056415))) (node (node (lf 13624500363) (lf 9298275991627431346204) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950966112276) (lf 945860935041040404) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 15101305041) (lf 7748515297854340235284) (lf 15101305041) (lf 15101305041)) (lf 3522871)) (node (node (lf 1515671) (lf 9297978762848117375020) (lf 1515671) (lf 1515671)) (node (lf 103916399599773) (lf 990896933328093234) (lf 103916399599773) (lf 103916399599773)) (node (lf 68727060930605) (lf 1098987168514752548) (lf 68727060930605) (lf 68727060930605)) (lf 3391869)) (node (node (lf 1400995) (lf 8855446057362144362542) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 828737101985251336) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781975) (lf 101162317971504) (lf 16577781975) (lf 16577781975)) (lf 927848737299611694))) (node (node (node (lf 2483134469) (lf 6862963500321660567580) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 9298276037806919712880) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733373595) (lf 765688909715030028) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056881) (lf 9002920943954426413126) (lf 1056881) (lf 1056881))) (node (node (lf 11745222791) (lf 95668786282536) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 105015977410596) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 91266713174052) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 12550627467) (lf 117659287601196) (lf 12550627467) (lf 12550627467)) (node (lf 1441184869865881632) (lf 1098983324787834936) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16040911055) (lf 6936777503711955402790) (lf 16040911055) (lf 16040911055)) (lf 927831143905607708)) (node (node (lf 8486322021408760414342) (lf 9298276005921082507318) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16175079633) (lf 9002758780282980319240) (lf 16175079633) (lf 16175079633)) (node (lf 16712114361) (lf 108858899480624) (lf 16712114361) (lf 16712114361)) (lf 1116999922186387510))) (node (node (node (lf 10134560903) (lf 9150404801462079504412) (lf 10134560903) (lf 10134560903)) (node (lf 11216124826914795126824) (lf 1004384090159480844) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332555767837) (lf 936830091722522644) (lf 53332555767837) (lf 53332555767837)) (lf 3326217)) (node (node (lf 10403094675) (lf 954855485617012776) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446215706) (lf 860288695038050342) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6912794663) (lf 7248150564) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 121506572230797) (lf 8265105209906579554348) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554259650) (lf 1099000917779185732) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443662515) (lf 9002956955159259398182) (lf 16443662515) (lf 16443662515)) (lf 13087604776)) (node (node (lf 11342766217) (lf 16107044936) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045651) (lf 1098953083654111240) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846119099) (lf 9002857882564526833714) (lf 16846119099) (lf 16846119099)) (lf 119859854393416))) (node (node (node (lf 1122439) (lf 123155772080156) (lf 1122439) (lf 1122439)) (node (lf 4094058533) (lf 122605478903828) (lf 4094058533) (lf 4094058533)) (node (lf 1826911) (lf 7231925398996240449556) (lf 1826911) (lf 1826911)) (lf 3326245)) (node (node (lf 954848892909928580) (lf 6715398563727063498796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499771) (lf 103360468844592) (lf 499771) (lf 499771)) (node (lf 16712081577) (lf 891816085010481188) (lf 16712081577) (lf 16712081577)) (lf 3342701)) (node (node (lf 1269903) (lf 102266258800686) (lf 1269903) (lf 1269903)) (node (lf 44535120453641) (lf 1098999268176199772) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298276040563618513108) (lf 7305793452179133595690) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107213927022636)) (node (node (lf 8633859947400709554314) (lf 123159127523406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443482325) (lf 846751503984590856) (lf 16443482325) (lf 16443482325)) (node (lf 1153060609606975676) (lf 8117459206319666413624) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 1080983770423492698) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 138554572243056) (lf 59927477723173) (lf 59927477723173)) (node (lf 1843415) (lf 666609713080860684) (lf 1843415) (lf 1843415)) (node (lf 2023615) (lf 7748524331441874059332) (lf 2023615) (lf 2023615))) (node (node (lf 11610988683) (lf 774711499716657192) (lf 11610988683) (lf 11610988683)) (node (lf 11437512781245968597014) (lf 105013293449236) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 876645) (lf 7748524305053594992660) (lf 876645) (lf 876645)) (lf 3522875)) (node (node (lf 1515657) (lf 9150422824656682041388) (lf 1515657) (lf 1515657)) (node (lf 103916332482716) (lf 1099000916571226162) (lf 103916332482716) (lf 103916332482716)) (node (lf 13429788191944845590572) (lf 1098993765584617508) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359103)) (node (node (lf 1368103) (lf 954863182198407222) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 909801896485879816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2039929) (lf 936852081955274800) (lf 2039929) (lf 2039929)) (lf 1008913530592428078))) (node (node (node (lf 9463472261) (lf 7895981168451274506268) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 122604673597448) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 7231952416195958210572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050849) (lf 9002956972751445442630) (lf 17249050849) (lf 17249050849))) (node (node (lf 14026924173) (lf 8264925063722461151272) (lf 14026924173) (lf 14026924173)) (node (lf 3825655849) (lf 108864469516324) (lf 3825655849) (lf 3825655849)) (node (lf 1597603) (lf 882798990016725028) (lf 1597603) (lf 1597603)) (lf 3227975)) (node (node (lf 1286173) (lf 136350985551916) (lf 1286173) (lf 1286173)) (node (lf 1441222253261226016) (lf 1004413780195098684) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1974385) (lf 9002839861568947552294) (lf 1974385) (lf 1974385)) (lf 1080971123422527516)) (node (node (lf 31338833174565) (lf 8265069188806141919290) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410819158163) (lf 7674611221371986198536) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 114356457701424) (lf 2056315) (lf 2056315)) (lf 107214866546746))) (node (node (node (lf 13355835527) (lf 9297996768450533867548) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 105012756086796) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890977949) (lf 7231871355800711905300) (lf 123709890977949) (lf 123709890977949)) (lf 3326221)) (node (node (lf 14161207443) (lf 1134999473396187176) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 860285396771553322) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892519) (lf 882803388063301668) (lf 1892519) (lf 1892519)) (lf 3539291)) (node (node (lf 121508719730837) (lf 8855446056262632734764) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276495052932) (lf 1004417079669555274) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846315699) (lf 891806189405732906) (lf 16846315699) (lf 16846315699)) (lf 963862690173468712)) (node (node (lf 32438747504683) (lf 1008922871206674504) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158293) (lf 9002812823478508863496) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366109) (lf 9002902918560800620594) (lf 68727329366109) (lf 68727329366109)) (lf 136350381572168))) (node (node (node (lf 1384585) (lf 8265069172313467502620) (lf 1384585) (lf 1384585)) (node (lf 7852154917) (lf 122605479002132) (lf 7852154917) (lf 7852154917)) (node (lf 778319) (lf 9002812830075578630164) (lf 778319) (lf 778319)) (lf 3457321)) (node (node (lf 1237127) (lf 7822203208151649861676) (lf 1237127) (lf 1237127)) (node (lf 4094124061) (lf 122609640030256) (lf 4094124061) (lf 4094124061)) (node (lf 136354878750888) (lf 990895278289027108) (lf 136354878750888) (lf 136354878750888)) (lf 3506545)) (node (node (lf 1564823) (lf 1080959575597318190) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 6789032397843495747592) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135041812513980628) (lf 7674737340853250474026) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 981879287706239020)) (node (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443416725) (lf 7674728314962298044424) (lf 16443416725) (lf 16443416725)) (node (lf 1153060609204125884) (lf 7305793462074738245692) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 1008919579315667022)))) (node (node (node (node (lf 1597579) (lf 1135030264486920288) (lf 1597579) (lf 1597579)) (node (lf 103365704237196) (lf 9150593980134220103758) (lf 103365704237196) (lf 103365704237196)) (node (lf 2040033) (lf 801717702841630732) (lf 2040033) (lf 2040033)) (node (lf 2105473) (lf 9002920942854914785348) (lf 2105473) (lf 2105473))) (node (node (lf 774704907278172292) (lf 7895981175048344272936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 105014500835364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 8117513229723985657876) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 6107144219) (lf 963864884029227052) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429847708) (lf 891817741928415288) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584210991) (lf 765703199339659302) (lf 7584210991) (lf 7584210991)) (lf 3506559)) (node (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434569) (lf 1098953083654012936) (lf 62127843434569) (lf 62127843434569)) (node (lf 1693419988264583224) (lf 891820483057057840) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 100066497462326))) (node (node (node (lf 13221601413) (lf 6862972507520915324956) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 860288693024784392) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 891789699281633292) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 9002947967751213940810) (lf 3162371) (lf 3162371))) (node (node (lf 114358739894408) (lf 100066832859176) (lf 114358739894408) (lf 114358739894408)) (node (lf 8120639529) (lf 122609640030244) (lf 8120639529) (lf 8120639529)) (node (lf 7315693637) (lf 1098971775351734308) (lf 7315693637) (lf 7315693637)) (lf 3457359)) (node (node (lf 51131384569869) (lf 8265069181109560524844) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 122608163848252) (lf 1614019) (lf 1614019)) (node (lf 16175194321) (lf 7674728331454972461094) (lf 16175194321) (lf 16175194321)) (lf 774711505823563816)) (node (node (lf 31338833174537) (lf 9150566947541339553850) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361344659) (lf 828737101985349640) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599027) (lf 134148204101680) (lf 16980599027) (lf 16980599027)) (lf 1008913531397734458))) (node (node (node (lf 7305658333200028598407) (lf 1008892084880998428) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620322978) (lf 1004403881369075724) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103322218653) (lf 801722100888240148) (lf 139103322218653) (lf 139103322218653)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 119858042454056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 1004413778987139114) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781927) (lf 1098976173398310948) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 990895282651873428) (lf 9298239971626505338924) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 118211393151111) (lf 1099000918181838922) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727597867093) (lf 6789203553321033809962) (lf 68727597867093) (lf 68727597867093)) (lf 1080971124227833896)) (node (node (lf 102816082665643) (lf 1080987063388209224) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 7674674271766769500168) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658288700) (lf 9002857885863061717048) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 13826023502))) (node (node (node (lf 9597722763) (lf 8265105201110486532124) (lf 9597722763) (lf 9597722763)) (node (lf 7852236857) (lf 1004403881905946644) (lf 7852236857) (lf 7852236857)) (node (lf 1827023) (lf 7748461254658811691028) (lf 1827023) (lf 1827023)) (lf 3408175)) (node (node (lf 14429642899) (lf 9297942734051098345516) (lf 14429642899) (lf 14429642899)) (node (lf 499741) (lf 134155384815664) (lf 499741) (lf 499741)) (node (lf 7315742763) (lf 936856480001851428) (lf 7315742763) (lf 7315742763)) (lf 3408249)) (node (node (lf 999903581216882830) (lf 116559910174766) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 8634058124478159274122) (lf 7231790284410349322248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 1098971775352274986) (lf 8121147447) (lf 8121147447)) (lf 1116987276527599660)) (node (node (lf 33538124898341) (lf 136353669906516) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002017000365523092) (lf 9002893888271801679880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093889000144529899614) (lf 9002893916859104002108) (lf 14093889000144529899614) (lf 14093889000144529899614)) (lf 963886881576763476))))) (node (node (node (node (node (lf 1106053) (lf 981902379597906006) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 131956025983066) (lf 33538393350181) (lf 33538393350181)) (node (lf 16577650887) (lf 9002902895471056437256) (lf 16577650887) (lf 16577650887)) (node (lf 2105535) (lf 9002902924058358759484) (lf 2105535) (lf 2105535))) (node (node (lf 13624270987) (lf 9150593952646429409308) (lf 13624270987) (lf 13624270987)) (node (lf 7852236837) (lf 1004411578487455764) (lf 7852236837) (lf 7852236837)) (node (lf 12987084341976450695200) (lf 9002857866071852417044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408183)) (node (node (lf 1237141) (lf 7896026213243641315372) (lf 1237141) (lf 1237141)) (node (lf 4094009373) (lf 891817741525762098) (lf 4094009373) (lf 4094009373)) (node (lf 16846250155) (lf 936857579513495588) (lf 16846250155) (lf 16846250155)) (lf 3187075)) (node (node (lf 319523) (lf 138550143057966) (lf 319523) (lf 319523)) (node (lf 114912858300615) (lf 765686706262540296) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130743) (lf 882806686598234160) (lf 16712130743) (lf 16712130743)) (lf 107214061240366))) (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 8855446081551400173658) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 76973061996556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034785) (lf 9003002007648207601732) (lf 8658034785) (lf 8658034785))) (node (node (lf 1433743) (lf 6715398561528040243240) (lf 1433743) (lf 1433743)) (node (lf 9076653869361651925142) (lf 122607492284452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 828753594659684388) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 14698127515) (lf 1135001672419442732) (lf 14698127515) (lf 14698127515)) (node (lf 4094107697) (lf 1004423675531460664) (lf 4094107697) (lf 4094107697)) (node (lf 16175194287) (lf 936839987327270950) (lf 16175194287) (lf 16175194287)) (lf 89620667236380)) (node (node (lf 6715398561535624495238) (lf 9150566945342316298294) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 132506252353743) (lf 7674593206973476683784) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130745) (lf 1098986069003108400) (lf 16712130745) (lf 16712130745)) (lf 1008906383028650038))) (node (node (node (lf 4764803079) (lf 819740898920677404) (lf 4764803079) (lf 4764803079)) (node (lf 3288703017) (lf 1098983321566609416) (lf 3288703017) (lf 3288703017)) (node (lf 51133398294557) (lf 846758097832935444) (lf 51133398294557) (lf 51133398294557)) (lf 3211529)) (node (node (lf 3422724115) (lf 8264979106917989695528) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 134153237332004) (lf 1531963) (lf 1531963)) (node (lf 2007269) (lf 108856349163556) (lf 2007269) (lf 2007269)) (lf 3408215)) (node (node (lf 86322065875085) (lf 8855392013067104190508) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940559313576148996) (lf 1004423676336767044) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577896691) (lf 891803992932794406) (lf 16577896691) (lf 16577896691)) (lf 92369916067880)) (node (node (lf 10920724719606218145828) (lf 14362001480) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8929206034056095482002) (lf 936823494652854280) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 9002839868166017318962) (lf 16846315707) (lf 16846315707)) (lf 116559171977288))) (node (node (node (lf 9740205152082650513412) (lf 116558702215196) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825623077) (lf 1004423672578670604) (lf 3825623077) (lf 3825623077)) (node (lf 1135030266232520860) (lf 990873288056373268) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3195173)) (node (node (lf 10537312389) (lf 9150539916047970631720) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 105015708942384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712081637) (lf 101162317971492) (lf 16712081637) (lf 16712081637)) (lf 3342691)) (node (node (lf 188431) (lf 7896026214343152943150) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 122609640243282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104664576213) (lf 9002839863767970807850) (lf 139104664576213) (lf 139104664576213)) (lf 878301994438541356)) (node (node (lf 129205167055019) (lf 1135043453861691464) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785941) (lf 7305757404690416893960) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224522429) (lf 9002893914660080746552) (lf 141304224522429) (lf 141304224522429)) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 1117010368419266646) (lf 1597573) (lf 1597573)) (node (lf 59927477755949) (lf 136354475212896) (lf 59927477755949) (lf 59927477755949)) (node (lf 16711868629) (lf 8117513223126915891208) (lf 16711868629) (lf 16711868629)) (node (lf 2056383) (lf 9002947960054632546364) (lf 2056383) (lf 2056383))) (node (node (lf 1155085) (lf 6420241649148895789096) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1004418175557320724) (lf 1499191) (lf 1499191)) (node (lf 17248821469) (lf 8117450179329202356244) (lf 17248821469) (lf 17248821469)) (lf 3359035)) (node (node (lf 12416360585) (lf 837764093523214380) (lf 12416360585) (lf 12416360585)) (node (lf 139100906021037) (lf 1004423675128807474) (lf 139100906021037) (lf 139100906021037)) (node (lf 110016824881924623630630956) (lf 990906273405468708) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3416479)) (node (node (lf 1466531) (lf 9150593962542034059310) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297862) (lf 846751500763168776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 1098979471933243440) (lf 16577781943) (lf 16577781943)) (lf 954870335063883822))) (node (node (node (lf 4630618117) (lf 774704902646890524) (lf 4630618117) (lf 4630618117)) (node (lf 11142328842871013457934) (lf 860268901815189512) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 138003542139035) (lf 846753699786522636) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056865) (lf 7748569368537659473990) (lf 1056865) (lf 1056865))) (node (node (lf 13892706439) (lf 7600842277067709333544) (lf 13892706439) (lf 13892706439)) (node (lf 466999) (lf 122608163455012) (lf 466999) (lf 466999)) (node (lf 1925283) (lf 93461709930532) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 14698111115) (lf 119858310889516) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253529727024) (lf 1099000916973879352) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16040911023) (lf 7231952430489609371686) (lf 16040911023) (lf 16040911023)) (lf 927848736091652124)) (node (node (lf 8486322024707295297670) (lf 12482838586) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429430990) (lf 765686706665242632) (lf 131956429430990) (lf 131956429430990)) (node (lf 2105593) (lf 1098987168514752560) (lf 2105593) (lf 2105593)) (lf 1135007172595253302))) (node (node (node (lf 11208302727) (lf 837755297430192156) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 105012755988492) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 945837291111481364) (lf 68725987057693) (lf 68725987057693)) (lf 3178765)) (node (node (lf 12013707411) (lf 1008898681950765096) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 1004423674323501094) (lf 103916399648939) (lf 103916399648939)) (node (lf 1958119) (lf 134148203610148) (lf 1958119) (lf 1958119)) (lf 3391835)) (node (node (lf 121508719730843) (lf 9150548925446248644652) (lf 121508719730843) (lf 121508719730843)) (node (lf 116561454579844) (lf 1004423676470984774) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577880275) (lf 828755793683021866) (lf 16577880275) (lf 16577880275)) (lf 927833893154439208)) (node (node (lf 12416524425) (lf 16643981384) (lf 12416524425) (lf 12416524425)) (node (lf 51132995624981) (lf 6789203534629336137736) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298289549712696230074) (lf 7305793456577180106802) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 123156241842248))) (node (node (node (lf 11342520455) (lf 131951865233436) (lf 11342520455) (lf 11342520455)) (node (lf 4094058517) (lf 860278798225293332) (lf 4094058517) (lf 4094058517)) (node (lf 794719) (lf 7305712375291212873748) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 1237015) (lf 6862972516317008347180) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 107764957872176) (lf 4094124077) (lf 4094124077)) (node (lf 136355549855972) (lf 909830483788398628) (lf 136355549855972) (lf 136355549855972)) (lf 3441009)) (node (node (lf 1564827) (lf 11677532206) (lf 1564827) (lf 1564827)) (node (lf 44535120437257) (lf 1099000919389798492) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135043461982863588) (lf 7674728333653995716650) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 11544059948)) (node (node (lf 8633913990596238000266) (lf 131955220676686) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832803989) (lf 9002857859474782650376) (lf 14832803989) (lf 14832803989)) (node (lf 9445872513900345000124) (lf 9002902921859335503928) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 954876383787122766)))) (node (node (node (node (lf 1597575) (lf 1135026965952036954) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 138555109113976) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040023) (lf 666609713886167052) (lf 2040023) (lf 2040023)) (node (lf 1958111) (lf 8117459212916736180292) (lf 1958111) (lf 1958111))) (node (node (lf 10537246853) (lf 94569274638376) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 122605479493652) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 9002902902068126203924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 101165137297544) (lf 11543314476) (lf 101165137297544) (lf 101165137297544)) (node (lf 138551150198956) (lf 1004406083345154104) (lf 138551150198956) (lf 138551150198956)) (node (lf 13429788193594314358828) (lf 120953527566372) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3383707)) (node (node (lf 30239724216359) (lf 1008906378532159542) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 936823494652755976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1693423836756623476) (lf 990895278289027120) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1080971124630487086))) (node (node (node (lf 10000343173) (lf 8264916049926136627228) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 860280996443275272) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 7305739392490930634764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 990900776921169990) (lf 17249018097) (lf 17249018097))) (node (node (lf 14026924169) (lf 8855220874082240544808) (lf 14026924169) (lf 14026924169)) (node (lf 8120639543) (lf 122608834625572) (lf 8120639543) (lf 8120639543)) (node (lf 8929278100447367282850) (lf 891806189405683748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195211)) (node (node (lf 33537050976269) (lf 138550008840236) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 1004418178241675324) (lf 565315) (lf 565315)) (node (lf 70926084186161) (lf 846767996659007526) (lf 70926084186161) (lf 70926084186161)) (lf 1116999920441557020)) (node (node (lf 22542605918217) (lf 9150512904345811009594) (lf 22542605918217) (lf 22542605918217)) (node (lf 133604958691475) (lf 765686710691774472) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389615707) (lf 1098992666072973360) (lf 8389615707) (lf 8389615707)) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 10469572636) (lf 11208417415) (lf 11208417415)) (node (lf 133602945163411) (lf 860285394758287372) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766869) (lf 7748380189865518874644) (lf 139103053766869) (lf 139103053766869)) (lf 3375389)) (node (node (lf 12013756563) (lf 113260972589096) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 860288695306485802) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911047) (lf 891810587452260388) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 121508719730829) (lf 9150593961442522431532) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 1004418179181199434) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 909820588183650346) (lf 16309182643) (lf 16309182643)) (lf 963877533915988008)) (node (node (lf 90068884532267570048622626) (lf 1117009263874179144) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327672045637) (lf 7231952413996934955016) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366077) (lf 9002947954557074407474) (lf 68727329366077) (lf 68727329366077)) (lf 136352529055816))) (node (node (node (lf 2885787659) (lf 8855364982673246896156) (lf 2885787659) (lf 2885787659)) (node (lf 7852154901) (lf 860285395295158292) (lf 7852154901) (lf 7852154901)) (node (lf 1843423) (lf 6936804515414115024916) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 1499287) (lf 8264925065921484406828) (lf 1499287) (lf 1499287)) (node (lf 8389107771) (lf 122610311200816) (lf 8389107771) (lf 8389107771)) (node (lf 136355549855912) (lf 103361341259812) (lf 136355549855912) (lf 136355549855912)) (lf 3309941)) (node (node (lf 1826967) (lf 1116988373153153070) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 630578721870413832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135043461982748884) (lf 891806191956049962) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 1008900885470511148)) (node (node (lf 33538393350187) (lf 119860995244116) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330671253) (lf 7748515291257270468616) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056891) (lf 7674728343549600366652) (lf 1056891) (lf 1056891)) (lf 1080977173353726030)))) (node (node (node (node (lf 1335443) (lf 1135039060579942512) (lf 1335443) (lf 1335443)) (node (lf 12617883818) (lf 8855401042256591503444) (lf 12617883818) (lf 12617883818)) (node (lf 136354475983060) (lf 846753699786424332) (lf 136354475983060) (lf 136354475983060)) (node (lf 8658067577) (lf 936856481880997956) (lf 8658067577) (lf 8658067577))) (node (node (lf 1171471) (lf 8264916056523206393896) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 105014769303588) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 9002956945263654748180) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 6107389979) (lf 981879282807144492) (lf 6107389979) (lf 6107389979)) (node (lf 138551150084252) (lf 909832140437930040) (lf 138551150084252) (lf 138551150084252)) (node (lf 7449731119) (lf 828753594659766310) (lf 7449731119) (lf 7449731119)) (lf 3539327)) (node (node (lf 96218610196615) (lf 136351656640566) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 747672308155727880) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693423836756623416) (lf 936856480001851440) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 107214598111286))) (node (node (node (lf 13221666949) (lf 783712101901647900) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 1004403881100640264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555817045) (lf 936825695555420172) (lf 53332555817045) (lf 53332555817045)) (node (lf 3187075) (lf 9003002010946742485066) (lf 3187075) (lf 3187075))) (node (node (lf 13959807116) (lf 7896026211044618059816) (lf 13959807116) (lf 13959807116)) (node (lf 12416639145) (lf 120959097602084) (lf 12416639145) (lf 12416639145)) (node (lf 7315693605) (lf 97859890708516) (lf 7315693605) (lf 7315693605)) (lf 3490127)) (node (node (lf 85835946946058649289785356) (lf 9150512896649229615148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1099000917242314812) (lf 1630403) (lf 1630403)) (node (lf 17248952529) (lf 7748515307749944885286) (lf 17248952529) (lf 17248952529)) (lf 878296496611885096)) (node (node (lf 31339370061861) (lf 8855446063959214129210) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056162730178) (lf 846751500763267080) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599019) (lf 6936804531906789441586) (lf 16980599019) (lf 16980599019)) (lf 1080971125435793466))) (node (node (node (lf 1122313) (lf 1080949679992668188) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 882810539720867852) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053717661) (lf 828743699055116308) (lf 139103053717661) (lf 139103053717661)) (lf 3522845)) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (node (lf 138001260044443) (lf 1004418177033715754) (lf 138001260044443) (lf 138001260044443)) (node (lf 15503777959) (lf 846777889042399268) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 990895282651873420) (lf 9298276000423524368428) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035945575865442498) (lf 1004418179583852624) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389599349) (lf 6936777505910978658346) (lf 8389599349) (lf 8389599349)) (lf 1116999921246863400)) (node (node (lf 96218878664843) (lf 1117015860944044104) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832804051) (lf 7748461248061741924360) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792886373586534460) (lf 7305793459875714990136) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 14228676692))) (node (node (node (lf 10403029131) (lf 9150548916650155622428) (lf 10403029131) (lf 10403029131)) (node (lf 3825508373) (lf 860290892853379092) (lf 3825508373) (lf 3825508373)) (node (lf 1843297) (lf 828743702544842772) (lf 1843297) (lf 1843297)) (lf 3440943)) (node (node (lf 12282159239) (lf 6863008545114027376684) (lf 12282159239) (lf 12282159239)) (node (lf 1024061) (lf 860288695843356722) (lf 1024061) (lf 1024061)) (node (lf 7181262891) (lf 945863679390810148) (lf 7181262891) (lf 7181262891)) (lf 3424633)) (node (node (lf 270365) (lf 117659421818926) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 7674512142180183867400) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 828760191729549360) (lf 7986667575) (lf 7986667575)) (lf 1116999921515298860)) (node (node (lf 24741897609229) (lf 138552693194836) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 7453376393276635529224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105595) (lf 7674737350748855124028) (lf 2105595) (lf 2105595)) (lf 1008922877850550356))))) (node (node (node (node (node (lf 1138821) (lf 1008923975214694486) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 136354072559706) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036119) (lf 909801898767892488) (lf 14430036119) (lf 14430036119)) (node (lf 2056439) (lf 909830486070214716) (lf 2056439) (lf 2056439))) (node (node (lf 11476885643) (lf 9298167905236374257692) (lf 11476885643) (lf 11476885643)) (node (lf 7852236821) (lf 1004413777510744084) (lf 7852236821) (lf 7852236821)) (node (lf 106390194929471084095471648) (lf 7305793440084505690132) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424567)) (node (node (lf 12416376969) (lf 8264961094718503436332) (lf 12416376969) (lf 12416376969)) (node (lf 8389107757) (lf 1004413779524010034) (lf 8389107757) (lf 8389107757)) (node (lf 15772246187) (lf 945864778902454308) (lf 15772246187) (lf 15772246187)) (lf 3219847)) (node (node (lf 352291) (lf 9150512897748741242926) (lf 352291) (lf 352291)) (node (lf 131405666967755) (lf 74770012209160) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880279) (lf 891813885987192880) (lf 16577880279) (lf 16577880279)) (lf 11678277678))) (node (node (node (lf 2483101701) (lf 7822176177757792567324) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 9150666047623862812768) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139091) (lf 1098955282677268492) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 1098986069003436100) (lf 1056889) (lf 1056889))) (node (node (lf 1695887) (lf 6862972514117985091624) (lf 1695887) (lf 1695887)) (node (lf 9076653869361651826838) (lf 105015708942372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 846767993437601828) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 12550627475) (lf 113261241024556) (lf 12550627475) (lf 12550627475)) (node (lf 3825606689) (lf 105015709368376) (lf 3825606689) (lf 3825606689)) (node (lf 16040943823) (lf 91266713255974) (lf 16040943823) (lf 16040943823)) (lf 107212853280796)) (node (node (lf 8486322024707362447522) (lf 8855446061760190873654) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15101206735) (lf 8117315064743311228936) (lf 15101206735) (lf 15101206735)) (node (lf 2040053) (lf 936857579513495600) (lf 2040053) (lf 2040053)) (lf 1008913531129298998))) (node (node (node (lf 4765048839) (lf 7600878299267658596380) (lf 4765048839) (lf 4765048839)) (node (lf 7583703085) (lf 1099000913752653832) (lf 7583703085) (lf 7583703085)) (node (lf 68725718605853) (lf 882786895388770324) (lf 68725718605853) (lf 68725718605853)) (lf 3227913)) (node (node (lf 5570207763) (lf 11274879016) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 134155384815652) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876165) (lf 111055640854564) (lf 1876165) (lf 1876165)) (lf 3424599)) (node (node (lf 103914386186389) (lf 9150539918246993887276) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681115941660810297348) (lf 107764958199876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846332147) (lf 9002902911963730853926) (lf 16846332147) (lf 16846332147)) (lf 107213658587176)) (node (node (lf 10920724719606218145800) (lf 14630469704) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1744981) (lf 945830694041813000) (lf 1744981) (lf 1744981)) (node (lf 16846250203) (lf 7674692309255023198258) (lf 16846250203) (lf 16846250203)) (lf 116561319460936))) (node (node (node (lf 1188989886728839174) (lf 117658213859356) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3825623061) (lf 122604942622732) (lf 3825623061) (lf 3825623061)) (node (lf 1135028616763703452) (lf 1098959680723877908) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3227941)) (node (node (lf 14295474325) (lf 9150593959243499175976) (lf 14295474325) (lf 14295474325)) (node (lf 9224227823600260169882) (lf 122607894986800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175112361) (lf 1098979471933243428) (lf 16175112361) (lf 16175112361)) (lf 3244397)) (node (node (lf 10551960966120767406094) (lf 8264961095818015064110) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 44535120453701) (lf 1099000918718709842) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104933028053) (lf 846770195682263082) (lf 139104933028053) (lf 139104933028053)) (lf 837764099630121004)) (node (node (lf 6862972516324592599178) (lf 116562057658446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704470319253) (lf 7674692286165279014920) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664395965) (lf 7674737348549831868472) (lf 139104664395965) (lf 139104664395965)) (lf 16107724912)))) (node (node (node (node (lf 1138823) (lf 1135024766928781398) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 138553498501216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761493) (lf 9002956938666584981512) (lf 1761493) (lf 1761493)) (node (lf 2023663) (lf 1098981670956924988) (lf 2023663) (lf 2023663))) (node (node (lf 1206988890263601156) (lf 6715389554328785485864) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 31339772796967) (lf 990896931314827284) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248821457) (lf 9002893894868871446548) (lf 17248821457) (lf 17248821457)) (lf 3391803)) (node (node (lf 1220745) (lf 102266124582956) (lf 1220745) (lf 1220745)) (node (lf 139100906021021) (lf 105015306715186) (lf 139100906021021) (lf 139100906021021)) (node (lf 13429734148749317144620) (lf 114356457701412) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3441021)) (node (node (lf 3020234789) (lf 9150422830154240180278) (lf 3020234789) (lf 3020234789)) (node (lf 8191291231262545068174) (lf 882780298319003656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577650871) (lf 882808885621522480) (lf 16577650871) (lf 16577650871)) (lf 963877534318641198))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (node (lf 11142328842871013425166) (lf 1004384089891045384) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 138003407855771) (lf 990868890009862156) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050873) (lf 9002947965552190685254) (lf 17249050873) (lf 17249050873))) (node (node (lf 13892968591) (lf 7822203205952626606120) (lf 13892968591) (lf 13892968591)) (node (lf 3825655849) (lf 107764957872164) (lf 3825655849) (lf 3825655849)) (node (lf 1990851) (lf 828755793682972708) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 14698373275) (lf 123156845821996) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253529727008) (lf 882810542942093372) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040714415) (lf 7305739406784581795878) (lf 16040714415) (lf 16040714415)) (lf 963877533110681628)) (node (node (lf 1384489) (lf 1116994970222919738) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 6789167505832317108232) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 111057922768944) (lf 17249018041) (lf 17249018041)) (lf 1135014320695902262))) (node (node (node (lf 13355786375) (lf 8264979100320919928860) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 122604942032908) (lf 3959873587) (lf 3959873587)) (node (lf 68725718556701) (lf 81371108507668) (lf 68725718556701) (lf 68725718556701)) (lf 3244301)) (node (node (lf 14161191059) (lf 1080956277062434856) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 1098983323579875366) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023655) (lf 828760191729549348) (lf 2023655) (lf 2023655)) (lf 3440987)) (node (node (lf 103914386137229) (lf 9298122878036193493036) (lf 103914386137229) (lf 103914386137229)) (node (lf 125357547602052) (lf 1098987173548294214) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577880243) (lf 846770192460939306) (lf 16577880243) (lf 16577880243)) (lf 927848736896958504)) (node (node (lf 101166412513416) (lf 16912449608) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158341) (lf 7231925392399170682888) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 8117450195821876772914) (lf 2072701) (lf 2072701)) (lf 123158389325896))) (node (node (node (lf 1122437) (lf 136349911810076) (lf 1122437) (lf 1122437)) (node (lf 7852236851) (lf 860280997248581652) (lf 7852236851) (lf 7852236851)) (node (lf 778331) (lf 7674647256766074994708) (lf 778331) (lf 778331)) (lf 3326247)) (node (node (lf 5838921751) (lf 783720897994670124) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 108864469516336) (lf 4094124061) (lf 4094124061)) (node (lf 1117024664420122792) (lf 936852081955274788) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3457393)) (node (node (lf 1826971) (lf 981880382318772270) (lf 1826971) (lf 1826971)) (node (lf 12175328513094792527882) (lf 134153237332076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135043461982863572) (lf 882798992701292586) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 954870334929666092)) (node (node (lf 8633913991695749628042) (lf 136353267253326) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443416773) (lf 7305793433487435923464) (lf 16443416773) (lf 16443416773)) (node (lf 1153060609606779068) (lf 9002947957855609290808) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 963883583041880142)))) (node (node (node (node (lf 1204363) (lf 1080987068958376032) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 8265123242996786741326) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843413) (lf 765688905285795852) (lf 1843413) (lf 1843413)) (node (lf 1958079) (lf 891820485607211076) (lf 1958079) (lf 1958079))) (node (node (lf 11610988677) (lf 7600833269868454576168) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957911) (lf 1098983322371915796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 8117504222524730900500) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 1269787) (lf 927836086473392172) (lf 1269787) (lf 1269787)) (node (lf 138551150198940) (lf 882810542673657912) (lf 138551150198940) (lf 138551150198940)) (node (lf 1957999) (lf 1098999263142838308) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 88858040197222780681601030) (lf 1116992771199664182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 990866690986508296) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259515448) (lf 103361341259824) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116999921649516590))) (node (node (node (lf 13221568645) (lf 9150359765465805717532) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 105012487651336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 846753703007846412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 9003002008747719229510) (lf 17248952545) (lf 17248952545))) (node (node (lf 14026907785) (lf 9150368779262130241576) (lf 14026907785) (lf 14026907785)) (node (lf 466985) (lf 122609103093796) (lf 466985) (lf 466985)) (node (lf 1876069) (lf 936842186350477348) (lf 1876069) (lf 1876069)) (lf 3359055)) (node (node (lf 51129237020685) (lf 7822347323339725979692) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 990896933999181884) (lf 581699) (lf 581699)) (node (lf 62129722499121) (lf 9002857875967457067046) (lf 62129722499121) (lf 62129722499121)) (lf 1134996726765027356)) (node (node (lf 31339370061863) (lf 8043744288718243676218) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410953375891) (lf 9002776794681489833992) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 1098993765584617520) (lf 8389615675) (lf 8389615675)) (lf 13087752250))) (node (node (node (lf 13355901063) (lf 927827290380369948) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 1004400582834143244) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103053766813) (lf 9002758786880050085908) (lf 139103053766813) (lf 139103053766813)) (lf 3391773)) (node (node (lf 14161240211) (lf 116559507521576) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393243) (lf 1004403883382341674) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911015) (lf 936846584397053988) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 846763051944411276) (lf 9298167914032467279916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47834058006599) (lf 1004423676739420234) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224480056519836713138) (lf 936842186350526506) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008898686447255592)) (node (node (lf 90068884478223274941366282) (lf 1135023662652096584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 7305739390291907379208) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329235005) (lf 1098976173398786098) (lf 68727329235005) (lf 68727329235005)) (lf 138551552344136))) (node (node (node (lf 5033271307) (lf 9150512887853136592924) (lf 5033271307) (lf 5033271307)) (node (lf 4094107685) (lf 1004400583371014164) (lf 4094107685) (lf 4094107685)) (node (lf 1827035) (lf 7231952420594004721684) (lf 1827035) (lf 1827035)) (lf 3309867)) (node (node (lf 1761431) (lf 8855220876281263800364) (lf 1761431) (lf 1761431)) (node (lf 68723570860061) (lf 12818677808) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549839528) (lf 1098981670956531748) (lf 136355549839528) (lf 136355549839528)) (lf 3252619)) (node (node (lf 1564815) (lf 1135002771931070510) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 666607514057605128) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023543) (lf 9002902914162754109482) (lf 2023543) (lf 2023543)) (lf 1008913530458210348)) (node (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007206549) (lf 8117450172732132589576) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056887) (lf 8117450201319434911804) (lf 1056887) (lf 1056887)) (lf 1117005970372755534)))) (node (node (node (node (lf 1597587) (lf 1135043458626453624) (lf 1597587) (lf 1597587)) (node (lf 11611226252) (lf 9150548947436481200212) (lf 11611226252) (lf 11611226252)) (node (lf 51133398278219) (lf 882782497342259212) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067553) (lf 9002947964452679057476) (lf 8658067553) (lf 8658067553))) (node (node (lf 5301985295) (lf 8855211866882985787432) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 122606955348004) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876131) (lf 9003001981259928535060) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 10537361555) (lf 1008900880974020652) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 1004413779926663224) (lf 1564859) (lf 1564859)) (node (lf 16175194347) (lf 846767993437683750) (lf 16175194347) (lf 16175194347)) (lf 774708756574732316)) (node (node (lf 127005338443943) (lf 8265069186607118663734) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192777) (lf 6789149491433807593480) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693423836756607032) (lf 945863679390810160) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 13087719478))) (node (node (node (lf 882786900221427845) (lf 95667980976156) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3288719405) (lf 882810539452432392) (lf 3288719405) (lf 3288719405)) (node (lf 68725987057755) (lf 81367081975828) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 9003002014245277368400) (lf 3219847) (lf 3219847))) (node (node (lf 13959807112) (lf 8264961092519480180776) (lf 13959807112) (lf 13959807112)) (node (lf 16711622839) (lf 122610311200804) (lf 16711622839) (lf 16711622839)) (node (lf 7852564549) (lf 101158828245028) (lf 7852564549) (lf 7852564549)) (lf 3211601)) (node (node (lf 85837127663781805736280084) (lf 9298086849239174463532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 909834889686761540) (lf 1663171) (lf 1663171)) (node (lf 140753663541456) (lf 8117450189224807006246) (lf 140753663541456) (lf 140753663541456)) (lf 878297596123529256)) (node (node (lf 26940786647049) (lf 9150593969139103825978) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 882780298319101960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 7305739413381651562546) (lf 16980599003) (lf 16980599003)) (lf 1135014320964337722))) (node (node (node (lf 1188972292462395396) (lf 1116978477548503068) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1089973376418857106) (lf 1004413776973873164) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135030266232520916) (lf 846758097833033748) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3359007)) (node (node (lf 5704491029) (lf 131952670539816) (lf 5704491029) (lf 5704491029)) (node (lf 7010609527555859234970) (lf 1004423674591936554) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16712081639) (lf 882806686598234148) (lf 16712081639) (lf 16712081639)) (lf 3490145)) (node (node (lf 270363) (lf 819750794525327406) (lf 270363) (lf 270363)) (node (lf 963883583311200390) (lf 1004423677142073424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121131093) (lf 7231952432688632627242) (lf 8121131093) (lf 8121131093)) (lf 1134999476013858856)) (node (node (lf 129204361732267) (lf 1135030259721961544) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443416787) (lf 8117396129536604045320) (lf 16443416787) (lf 16443416787)) (node (lf 139105067245757) (lf 7674728341350577111096) (lf 139105067245757) (lf 139105067245757)) (lf 14362894422))) (node (node (node (lf 11476770955) (lf 9298122869240100470812) (lf 11476770955) (lf 11476770955)) (node (lf 7852204069) (lf 1004406080929234964) (lf 7852204069) (lf 7852204069)) (node (lf 53332555735073) (lf 9002839851673342902292) (lf 53332555735073) (lf 53332555735073)) (lf 3244337)) (node (node (lf 14429642887) (lf 819749695013699628) (lf 14429642887) (lf 14429642887)) (node (lf 4094009373) (lf 1004403883919212594) (lf 4094009373) (lf 4094009373)) (node (lf 16040943819) (lf 990899676335603748) (lf 16040943819) (lf 16040943819)) (lf 3449251)) (node (node (lf 6509830173) (lf 123156980039726) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 7748299118475156291592) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130803) (lf 846774590507466800) (lf 16712130803) (lf 16712130803)) (lf 1135001675037114412)) (node (node (lf 59926403964965) (lf 119861129461846) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248573974) (lf 7748524298456525225992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105591) (lf 7748524327043827548220) (lf 2105591) (lf 2105591)) (lf 1080980471888609364))))))
set_option maxRecDepth 524288 in
private def p23584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59a31dc65f02cd000e31d8002884b11bc21243fd88e20ff21ffc47107fd0e0e2398382890b11b4242448188da1202241c46d090530be0c08c2e9e030c7c7804ee383123b8a1a9c33b06a53b7e18f8ede9dcb0d047724f13898e340274ec62d1d393abe19f8eae9d6f155475b4ea3867e3a8a73ec3351cf93a9619f8ea49cf30c8c73c4f0d807639aa72fc4571cbd39ce01e8e7284730c8c11c439588f60e520f3c18b03cd07ae0c581ea83d3062c0f4443188ee10c21a6c33b06990d2e19d834a86f70cfc1bd4375867e0dd21b9c33f06e539760c68e5c871f11ec1c7438d88f60e321c9c47b07250a8e19082a2854f0c8415342a986420aa21dec34107790b9e18f82e685c30c7c17042df863e0b7a0d5c189035506b60c481ac83db062c0f64259831a096212ec18d04b90f161a083c4877f0d041df41a5831206921b1c33d06c5102623c840885430c8415042a586420a92130c18d04c1096e0c6825a84bf063412f41ef831607ba1b2c33d06c90d8619e836086bb0cf41ae435f867a0d7a1bbc33f06ed0de619f837887870d041e1443988ee10e221ac477086910ce23b8432886f11dc21b449188ea1242775c33d1e1934f615f8d3c9dc30d047704ed783163b5a259c4b31dd53a3e0c68e8e9d030c847404e6f807639ba288c1890a210d4601e83509e2313142b64f0f817e315e02881a8828f051c0bd46718dfe19c2364c6e10d911a1e37f868698a7314c62b4f0d80b213741b24f0b815602a40104347866a0d1a6cac4a5002a06a269ec3210b0a03d41524c2f88da18b4242413598ca365409a8c2e98ab0bbc7854c5398a631541ed8d3c98a70f4c1e78c529e17112c7764f078646029473c4e2187a63882366c12d014205ea362c62508e23c0c1d886cb0d9a1c5438686d70d8a3c1c2424f09823211c478183b10d961b3438a870d0caa1b1409f8f0782c20ff2782c62508963bd40bf86e3027e1976351865c9ddb06047764f03823a16e41d884249e031704170448988da122277fc47908ea107277ec4d309e53bee290851f09693be619080f505413bde36d86fd8dfe1bf277ac46d02fe112c2424e41993e38941e88e409de717fc30385e89a9718c42f54c5798ae352c1e88d429de32a645b383d1169536de6d28c6707a236da777c6311d2a306425a4eed88da18b42428ea106613bae252801503550b8e18f82e29dd305a408a4ee7822a05a40ad4ee5819e0f0a771c04d03553b8623b84790779306626d84d70c31085e106821718310f061a080cf07813b7e2e082e29d2b18c474a4edd86820f02324c6d50c9136d607a82a69b630cf426883609b5b36b46d8837f1b693b6e70c8e1b06fe387a0d3c18909a6069a172c31f05c93b6618f85c105c93b5e283808b03d93b5630e855d0bb53b4e04c80bc847b0c8c11e4343866a0d0a0ecc20303b1284e5028a13087e282a768c02d0ceb12ec1a441d9897613ec19a818700ea00b40ec867506911aae36a86aa9d9f179c766c3eb0add2fde6068c11079e2fda765c0df027d3b2637886ef0a713b1e05280bc9d8b18841974ec3866a12ec1a24ec18b7618bc30c4ebf8b4a16be2d786189d7b01e40eb4ebb925e142c5074eb9814e02ea713ceb9098212f47134eb99a0212e46814eb781b20f1275ac029068a018603086458c8a1a9a759c02906893ac60108e6304aa0a92757c08106e919e638a86789d5b1b6432bc70d0cad16ee2de85bb09693aae417844112593aa605280be9d4f332469281b5178906a60c481a89d4b02041bb4ea381020de2750c69f0dbf1b8436f4e9f85663a760c083329d3700e406480209d3316e408e82c89d2f0c7c2e48e958a3e1862749c477063e172c30c4e918ace17b2747c55501b20972746c1b51d17064403186658cca191638386449d13149429f4e878b821862742c6310bd13a0e169817a9cff1aa4373c6f70dcd19d673f86749d03163c08082a49cff1c14352434f8036001c1a74e7d897e00bc1ed83489cf7148c29f4e798a4a08f25b8cb710412081c5ba4b7196e2083c5cc4e7789da1abe2d185ad0c31145619f86ae8a23134c0e4829900aa06aa249c5150926144272bc4f90a251abe283808b06ed032606580c902f508ee191823a8be711ec29783948be317c42fe85f28cdf063472b439188f60e42320c6410cdd18f631e86ae86a30cec1a84e758e0a19d231fc63f0d691ac607b817a8c7f18fc3584e7386760fc41a64e71898a131c681435189920d42737c33b098e0d3a1a8c3f906a108de19182369cdb0cec1a8466d8e0a19b2735c33b069d39a606783e101d5399e04a81589ccb03ec07f80209cc703f407c80209cc303cc07880209cbf16fc09284349cbb033412e457580da01c4010456f8aea126c2b748c185720ab415b88c0985330ac61482151ab130ae104820703e630aa72dcc191996080c6564e599a3233341078c269caf03342a5825c9cab048c0908dc48323060c0c84e518312128c12981ac9c9b333c7268e5119ee09946e54ccf999e09ec131827719b5394e3f083b10fbd3946134827f19a1393e66082731afd39366678e4c9b8b033401084af04bd333e6e2826f050a333a6e2cce704d63712726ccdd1b7a09cc6ed4e4b873e0e6c4f54e498f12090c3f34e4780a201540bd435380760d4a722c03901d50806100820d042632b2721c181065d) (q (ReplayFast.packedGroup 6 0x69c0e481cb15953f3e18f8321064607a47e781e69fd712a42b64fe9863e0c84191825b04b2128c00881ac960b0c7c1908b04969f0c7c1908b4915922c0a582cb0515922d3a7f3c07f03dd3f9603a808e9fc7099458b4fe1832219a435583449fbf0c7c1918fdd8a0e022c0f74fdb8d463f66356864b00c93f4e2638fd29cd700147354fd789fa0dba7eac6c907fd3f4e5368321064639ac00284d303593a2e1038e8a8ccb19940c84fd186420c8c26e805903593f3e250800f03593f363348651011d3f2e10e809a9f93013c1b14fc7863e0c847e2c0d90aaa098201bc4c7006d3f0e1d480be95370c7c1918fbe94db29b454d4acf82aa17a2565c17302292b262a5825a8c9f193c3334a6d959e2b241388a6d04ca2b2a000c00100bd3f06262857082a305447224fbf80fe079a7dec4d106c52b3e18f832104b61a2c2a58a6d05122b3a01bc0371cd52b2e0888aca834b0c84191804d03491c761d4871c9f770bf47624fb98b6e197a7a5cf4b03210ee6251836107713ede0c5818904710ee61dc84089ecb154c7b24fb598f237bc1448ce284770084785823a9f6718dc1d584909f6315e42ca461f825e172c21a404b8c3e012a7d7c0a101460082090c121023e3eb6037806b00413eae1868ed88b1b16341544fa98afa03bc1494fa7889a0502348c6870d213e967c1809a9f471a3c3894fa1887e281a7cfc0d300413a6e03f818b1d3521d61cf839910e921761ce885c9e0705fc08d84411e06121275dcebb14153e7608084089f3715e42cc40d381ae034c0bd4f99872a0eb27cbc005001e026a7c1c31f024605ea7b5c12305c93d4e2fe853e93df14bc0578392845b08b47cb49bf81de3e0a4dac68b1c9908b61cb86311cf608b24d7c1eb010601fc05e422d8c620e5c7a98f991e4e14fc27084e70c12147c11689af061e048c76f89870bd606342a581eb003612d24d7c9bf136a0e644d74987861e3daa116c3971e4e18c47a989871f323e6c29f851705da08b24c3c98d12ea0e644c3422d93de08b27cdc95512460e6449e422d847e074c11686790d2e2834784c1811e1127be04f89ee9f330c4404c82229f2f0e5c7938a0d1f2b28441cf89cc9f27048c76f46898a9615c227bc11b088a3b2a27ac4f5092e13da0b3c0ef0afa059c34482909f2302ac0d1823c9f1f038c07480209f1b039c0ad4f858a5e3e127c5c50503d92f2e1398bca8d771aec36e4f89849e3a62345c0cd04b1012e242804b0bb517ee34585fa9f0f0d0419f84329f0b02bc11e4f838afa0a427c0c56101be327a7a8cf510d713dfe094817a8477077411d4425823610927bec16b086d3dee0cd8239046e183c0b882a6855f06541578d1c9d2302bc74845898b12073a7bcc16b017d3dde01b834c87f30fe47364711814202f2383c1eb03ce141c3884589817e028c27081ad096a16243834f7586623dce0a0865b8cb61a7a793c6331e4d3dc63188e888d873cec36186d709113dbe07b84089edb047c09080209ed7048c76c4f698bfe181c2f746eb8a26194c3754f678b0e18627b2c54f0c313d8e28e822c9ebf048c7af4f618a0a07ba0ccc44d0c3e06627afc1db1e6218241724f5d8c6e12427a9c0a51ea602fa7adc4c91cd93d660c0862d09111ac623c86b09eaf1bdc34c4f5581ca03840104f53839639e27a8c6c707fd1b7e36f84809e9f029479c4f4d80760d32294c237047a14a40f644838232050432b86d909053d2e33586ac9e9301cc79c8f4782e20452038c071012e03027a2ce63054d3d0e04f83829e83023479c4f3f8b9610e279ec0970126008279dc3570afa03bc1ff4f3980e602e279bc0f505493cce2e28f329e6b028c05f4f33824e095c1734f3183b608ea388c12f086d197632e87109e5f07bc10f4f2d809a06a2795c15f05953ca626981a89e4f116c2484f25824a10da791c4dd06c53c860b580ba9e3f039c0ac4f1d825e172c21b4f1782fa3c5a78dcf091e331a7c36f84889e2f18ac1984f15814a08ea784c62d06613c0e75681409ddf029474a4ebd898a13ca75ac10902f53ace08d85b507621092758c6df0de53a7e05281db1d2b149411d4e918a5e08ea746c51d045d395626884f29b8b044c0604db5898e0d2a025c6f70db10126024804b02f51c7629183928e37330c25f8ccc8e330f3c63047178d1a0b2238ac0d90aaa097a386c1891ddd1c2e2228f088e0f0c8475846c58af21b12382c3211b691bfe19a8eb48de3009c74646e1831a395236ac18d1b891b3623b86cc8da311bc78145bd8b7a3a5210bc213042d19d619a86748d470cd4759462f89fa3af2243c62d1d3d11b63178e9083ab061c0ea41d7830e075a0ccc46d090d06160c28198832f06140cb436f86720dba1a2c33506890d2619a834886b30cdc1ac46a18d461a82349c6a30d251a2e351868a82cf1b840b3465b8dc2196a35ec6e10d791a5637086d08cd71a5433546538d2a194a325c6950c95194636a86508ddf1bc437746bb8de21aea339c6f10ce51a0637f86808d8f1bfc36346f78e1a1c2a347c70d0d1d197e38a865e8c771c5431d46cb8e2a1b2a361c7150d851ade38a86b68d1b1c5434646838e2a1a0a360c6f70d8119fe37b867e8c9f1bdc32746bf8e0e1afa001c705000517ee38e85fa8e271c5c2fd46e58e3617ea330c7190bf5197e38985fa892b1b9424a41678cc2) (ReplayFast.packedGroup 6 0x29ca7abc47508ee297e1f6846094a329445958a5e9e47053c18e4eeb96222bca770cb59083e2d92764c3df15890f8e1f18ac48de3010c3784ae1842a07f45704a89875a2a225a9c3ad16a5118e1bf804687ef054c23a847707ee118a1f2c3e5157939ae23c847b1cd60d7a75bc86f088228325bbcb7716c53a1e5668eeb169939fe23a8477088a112c5014e7d842a29aa330c0cd04bd0d662ca86fd0cc1011e02384cb06b12de677b859c96ef0f8455e45ab8b563bfa5a7c3eb169d0d2e1f4834a96df11e423b847b06ea0dcc00b84a907892d3e23a847708bd2cae23b847b0116141c1bd44638bce118a003c47708f60dd41b98007093239b258dc6fd0b392c4623c847715712c3e0188f4b06912c0604f8f6295fb16e47d18f8895f305842444ad39d921a72567c1810c5a16d421f82fd1f762b267ab85da8ccb19940344a5784e2295a55ec47908ee2af2562c5491dc12af606783be95730d0475b4aa3809e0d7a43ac5cb025e0b92287c4f90976143a42ec0591e45215e43a885d10ad2a763188e86952f0af41534185808e0612549c68f05912a3e547827304ea2dda547cb7905122e22545c0771f9929f62df843094f3107c4fa4a758a0e0de2537c48b075929b603b808e94ab011402f4a4d821605ea524c45f024a11a2516c295035525ae2e085ea92c7163c7ce46f58932125c1c28361001e0dda33bc03901d616a600b809a8a27098c25c85130b5209ac33b45a994ea0a0c580451384c612e452482630dea144c25c85a88cd714342cc45a98b5228b452645a9948a0f1c4b584c300620d24356866b12c629d453781ff0b51258e1388ad303fe258a37ac26309721bd2289c2630972144c37acb0304e22a02289c51304c612e437a8a4994aa09c452449698b563b3a37ac96914da29d41eb83db16161bd45884a6d92d229b41eb83d507922a5c53c8a8a94db09c45364a79898a15242d3857094db2a3c13986f5152d29a60be8f7492d329144b48a6f148a09c45694a4584322a6a4b4ca4512d2293653a8289162129164b48a2d84e609c454b496992d225ae5498271161d25a6261803103fe25a453a8ff50b53130c0188321032209940d785a914f125a60ff827112c7130c018832106921ab4335819104fa06bc57e85a98b520b0a37ac31f02aa179c18b451384c612e42898b010cef09c453e451384c612e4289459395362b622b1c4b904d62c0a289c26b050629d2286c6a10e05098e25c8aa30a1a098c534826d1555098e25c8aaf04c60444553450d89722a8c5578263154e293418f85130626053c2868a688a272a8c526866f063e0c8c10c8a9d1542089c2c9896a8a1b14342b186e9063e19dc54d8315153a173c56084bb09f6144c0fc8aa08cef19dc33781f104322b0454e8aa109f6089c0ea85938cde086454e8aa1044e0c84191824f12c1158e01786ab0cea2b02286c50d15720f1c18f8563157a055418b85e7158a0f6c53480cf1c8914361e8811114d1098e526831f0a1a164c13186f515720f44534814f062d1bd61318593063e158c18b81551579098e1318aa28b272a8c2c9826384c62aaa2c9caa30b262ae42b18abd0bce09a4562456387ae29a401c85628b270f3c1e48ac50bce2af22b1c14f1cd1150602d80208a1b2a8c2868a4d14d219bc147831f06420c8c131826915562b140a783170626086454e8aa1044e258c15c856712d114361338aa2897328b425c8a4d1f8e2ae4557831f06420c8c12c868b04b6005c53484a30a8212a424d854b03de2b1454e8a450ac60c5c18a81550a1a2af42e98ac08ac72b1455c8aaf14d2183418f86050b9e143456783128a1b0f440f88ac109f629b437486f50a1a158c299859309d929b63558e7c948b2b145348287155512e652284bf09722d1a522c31f06423fa425d8ac916dd28b61268a2d098613045a7450f869239fc2874a2d9fa628b41558a451fee29b454b4a71863e0c5404c8316948b09f4516cb1b1fa63fbc5168a7105123fdc018866f148a010c57c8ff916dd29c6516831f0642044c1448ac9165528b653c8a71022628b2538ca71006219bc0218a931ff308247f9c1911fe619a27fbc31f06422b227f7c66f036a06c451b811315c93fb6021805e9fd309345a74fd3863e0c843454fd18326073a745c4a904b52c6e126831f06421a2c5a78289150118fe10a819086df18fc1b74b05898a0fbc7364a6d84fe0a2453c4a398ba6395a337ca6d06420c8c7e981a703962c6c7f78fed0cde28e4571c031005228c251cc3210646134c0d68011000a069c0e58a3915422b14571832515552b8e0bb8ff7029e02e251cc3210646134c0d68011008200140d381af03963f44261827704ca3fa45808b0514722b8c58883691fee053c7458a549fef0fcc0754ff1829e026a337cfed1fde2c6c1908aaf169219bc1328b029fdf0c8419181a70392072c5658b1b1fde09fc5574fef86420c8c26981ad0082069c0d781cb1fa23fbc7f883d504fe2af27fac6690d560d227f7c3210646134c0d68011008200140d381af0392072c7e88fef1fe13fce324805e9fb300a47ec4ff1897e09fc5598a3100520da47eccfd9068d3fbe2ac831f06420f1c075815313692c6e1908323034e072458b83210646069c0e48ae5039628ec5538031035e3f4458d836909863f840f881f31f9e2b527f6c3210646))) (q (ReplayFast.packedGroup 6 0x41361d38952a0970eb405f50498c3a15742cc50458a2205ea821c0a5208602fa29ac53512613f6e05f8d0788360eb229ad0450a6a01cc2628a970a5e13d42058415021e3f6c6248ce10502342a29ac297208a0ba424c84970c2e183c68384e9039e14d42e890251da23cdc0cd80f50a62400408a807d059e00e436a502585720ab4484453589d214d46724d07a08a2a5c29784c7098a126c24b902509ea106420a835d1fb640b45c88cf91a16341c0e18898a05b337c8168b8aa08f0b347ff502f800a40fa024c6170c2a003c024902f206d0a6614c81aaa08b0a5c81981cd12a640d4821c1c9098a1824300852f1e9e175404a831d075a122c2f45041871601641b0503f80fa052404d502f85a614a2812c249112534161b48d048a6f248c12182b511de066c47f45358a6a131c66f81af039e2e2c812902f0a6d40f60228fd88a6f14dc6718499096e125c298838b19c240ee022836919e140be0c9902f0af60a4c2ce50259716073c491902506d214bc0ce8db119c140e602c8db0a06b090c478502f8a5e066c0ce8db111fe40b61b48ce0a04b090c47c4d0787b60f3c62483c11a0d3f6e1248e67912e399c44949538932125c4a942938df21c0c34186a1052605841974ea185a6021c2944e7185a607b2733c35711352c6e1978b1b0d35345e0c086de983b01fc11b4b7986ae0ffa54bc24304922232414c181105117462e8895b82e202e24a9cea90a62029c05f4921985e3a8472148298c5a3c6472145d7808a33c22eac49d0932185481b80a51ffe01fc04d814f02aa399c7c1440181a60f1214bc499052e10042ea820d03f2082c66e8cb100fe07ac1198247206208340fc8cb10932082c03f81eb0466329c0db88de8bab180414b84010c1217542eb8325098a17ac8128ce68baf180430484c50bd6256c2eb889f09d240bc4ac45d7856e33722eac601080218242eb84c50bd6175449a46df96f212222eac4c50baa0c9467345d78c021004304860f19ba13142f585d7205a13a4121895d11f60ad448585d983362a5a2ebc4c5207633da200c4c50801174624c84970c2e40ac05c9001014a14c2200c2ab0c1218042f58401041a175c414895b0ba217642ea8d171ce207342748b9b12b224841b68d110b3e122c38086df12a520a630486010bd6100441485d5183933ce2bd859c983b083430486010bd624d2414c20d126a175c0e681c90a6e344410686090bb2345c1218829207240d22ebc20d183a08342eb44018c1218042f58499096e185467b84c719d210040fc820b19623ffc03f81eb0a5e08cc11a8ca70dea06bc0e68b8d0086091c67989e306d233ac7d2cdb1000a015c7d24cf38ba633cc678836d14de33ba678c0291fb51bd6123824511bd102e0278db08803131c67482ab1a2a07345c680290802256c490856106da0da42878cef19d61bd467644018a6e33bc29a8b8d092e40ec492836919d60e2c1ae840119e20f3c4a4840b12ae390c0c08f18a07714dc67785d319e6090c47890398a5e29ba816c24911453bde77b84889a2b24c42ebc24911290a5e67a84c5052e339413d8d18852f33d417c8cf5206607345cc84c71a02346430486010bd60a5c4ad89210bae0db41b48d151a1e3424245838b07590a5e67a86090c0217ac8198d19039a126c0e486170c2a090c4149035046a40b417e82fb050e09bc41c8c4f052e336281ac499092e14c40f580a700fe02e2414d0391ed640d4414830311f540e681b88fb05e223b281bc0a5046d0a5e0918e5d052e05ea81ac2e502d608da819c5b109e940c603981cea05f157415c8ddaa05705ac05c5029893612643048615205201fc0f5809b046a048c815502d8c1218042f5890f926a0bd4487502b85c63e0c14b80d104b940a61728f6b0256026a1c3c3871d4901a601486ad0c9601a2813c04f06c1307617e895a84173074106820b1849307660e820f19e9408e24c8497204540962ea895aa04708cc0d4800f03d5401e013900684773edc11d416788e2059a7a9c6091ea53e9e0bf8fa69f03113c7c0500381aa400a31fc02b0c7d2a7618f8a9ca04312ec72b4f5f86163d7a759c4451d65402626190209da303f48044a9781ea2a5a0ccc17f033118be19a8ed0830f061c3174e438c5a390a38ec0a70e39397e23b8e5ea04300c41a2472b82d602f2392c72b07321c9280fc23f04821cea80ec18d03160c5480dc31d02460b9a80cc00b001a3bea0ebc4fb03ad405e29481e6a02b03240755013899a133c30c42918af60a42808c60f0c12155c77d500f894a127427643b980ae0d7a07dc01101f60ee2806c4d506c1402e029817aa01306841534dd5814605ea6e9cdd304e20a246ea4dd3993209cc6374c6d98da09cc1388c9498db31b41448dd29b9b38641398dcc9c2b385c70c85d31c29401e0da8ff2a00b19bc0da81b1146d400e0b7816d1eca097a800c47b014e05ea733c1691ccd0a2e127828a9c7f325c68682891c7d399e0ac8e6701223982215c08908560de27ffc07f03d93dfe30086090bd11b363668fad08ee3dfa7fec3ab01793fee7a48073012a02447fcce6102293fd63128f9a954b0a2413a8aa49fdf11e423b8fe9888227fa7e9c47910cd3f3623c84770a920f127e3c54b0ad93e8e1f5846096bb0eb45ae435389920d4a7cec07f03d53dd60a78e4494f30f2453c4f638412) (q (ReplayFast.packedGroup 6 0x42928a8f047e2ec2547c0010a4a2a3c00084e71129243e17482fd121e0bec45188391ed62fe67ce81eb01063ce25f8c2fd10512fbe4b6839912f12f66380835701de3f524f2c08303d5275e4f2855f13ad2ede4e7839913e12ed61048bb49753027c37dc0ef0df513e627c8209175122be12288ae976b35e40f98d0e89f3187427c859e916708fc12288b2976309144554bab918e0e6446a4ba99cb207e47ce8cba8df70d5c2be86fa916f091411f88b6974f091411f88a897472a3c44a4ba185fa24825bacf9d03d6020c05c4a979142090447c4a55922a295449745fb8b6a17ea547c24111e129561cc892694733cb478745dd83e62ed20fbcc2b03ed115e22b8f2489f313e42ee49e38af611bc57e410182020aa24f0c43907ba11a24a9c309028514a660e8528890b3ab424248f79ba63444625827519ad227e54790548bf715f42fd8fa88df73d441c146f7889a0c0c49046e7856a33ca33ac0a5209519960b482a88c9310dc21881291db9190617c88288c530d5c0cc45d586ae15e41ff44f98dee1bea274c629091106666368c4882cb0bec414410382ca0e0a024c89f116a2a5c12088f68003127c6508073093e01246508001041207cc27c82050932190426284e91e9e040c12389e10c92175401c81988c9318243008e0f0bd615744f14237846e05ea2a1c3991051040e27c849f009232840008641206e12647ff8c1d098a08240f98543014a14bc10286170c2a192411b817b02060662324c4c717d637e41b48fa51c05190610481f30392150e0e784c5046635ec13f8d628a6f00c41a444f98932125c298849f0092000410381f30412131c82e849909f23e740608b7518720e2c5db44f9976a32cc6b783691af20e2c6ba438785b205ea000c49f194201cc000402381aa05ea000c9310002127c81a80a5004602e2000c49f194206bc02484b7039e131c27480010a6e0e1c65a8bd4870f009c3324001800217420c3c2fb1241000624b8953093e012465081cf208213a426384c5035e126425b8387206a0894297823303360eb40008187204a2f520c3c233044a125c25b80310322198c33486671cea1aac37384f918b2061c60344f989f240840c38bb1126513e68128bd883af0ad44804001835e009c0c886630cd2199c73a86490d561b9c0008a551c22061c6b54001835e0da46b984f90002075a27ccd711aee40846a089328997127c24e8ff8892b090c47a41858086401a011c915093201246508953070e02cc0e484c7098a06bc0c184b70c2a08942979037183a3ffc5d48675209e3e9451c8ba117e22fec5f7833909f20614265866d0c821254331854303222f3c01182cd205128e601881910cc6199c33686e709162fe40c28bab174628e45d34bf9980a2ff46008a398ba6408233ac4991942072481b8fff183a14bc1128387016613a426384c5035e012425b8615004e064433186690cce19b432486ab0dce413c7d2867517f206142458a3897f3122c5fc4675926619d424583690c1218042f489350ab63fb46a34a399a8634e451c8d3e97f3385472b8e10975312640e490371ffe074460e852f044a254c05984c7035e12dc30a8c7117522fe401881910cc619b40c28fa5180531c624c90371ffe307429782250166131c26284b70c2a009c0c886630cd219b435583ad1f4a31c46b981851c2d35ce1b4848b069238d41ea8e389a8b04041534bb786d230ea5d8cbb71762156c33a4d418ab60d22659c36d19652ea65da8233175132d60188fe098b308cc62c4185899606125d9cd6d1ae60da45d9489f916a2a5c44f464f80563f9432781909967131c6b74c719a8231c45d44ca19a2a01240c78d15048e237a638c3691a8931668208bb51ade0da46ba4a8f951e2e041388bd2982f037c78245d78412081c61b419983320a241388d7b208e375a0cccca118b209cc7ff82cd18e1050e22681991d5a050a024c04900e6175a2bac1f9195d14d60938574852f055418e40498bae14d414b80490c2e185445a80a503ee408c11b8eb48093175c29a8297093a185c30a8033116a02dc0588c17206e08dc024807f1969305e26388b50a5e12648118ea11966417c2058c16996b0084078817a8baf174482185350932125c7ed81af039e131c2eb9041196a41747ce9062996b125c82084c7096e08cc82b8cb3207632d22ebc4c709323a8478981af096e125c297819d04660d8482b8cb3196a0db42eb506580aa06aa7edc535116a02942978fdb09e9418e82b8cb306d232d25c1c1c3036e2e0a60bc367196907de60b81f69a1708fc4c04cd587d20d32624cd0b189209d466a4cb39966340265accb503f23422830cd01041e307a828c20f1a11410e08990429847343c1078c22a0870aac29a829705d2126424b90430a6241347898397048e20a48284f13898e12640608f9d20ae32dc82e8f1306da32ce0fc8cb2a0bb091c82e5043852e410c8194f139e262e641b68d0e916b091c45a505f848e0914467505d847e25ca82dc12f05cd22d6122823f1169416602c81a88533015414c4c25808633c20fbccb903ee309260ec0a91839415e5cc8b8583f22e1260bc20f03f2305a82aca8f17353a866878cb7041e08cc7ce8c22996f343c0fc8cb69a0b2e546828cfa846f05ac7508236a0a7015c2038362a0a308fc4c546818d021962827c52f0759) (ReplayFast.packedGroup 6 0x145c2ab821d130e062c0f782e30aaa10e42328fc707f6037409f8f8e8aaf094c2e8853b09ce02fc051817102d6027420784170126148c27f851f0a42025c04c808d0c12145c30782190aca0af41518f370b12045436a855501ba3eac21c813f827e155a2b2c2530ba20864174853b09ce02fc051809d081e105c29180970132145c40d81cf055620a448785650fe21e943e686fb100d159628b809d0a460ba420b840f12b23ebc48e8565062d15a62b48f7e9103011443dc3690e6b12ec67845578e6a207c2ab88188bf721ec4408849110e11c42fd465b82fa0bec489865b0279222e17d82fd1115278e2bd8cf2937b05f417d8f73122525f630b86150c1e016c20483411f3d2146257825c8ba326142e88c0290770bec175883a90570bec17588509037185c30486150c0220aa397c8290e5d1fe64148a2689ff13fc1bb4731814e0eb2397c24313191c9e12189708613269c51289e3137904fe09f87270e5e206c18487308e5f1894397872d070715e41c1472785f61c9a396c72d12fa1fe24d9c46507f5261e30486011a960fac2f749858a76030209fc6b910361cc4408817d027d1ae615c882887070d5c1c186b90d6e1b1c36b8af916f11cbe397880f12fb11340c3490f93ba286c51186fb13511a06307890e8acb145c20789591df615943408f7e92b320a43d387f30f9e1bec40446818a2e11544148a0108e215e44ac86811391256650b89b3133e189c57e46818df6266a03dc07d00f605ea11bc6170c2a08cc11a82368afb185c30a868113ca3a0a1ffc0d504b30b3c12c405380a60d82081c57906ae040c1ff430780fa15f2129c30704a517762ee8b9892a714040f5438b814e0e2c05f48f9810e05ea415cc1903590c1e183882a8aaf05fc4a9430792b2183c03983ab1f6602fc060841702e2261c18344f98af230aa183c52503ae0c1c11f8982860f256454b84f9075601cc2928521017e028c0d68fb30876147c0eb8ecd039e0aac183898489f300041d580730182149405f8413014205c423e8837013600e480c8627022a0aac27c85590b361c0c350891311f113e6292896112fa23e42ab869b12250c1e18384f892b314ec292851f03ae256454b897f0a4a148c5f74ba3923a0b9c12e818d095e3eba54bc23f03ad26be1048d668e17051404d40df8af2037c3854959935e2a3a4a6c2f90a85250627f8ea49273159480883dd1efd247600f801d1e663bea35dc51f0a42148c304860f02d605c405186bb05cd246e00f80cf2021243e20483410a46185c30a860f1df6399407d8c0689f3157427c48f9907e25fc41bc45b1f6520ce2ac859a8efb003c1b0413f8b6a111c08d813e890b11342428fa68d0314040f4428b8232157c06f828b0d0204f23bdc1f91961075e0eb8d1509d62e8a27bc2fb09ed1aee8068555081117de1cc83570d761222116c4cd09e1075e62c85f70002145c11681d711f225643bd877d0a4624f4207894d152e248c4198909082e0ff44aa483380e63bec30780f5057a3cdc08a853b04aa03a47d780be83af08b420b822d1056103c129852300e614ec06080bf02e2028441981d7120e24ec4a5891d123d075e20785230c4a060441b857903ae295436f48378302189449c891b120a0e642bd82b50dbd20ce15e811501d2039c04d46bb8d763d0a129c2531057000460143fd813e0e6437d422d926608b468a83ab106e01cc05f80a302e2148c290841306ba03042fb851f17f23ecc0d780010c12183c4c381ad039e0aac08883fd1282157c2cd86f90e061a0c3508627075602fc0b584131f66244c4808833049a093c1738bd91056116c2b748338c4e244c4df82911066058422d890f065d2f6647b889f06d606624a0c9371206250448ec62717b10ff648c876b12361da447f86271df615e40778c010dce1a6c38089130d9220b41fe8453076224724c3c2bd1e6e04540668150922705f417d832e906f3454129c521000213ca116cd15194225544a385f70002147c2908bb5152e094c41b8bf90efa1dec69c9025174232dc116898710520bac48942538c1e18b40c0844b1dea0bec36c89210cae0aac81282f31e6e094c4894d3f8312073a650cca1125d34e603986170c2a183c07a82bd054a0454768825501ca1b846034ca185722e8c68a89290abe18940c08d391942122436d86fd0b3215ec4804cb7835e148c28f85f70c1224fc4878cb69a73345429180010c1e03d415e82a50d1214ec52a8dee974717dc5d14d1598b224c25d0c4491741061e15c818699e705f41818ec50a1a2ff232ec4a3095214c209fc13f0cba3b5265dc2fb05d620aa65bc543124932ce0b880be9943148c52a4c7182e202f2636c0f7083931662fb903485e704641798eca854706240c682a2989314047ce4c2b9f7216dc17b8c1d8e12176a603cfaf02f5300e26684ec8bef14942fb893097fb18742ad85988bef17dc20d8bfc8bef24cc2fb8bfd122a188c297860f124e1764209890112562f662bd8bd90dcd300637e85570ab23e6a0b2c2ad02c92ff605285f70a4a14bc039904a8aab06341a0855509692ed63bd877d09691dde3ba8777096917de2928d148afb052c04d45578afa03bc304860f0d8e1a1c2ab459f8316062481b455787fa26fc1d7824d0aad166e2cf85f70b3522be11f88ae97630eac4974a8f976a32da000c00109ce)))) (q (q (ReplayFast.packedGroup 6 0x1a8a31dc18d0c7526de60f836918411bae27d820300ea1bac04749b38976389a4d5cbaf03fe2e2a4d4c3691b4d263e6c28d8706d22eea4c4cda31b560da45e449659846082461e8207184508061008964930f35440ff8cc292fb33140ff8d52840308046ac81fb199525966a78d9703fe3302241c17f090525663158ad31e2d2436436839b10c5213622089f485db0bb417f82ef12190bb641682ed1099046608c8a68927305f435d491d98da0452482c6270a1a0cca00cc5791209002e00580190135243e64d83cf191922261ce89c08e331c6463148879e323a72429c18110a318b478d464f83fa193a423c08d04351e6e3cd8fba9037189477b8ff4900f09742578e608ff30c5c11146858d0a0a422fdc21f0593185c30a850103de17ec041817a82c70a440b182c88fa70c3411147cd843e0b34111445588aa17a2025c55b0892012a3d8c55d159d1436286859a8f37143482447158e2a258a342ca930d091cbe1418c988e5b1be4824463b8c760082393cbe106d237921c1c3990c4a0e0a392cd0504fe1c5e70f8e2f06d2302a35dc57b056a1622344c6271a2d0d6e1ad805a8c8f05f4323468183021222323c2fb0b11019e03980668acb1f942b287da8c77185c30a80d1004514d609585348bf7021c29845f98c4e0cba2e8c0a7071d16263138b1a8ae315e44b245578146016a2a0c60904320b8c298c50103dd132e04c80b8890b13541ae40fd814603f402d413f892e04fa0a1c829028510a617582fb05fa214a1c5c62713790c260c5821e82cf0ae44cb41438e4e276a0a0c9cb048625b2077c5791345019e077806704a6174404980970132023430086170c1218543078c03201e050424c849b093e13148268e61014e40041c5841d017e25f408b8409072e072406981151e7a0f0c06e81a1025e10a40f785e9043a0ba4184816702fa04f432b86d90286090c274898c8287289c0a18a2a86130c24121883f0c4e05f409e86590cae1bf436c86e709d2259a184c86d0c4e05f409e86590cae1bf436c86e70912269a145c0cd1c89059e4218243111103be03380ef072e02fc05381418c2e182430a86012026300c09fc4990a6103be03382530ba2024c04b861701de133409f8c03201e126424f84c51cc214c410e900103de0b64726413f81de1334207841700ce094c2e88093012e026404686170a2e0ba40e78c03201e06240c984990996398429880dd07da3e3c80085690342045c18b812f028204fc1568329064e26a44d58485109504fe414813f0c4228a20a0c627057204fe414865b0bf503be03382530ba2024c04b86170c121854300810b01de404c601900f0392126424f821d0a6207bc05390010716049c2a040ef8216044415e82ab082e019c12985d10126025c04c808d0c02185c30486150a2e0ba48098c031cde403c0e48499093e131429880a720020e2c08b805b0042034c094812707f610ec077872f0ff103be3138829137a0c24121884080cf094c2e88093012e026404681af0c12148c290851f09fe04fc2c482ab057a04440858557072e02fc0b584e705163ecc033821d0d1207ba033c4131f66148c2908397017e014c0b5809d04a6025c04984ff0132023430482191d9e019c18b8467123a1f3421c84b11db9019e174843b082611f41cb8253061a1144033886f02fa21444de81410bf2195431d8167049a2f644ec80ef132d059e0be88510282195434689bd0bea0b240b389b880cf148c2b883970a66227c0cc8bd9008a019c32386c1074515c612686270e5a15e42ce87010df21c0c36486830d4226fc197891302c2211c5bc88448517148c2908397017e014c0b5841d0d02062c0c684b10fc6087435d857117b21c940c082e90fa61f143cd828b0f611626049851f012e02640e7853b09ce062405f858902e2007c72281148aaf04fc12985d10126148c27f851f0a4202643048717043a07bc2ab83ab1f6602fc0b584e70d130b8c34485551a9610e4233471782220af415582530ba2025c09f834d0a46147c29080990c12145c10c855707563ecc20980bf013a05ac27381c90e2e2e8c18b471786ba3b3c21d821905d202341868451100e23dc12685551036059c42f884b0df621da0b3c17d10a205044de81670caa17d438b898e90a3046c08c89ba903727644c48a1f1766089c629480788a210ec046862711ee093439685790b3a1c0437c87030d921af434186a1137e244c4228103108d1cb63138867137a046c08c89b68aaf042c08882bd04a6174404b813f012610742ab853b017d155e29085230c1e05ac05980530812139c7478681096215c447b413f8ba2094c09f839709ce39bc05f80a302e205ac20b80930a4613fc28f85210132182439681110aae08744c381ef05c615547e384391365155e049852309fe025c04c808d0432155a396c417039e04540c483f307da3e3c7bf87e50aca1cb43fb456587321f022abc2e902d6105c207860905560af44038565031a1f8c1738557062d15963e68565062d201e4378a0d0c5a2484781843b086e281a3e6c16b0c12247417388511f5d159617485570fca155c3138efb1272093450085790b3a1be438186830d4226fc197817d1091155e4908e4308761a6c7bf86fd106504fe12985d10a76139c73780bf014605ac04e840f082e024c29184ff0a3e148404c808d0c12) (q (ReplayFast.packedGroup 6 0x2bb41638b170cde06dc44a8335058e2c5c337817706420c8c475828f16063d0425c433595da05dc16d8a9b1e710b1e5a38aed058e2a6c52e820f066a090444a82c7153605dc0e680b8866b2bb45a382c715362974107832311e10b1e5a38aed063e0c841918ad905b607e447688eb058e1a2c19b42c7858e2cbc190832311d60c7c4768a81066a0cde1278b02866b183418f860506420c8c7e28ff716822d2418a831307a617a422e88f2858f0c8c18f88ed0c1a181417482f1058e23ec5818ff70bd50b6e337822715b1060e31a853e8277169c75e40c581ea0c8406240c781ea0c842c780c58c320aa416d9002818714745d440778276305409c8c2c80eb21944fe844d13ed000e0018abe808f11e423d8cf28007011c5a28e6f0005011e06384c3008e290c6a180c51969011e00180b708f6000c23b80471d5e2d5a023cb0d16be11ec2058b4d098600c4063837f068a32d435281af0c7a011c566804d09a62bd40de8b25021a28b43968a90800729940018a4303062d1403b802b018e01d40d78335018613c42628b6d051209fc548810d1649030e0618074866b29942998b690c5e143c3568b570ca62cac7f28ade8307000c01b8a428187134c57a81b1159901d60018a4300ea00dc5a240758006290c532802b018e130c0c886690d5601d403bc4750c2211ec1e3807716da2b14205808f8b4e26f203bc3db079e2ddc54840758c5e2da2001ca650056031c0c1847908ee35140478b6d098201dc5ab8b2b15be01d406281910cc619a43558337168a0cd46a1834700060f1c1e780c3077e2d8a19bc47708f60dcc1ba8499069d01de0478b6d0982299403b80c5837e2bd203bc0770672351401580c7030606446a38663168a000c0628e731521023e532802b018e060c57a81bf09922d3419b84c51aa62d5c03b8d47168a023c6a2864d00060314548803d07f1351e0638d469aa72cac56f864f097a2da2264c1bf018e13245a28d478986350c65a44c9899239aa6a2c47908f6010c0228e869a8711e423d836919e62d32586c47b16be0d9c1b68b4d0816290a396c27116190ac601c8ff0818f2da41048af4818b031c0628b0d16222d8a0b1c2b1049e15ec2db81630e59057e158824f02bd058e341868d02c5350622186d0884b11142124d3981320572679c4d106b904b60968cf2810b02141bb4d17839613d268ac4c509d9344e09785cb05c533f62688fc899e704a40104cd38d76283265bc38d071e183c0b8840899430e341c786091ef9171e0978f3e8ac3157c2b08a148b87170c2e384b48727029c1c946c181120de22c3c4cf0b0e12d2359c6c10d651ad635f86b499370c842c2861894eb022c53a4c9981ee1b3405f4c938752318a646c4e509be12d2635ce470359311e623828904e631aa632c2d51f15311e623827519a508e62928e7918ca08e24ebc4a1093213ca40fcf6504b5200e4eb85610aba2752400c8011006157c40f48018ac215744004c7ba08a39e2054c00f015206ac73c454d8aa2153430c4c778b0e18642a8840898db27f42ae89fa98cb02a40f64c639b62134402980591cf11aa626981aa8a8f1b0435445458a8e151430c4c6183923bf262cc5c105cd313631a8e88987b027c74645818c6e0eac744457f8b0215fc25a4c1b857e1c121b8c3710729304e6098275183530a61d48523184718c429f4c21829e17ba60fc159181f023428943bb877610e2242c35d090a302e26c8618980f404c27647278e4e37b25fac85d047a14bc24246f39f6e0084785804d04791bb628c86230a721bb437986c717e9300e07a81149803324c71883d71c252fe6253849f09d92fd635e81028a9315241de476b85fa24923b4c7690ed600825bdcb7b1b4236e41ed8c64900f0ec41ab8dfe8d0b063407880f5100d0d3601e834c82bf05840af868497df189c443c181110d16ee27284df0b752f8627084e70b752ece0e49032974706fc31f413b826e04ec62f4b9d9cc21b32362c43d0d8907f60fb81fc970314747a140fb8b0e03ea31fc4bd0c7d115e2df84569637163c6a244dd89ba4162187c30f1f25265e58d82bb0566265a57cc249048622aa514ceb7140d07f672d8af9185207f46184671924e24bc1ce8930838f071c338869a9027202c40983b10ffd27b65148e4b073227b25bfc0d5026125ce027900c915322a4124824112e528a67258a0a930309044c044d7809a135a486c90d10a9289e5138a2918a1289e1e783db18991c6651387191b6d2dee5bd8c6707aa31825bdc3d907ae36925bcc3a71d712dd605280b89637234415a88b895fb02e40528b7495f3396c0ff8c289397224c17f8822911322244e54ad380f23f5a418c83105de2442567c18b04392a5e63b8c7f079e31ea549c1c11739135e26b81a88e371c6c26084c31b490f4654983db07a237c2549cde507a63782515ca2b16f62dfc1e78b80945728ac1ed83d1181d28ae5fd83d317e928a61e88d12944f36dc1e983db1b3d16a600485a8944b33f462383d31a0522b611f88ac943f2f2450bcb8703fe2eb24d4c9a91b3a285c5df49a99352285c1b38bc0935326a45e24a1786d60db46cd49db9b6607fc6ab49d993b20924120879493b31d6c121873e919f32cc7bc80bf2002014a454c8a90486233a4decf6f0839046617781189377149c75185d0937308cc4a9406980d2) (ReplayFast.packedGroup 6 0x18742ad847109f10cc603984f285e709247d9900e849308a4199833d06821592025c7e906661f943f587dd02fe012a114c2290682397c39482290ae610ec32987e90dbe1f94312817f1dea1b6432b82f284531fa436287e108de16e4114824905df0e5c1d587e70f82299434f86c90d7a040c522424984521b141d387da84531b1431984910d8a3c9c3f087e90876092436f87e70e523dc43c4817d05de2914313811d0b7211bc2bc86d10da61a5435086930dca0cc411482ca8dbf0ccc3ee424986661f743628f2704921ca234fc623067a0d0453286e5084b15e42bd88010fbd0926177853308761b143f0811d0b721fa4124808d0dbe3c5c34f86951522109236fcec71c91092617786230a6629a472482491d5201cc3a546c58fc21f9419986e30fd20cf41a087dd0d8a1f7c4b186df0f3d1b8e21e87dc8dbf189461786db0dfa1b9a342c47b014e1a122b2ca5d067e0d0421c8a4908610cce255849d095e159425287ab176a105c40c87d515be18b434086db0d8e0604207880d067a0ccc3ae86df0f2e13b42fb871d0fed0cce2b28417103218b43ea8adf0d021b8c3508181101e0adc199480f895612742578565094a1eac5da841710321f5456f862d0d021b6c3638181081e203427986df0f2e019c2fb8aaf0fed1b7e0cb880f0dbd1eae2b2841710321f5456f862d0d021b8c35086db0d8e0604207880d03e20be41988245047e094c3ae8797155e029431f86df8fee3cec3d54565881e1f7c20b833d067e1b7c1cb8564961b0e641cf87f48dbf1b7c20b87e48dbf18940c0857905721b7a581c1810572206a557c33d067e2aba57cc09916e92bd66a68cbf03fe362a576c2fd0572390a2b2c5d10ac92b7e19e833f072e0e642e887f68f2b08fc123879495b301cc08a45f78a3a17da566c2411dd9276619e81970e3a2762516c33d068215e42bd8a2c900b11c423788048f5f18dc1d5853e8b33189419e83410b323fd42bd87ae957f0cf419f83ad155f029c1ca462b8c56090c29c4a9782de1862549c2b30f012a4632984131ca52a062618b0e94fb1d541ab874e94cb146c28c8789032e1f6a407c4af003e0af40cd8f7b1df2076c12f47af8f5e258c4074a43947e1f6a342c01b001a0c3c3428f82947f0cf419f8a64874b0cf419f8523074a0e32329c4510ae51936329864c8f970a6c0d547b3867e0d043d985c70f9528b63d38963101120064b1879e890318942404573867e0d0453e445388a628fa0cbc52f067a0cfc0578394811f065c3ee87291502023c400841d0ae6290c19d834117ee2a4451685b115263b9a548c33b067a2a42549c33b152609ec6f14a43947e0cf438e810f148515ce257849d0ae52006047841510012a4e19e8341079e38c41b4810f1819200654084af093a15ac1a0833b152620047204a93895e12742b5833b067a0d040878bf710022a4671b83691c49023e2f88f69067a0d040474a818fca28fc21e87e094cb148c1c64a5d8c0e26f20cbc7dd032e1ca2521c33b067a0d043f087db0fbe0ec41ab8c00832f065c3ed87c11486291620987de948728fc3f084af06760cf41a083b106ae38c470983d51c66169c7e04a3f824a3e1a516c33b067a37dc700836917d117ce05785f28d9716d4759861d0ab61b2c60e46f78dee23724c0c2f10095238e6418cf50512383a2d7c5af050a19322d7c5af18a209bc62045af84da0a1c66d420f82f60a7416e85af041d20ce72189210d3610ec37e883307f5151e2a383a08def209437b88e291f7029c1d480bc91db01bc5ce48eb91da0cf427a84d10816275c4758fc909e6029c34883a9093e14fc30288f919323a8a47cc0a7017923ce28282d503dd23b626884151f9123ae291897285b7311c16d4387870e0122452c4c311490e1e12986fa853b0a741c348df89323faa453c1250b9922960188f4b068d1cb62ff82a8810b029c04247158a4a019a37dc0a504791a46053852307520e42336c4d3042f03d4832421185d20844102820a8423085c6658211186104062c7810085eb360c1388c6685b70b6c681424f85ea093c7c48691137d16861f585a1083919a6272857e8cc7128c24d84ec8697131c1a5465384e60a141448c688c9b193413882831b951936642826b18e518fe0cd823c8b27169c38c45638b0a306a2b0c7151d01143e1278dbc89f711e47b344c98946126c27942619eca09821d9c129076610ca0a3c0c901d604140a3445d8cde28c40dc8aa0884f188408d844714d10fe613a8ccc82c70bd40b1408383ce020c47c43d1836606d45dd43bf952634721b9c42707790d3e1e88a96868b158463642af84820aba19cc39b0a321bea19bcaf91302237a19ac18b03fa1db216dcc471ba209c464742c789421264277428f894203e624c84ec80470c8407c8023041f161415241d5898e39520cbc3a51eb900ae576866f051e28fc0dc8043058e12e45818b4700562b6427d82db041e07c455784bd004e06443318e750cda07541278196851f0a3c576802b05b60c7c1918337039a0cd44534337955e0b1c25c8fe316050cd601582c709722c0c57682db06420c8c12788a4858f00ac107808d043d00ae015828f95da19bc0d88aae80570a3c52e8323063e3f7459f820f03e22d1c557863f00562a2a147caaf148a2cbc0468562841f2d1c576828f041e07e42c98a5c851f))) (q (ReplayFast.packedGroup 6 0x7c19d825f011e086c3938381079e076c6c2438180361ff43f6894d0edd086e2d3804a83b7006c19d833d1bba2f5466f81bf14f9023e099801f0616076c047815104350ca6194804b057e006c025833b0682106408787ff0b4e0d3a199c01b067a0cfc4148921072e2c3421d8ca08653012c69e82bf067a0d044b184af003e0cfc20c87d1041e204c2e3825e841f006c19d833d068237a46f0836917b9006e1c083330096006c20c8341082a083c3e0833b067a0cfc316838d074a0ca44d483970d021b743778aaf014e132c28b85390ffe204c39985c718aa1ef21d2c333093a129403984f0871b18b4199804b082a083c3e08b0d0d021b74377838d10161fbc28c8538871b012c20c820f0f820cec19e8341071a1fb41d289a9021e164a1d2c3331a0e012a1c6c20f0f820ccc586804b08360cf41ab83ad1b4d0cce025841908360d0420a820f0f820cec19e8333147e26a408785a70e321ff43f687fb06ae0e646d343818096106c3f243338096106c3f282ef0096006c20c83330132169c1c082b70ea10e060258419041e007c19d83411c8a1c62199c3970302083c42882e90446006e199801b05e60e02199c33300360e9417c838c874b060410787c110a20e5c1cc8a42873f0ec4579438d856e1cf21c0c2b70eb10cce24e801b094a13c2198c3970ba22c3200dc01b05de1f9a194c20f0f820cec19e8341178e36a41b48d9e80371f0417982490a660bcc257849d0956129419487770662060400d432986521f92198c073032e19d2194c20f064f060417c885085e7106c025420f86520c9c3e0804b05e62764107841508360cc43aa874f0eb217dc39f433185e6083c6ca804b0ac60904549420f85e6127425284f113b2012c78384b31a7a161425282170a4a3bbc20a80a506460c94257801f067a097c74f820f059a2cec5568b31037a082473342f386520c9c3e0804b05e61054039841b09d6168c19985d9032e029405f83970662091c156876486630cc43fa4333809613ac3ca801a86631ea440b86c310150bce03982f30096106c0cb80a5017e13ac1d642f3809610641a0841505560c943e084af003e0054006833d067e0bcc3c7878d055a1e041908d3d01ea300c12f80eb0dc2171c18590010f22201c3c542f38096106420d841506520c9c15587c1003e00540068243055a0bbc40b880b0f5217dc1908d3d01ea300c3fa80eb0dc24002177c4eb0095092619e833f072e0e6c1cf85d10fe5006e257801f002a127400d84ab094a00343b487770ef21d841cf862d0a361224758862a84530f441df404b85de012c199833d067e0d0417987b70e52171c230822901ee10242ff824885e70e0402587b7061e0bbc19984af003e0cf41a082f2849313e408d838100961edc2e082ef0fca0ccc3ee82490bdd08a611482ef8826127419d84a5067a0d0417787df071a0e943ed87c106ae384c716836d06622ffa177c44f05de0e3619984310fb90bbe3e082ef06ae1f7a177c3810ca620143f4833d067e0d04714848b1c6213e421182ee87031fac1c086df088613e21c0c2fd090212bc24e83330ad60e3436f87e90ab611bc21684710aca0e0430e8473067a0d042ed8709084a197a2b2c33d1c6e122c717446f8dbe1fa42ad861d08de012c19f83410f7628b42e388110b6a176c38786fd05722ff2240c5b509f111be19e834108de258c23e822888df1fa41c686df08de112424086db0dfa1e7c2bd82b517f911be23786df071a012c3f4833f06821efc2e38815087a120436d86fd05721662237c7e908de1b7a238c6df0fd211bc22787e508e21faa27cc04b067e0d043db85c70fc111c63f4838d0dbe112424086db0dfa189422783330fd20cf41a089bd0aee1652227c7db074b0e948074431889e394a1c6c3330fba10c42b28397095e1274199856b067a0cfc1a084f908e215cc2488601071a1f6c1bf8e33079238da2b9c7e509f21fac23884310aca0e5c257849d066615ac19d833d067e0d042248e371c820dfc06e85d10ae513e622784f88ae70cf43e1836706da32540878c0489f310c4257849d066615ac3f487eb08be1f842ad84f90762291227cc33d068213e4719443180960cfc1a084310fd211bc1cb84af093a0ccc2b5833b067a0cfc1a08edb1c461f841d887db196e1f7a2b2c4af093a0ccc2b587e906760cfc2b2846f1c351596257849d066615ac19f8471067a38ac27cc3670f8111c63f4846f8ab61faa229c7c907621eca227c04b067e0d04218c5c70f6d10b619f8e3b091638f2179c2f304b90bde2e0830d1a950bce4b1841c84931fa41748c1684530ccc20e404b8fd210b430e8333067a0d04114804b08a61f743f0855b0492258c3ef85791a821b3c37e85948097012c394422986661fa421687dd04521f92124c7e9085a058c3cf42298b6e06044c0404b866608a43f482f3049210b42db82f70fc21f7402586cb148910b611487ea849308a412485b70fd50bce3f5844f0fb90926124833d067e0d0421682f30aee181c3078439086205ac21d8395091614fc11487e906661fac3ee87db0fce18742ad847314ca30aa216c33f068217f4246843085e709241798f8708760ccc11487e90fd61f7430e82f70ab6176c38786fd08263ec43ef42f3867a0d040b4840902da11dc179843b085a186428b82290fd20ccc3f587dd0fbe) (q (ReplayFast.packedGroup 6 0xba47e585f108520b64667408f90be2214421887710fa18b4047430f856a1ae442442b58c4e0c3c15a857b0525164e02d835d081e40522c3c07d0e1515862b09039163502ee07080ba89ab1354605457f85721e6a006c00d11d915f600686688ae700342e1456b801a161a096c00d0259159600686f28ab700347b64551801a2f822a0c00d0b7514e6006857e8a6b00347a2451b801a3fe228bc00d0c75143e006853489f3003436644f7801a3fea25ac00d202112ce0068fac82430034090423b801a08ea257c00d1f5d12b60068f54895700347c744a5801a3a6a24ec00d1e79121e0068efa890300343864471801a3b02237c00d1cc511760068e6088af00347324021801a008222ac00d0969114e6098c26889f081c1048c3887f30fe465e443189761bfa0e9c16d152d039624f84a709e501de0d7849f094e13cc31a80e503e2074c1cb8077084a182429f442d85d216ba1e8c1b107a1109e2df8454846f08dc1d2439180fe0e42212d01d003d0dce2a883728847401422e43bb8a4a18fa094c1290775104680f8340843701fc10d43fd93da27221dfc9bb07250e96280857c8723150462443338572191a196c17d09ed0c3e31386e683a703940d7849f0312129c0e9830f016e13cc2d8832b8452328c65f81bb170d0c3e0c582df93b633220e9c33301cb03943b6407780ee007c188876c80ef0d040c6830f00ee074c3da4077831a0c3c41b8c2905be06bc00f82e906821ee43f882b7160219ec33c868f0d2e01dc19585f51e550b7e614801f05d20d0478486970cf22c043ec401f8682062c196801f05be062c10e876c85bf074c16f8cb0803f06340c5801f1e021ed21c6c0a707210cb6175818d0316007c7808acf05f21d9a178c49f094e13c200fc01f0682062c11f820085bf359c104820084570bac156850e803f06340c58acf0efe007c178830305be048c38f401f803e0e3416084b1093e15b4115832c871b007c0c49030865b0d040c4818b065908ae1158341031a06240c58e4f04e632c41138ca6865b366469b82271ad108ae1a0818d0312062c6ae8d7f044e34aa00fc18b043a0d043a48241003e12c40c6849f095a0624253818b0efe1d9c17886211a3e2bac6608d4f032a08ac0d98763065a040434b87711f7215e42b18bb480ef06340c4832d1e120aac1c68756803f007c3af83a50f5a06340c582df02461cdc1a081950482062417d8d1e803f0bf41a0801f00ee0654567873a803f06340c582df02460e9400f83410ec61e8c3a087230482211c21340778312007c0c6818b05c216cc16f81231a56329c10e80768763105c23340778682407c39d87730e3e0acc223827300ed0e960c6818903160b8416f86070cc90e361598ef90f490d062cf8786867f3164189426799ae338c1338c4a85e30bc43b3433586120cd219ec49f0312129c278833b8b62073a199c18b03f90cc60f989ae86531dec67a42f38cae1a6419540e581320c2200fc12f003d02ee00680e51eaa3ebc04880ba8493279c1ce89f8845f0034117806b1f5a3cf4388422f801a030405f80a31e79083e0068ad901e203cc79e8f4883b700340398ff8838f134c0e58ee2832f0b8c16f85051f3904d60538fc280ef1884564832c80bb00342e285c91919012e03b8134803f06340c585cb05cd006e21c84330b7e11a200ac2fd05f621e2006c04b001a005400d841b0c821f92006c7c1001a012a00ac04b0f820054006c41b0492003200ac0150f82017400f801b0096043c08985a71f69017600d804b067616c40ed83691bbd0056025841b0fca0e5c006853300360ca4414824305fa0bec175801500ba0eb40cb87210d0a1e0a02ec7990e721efc0528f5e802b003429981d7157d003602e8015001a006c025833f0682105420d8419058201cc40b87ff041e2e84409881d0b8e0ccc22b882a80bb012c275800c802b003402584eb0fa1003600683a500ba0e340258015094a06ac19e871d1e0e09043c287810f160bcc3c981810c5a0e6424486db0d8e105479d878e80bb0cc41d2805d002a003425281ab045e005425281ab067a1c7478382f3038e1e9c1d887a0838f0efc0ca81c6877f1e4c3c583b187320ca20e3c1c707621e4a0e3c01b038e3a721d8c01b00961fcc61e867d0d0e3ea420a8808845f006c025833d0f3a1c7478387c30f0a027c28e8195045e19f433c86870d2e3ea424387c908221f3a198c7d100960cc420d881686630cf419f83310651007e00d804b06760cf42d88bd5003e2f5a1d2c015001a12940d5875b0e863c1c39f8747067a1c743a7851d0096105420d875507fa1d6202ec05d0e950e0628e83fc8653006c177405d801a0e3402e85b10095017600a84a503560cf402e801b06760ca41c081b9131d0e36252849d09e10e0600d833b067a34bc1b48d2c8653005425281ab1e0e1d1c3ce82af0f090bbe31688868437086463241db80360cec19e8ddd06da379a047c1810bed007e1b38bda801b0ca40258585057e34f42b1833d0682258c00d84af003e106c20c82ef1b2a149400687cf0f8e097c1628ba108a61f5c5908a9c801b012c2b182ef1b2a106420d82bf1a7a00340528525032e006c257801f06760d0412f821b1e620d3c1c0400d8096106400f800d01d6012c15f810f041e158c1778d95032e106420d8d3d067a0d044b1801b095e) (ReplayFast.packedGroup 6 0xae4313865b04e21a1420f8b0682ff2adc20f8aba826711d423b8007140604cc33483e102fe107c5ad8273160d05fe5b38273161104ce55b841f15762c441f0866882070e5c41440078876182c301847702fe0d64081818f0266001c55b85e9158a0d4455d867914d504ce23b817f02de10ec09983590206063c1828159157a0e745588abb149e2cac1e48a9f1252080c561418f87fa10f4496818f11b50ff6494818f11ad0c1621d860b0c0611dc23d8eaf184211e423b83fd0cd20c1455c867487fb11dc562839d0cea09c42d38fc10a962c2433c8b06860b11e423b866915720e7433d82890cf22d6a081c17f020613ac77f417f82660c140bf8073087605bc073815b05d205e44148397017d05fe099843b02de039c0ad82e9060a20a421d816f01ce056c1828f1f02fe11fc21d860b0c0611d423d83fd1552044c20c8a3314aa2eac12285e91cde15644828ab106da27321fec47508f629540c78baa82ff0ba40bf882886a73e8450a417f88ee11ec5db843f02fe27a2182c103060a0d4c21e82b9056e27ec27588d686a711dc15c82b7140e13ac46d43058556040c21d817502de039c78f8115016e1854301853e826704cc320841910de0ae4099882f05f219542a18854826711dc09984411fde19041248419140d09262bc833282ff11dc2a189c6820711dc12481330caa190418286590c7e1104502851902fe11dc20c8a0709d21b6c36b86c70d6e040c4e3430588ea24bc50583050a3211d4505892f08f6091c1fe8958864f09cc554424986a60c9c12480e7073f11d423b83591406283c22189f684930924193439d88ee2aec5588a79156d09261a980e708760e7c305860308f617bc174839d125227e4124844c873b11dc23d843d140a27a44968247073a214a1cfc475141611d4497824708ee280c23c8a0101ce2af41cf89f686b30d64224843d14110d664fe843f13e90c9e23a84770caa21ac417886d0cb211d44358247064d0d4e21d816f08ee0d4c0ac865506b21964210860b0c56180c21d85e90c7e18ac32085590ace2c0c4374421887605bc1a9815906b211dc32a86590ba611d423d8137075a29821acc5d3087605bc1a9815908ea21ac09b86551416146431586410c16180c2f48567141a188c23c8475140210ec0b781590c8218ac2b38a0d0af2156423b8a0308d60f7c1ac842114c518ae23a8477088f0fbc5078a03088e21aa1f7c3ef10e210fc43445d3887605bc1a981590caa11d423b847b0c560d4c5258475125e142e73e8a9486a711d41a98a9514d6142c7b1892e8a170d4c30586030876142c2f4847708f63abc54385d3140a107c7648a8c8c57196454445d38c16180c21d85e914d6156454a847908ee11ec7b1892b124e24b41ce843d160624a42b389328a170d4c54a847508ee11ec5098ebb0ba6142c4f8839d15110d4e1a98ec916221992226c24710a50fbe220844d14110d4e23b847b1d5e10ec305860308ea11e423583530cfa1a045ac86930bd217bc2b382e9156e0fbc500892f13d6280c5058a0d03fe108431185190af209c456d8713160e1a3c1668e9913610fbe340847708f63abc305860308760d4c5ac86930bde17a455b82e90ace15643158f9505720fbc419462b88ee11ec757847915e208243158b0312551a4e23b847b1d5e11d475d8a130ba6142c4f8839d16a51a061a9867d08ea11dc23d841f140a280c4f4892d073a1a04504850b075a2d82340c47508ee280c23c89ff0876182c30185e90ab2159c5818a068cfb10ec305860316ca19f42f485590ace2aec23a827d0d0224bc23c847b1256249c498893303020e7440d468588ea11dc189827116120b3456e81ff1d5624ba33ec47508ee11ec75d8a130ba6142c4f8839d16b9174e496843f12690d4e23b867d0cf22d941a98b650876182c30185e916ce174c1ec89fc86a711dc33c8abb0d0a0f5c1a98b428d0b24a4340c20915e519f623b847b1d5e2d541e6892913f2091c578467b96ce0a2455d4679883e0f344fa467588ee2a1c5468a79150519a63328a9914d609cc53b4665954a2c4c1388ac68cb30e7443684411409190623b86410caf195c225884c8caf21a421e88648cab11d423b847b13d227ac22088628ca7090c41d464791d21574473464188ea21ac23a8e7f13ed18fe7f78fd28c77139c243853e8c5724cc1238a108bef3a3c2e345d9868206340c485d90bee089c6528d3304e634a2310c18d03120af477c44258bfa18c4212461d831a062477c87628bef06340c58d5b195e09cc6b245f5856e176e15687408bb306346c68cbf04e635f22e8cb8717962ee22e4cc6718b609cc61f42c5858a0c4a283c16d183d015e02b900a8117022c28381ea8b8733dc13a8cd08b770b9c0bd823118ad16de048809508b916ce103802715162e8a2d7c4a709a6134402d80208b27139402e85730261031e0b780c6884f109c098408f8222023a065c2d7062d023e01c807d019605140398f79075604d427584e102de05b40b581691a7e00842c981930342067404745958b7e17aa09ec885056a2122047c14502de05b40b58039202a0fb41f9840f072e051408b803901ba0234047817d05f604f432c86550cae1b1c35b86d91eb20c3c2cc8595132a1aec4ee4599933e1aec50d45959e760d5c5c08966861f288c35d89a2811f0e5c03e808f061e))))) (q (q (q (ReplayFast.packedGroup 6 0x3202009c0110026003c26f859287d30e6c43940c58ac60e7c27984cf01890f9e16e81ec80bb0c7c02e806487cb0f9413e826518dd0f9663c82711b810f8e095812700410f860128c4d1df90f7e0e18068879f39bc01b80c08797233c4d443c9875239ea1d7c06b0242018405080b1095a0562023c0a5008e02e21cfc32101ea01821ced01b05c10dde052806086b319342e18c4486ab131c279405180aa0144030414583a20514030435386a60d5464e83d519150d561e483cb191d0d4e4878c9e853b02d407a82bf1a7a018427c8023053a0484043813086a30ddc1ba850308690b9609782e505c614542aa85c6868f14f40324003800616ea02bc00300ad0cb600184d4864f000c40f429d80060a720a3c003028d0c1600186ae85e7000c52640838006020a130c00304c1031600180c48047000c01142cb800631da162c003180d09d60018c7a80f7000c03d426f80061532127c0030a8908ee00184848407000c63541d98006326a0e8c0032029063e0018dd482ff000c809417b80062a720bcc0031ec905d60018f8282df000c25240d38006034a0afc0030b790576001848082a7000c60c415180063afa09bc00308e104760018e9681d7000c73b40c980060322032c0030c310186001817a809b05f417d82f30659011e00180950122117404c8323014a05ec7c1855b033a14a201ec0030a9a1002017c00300ae0d82012c04d03963ca2003c4a3093613c2001c02f022200bc2d8811d026e01945358ac707a6011c1aa803d005e001c00184750c2226f41f48113004a2ac451984bf008a0da4030834680cb011c08e8137005e03ac14484c10226057c0a9802502a201141b483cf068e1ab4325815d00c903ae01780eb02bf001c00183e908ea11e42d8841c81d704740238355007a00bc0a88ef10986044c0a9815f008a3f6408e80ea808f05d4023816e82eb011c55a416f823a2a141448b5082a704745238289145d054608e8b4b05122a0a075c1bf15f500f60038003075e0f8c1f28136806b0fac7e0402f805e04745968035162a0a145544035805e0474596816f15fe001c0018aa9051229ec0668153006a2c641fa803d01d500d60178b29006a2b5c0038003023a2cb4554828914f6054c23b847902de2bfc55c8b21079e054452d821f058a07620a8c02f155205bc57f811d165a0a2453d80cd000e05440014035805e04745968aa9051229ec0b78aff059a1984251861102ea1a2c1538b2b163e001c0018153019a185457383130432296c59485b3147a00d402681cb04763cb20a8c3ed02a105be0b7826b005e09bc563817f155105be017816f04ea05e458a8b3d02ff001c00183eb0b5505e60b78179005e09d459680070006179c5a7417982de0374126800702fe000a0b7c24d005e001c001816f02f229ec0bfc9690cd105e6003800307ee00bc0888327165905be53f802f02222c520afca4716960da45a8402f800e000c23a8477023a00bc0af8ac704f62ab40a98a5e82bf0474017827f04ee2cf4003800302a63d5a08ec00700060fac08e402f805e2b1c1408a6a805f09f413f8a98804b00940178029145d00965418025148105760df8a72826f11dc23c8669157219ec546413388320b0a08ec5a71dfd046e0c085790afd001e08d860b000e180c21d85ee8237001c08d843b02de11dc1f78f8d073d001e003813306220e7c20c811c8267047421d860b0c0619040bf862a823b0ba423a8477023a28a408d81810c7e15e415c8588823b0ba408d800702f211dc1888353057220a41cb8ed28237001c21d811d02360c441cf816f01323c7a08dc11d08ea04cc4d882eb023611dc501843b02de11ec0ae8b351d5e04da08ec475026626c421d860b0c061904315886b02fa04740bf8a0c823b0bac23c8475140215e415c86270bf2047434b413388ea046c23b8a03000e05bc099862b10d60c347d582fb16562cd409bc41f166504ce003843b02de0c2c69c411b88ea11dc5018b11026626c42dc84791402001c21d817902ea05bc308811b05d604dc50685790c4e047434b8913065e21ac0af899b0132132c152810d02b1047623a8477140604742dc847b13d605e4235868d0cbe0b2c28c851d03a2282c74a897e826f2c4408d8475026626c421d860b0c0611e423b8137141e063c2f6846d0a91063e23a8007162204cc4d8811b026e283c21d860b0c060c44320817f8ace17a209bc47508ee280c23c8a01049e34f44cd4133800e182c0b782e3061a0c2c315411b82ea11d430882ab054a0ab44cd400788ee11e408d8ab908ea001c501892f08f604dc7578ee102fe0824775841f15e1046e23a8477000e280c497843b0c16180c23d811b0bd20e7c0c781331d5e04da0c7c6030c1610ec08d85e9073e2dbc099411b88ee11e408d83df0a91046e23a8477000e280c497811b026f04dc0c78b2b15c22b0c1018a9e831f3b8410a817e8237046c23a8477000e280c497847b1d5e3b840bf8213031e107c59a8b09029e09c4546418f96662c1c0a78271150d04de5338a4f14c607fc20f8a50823711d400386410c56159c506892f08ee11ec09b811b16563abc0fe4137800e11d44358641125e0f9c7e685a9026e063c5274137826e142a0c7ca571495046e23a8477000e280c0bf847508ee001c5018ee1125e0854435811b0c16180c21d862b0bde) (q (ReplayFast.packedGroup 6 0xda44db820918750f7e0588033024202441ef455b821211e416980828aab034c1e242d58a0a0b522a6c23f0681152e2e5905a83e7152c6b181f319c9152e104857486cb01ec04d405780ae0d9216ac2d503d115260bb80b88a8b18c418e453984a605ea296c3ef12fd146602b836282a7086c1698152826313ec03d81308a1f081c828415382a6080a285c3130b52097462c45038bba08245c243618bc20d8227dc0b300c113a602b835e87bb11a423283dd0b8d0896112834102920254119432999ca0ca463e44db83e20c7401144d58a4a08941a083230c6a14e403243d787ae0d4a260c35307b63902252c5c508a90ed627d858b08a903ee07d83b50839115e13783fa889f034c76e43618bca0192196c32d06c1078e11283410646078c16983df88ba018219dc44f20c10ca61388dc285db034c1fd426d85a60c4a0fcc1f904da2f941b38be284db0dac1b68df284670c8c22e8376841b14f405980650136164422b817484172dcc6198369186908160bb80be80db04140304063a056055a02cc4db0f9501560c9866f00c211bc10140238416008c0f88063014a015411e800104a63c1c05b833a80ab082c01180b700c6081402c8c9300aa01b41068b8d19d639bc1b48ce880db02dc5cc8d091cde0da4680405580c6082c01180590b0202dc1cb820500aa2e3467a8e6f19d212ec1ef8829139101560f880630646082c01180a50652016420f84a5046601fc102801f041a134c29e806d00aa025417f82ed02f607942e0857d0bd6131477e40558646026c192801100aa068c0ba826104da3362192c1ab0ab611bc030406d83920c9467240598416008c05b8063014a0ca4102832300da13045c684d31cde33a41b4805919d51306036820b004602dc03180a506520814191820d1732134c7378d0106d2342402ccbb320a640e402c900102de3ba2036c20b004602dc1028e6f20be07240368cdd171a33d467484bb07bd01b61058205041a018c05283290646417c0ce81c902de339413c84a48047018c01184c104160ca403f81f1014a3c1c294823d000214b403684f080470ca4031823304161304019807f03e2008c62684d303960fd4118c9d703d9008e10584c100c60ca403f80330466159411881c71a2e0afc011433b867608b2180c4bb0a8e1a8a17fc30105fe2182260cea900c5128e0a58060865308142518328894b0814627820d1889082e102820a852b1acc1d0420580c607c410281f30412081c61b8d6700fe029414a8f07047a405c0008253045a0cec036c609003e00cc036850f0a2e0b8a14ac209040a07cc6b38063040e30dc0f8823106460a5420fc03909490a5664188e304fa09c46ec8dc9052a152c12d825d05b2107a252c16f0b0e0142235cddb051231d21fac0a51dc61594093839e8687095c22a433187ea38320fccdfd17ce0da46fa41f58a7204da031c34308d60cc40f8820b03f207d41068cb91582022c6248f9d00fe079c28281510d221294250849909e607345cc806306d20db468484c11a1d018e250849909e607345cc8c611956010c0d784a900c5048e6d88123005d018e0318b98894b39bc68041f988d6082c1a1833103e22aac67a81f91962022c6248f9d00fe079c25084990a0a05442798c61035e07346538b8d00861a4425284a1097633c41b4836d19d633bc260c35d0a7a101408e44a59cde33a21a1c46b066207c410584a503ea083465c8ac106851296235820b066207c45558cf503f232c41a1cc491f3a128424c850502a213b2123c2471a15018e014806319e2192c25f86ad1a320d0c1e38fc08247048c7cb44a383ea083465c4485848a22b2235c33103e208140f98209040e359c59c8c37011631247ce807f0942126428281e702a2318427984ed1a6a06bc0e6869117d6010c2358e6f0a7a37e408e848506d2380c202835c890b130c678446b840a08245f58207186e382c23582050412382c5f58043004e07cc6b38207186e07c47ce84a10116381c59c80630c8618f423188cf1c0511ae1b68df91ce600ec58288e285330a640d483f982ea3e5a198c1f107f211ac198808b090a128c5c684a519ea13040e78e6f19d213543489039110233aa26ac48507f2129419881f11f3a141424c84a118922aac07544c1866207c42528f9d0a0a312424283f915561302251c1f10662022c1fc848519da11ac2528c491f3a02dc1c684a119de409c2518cea894b082c242c1f10662022c1fc846b041212942428a9b18923e745f584a10932141426a81cf1cde37e426180eb0d2240e481d8e0289ab07c47ce850518922a6c260c30513ad129610481f10662022c1fc846b090a31247ce80b71c0e0e342508e0b204e380c251c37f00e622b2242c3f90bad1206043847885030a0467b44779f3a01fc250847703cd11fe1cf820286630fe419483f9066111ee0a981ac88f304240304477803e00840d6812704a2065a23ac0050072300c0d643f9864a0fe4102820d19c911c6066802088db08fc410446b87f206f40db81c3194e00945c643f999ba08246ec42f585ea0fe2226c27d05023332221c177017911062ff860f0a7d10fe10f82d304450bd614482f4887b25f46d5442199c234bc0d88d86883f0344030440183d6275c0f589530942060c27843fd99c636240d88d3087ef06dc0de8ca885bf2a3c16f43f58512) (ReplayFast.packedGroup 6 0x261a0a9c00115e9020e0fe805380a63c1c0e480531e0e020c0e5821b033a067c05283bb0a4a1604191818b035e00040f884e7008e02fc0b78f0d192614f456c891d00ca03dc09e83c702be16840bc81ac81073d3c029c1f101161a440c581af000201cc0298a9b18923e747df84a1093212a416982cd005e020c15e81530a7e18c4088831d11be05541e78b7b035b1c6c0cc4153816614f4358856a810701cc0a9405380e607c416a818b0a923ce44ad89e5010608dc250849909520b34029411b938a273c4e6811b1391014e79c8073018240ac4ad854903e2014c29e82bd00ca06b42b5423185de27220a9cfbf059a0b4c54d84e109ce073c0a985ff0a7a32cc152830e82a73f3c0c58c491f7e0b4c29f811d09f60a7c0a9420794560db4515836b1c32321c1e98e1283ef021c73841e39dd2300c18740fb81f6036a09ec40f0b22093c22b402389ce1384303855106350006000813d0de900060fb8f0709a63bbc2cf80a50646000409e8023189a02e414e8ee2804707dc78384d31dde02941918001027a008c0f880b9042e275c037837703c6021c0f641f7800204f401181f1046218d41e4841b11662e9c2428399047a14ec0fb82d5058e00dc05a88eb082a08fc1ab810f0ab6144c1038ab2858f1524182423d80022592118c001027a008c0f8825313ae1324118853d047a02d40fb82d503d20b4c18f806502fe1ac41cf8590847b00040f8847f017108c600081f108fe02f20f9c45d09f5054622a8f33095d000e2b688cc800300040f8813d0046054445a85b10646094c16383871e2a3ffc269851104360b4c166800282a3000409e802303e207cc19180a51dde149413a807f02a20b4c11841f3827a07c42088001004607cc31a841b0b4a2e9c1e488b3090a0e6418c805d1f7e08f4189431983e214ec6248a8e83e7000415581f1027a008c17482530f5e22cc0f98631079212142a18ba683e704f40f882530f5e22cc20880010046136c0488149012a11740f9823d827a07c42088091012a11740118149029e05547378ba70a0e13ec800859883e72a6c7ce8fbf059a13ec25082c30a7e28e4396415186463c5410d815083573bf42c640ed89be13940058318800303b40528323027a07c42088023035602440a4809503e608f4783800083e7134c0288324835703b40528323027a07c401181ab09ea000411e850f1e290006000822c83570c8c7778f070a4a086c03f84d31f2e06ac0f9853d00ca076414f89d71ce213ea0f9c5451d1103b609e81f10822008c73781f301d909160588478847f091411f433b89be0c6602e8137063107ce0488155029e0254283851b08ba0eba076c13d116a07c4208808d00460ba47cb8f290b260e5c29d853d016e0eac45980ed08320cec2d188af03e6140c02e81c308da112c24188c281db04f40f88f971e52164c05b8ba7116a0ea41d588b3090a02cc1cb88b713ae18947ce81f30a06070c0c084890db61b1c07681150072161c1cf88c081db03b407b85d5047f08fc4584593827a2e9c45a81f10b2618d420d853f079222cc6248599890a0e645474593827a22d40f8825313ae14fc7ce85ff03e6153638288c089ef3e7424c8400897f12cc25780be848f12fc26189b31a31082626285df058904f61238f39027a028c27b80a7014a01cc7398db120ba08245b844f7848e3ce4052813d03e23d24160828f08ff27940fb424788fe07240f882c104a61bec09e8246894b39bc289447f80e6008c23f81cf032619bc0a7803903e20416082836488ff04f42a68073035e008c7a384f715b202fc0b980f71cde11fc0e7819f0b26106c25283ac8b27008c0f8831d062617047a380bf17ea300c12984ed1e2a12dc24d84c5059a1644032848f083a0f1c0ccc19905b6227c81e856d83320b6c1b4889e88ff2b640b9807318063ba4201c1cf061f134c101413d80e6008c0f884eb09c2094c09e8f390182256c8158549014a028429e8053057a07dc0c582d503d6020c03284a9059a16440d6c11102bb01cc201840f01b636d401f84ae80a701cc06083ab0a7a04d42708f3900a60284051854912b6139c2758d3f1e9212b4255841d05960c7418981cf0aa206b40ae413d811a07c4275825300e604d427384e100460ba43d7847f06460294777859f008e3c1c1dd8c63017e086c0c981c9033a0e5c737853d00ca05bc28a85771dd22474358815f049e09bc0bc83fb087210ec09e856d13ba0ccc42d413d85d215b409e817d061e18a42cc456d924218b42b68f03057205944d2456d85720ab4425447f83e213ac12987af011a01cc27384e1004615b41cb8e6f0a7a02cc23a82ab0222144c179814900160c4c08e857700460ba411f8829131a0ccc4204475839e064c23a866f207e11fa2b6c1f109d6094c3d78073026a139c27080230a7e3d4c10280bf1ef232cc467863100f615d415582bd0222109418e831502aa0254257856d09523e74799456d83e2008c18a825308aa15b42be839d0e0e2f6411f897712ea25c43d8896e8afb0b3474783510a1115d67918f4682bf11542c8815f0637047418d456b88aa16440af811d0629159e01c858686772a6c19d450f843601fc4dc8304894b0c8c748852f04360c1219dc21b18920c120f2c28f1f39047618f8065023a12920d6c56b0b1e06b40f28eee84130cec1b4850f0676))) (q (ReplayFast.packedGroup 6 0x48e018800b000236ca018c00b001a313403b80230062068c31a8e7b0245068e005800d189a071403b808103450716018800b001a313403b80230d220714091cdb1001e010400284df06ba102c26e81ff09ca07c400084f7175a346c20681b51cda048c6a841c5801a36c4007800b189a01dc0d1c02303e213dc16f403183fe00c4006863503e201dc005853f189a31240b740318e3a0034272863503e2008c03b800b000214cc1f080370a7e3134624843d1a360b7c0af8367006225046aa419d9b462f2469384c3036a30920bfc37f07421ad4569415386ee28e2019cbc3178200cc5df40ed998633140768cc68063118c1bf8294801b01dc7378001001a332c0ce815f03aa0674777802300623ca40208efd096e064c006817f000214cc0a982ab03461cd435181c50d4e19cc35f869d1d3a0e8a0d1ceef004a00045c3415383aa00c40ce8eef00463ca402084dd0e3a009403b800d02fe275c2188b9113563a945c9837f11920aec4e84031801a00040188cca808713f402140799f2e0d8a021c07906fe0dbc2314031833a057c0068001194605fc01881fb008610c2019c37f0a8e4022006c00d033a3bbc01184d3001628e2006c033001a06740bf8023099200040af8d270986010c0da88d11fb20f1c2af8fc11b7500ce0ce8eef006600940fd4033833a07ec018c031033a07c4011807703d600cc07283df020e0d92018c19d02fe008c00581530346265c29f860f0e0900360ce8eef0046002c00684d31471003629980770046275c072817f033a3bbc0ea800d006207fc0008d1b02be010c0da8734806306740fd400d83fe0004058802503d6346c0af80311d861a94353863d0d7e0e841be840b087a118c6aa8081001a0dea0eac19d00160b7a0bfc023001606740bf81d483e735b467d81ff1c39075600082df03f60dac1b6843d03aa057a0bfc11302fd057e000815e82ff06740f5800b1ea607cc0d1817e83e70674011800b05be00041aa81a31cf6409c21e836702bd068e01181531dde00942ff854c833b008c4eb81f100ee002c03f8f9d1ffe149478384d31d5200cc1fa408b8316137c045835d0b060172076c37f060101de00581f118e207f40ce80770c6a31341d2853e80ef07c400581fd00463b1c4eb89e5017900f642988cc801700f4076858506420ea4011800103e214ec26f81a303fa02dc7378201001607cc0488095029207dc27d846f00ee1d120d1c0ed007a18d429d81d909ca137c190818b0a0a11540bc8d3c81db068c0f880b7007a18d41d480010a7639bc26f8211040207ac0f981f70b4e168c2d880ed012202540a7815516f610643e2851a8017139431a800b067508460f8803d034614ec0f341f39b6240bc01741e78b4618d40c58a9b00ba0c142828ffe834707f4011803d09be07c40ce81e7018e068a0f3cc6501520b520d1c53b0609065e45d88dd11aa22ac1c088d882d3214c46e40c78002294c57b82151541016607a83210b1e258c165806501ae05a42078409085e0f0a01ec1e7032e0eac1d480230a7a14ec02c8eef007903160488095029207ca01ec1eb0002080473780b3011a0e5c0f881a3073e03d408b903f0ace05240028115062636c479482ab025e07dc06380c5007a107426283fb05de10ec106c9dd0716216a0d1c2c31182054a02cc02313ae14ec29e80b303e22a6c7ce8fff1e0e107c10681a3073e300c02c82dd03a5083626986a920ca0fe20afc15f1b4507ee0008a1e83ef000421e898902be0da450b41eb80022b4457b81ff154107a6267859083cf008c4eb81fd032e07c457e41cb810e07b40f581270a4a15920cbc0b5016e06740fe8197063e0b4c23c4197816e07f40ce80b5004607c44eb81f703d20c8c11c866d00c1022e0f481e709421df2011c4eb03f607240e58073004606bc000808b05f2364c68f8d97177a010c0918e6f1b1d048e1b68734811707c40fd81c91e0e008c000820101161a440e58f9d0a0a12a462487af1f7e01fc54d84e100e606bc73781230426084415e853d003e07c41068009012a0bfc2f785eb04ba065c0978fa28427347c6cb8bbd1b1e3644021887a83f701cc27381cf0396008c0d7800103e2080403f89b903f614fc3188213043606840cd84770116025401d869105fe40e44d4421b9ef2064c3378ea9061d084e6c98cc11b2e2ef425e8f0d1b1e0db403441fb80e6072c73781cf075240e400081af00460be40fd4211800226241098b87198a0da466141fb9982365c6c88bbd1b1e12f481d41cb804606720d6c00115a207ec550419f800233240fd8d56833b00041088cc1185a08546cb402389d6008a0c0c9dd132a24e442d4083933628044bf80c313d5014e0c086ba804701cc0ce80bf01060814659807b1ea63de401184e109ce04d402981f102de18042ba82bd063a109418a8155012a05442be839c833b008c27080730106014c77781f1016611d4538831d02920bca011c0730106014c318816f0c6213842738073026a020c0298eef035e00040f880b30a7639bc23a82bd033a05b4047814900163e5c2d48313004636c412c854b1d5e142422a824f04de1c6c38c8198833b07c40ce8155029e141c179419d8626142c18f817918b105be6598f79040a063c1e78f5305be00041e4853f065a147c21e89a91d4a27041bf8d551b5e07fc663415f8002) (q (ReplayFast.packedGroup 6 0x139c270815105ce147c2be843b12410846096802108ca0bb20f6c2e903620aac0e681030181079e21d83ef076601d20eac3ef00ea103c0968cf30aad06e604381ee836b39042608e2106a501d623e8074836316c4161419b93c211920a5c00d12b617ea03ac0750892112c43840fd846202ee463824112d90036006800b0336015e15c8932801b002c00683ab125e002c0cd80fd001a0e5c02b8f5910521b6c17486fd029624ca02bc00d0756002c497800d072e002c02b400d801a03f40398d3f017e030405080a31e8e12ac05d8676833713ac07e416183363c1a0afcdb108163cd2076c36b1bb9027e05a8060801b00340e480fc803308dc0d1400f876a0192006c00d1e0e0aac007800b00320ea41d580ed013e057c0058bb082bf0e5c0b088291eb20ba436d86fd0297007c2a882150b35027e155888d0586225c449889d013e14740af4019801a0aac005814b01fa0af40d88fb30826116c499800b105e0bec00c41b181fa01cc270800d040a052c318800b0362247c1e783cb04a614fa0d8c0fd09ce13840068c29057a052c31882ab0016058452a882917de1a2417482eb04a615dc2bd801f023a23f20b0c00b1265057e450854307060e64175889b17de22442c78538829700346148f07001e002c20d80ed857e0b0444e888f111a224c44b8381082a226a006c2ab001600341cb83ab125e015e5f88934801b052c78382ab0016015c0e682bd09c204d405f820501823de4659802f014603b47d984170826003414b8ecd02be06d44d4415f924623fc3b588030c4e08442bd82931bf62fb467b84c3030903b6076862702be1dd447a890712ae247c49d857b0aba0bf4239851d0b2e1c0437c87030d921a0c32f86a10b6a0cbc489895102c220d42ea8291017609644a5824d076e036a0afc1b102be242c49f857b07321a220d8c92311fe2494313857b0aba19ac576405782960aac007800b11460b0c450855d06420bf40af889d1f6618dc20981131d9a39ec733805701820a5c702415f8aba1434576414b858203f6007800b1129037606e82f481db248c4ae82fd0295003e0d7815f01da071407e84d3001e300c0d48567205506a610b805106ee06a207ec15f01da07140f381350016054c0ea828d0c3a03d41538c03163617fc303860f04761ebc07e841d0956028403d80b882a7076465f8b8b03723292076c1e702be06bc076819309a61444337800f05363bf426489d7098a02a429e853b00ca054c77780a504ea2bf403f83e682a7064c33784d31e52028c02880b905323e5c14f88a68153064c3378f7902a5003e0f3815f035e1aa40d38005001e028c77780b9013602a477e40ed8016079c78382ab01da0e5c1d5823e81db0aac0af8135017e028c6d881af03ce275c2648f0700160f3c04280ed082e3f040d881b584a61eba0d8c9a91246245c14a891881db295475381ed008734140d881bf174900ce0218033036a03b4665415182a2063417341ed923e23bc12082ee80db159c03641e7835e07b426f81e70a4a14ec51c41e782be08a477780a503ce02e2114c4df03da064c337815f035e085c2d881151e52028c0288567017107b62d8800b1e0e158c0f641d984520f440df81bd173d072e2ab84aa82bf01bc03581af04be057c01289d70d523bbc05281cb073d057e0d7825f02be0694037806b0c6a137c01286a9042e3bbc1bb81d90a0a072a12fc2a50016044c12f83210cde0754150cae503622a9a12fcf07001607b408481af054a0394264806f00d60a9c1508441016a01840c180d504bd0ad666f81b11a590abe168825a854b002c7838563022607b2044c08906e902061fe83f701010a7e0028051060e40fc2f842958abe36b2137d00309f509660488095004108fe499892f11e209045f7423d866233ba11cc31d02ea0c520f6c8f1055e2402054c497093202a4832817503d908de17d882c8437093c7e042158ab2352a109c5410b4e352a03cc2fd05f620e202bcfb309a2015c03c8518842316742cd85790aba253a0a5c93d0a86255203cc14b00f100660be85890d7600620ffc127096507ee19f831c838b19bc0e281bb837606cc51841eb86d633e20eac2bb056624220c1c31f030507163378a3b036a2a9a0cac195056906761dc819c834720a448f419d89ba16341ae418387c611e20bfc12d0d8105be32b8a0313ee111443541198c4e046202bcf2116f2015a0afc52509ad048e28b802101a612d2045c96d118e0abc4c84081999234940d98d8880ef330c6d282731b01010e6918d2102fe346a019c033170d00ee18f8060806300e40e84023810e1ac2006c03b19aa3eca005c00b03e201dc0068635189a008c0918523189225cc0b740238e3a01dc011808109fe048a011c0230016003462681f100ee00042998123189233146638cad05be05fc1b58367170e00dc0af402380ee008c04081230a4613fa011c0771cde022c02186910816002c0068c4d0046137401880010339048e006800b0305022e0f8800d001631340218691011636c400284df06ba102c091803109ca00045e4840d06da39b40af408b9b62003c31a89530115010e01881230346010c005800d0c6a05bc03b40438e3a00342728635004601dc005800107c200dc6ac8dab1b46349c29f8367008625046d741a38016003462684e503e2008c03b807f0801) (ReplayFast.packedGroup 6 0x3f24203804f0d2205fc030407581aa0182009c00d00ba026431a84df09ca01d419185251e0e06dc29f86a920ca004c26a407580ba003427284df0c6a026400781df02a214ec04185a30376007c08e8429083206c446e846900ea2cda0ddc5a3010601740a8853b03be18d41e4800d1cde139426f808d001e002c2998219082a064446e81b1003b00741a041b180ca02cc00680970126026410b408380ba0544059853b072e077c0d886350792069c00684e509be025c0498099001e06ec2d183050106007c10bc11d0ae6117428d80c90261020e1748415010506ee0dd866e82a3077c31a800d09ca003c29f85a702a2007c05f8f47045e033448d415183be3de4006805d0c6a14fc7a9809909ca147c26f8097043202fc0a8831683bf06c415b85db00ba139431a80b70a7e003404980970162169c09141b18362069c02e800d0132003c0a986f6824701ac09141b18b4e003402e80930c6a02dc29f80b109ca025c007806b0bb2048a02ec1b1001a017446081cd1d3e2be43fc41cd834e06c40608397001e00340a9822305d2088202ec1b112b615248158377001a088c0d889850a92030429e800d0612168c02e8305062e132c05088f3043d06de00681df1ddd06c60068223043606c446040838116020c20c807505662b344b041b18436065e00781c71e0e18d41e4808b042e003410f81b10b46003c0e38f07011618d417483970a7602d40e6866f082a065a0d9c66f036606dc5504197832e020c0db8852844f31c4164853e843700dc007800d043e0ba40e38f0703020e5c1d4853d0a7602d40f3821b044320a446e421b93ae132410f81e1090207340f784cf0b2210fc35841e7838e022c0f38217882a065a0f3c5a3039a0786150866e839b019424088f28303003c0e38f0701160ba447c840b0302052e040814b06ce10820d8c08101160acc4cd83991331060646e854311a9052e15a8d84827b007c2574063814207ba029c8c11052018a01ac8c10ded00ce18b821c803b1d143a0874d07021d4a007c00f003a0eac7d9845b0f5e0d2c30b85210b62044c161871508260f2c4e288550492273200ec00d001e18c40198099003a0c7c18682f70b8217bc08583eb08c204bc27d814a803b003400781b10066073404c808d0c62014c2d884e11cde052c29d80fb0222042c2898327030200740ea813d0ada093c01a401d801a02642a885bf003a04c209ec63100ca3a1409e821a829700cc73781b109c216c400781cd00a6308c10287150796272207dc2fb05d6213a019c1b103ce003e006800f012e03ec1d585810c6e00cc0d884e7022613847bc80bf0f5e3d4c28f815103160e4431d8257095d00ce07d83ab00660f3c2d8811309c2081446787af0e2a26a44e689ad139e058c4c8403381f61604006800f012616c44eb81ef043a003400780fb022604d42d889d71d4a024c2c081ef0756057c20984171cde069c04c82ab0a660ba402580331352052c0cdc8e1032b05f435d85890af222f20a5c17d0482260c35d85710b1100ce01988cb11a622e44f188d08067052c0198ea6829709040be89750d76257a025c14b009626a20a5c82310be20f40ca884481f7044c006800f1cde16c404681b109ce13840e4819b003e0874088810b026a144c0a581e108aa17140ea8557093a049c12b80fa83ab233c29d81d48297003400781b1033608740898053013213840e48f070b62052c737808d0222144c0498fe70a6212a428288df04b615b40eac13519e610141a388ce8337003c006809900a616c4174886b02fa334c4cd415d8a7a14ec16b81d280c722fc47488e702c62312007c00f07563712025c825048220fa007c053001a044c08880b911f62dd4060902b01420e5c0078063044214540ae804b1392020c160840f0ade07520aec19b07ba3d82025c8dd10d625fc120804a8297277c4ca89dd10b615ec0be857e801f089c0a58317001a0c2408980c1072e02e4050854916ea23ec029821f11e6078427389850a7a003c10b414b844e0b04006811302160444185800d061202e4050902b0a9203045ba821f029607bc47984a904b614f40ae4227822603041cb8b7511f6014c11382c283ab11a40ea8a0e844f105410bc083139108560068097012601ac05b80b118461f8c09141ed88460642009c01309f507564fb8f8110d5014e006847d0362075431883c903da026404982c109c2139c0e48f0700a6007c10e85511a9617bc1f584611f8212a417281ee80a707b40ea81b102220aac0e682c1046207247838e6f09c20ba40818c2300ce0f2c4c8805313990646337802b04c62b8c2618191030a199c51b8a350cfe089c12541ed836207540f3c113058204440858b750a9240ac0068f3901420c243188223043e0c3447982c903de0c9c0aec06502ba08520eac229036207b40f380b3072e0444160800d01320aac10e823105e6075408182d9085a15642b7840f11160bf417d8b0310fd075611481b103da079c059800d022208c417981cd026a042c04b8099003e0aac0e481d5042d08c604684a483cf073409a800d012e024c04c801f05563de47a984e7097e138410e851503ce085c0f0834305c5048e30b8122845307b4111800c842f10a44904215895214140f4806483db06c40f6800d039a086404b809301320ba41558135062e040c05f8f791ea6)))) (q (q (ReplayFast.packedGroup 6 0x25c03585168013000c3d7851f0b0200347fe80a1013d000e00980091a7a003400886310006002c009832101ea02a427d8117016e0ea41cb809701320234004808b1cde018c26285eb0be21654303843b08c20fb402d82a920720aac21688290ada0832008c003003e002c009832101ea02a427d80b701660034049809701320024045853b1cde018c24b84c50022044401a811b03aa163c14d8058806b087426489d7003e0b742e680c91f2204b2008c0f50106018a001c0130116002405480f500c613140058e6f001a00d418682191dde0ba405b83a9072e025c04c808d00b60aac088801102020aa40ce8ef3087620a408c80028023002c009832101ea13ec006809901163ca414d8011023616fc098405b816e02cc07a8321022a3cdc0a283ed1de500d6009808b001202a407a8063098a03940058e6f001a0864777832109f602dc05983a90126025c04c80350202033c0ce8059883a016c1084035815214f429d800d001608647778013064203d427d83a9012e0264004808b2072016420e80350536057418b403581ea018c2628e6f05d202dc1cb81151cd20fb418b861f010e03f4081898f006a1c9c29682410c8d02a600980f50012022c2208f370552134c08980a8823714ec29e81d28193275c0dc821c805f007c25681568017002404580130642003400580c12056256c1d489d700c6125c26284c7043e06a405c83771df2040401780a103de0bdc088856d0235018e0d584f28017022c009800d00c602d44eb839f0016087c21f81b88017022c03180e5002602d41cf812107520c84035806f081614ec01b8009001a002c2998eef1e0e07742b28efd01ae032425b84c512c6044c20e83c70422173c04382db0652124c37486ab0a6e18bc229408785720adc4704063801231c4009844101160c8415484d30e5606a2004c013064200340c6800900c6021c04b8093016602dc23782bf022a10640a2408780c6002400985850642021a04fc21f0f9a07ba043c635031a137c006853b09ca01940bc84550a0a087a031c00d031a004c00486350a7e13942438255045d0026004808b0026003429d853d13ae03d419080630f9a13ec16782d90439018e07a832104de087c04380b916ea018a043c18d016a027c27c808702422dfa00bc3cd07ae388a004c08b001a063411780090026004419080f501aa400400b8251046604dc6d88099011a110479482a70556036412a89d7137a3f9c10e82e9062e308c2438569087604a446a88c70a86237209bc00d13ae3cba09acbdb037e338a094c921023325fc120811882470034113821e823b13e405f411990d626c408c8a0c811f0a8c29a408b80e604d400982bd01ea0454006808b0132023c20c828b1a79023e04982bd00e603d408a8621011e068424e84ab083a0334740408f857a01cc07a81150c422c6c067408b89d6004c31080730172028415e80f5022a028c25580c1026a0584190841d1d022c6c2c78561207226f47288ee50b9626141a34055855a059a016c02d057226740b2886e805b0ae4506401d9fa219ba009c01d0026003c00684e1005a0264049809700e604d469f820f08ba023c119808b016613ec02a86131cd2033c20784091c8a00446d840cf883a33cc0e5408b801a003c00980731a7e083c270801d045e081446780cf01c611044de40359bc637ac1b48bde805b004c007807316ea40ac2a484028047389471b8369182100762758013803a230400e85f5005a0034009802309ca025c04980990b46169c31883c9001e15042f484190a3600d42308e4509fe04a4243402d801a004c011801d09ca025c04985a7016e02c461182b70bb6048a011c0130b46139426f800d0612008c4c28549026d008e009801d0b4e00341848541032e352a00ec013001e003400585330046023404c8093012e007401681a71cde03944eb808b08ba146c08e853b0166051c27984cf0b5e05ec0648fe703d9051e059800d1cde025c0498099011a18c40058533098a054c17b8fe71f9606440a384fb0192109a08ec00d0c620f24220822f02be39a407189bc811700740118013005a39bc0d386310792003c05b840b18463d4c290813b1a963dfc174843b009e248446e404f8296022a016c00d013218c41918eef1ee23a7c78382190d52134c8328efd002213142ca8130803b004c26f84e5003a0c8c2cf8525036e07d200ec00d0026008c04b84df09ca024c04c86310792003c0d385a70b460bdc0168153082a0d7446e801d08ba146c01a85570daa39a425a4035801a308c73784e509be0234318800b0a6606c4109821903d900b600985a70046139405b8c231ea63dfc6a5843b05d2248410a4023804640ac2a4895b06ee0732011c00d002618c41e485cf001e002c29981c7006e3c1c01a853b016a013c4eb802302f600b423c805d8372087a016cb270056296401684bb09261bac3748ad50ca23f7c5368b1c809f0c24318821303ce087a011c9d70992184c267859109e6131410f82f7004607ba01ac00d006e06041114013806a3c1c354801109a601740068eef04323a7c29283230026003c027853d09e60984041c4c51c99013e01a8f0709a641940e380a8806b00d400988c0806b013c009800d00ba026401a404f834e004c006805d012e003c0a981e1016e02c401b80e513ae022c0a5840b09a2) (q (ReplayFast.packedGroup 6 0xa407180e9000a34fc25781cb06260c7c0364029805200140e58093012e062c033407d9f92021c25084a702fd019e001800f0a3501160768bd48053072c189831f005202c423c802900e60c4c001812b094e127c20c84ee8053001408a8cb308320c4c18f831d000606d40028003082e106427a81cf004a0c4c1d68029059a3a42014c0051dd2000c20c840f06260c7c01b83c7035e073c08d84d309da12dc0cc400582220012010c8a5005222947138020805337340228196804322940134005822604cc16080370396023400285130432025c001841700423aa405f80a700b62fe414784af010a00a418b83dd1e3a3ccc2238f111c7d00a602d830d036a23dc747815f0bca0fea010c10b082e0b042078037039602340028513000602cc27d802101960c5c31c812f058a126c26280fc8043000c14781cb006e023428984fb07fe08641d68e91016606bc2078097012606d40418067004217841b085e5019213642c8849b058900860018bf9078e0fec06b80210b5e010427684b7113e00a416d4005822200140e580a7014a00dc001841902ee05ac18e85a9051e3e740fd8e8f04ba153c32e8361036a0fea002c1cb011a00dc002810d020e01bc02fc51306c9001600281cb00fe01f4046803703f612e4179400583960ac4002402980520d24322805e804f065c0138ff281a304d403480d0800b103c002813281373e140f2400586260c7c17983ff04da04bc05f8313063e0c7420b81cb01360b040018005075a3a447de8003051e06d41bc818100ce020a0e9c00309e907461f28266839b01cc0e141cb837e062e03981ca82cf40ac0b3818b031a007c10f81fa837f105c0dec003037a030201bc0371cde06fc4ad83f1022906fe0df81131cde03020e5c0030387106427a41bf9cde105c08981be83831f34745809e8187000424a8a191316269c0618a20837f000c0dec731017103fe4958933122a24c402189268193400405380c901fe0e520ddce09192e0a0c686412b825607fa0d9c1b3160611f451441b39fd2219a077c6bb01de16220d6c1ad15d102ee62f80bb1981058e48189471292058c488413b9052250a09acb97182209cc5e84119823204ec09a4025804a06ca0a8c1511a0900264da800882a7169c0a940898a2a02220d3c501034d06e60c68470836f0a742b141b58bc608220d9cacb03c5051601c81448363002472e8e4c8357056c08f8125078906a60bd8d1300f1067e0cf8d9281ab097412d80d51db1069e11a89e4833b0af46014101819e002415e825c801300240ce810105023112080c27b04f23142004c1010012339c1438c42833b09f413b827f190900ae0158a3706d22bba0cdd00109d102be319849081572fd405580af06bd065e5fd8273179d06561f5811101b906462fb825a830302cc7cc40df81be0a0c1358c6e82f73a4453a85f282f305ac0ab4167895e02e20b0cc89114a312a07fc42b01fd057e12d865d064d00ee01d825c81bb08f406e8d11050e312a0aec4ad0229054e1f98fc082a305440f58b8e82a30d9c1b68b9081ff0e2403040ad81fe02b41ad40899db221d4044414b90a622720a3c14704fe09a45c4414797a609945cd413b837a070c5ca413780ea0972081c1031b8104c6447822b112104a64e5803c8247053c00f85b68237134428c411999922f140e08d88822f0cac0a981d91705040e6f7827319c501460288f28820311ac66e40fd88ca15541fd40e5939e0c0c42a405985f6016206fcdc704e2320206ec2850e5d03665138a2481a333fc71282731b9d033e216835881930e3c1c985270855002e001804900161bea045c14900c101d60688074802f06d41a983d9002d00ee06a80d10076096a006c08b001902ee14182711afd02a60058f150091022e2268c3f04fe319a02dc9ed00b5021e5518fc90a560e32041c0dd0b9101e67488ed70be5018e250849909e1016e44489c880b3215c42d83e91105013e17c8cba809b0be403c404b81220892023c073008d010e1cd86ec806b0004100403383660782009c553055d00461918376801f0cf45fc400d98ba32fc1448d8c801700040eb400985060a1463f4003801e000c1d580091846133430b8fb308a20d2c22c845b0b02002c27580670796273442a89c3138e0ae4026400b80060eac00680090c6e0f2400780bf014636c46598c23099a185c7d9845108823d4c1a5845908b6160409d8a3905ee352c174841b082613241de800b02220a9c02588c1009e066a005ca3900160f2c00888e111ae236441288db01be230a008c043040e09044bd400f80e6003400183ab0012308c30b800f012e3ecc22d84590162074431b83c912e6160401284cd08823d4c1a584510276352c17481130e0a106c20984c911820ef4027834f104e0654472400f80060eac00680090b0218dc3e98122801702ec38c89c28013000c20d8003075600247bc8f5300161ebc4c2858107220b9c00680990065002e0018fb3001a1ebc004898501320eac05f851f010a3d4c7bc80a3031a127406c8439076100260398003075618dc1e4815f006e1604012800d0f5e002400580b10132185c7d980e50212105c27c84668017000c1d5844118e20aa4039800d00060eac3d78ffd0142088c2c0821f0a620c2c00788c1009e238441288bb0af60cca004c0030f5e003400480930162) (ReplayFast.packedGroup 6 0x5c40b5800d005201cc001800f045e036c12680050cc63f040e48177006e104c0cd80c11e9a0af415580a7014a06bc0f880af0922005c30d801500aa26a40fc821900722434489869b0d0e009c1cd824312f100e60a8804d1502013a01bc00d00e600a400e8003000a1074038803708c200e41db800f095d00e6002803708c2007405180a71b6210740b58003137a006c2c580f9010900de00e80a70052000c02d8005057a044401b8e8f0cc63f0447b403780e6003400e80a50146029c6d880290006016c002841d057a02840bb816b03e20d444de801b0bfe181c2c5816f08f613b46048d0d1a9212dc0c240298222007405380a5014205c40b5800d016600a4209848b057a01cc00280031b6a00fc0b38223043e0704479851501b610dc33183bc805300740538038803b003403980b9012e000c00780930052076c002801d006100a603980b90006001405f8f4d011a06bc08882c1057a144c3318fc1007601340148413074e122c2278cf300f500a6002800d00e602e405f8f4d00060b043318fc1012e024c007845d011a044428984fb039210741d680ad093a04b4069846102de005c025400d80c200dc087811300e6000c01480a50092169c0064029805202f401b806f0212043c04680051eee017a030c03700e6074a02bc919128a0e6c49b4029806e02d41cb810f022601cc037806b000a000c7bb84f50b4e001c20a841b00c201dc0c481a5038e060c0db844f00ae1c64014407780e6002c00640618002003202bc003015100e600183ac806f015c0308037017e081465985b1007100de01b8077000a015c7a680b300c2105400185a7000e01e433b800515960454601844f01e61aa408b800b0e32226203cc00500ae19dc0008061006e000c0318077000a015c7a6839708361054565811518063ba407983ad02361aa408b8f8502523e740fb403780c2138c2d685a300ee015c20d8415039e064c337808310ba000c01b83ad0a5e0084749807880ef16c403040399e8e00e41b24061800613d402b800500c201fc05f86771e8d01a638d807700d21742041c039020901fe0018061039e134c27684c5096e064c337866300ae02cc0028f4d035e00c408a819d123a03c407b90530076122c76e807b802e0662030c05702220af403080bf1ef23aa400280030cc60a3c7e089e50b5209740fd810080c3015c0028f4d0222023428982bd035e000c05986631f8200ec0308413074e122c679844f00db005c026819880c3015c05982bd0006198c01d80051f820e5c08880610002020a030c92f12020594417405780ae106c0de4057800613d405c80a50a92000c02b89e5034e128424c850501d5015e05c80a7014a028c4ad81bd08260d7c03681151ce606bc001866302a607f402680ff0282015c030406d8172104c15e80a7013a000c0fe8901122a24c4493833912550186105902d0c9e35846af8369175d01662f8801702c501564c9885912722752027c1f319f62fcc0c28d3a809b091c713404b90ca27dc0c389fa808704fc11640419386279c4fc89f3008627ea01bc1930cde300c7748202805b270c42a89c7088a0342014c83110a6250a013ca1d137e2682010c0ab02f500160c58004803302640aa808b0472181430685e8800b00140df8091012a039c0338419000613d40858037037e023400280e70a26106420b840f0006006401380bf1ef2029c01040278006198c0488095016613ec251811f035616bc68a83fa8043056c02d83eb01b9006600282bd02160aac01b81bf011a039c2898419082e0264207800305d2052402584fb0336400402d828f1f3a0b7c00c800300b626a441480c28033247c0a18852800b000c0e680030386001407a81cb064201ec15e8ad90c4212ac0d081ce800b000c0e681cb0032024c002801f012e009c28d83f30832000c0104027826600a40018037003204441558419082e103c0e58093000a007c04b845d03e20f1c0d78027017e08147548f79014e066c02d804101ca00b476f85c101123a3c21c8161032a06ec14381390366216a020cdf517ce382c6fe84bb207900b641580fb0ca60bba014c133000600dc00c8111082e103c0e58093000a007c04b845d004e02fc1028f79014e066c4f681f902a20a0c5be8c8906d23242013c4170396006400183ad016600dc08884190126001400f809708ba023410e851300c22ecc14786631f0a3f9c09385af09da131408040198032001400183f302221064010c6630361006620c81d3006e072c04685130832105c207800500323ba408d8f470006073c05f80250cc60eb409b81a8803300dc0e5808d0a26106420b840f000a000c155810b00420a3c3318027017e3aa40538f9d00b60064000819e804f0e5c0598019026e000417c80ba80430aac046851300062ecc33180211e2201340138f79033607e2013c0b3026e033a010c0030cc60a3c0468513004202fc7548f79014e3e740cd80d503f2054402c80de8043000c3318397016604dc01085291f7e00d4027882912aa20d40be80ee8043170400182e101360eb2002c029021e106400184f500520fcc20c8417039601b4002840f01c600dc1e38003035e34fc0e784d309da08bc24e885d096e126c0208e5d03e2009c02a802119be3f645c54027872e00b40f8902d0e4e09cc0138dbf06d22f32036c0030386))) (q (q (ReplayFast.packedGroup 5 0x13d4089810b0022001c0a49001001e011c0c78db1018a05541748099051e3e740028db5001a01345d981110556016c00e82df009e1c5c00983db07aa325a009c67102750046003800300360bc40118121000a01bc27a81130212043c23c84150b460ebc008900102f2009405084af011e010c18283730026036a011c003003613d417885b1000e02e44ad80a101460572010c3ad06e2117a00dc073000e02e405080a300360cd4256401b800e01cc05c80a1014640ac01780c112b6006c0ac401581c2005200ec05b003a068c0008b7a8037001c001814d200229ba00ac123028a3dd409e400d8cc63f02003c029000e00340b98021040a043c6078442801b001c014800d0006008c20a841b002a02942cf80ab017e08bc4f7810f00ea016c0e840158046106c20a8007002a000c016806b00de042401580b108f201f400d805b077e0e4c08e849f0459006e016810f000e00a400d80250101006e011841b002a000c00d402b804600b4084841b000e00a400a80030e56400402d802b00a20202016c0230836001c0148015000602fc053805b023200ae02d801a804300141a68f770229001e014801500060e5c011841b000e0c8c019801b866e00b2003c0030046106c1d68007016a042420a801b0b3e13e4010401b8006008c20d83ad000e042480080b5016e01bc0358015001a018c184818300b9001e011841b082a00a400a800d000a000c0de808d0126025c7a6806700620eb41cb832302da071425c8037000e169c1e0803b08c2006c1c28337005500ee306816d086a05bc5918b0b04d22daa018c0030046106c1d680a7005200340de8093012e00140188066806f22a441182fb007900b60b482fb104900a62d88023802a074a00ec82913a500560398015058200740b88115083602940bb816b000a100c69e80cd1c8a06f200ac01d02e205dc0b58003000a003403980a10146029400a81150052104c0cd834d035e198c7e0802300e206e40168003028201a2016c151005a00dc13f814704ca0db46e840378e4e011413983671b7d00b639281028047000c00a800d00e6073c26984ed096e0074002816b02ee02840528171022a00a414780850826198c1e08fc103360d340d780b3091e122c111821f013e10cc47985e9005a0d143938023057227ec4378445140d00a620e8403051e3a040668e45013d005600e8177006e104c0018029000a0af405380a5002a198c14781e9077a0214013848d06e6019409f82c4804f12442fe8648802b00dc001800d00e600a400282bd022200740b8816b001e198c1478fc1045e021406d819104b600542468467061a25aa00ac111003a) (ReplayFast.packedGroup 4 0x24009c111001d00460398007001e00040a78548801f001c000816d001e08c40ab400f800200140078011011a3ddc2894011800e00040b68159001e044c03982e90cde064c0b981770022002c11c84430066031c22d8397029500460078007062200040b6815905d2044c0398001063e185c0bb832106460014001844300660e5c2458053082a33f403180211e5d003e0008007000a00340468095001e00040b981770032001a007cf5b0a2500362a48001800e00140088095002a0004003801101220254006801f07be146a006c011000e05241228007002205540a48001000a36d4048809500063d1c08a851b0d6203cc0c684b105e22fe47de844f035e169c03640018006001400380111b6a026408985b10222042c5d9800f09ea0a3c006819d008e01347ce8001006a004c05f80a3014e36c406e80cf00ae3a3c51580d918a6081c3784013800e00440018099000a00343318db5016613ec0ba84a3023e04941e180588003001c00880030b620a3c002800d0cc6044c007810b022236d40a481550116031480080850026104c01383bd002e0104003801102aa04440028db5000616c400680130826198c089800f018a0a3c085808b010a009c1de801709ea05248008047031e36c404c8f9d035e2ecc000891900ae00e2009c0030b62)) (q (ReplayFast.packedGroup 1 0x3c0018001063e0c84003868b01c219bc0c9800500260714006809915363dd400581ad0261000e00780030012054c2d3866280130044000831f0642) (ReplayFast.packedGroup 0 0xf021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23584 : (runProg 6 (evenMask 217) (s23584,get4 s23584 0) p23584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h72 h76 h82 h88 h90 h96 h100 h102 h108 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23584 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4668,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1085,(R (R Z5803 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u108 Z2217 108),Z6852,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3250 127),Z7701,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z227 65),Z5183,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1304 26),Z6130,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2475 u44 44),Z7121,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3566⟩,⟨⟨(R u79 Z557 79),(R (R Z5343 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1515 32),Z6406,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2739 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3863⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5478 u38 38) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1989,Z6747,Z1989,Z1989⟩,⟨(R u127 Z3049 127),(R Z7491 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5058,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5857,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2301,(R Z6908 u82 82),Z2301,Z2301⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7755,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5206,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1388,(R (R Z6178 u82 82) u88 88),Z1388,Z1388⟩,⟨(R u113 Z2530 113),(R Z7172 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3619⟩,⟨⟨(R u79 Z646 79),(R Z5379 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6472,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2837 127),(R Z7311 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4132⟩,⟨⟨Z951,Z5635,Z951,Z951⟩,⟨(R (R Z2053 u8 8) u38 38),Z6769,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u108 Z3100 108),(R Z7527 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4440⟩⟩,⟨⟨⟨Z88,Z5098,Z88,Z88⟩,⟨(R u32 Z1187 32),Z5992,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2352,(R Z7040 u82 82),Z2352,Z2352⟩,⟨Z3328,Z7839,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5245,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u76 Z1440 76),(R (R Z6226 u82 82) u118 118),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2550 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3691⟩,⟨⟨Z695,Z5397,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6546,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2912,(R Z7360 u118 118),Z2912,Z2912⟩,Z4202⟩,⟨⟨Z984,(R (R (R Z5753 u38 38) u100 100) u102 102),Z984,Z984⟩,⟨Z2133,(R Z6797 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3154 127),Z7571,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z4556 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5156 u100 100),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1287,Z6076,Z1287,Z1287⟩,⟨(R Z2396 u102 102),(R Z7085 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3465⟩,⟨⟨(R u76 Z486 76),(R (R Z5283 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1495,(R Z6344 u118 118),Z1495,Z1495⟩,⟨(R u116 Z2680 116),(R Z7229 u82 82),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3763⟩,⟨⟨(R u15 Z727 15),(R (R Z5434 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R Z6648 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u26 Z2984 26),Z7425,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4256⟩,⟨⟨Z1058,(R Z5786 u100 100),Z1058,Z1058⟩,⟨(R u108 Z2166 108),Z6828,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3213,Z7646,Z3213,Z3213⟩,(R (R Z4604 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1089,(R (R Z5810 u38 38) u102 102),Z1089,Z1089⟩,⟨Z2241,Z6865,Z2241,Z2241⟩,⟨(R u127 Z3254 127),Z7714,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z238 65),Z5190,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1308 26),Z6144,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2479 u44 44),Z7130,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3578⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5350,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u26 Z1519 26),Z6428,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2750 u118 118),(R (R Z7263 u82 82) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5497,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2007,(R Z6751 u82 82),Z2007,Z2007⟩,⟨(R u127 Z3057 127),(R Z7505 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5073,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z5871,Z1133,Z1133⟩,⟨Z2328,(R Z6932 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3272 63),Z7770,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5212 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,(R Z6188 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z7181 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3635⟩,⟨⟨(R u79 Z657 79),(R (R Z5383 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1624 32),(R Z6488 u118 118),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u127 Z2847 127),Z7320,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨Z966,Z5648,Z966,Z966⟩,⟨(R u72 Z2066 72),(R Z6777 u118 118),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u116 Z3112 116),(R Z7533 u88 88),(R u116 Z3112 116),(R u116 Z3112 116)⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5123,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1200 32),Z6030,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2360,(R Z7044 u82 82),Z2360,Z2360⟩,Z3357⟩,⟨⟨(R u65 Z434 65),(R Z5269 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1470 u31 31),Z6242,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2575 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3722⟩,⟨⟨Z705,Z5402,Z705,Z705⟩,⟨(R Z1737 u38 38),Z6566,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2946 113),Z7379,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4218 u38 38) u102 102)⟩,⟨⟨(R u116 Z1005 116),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2141,(R (R Z6804 u88 88) u118 118),Z2141,Z2141⟩,⟨(R u127 Z3165 127),(R Z7586 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z5160 u38 38) u102 102),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u26 Z1292 26),(R Z6102 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2400 u102 102),Z7096,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3495⟩,⟨⟨(R u76 Z500 76),Z5309,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1500,(R Z6358 u88 88),Z1500,Z1500⟩,⟨(R u116 Z2688 116),(R Z7238 u82 82),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3816⟩,⟨⟨(R u79 Z747 79),Z5441,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,(R Z6696 u118 118),Z1822,Z1822⟩,⟨Z3008,Z7443,Z3008,Z3008⟩,(R Z4274 u100 100)⟩,⟨⟨Z1071,(R (R Z5791 u38 38) u102 102),Z1071,Z1071⟩,⟨(R u108 Z2173 108),Z6835,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3224 u118 118),Z7654,(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R (R Z4616 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,(R (R Z5814 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u108 Z2274 108),Z6880,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3258 127),Z7733,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u72 Z275 72),Z5196,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1364 u31 31),Z6156,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2504 u80 80),Z7138,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3593⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5356,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1546,Z6446,Z1546,Z1546⟩,⟨(R Z2777 u38 38),(R Z7277 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3879⟩,⟨⟨Z887,(R (R (R Z5608 u38 38) u100 100) u102 102),Z887,Z887⟩,⟨Z2027,(R Z6755 u82 82),Z2027,Z2027⟩,⟨Z3068,(R Z7513 u88 88),Z3068,Z3068⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5081,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R Z5962 u82 82),Z1167,Z1167⟩,⟨Z2342,(R (R Z6957 u88 88) u118 118),Z2342,Z2342⟩,⟨(R u127 Z3292 127),Z7783,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u72 Z380 72),Z5216,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u26 Z1398 26),(R Z6196 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2538 113),(R Z7191 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3644⟩,⟨⟨Z669,(R (R Z5387 u38 38) u102 102),Z669,Z669⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6500,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2855,Z7336,Z2855,Z2855⟩,Z4176⟩,⟨⟨Z971,(R (R Z5676 u38 38) u102 102),Z971,Z971⟩,⟨Z2084,Z6783,Z2084,Z2084⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7545 u88 88),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5135,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,Z6044,Z1273,Z1273⟩,⟨Z2377,(R Z7052 u82 82),Z2377,Z2377⟩,Z3378⟩,⟨⟨(R u65 Z446 65),(R Z5275 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,(R Z6294 u88 88),Z1480,Z1480⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7216 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3739⟩,⟨⟨Z715,Z5408,Z715,Z715⟩,⟨(R Z1762 u100 100),Z6600,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2955 113),(R Z7401 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4228⟩,⟨⟨Z1023,(R Z5766 u100 100),Z1023,Z1023⟩,⟨Z2145,Z6814,Z2145,Z2145⟩,⟨Z3192,Z7596,Z3192,Z3192⟩,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5164 u38 38) u102 102),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u26 Z1296 26),(R Z6114 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7105 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3510⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5318 u38 38) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1504 32),(R Z6372 u88 88),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7242 u82 82),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3830⟩,⟨⟨(R u79 Z751 79),(R Z5469 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R Z6714 u82 82),Z1912,Z1912⟩,⟨(R Z3015 u90 90),Z7453,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4290⟩,⟨⟨Z1076,(R (R Z5795 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u108 Z2177 108),Z6840,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3228 u118 118),Z7677,(R Z3228 u118 118),(R Z3228 u118 118)⟩,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,Z5832,Z1110,Z1110⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z6903 u82 82) u88 88),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3263 127),Z7740,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u72 Z287 72),Z5201,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1375,Z6168,Z1375,Z1375⟩,⟨(R u113 Z2526 113),Z7157,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3615⟩,⟨⟨(R u15 Z621 15),(R Z5375 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1550 u96 96),Z6456,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u63 Z2814 63),(R (R Z7292 u82 82) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3883⟩,⟨⟨Z940,(R (R Z5617 u38 38) u102 102),Z940,Z940⟩,⟨Z2035,(R (R Z6762 u82 82) u118 118),Z2035,Z2035⟩,⟨(R Z3094 u44 44),(R Z7521 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5087,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1177 u88 88),Z5978,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,(R Z6999 u118 118),Z2347,Z2347⟩,⟨(R Z3316 u96 96),(R Z7796 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5237 u100 100),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z6210 u82 82),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u49 Z2546 49),(R (R Z7200 u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3683⟩,⟨⟨Z690,Z5391,Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6526 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2884 u52 52),Z7354,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z4188⟩,⟨⟨Z976,Z5696,Z976,Z976⟩,⟨Z2125,(R Z6793 u88 88),Z2125,Z2125⟩,⟨(R u63 Z3140 63),(R Z7563 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4498⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5150 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1282 u90 90),Z6054,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2386,(R Z7080 u118 118),Z2386,Z2386⟩,Z3454⟩,⟨⟨(R u65 Z452 65),(R (R Z5279 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z6310,Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3759⟩,⟨⟨(R Z719 u80 80),Z5415,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1788,(R Z6624 u118 118),Z1788,Z1788⟩,⟨Z2965,(R (R Z7409 u88 88) u118 118),Z2965,Z2965⟩,Z4240⟩,⟨⟨Z1048,(R Z5777 u100 100),Z1048,Z1048⟩,⟨Z2155,Z6821,Z2155,Z2155⟩,⟨Z3197,(R Z7641 u118 118),Z3197,Z3197⟩,(R (R Z4590 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5177,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1300 26),Z6122,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7111,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3536⟩,⟨⟨(R u79 Z550 79),Z5325,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6398 u88 88),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2706 49),(R Z7248 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3858⟩,⟨⟨(R u79 Z755 79),(R (R Z5473 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1922 u102 102),Z6735,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3024 63),(R Z7472 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4304⟩,⟨⟨Z1080,(R (R Z5799 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2182,(R Z6846 u118 118),Z2182,Z2182⟩,⟨(R u63 Z3235 63),(R Z7695 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R (R Z5807 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u108 Z2218 108),(R Z6854 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3251 127),(R Z7703 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z232 65),Z5187,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1305 26),Z6132,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2476 u44 44),(R Z7126 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3572⟩,⟨⟨(R u76 Z594 76),Z5345,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u32 Z1516 32),Z6410,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2743 113),(R Z7256 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5479 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,(R Z6748 u82 82),Z2002,Z2002⟩,⟨(R u127 Z3050 127),(R Z7500 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4324⟩⟩,⟨⟨⟨Z35,(R Z5063 u100 100),Z35,Z35⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5858,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2303,(R Z6910 u82 82),Z2303,Z2303⟩,⟨(R u63 Z3269 63),Z7758,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5207,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1389,(R Z6182 u82 82),Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620⟩,⟨⟨(R u79 Z647 79),(R Z5380 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6478,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2840 127),(R Z7312 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4138⟩,⟨⟨Z960,Z5639,Z960,Z960⟩,⟨(R (R Z2056 u8 8) u38 38),Z6771,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z7529 u88 88) u118 118),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1191 32),Z6016,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2354,(R Z7041 u82 82),Z2354,Z2354⟩,Z3351⟩,⟨⟨Z406,(R (R Z5249 u38 38) u102 102),Z406,Z406⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6228 u82 82) u118 118),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3716⟩,⟨⟨Z697,Z5399,Z697,Z697⟩,⟨(R Z1734 u38 38),Z6548,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2921 49),Z7361,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4204⟩,⟨⟨Z987,(R (R (R Z5754 u38 38) u100 100) u102 102),Z987,Z987⟩,⟨Z2134,(R Z6798 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3162 127),(R Z7576 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5157 u38 38) u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1289 26),Z6080,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2397,(R Z7089 u88 88),Z2397,Z2397⟩,Z3488⟩,⟨⟨(R u76 Z489 76),(R (R Z5284 u38 38) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1496,(R Z6350 u88 88),Z1496,Z1496⟩,⟨(R u116 Z2682 116),(R Z7231 u82 82),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3764⟩,⟨⟨(R u15 Z731 15),Z5436,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),Z6660,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2986,(R Z7432 u118 118),Z2986,Z2986⟩,Z4262⟩,⟨⟨Z1063,(R Z5787 u100 100),Z1063,Z1063⟩,⟨Z2168,Z6829,Z2168,Z2168⟩,⟨Z3216,Z7648,Z3216,Z3216⟩,(R (R Z4606 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,(R (R Z5811 u38 38) u102 102),Z1090,Z1090⟩,⟨(R u108 Z2269 108),Z6868,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3255 127),(R Z7716 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z239 65),Z5192,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1311 26),Z6146,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u108 Z2491 108),Z7131,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3579⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5351,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1534,Z6434,Z1534,Z1534⟩,⟨Z2768,(R Z7264 u82 82),Z2768,Z2768⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5503,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,(R Z6752 u82 82),Z2009,Z2009⟩,⟨(R u127 Z3061 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5076,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,Z5872,Z1142,Z1142⟩,⟨Z2330,(R Z6944 u118 118),Z2330,Z2330⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7775,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5213 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z6190 u82 82),Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3639⟩,⟨⟨(R u79 Z658 79),(R (R Z5384 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6490,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u127 Z2849 127),Z7321,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4158⟩,⟨⟨Z967,Z5652,Z967,Z967⟩,⟨(R u72 Z2076 72),Z6778,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u108 Z3113 108),(R (R Z7537 u88 88) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5125,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1205 u8 8),Z6032,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2361,(R Z7046 u82 82),Z2361,Z2361⟩,Z3359⟩,⟨⟨(R u65 Z437 65),(R Z5270 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1471 u31 31),Z6246,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2610 49),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3733⟩,⟨⟨Z706,Z5404,Z706,Z706⟩,⟨(R (R Z1759 u100 100) u102 102),Z6568,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),Z7387,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4220 u38 38) u102 102)⟩,⟨⟨(R u116 Z1006 116),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2142,(R Z6805 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3166 127),Z7587,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z5161 u38 38) u102 102),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u26 Z1293 26),(R Z6104 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2401,Z7097,Z2401,Z2401⟩,Z3496⟩,⟨⟨(R Z510 u90 90),Z5314,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6359 u88 88),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u116 Z2691 116),(R Z7239 u82 82),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3817⟩,⟨⟨(R u79 Z748 79),(R (R Z5445 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1825,Z6698,Z1825,Z1825⟩,⟨Z3012,Z7444,Z3012,Z3012⟩,(R Z4276 u100 100)⟩,⟨⟨Z1072,(R (R Z5792 u38 38) u102 102),Z1072,Z1072⟩,⟨(R u108 Z2174 108),(R Z6837 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3225 u118 118),Z7656,(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R (R Z4620 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4700,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1094,(R (R Z5815 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6884 u82 82),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3259 127),Z7735,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u72 Z276 72),(R Z5198 u100 100),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1366 u31 31),(R Z6162 u118 118),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2510 49),Z7139,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3596⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5361,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6448,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2778 u38 38),(R Z7282 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3880⟩,⟨⟨Z917,(R Z5610 u100 100),Z917,Z917⟩,⟨Z2028,(R Z6756 u82 82),Z2028,Z2028⟩,⟨Z3071,(R Z7515 u88 88),Z3071,Z3071⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5082,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1168,(R Z5964 u82 82),Z1168,Z1168⟩,⟨Z2343,Z6972,Z2343,Z2343⟩,⟨(R u127 Z3293 127),Z7786,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u72 Z383 72),Z5218,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u32 Z1399 32),(R Z6198 u82 82),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2539 113),(R Z7192 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3645⟩,⟨⟨Z671,(R (R Z5388 u38 38) u102 102),Z671,Z671⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6504,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2859,Z7342,Z2859,Z2859⟩,Z4180⟩,⟨⟨Z972,Z5683,Z972,Z972⟩,⟨Z2116,Z6786,Z2116,Z2116⟩,⟨Z3124,(R (R Z7550 u88 88) u118 118),Z3124,Z3124⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5137,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,(R Z6046 u88 88),Z1274,Z1274⟩,⟨Z2378,Z7058,Z2378,Z2378⟩,Z3380⟩,⟨⟨(R u65 Z447 65),(R Z5276 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,Z6298,Z1481,Z1481⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7217 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3741⟩,⟨⟨Z716,Z5412,Z716,Z716⟩,⟨(R Z1763 u102 102),Z6604,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2956 113),(R Z7402 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4230⟩,⟨⟨Z1025,(R Z5770 u100 100),Z1025,Z1025⟩,⟨Z2146,Z6817,Z2146,Z2146⟩,⟨Z3194,Z7604,Z3194,Z3194⟩,(R Z4582 u100 100)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z5168,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u26 Z1297 26),(R Z6116 u88 88),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3512⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5320,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1506 26),(R Z6380 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7244 u82 82),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3831⟩,⟨⟨(R u79 Z752 79),(R Z5470 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),Z6719,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3016 u90 90),Z7454,(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4294⟩,⟨⟨Z1077,(R (R Z5796 u38 38) u102 102),Z1077,Z1077⟩,⟨(R u108 Z2178 108),Z6841,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3229 u118 118),Z7688,(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4720,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5833,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6904 u82 82),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3264,Z7747,Z3264,Z3264⟩⟩,⟨⟨(R Z298 u102 102),Z5202,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1376,(R Z6170 u82 82),Z1376,Z1376⟩,⟨(R u113 Z2527 113),Z7159,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3616⟩,⟨⟨(R u15 Z622 15),(R Z5376 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1551 u90 90),Z6458,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u63 Z2815 63),(R Z7293 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3885⟩,⟨⟨Z948,(R (R Z5621 u38 38) u102 102),Z948,Z948⟩,⟨Z2036,(R Z6763 u82 82),Z2036,Z2036⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7522 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5090,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1179 u88 88),Z5982,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,(R Z7007 u118 118),Z2348,Z2348⟩,⟨Z3317,Z7802,Z3317,Z3317⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5238 u38 38) u102 102),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u32 Z1412 32),(R Z6212 u82 82),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2547 49),(R Z7201 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3684⟩,⟨⟨Z691,Z5393,Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6528 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2891 116),Z7355,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z4190⟩,⟨⟨Z978,Z5700,Z978,Z978⟩,⟨Z2128,(R Z6794 u88 88),Z2128,Z2128⟩,⟨(R u127 Z3151 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4500⟩⟩,⟨⟨⟨Z139,(R Z5153 u100 100),Z139,Z139⟩,⟨(R Z1283 u90 90),Z6056,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2390,(R Z7082 u88 88),Z2390,Z2390⟩,Z3456⟩,⟨⟨Z455,(R (R Z5280 u38 38) u102 102),Z455,Z455⟩,⟨Z1492,Z6320,Z1492,Z1492⟩,⟨(R u113 Z2635 113),(R Z7226 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3760⟩,⟨⟨(R Z720 u80 80),Z5416,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1809,Z6628,Z1809,Z1809⟩,⟨Z2977,Z7411,Z2977,Z2977⟩,Z4244⟩,⟨⟨Z1051,(R Z5783 u100 100),Z1051,Z1051⟩,⟨Z2156,Z6822,Z2156,Z2156⟩,⟨Z3200,Z7642,Z3200,Z3200⟩,(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5179,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1301 26),Z6124,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7112,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3538⟩,⟨⟨(R u79 Z551 79),Z5326,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6400 u88 88),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2707 49),(R Z7250 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3859⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z5474 u38 38) u102 102),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1923,Z6738,Z1923,Z1923⟩,⟨(R u63 Z3025 63),(R Z7488 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4306⟩,⟨⟨Z1081,(R (R Z5800 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2187,Z6847,Z2187,Z2187⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7696,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4676,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1087,(R (R Z5808 u38 38) u102 102),Z1087,Z1087⟩,⟨(R u108 Z2223 108),Z6855,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3252 127),Z7704,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z233 65),Z5188,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1306 26),Z6136,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2477 u44 44),Z7127,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3574⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5346,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u26 Z1517 26),Z6414,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2744 113),(R Z7258 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5480 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2004,(R Z6749 u82 82),Z2004,Z2004⟩,⟨(R u127 Z3051 127),(R Z7502 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5064 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z5863,Z1129,Z1129⟩,⟨Z2318,(R (R Z6915 u82 82) u118 118),Z2318,Z2318⟩,⟨(R u63 Z3270 63),Z7765,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z5209,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1390,(R Z6184 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2532 113),(R Z7176 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3632⟩,⟨⟨(R u79 Z648 79),(R Z5381 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1617 32),Z6480,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u127 Z2841 127),(R Z7313 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4150 u100 100)⟩,⟨⟨Z964,Z5645,Z964,Z964⟩,⟨Z2064,Z6772,Z2064,Z2064⟩,⟨(R u116 Z3106 116),(R Z7530 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4454⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5117 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1193 32),Z6026,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2355,(R Z7042 u82 82),Z2355,Z2355⟩,Z3352⟩,⟨⟨(R u1 Z414 1),Z5254,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z6230 u82 82),Z1447,Z1447⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z7206 u82 82) u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3718⟩,⟨⟨Z702,Z5400,Z702,Z702⟩,⟨(R Z1735 u38 38),Z6556,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2940 113),(R Z7368 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4214 u100 100)⟩,⟨⟨(R Z992 u52 52),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2135,(R Z6799 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3163 127),Z7577,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4562 u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5158 u38 38) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1290 26),Z6088,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2398 u102 102),(R Z7091 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3489⟩,⟨⟨(R u76 Z496 76),Z5296,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1497,(R Z6354 u88 88),Z1497,Z1497⟩,⟨(R u116 Z2684 116),(R (R Z7236 u82 82) u118 118),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3774⟩,⟨⟨(R u15 Z735 15),Z5437,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R Z6668 u118 118),Z1817,Z1817⟩,⟨Z2997,Z7433,Z2997,Z2997⟩,Z4264⟩,⟨⟨Z1064,(R Z5788 u100 100),Z1064,Z1064⟩,⟨Z2169,Z6830,Z2169,Z2169⟩,⟨Z3219,Z7651,Z3219,Z3219⟩,(R (R Z4608 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1091,(R (R Z5812 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u108 Z2271 108),Z6870,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3256 127),Z7717,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z247,Z5193,Z247,Z247⟩,⟨Z1341,Z6148,Z1341,Z1341⟩,⟨(R u108 Z2492 108),Z7133,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3589⟩,⟨⟨(R u76 Z605 76),(R Z5353 u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1535,Z6436,Z1535,Z1535⟩,⟨Z2775,(R Z7274 u82 82),Z2775,Z2775⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5504,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2024,(R Z6753 u82 82),Z2024,Z2024⟩,⟨(R u127 Z3062 127),(R Z7511 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4344⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5078 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u31 31),Z5958,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2331,(R Z6948 u88 88),Z2331,Z2331⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7776,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z344 79),Z5214,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z6192 u82 82),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u113 Z2536 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3641⟩,⟨⟨(R u79 Z659 79),(R (R Z5385 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6492,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u127 Z2850 127),Z7333,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4160⟩,⟨⟨Z969,(R (R (R Z5663 u38 38) u100 100) u102 102),Z969,Z969⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6779 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7538 u88 88),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5128 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R Z6034 u82 82),Z1235,Z1235⟩,⟨Z2364,(R Z7047 u82 82),Z2364,Z2364⟩,Z3372⟩,⟨⟨(R u65 Z440 65),(R Z5273 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1478,Z6280,Z1478,Z1478⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7214 u82 82) u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3735⟩,⟨⟨Z707,Z5406,Z707,Z707⟩,⟨(R (R Z1760 u100 100) u102 102),Z6588,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),(R Z7399 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4222⟩,⟨⟨(R u116 Z1016 116),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2143,Z6806,Z2143,Z2143⟩,⟨Z3175,Z7588,Z3175,Z3175⟩,(R Z4574 u100 100)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5162 u38 38) u102 102),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u26 Z1294 26),Z6106,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7098,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3498⟩,⟨⟨Z512,Z5315,Z512,Z512⟩,⟨(R u32 Z1502 32),(R Z6362 u88 88),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7240 u82 82),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3828⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1831,Z6700,Z1831,Z1831⟩,⟨(R Z3013 u90 90),Z7446,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4278 u38 38) u102 102)⟩,⟨⟨Z1074,(R (R Z5793 u38 38) u102 102),Z1074,Z1074⟩,⟨(R u108 Z2175 108),Z6838,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3226,Z7659,Z3226,Z3226⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z5816 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6887 u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3260 127),Z7737,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z5199 u38 38) u102 102),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1369,(R Z6164 u118 118),Z1369,Z1369⟩,⟨(R u49 Z2524 49),Z7144,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R (R Z5373 u38 38) u100 100) u102 102),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6452,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2779 u38 38),(R (R Z7288 u82 82) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3881⟩,⟨⟨Z922,(R Z5613 u100 100),Z922,Z922⟩,⟨Z2029,(R Z6757 u82 82),Z2029,Z2029⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7518 u88 88),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5084,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,Z5970,Z1171,Z1171⟩,⟨Z2344,Z6973,Z2344,Z2344⟩,⟨(R u127 Z3295 127),(R Z7792 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u72 Z386 72),Z5219,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u32 Z1401 32),(R Z6200 u82 82),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2540 113),(R Z7193 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3663⟩,⟨⟨Z688,(R (R Z5389 u38 38) u102 102),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6512,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2874,(R Z7351 u118 118),Z2874,Z2874⟩,Z4184⟩,⟨⟨Z973,Z5685,Z973,Z973⟩,⟨Z2119,(R Z6791 u118 118),Z2119,Z2119⟩,⟨(R u63 Z3127 63),(R Z7551 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4478 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1277,Z6050,Z1277,Z1277⟩,⟨Z2380,Z7062,Z2380,Z2380⟩,Z3451⟩,⟨⟨(R u65 Z449 65),(R (R Z5277 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,Z6302,Z1482,Z1482⟩,⟨(R u113 Z2632 113),(R Z7218 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩,⟨⟨Z717,Z5413,Z717,Z717⟩,⟨Z1765,Z6608,Z1765,Z1765⟩,⟨(R u113 Z2958 113),(R Z7403 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4232⟩,⟨⟨Z1045,(R Z5772 u100 100),Z1045,Z1045⟩,⟨Z2153,Z6819,Z2153,Z2153⟩,⟨Z3195,Z7617,Z3195,Z3195⟩,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5169,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1298 26),Z6118,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7107,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3517⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5323,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1507 26),(R Z6388 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R (R Z7246 u82 82) u118 118),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3848⟩,⟨⟨(R u79 Z753 79),(R Z5471 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),(R Z6729 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3017 u90 90),(R Z7459 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4298⟩,⟨⟨Z1078,(R (R Z5797 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2180,Z6842,Z2180,Z2180⟩,⟨(R u63 Z3232 63),Z7690,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4728,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5840,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6906 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3265 63),(R Z7752 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z300,Z5204,Z300,Z300⟩,⟨Z1381,(R Z6174 u82 82),Z1381,Z1381⟩,⟨(R u113 Z2528 113),Z7162,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3617⟩,⟨⟨(R u15 Z634 15),(R Z5377 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6462,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u63 Z2826 63),(R Z7308 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3886⟩,⟨⟨Z949,(R (R Z5623 u38 38) u102 102),Z949,Z949⟩,⟨Z2038,(R Z6765 u88 88),Z2038,Z2038⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7524 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5092 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1180 u88 88),Z5984,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2349,(R Z7020 u118 118),Z2349,Z2349⟩,⟨Z3318,Z7814,Z3318,Z3318⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5241,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u76 Z1428 76),(R Z6218 u82 82),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2548 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3686⟩,⟨⟨Z692,Z5395,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6532,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2902 116),Z7356,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z4192⟩,⟨⟨Z981,Z5702,Z981,Z981⟩,⟨Z2130,(R Z6795 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3152 127),Z7567,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4504⟩⟩,⟨⟨⟨Z141,(R Z5154 u100 100),Z141,Z141⟩,⟨(R Z1285 u90 90),Z6062,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2393,(R Z7083 u88 88),Z2393,Z2393⟩,Z3458⟩,⟨⟨Z459,(R (R Z5281 u38 38) u102 102),Z459,Z459⟩,⟨Z1493,Z6328,Z1493,Z1493⟩,⟨(R u113 Z2636 113),(R Z7227 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3761⟩,⟨⟨(R Z721 u80 80),Z5417,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1812 u100 100),Z6632,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u26 Z2978 26),Z7412,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4248⟩,⟨⟨Z1052,(R Z5784 u100 100),Z1052,Z1052⟩,⟨(R u108 Z2163 108),Z6823,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3203,Z7643,Z3203,Z3203⟩,(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5181,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1302 26),Z6126,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2454,(R Z7116 u118 118),Z2454,Z2454⟩,Z3539⟩,⟨⟨(R u79 Z555 79),Z5340,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6402,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2719 49),(R Z7251 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3860⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5475 u38 38) u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1977,Z6741,Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R Z7489 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4308⟩,⟨⟨Z1082,(R (R Z5801 u38 38) u102 102),Z1082,Z1082⟩,⟨(R Z2212 u44 44),Z6848,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3248 127),Z7698,(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4678,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R (R Z5809 u38 38) u102 102),Z1088,Z1088⟩,⟨(R u108 Z2224 108),(R Z6861 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3253 127),(R Z7710 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z237 65),Z5189,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1307 26),Z6140,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2478,Z7128,Z2478,Z2478⟩,Z3575⟩,⟨⟨(R u76 Z599 76),Z5348,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1518 26),Z6420,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2745 113),(R Z7259 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5486,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2006,(R (R Z6750 u82 82) u88 88),Z2006,Z2006⟩,⟨(R u127 Z3056 127),(R Z7503 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5066,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,Z5869,Z1130,Z1130⟩,⟨Z2327,(R Z6916 u82 82),Z2327,Z2327⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7768 u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5210,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1392,(R Z6186 u82 82),Z1392,Z1392⟩,⟨(R u113 Z2533 113),(R Z7177 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3633⟩,⟨⟨(R u79 Z656 79),(R (R Z5382 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1623 32),(R Z6486 u118 118),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u127 Z2846 127),(R (R Z7318 u88 88) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4152 u100 100)⟩,⟨⟨Z965,Z5647,Z965,Z965⟩,⟨(R u72 Z2065 72),Z6775,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u116 (R u108 Z3111 108) 116),(R Z7532 u88 88),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩,Z4456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5119,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1197 32),Z6028,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2358,(R Z7043 u82 82),Z2358,Z2358⟩,Z3353⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R Z6232 u82 82),Z1452,Z1452⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z7207 u82 82) u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3719⟩,⟨⟨Z703,Z5401,Z703,Z703⟩,⟨Z1736,(R Z6562 u118 118),Z1736,Z1736⟩,⟨(R u113 Z2943 113),Z7369,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4216 u100 100)⟩,⟨⟨(R Z995 u52 52),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2136,(R Z6800 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3164 127),Z7581,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z5159 u38 38) u102 102),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u26 Z1291 26),(R Z6096 u118 118),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2399 u102 102),(R Z7094 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3491⟩,⟨⟨(R u76 Z498 76),Z5308,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1499,(R Z6356 u88 88),Z1499,Z1499⟩,⟨(R u116 Z2686 116),(R Z7237 u82 82),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3813⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5439,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1819,Z6672,Z1819,Z1819⟩,⟨Z3003,(R Z7442 u118 118),Z3003,Z3003⟩,Z4266⟩,⟨⟨Z1070,(R (R Z5789 u38 38) u102 102),Z1070,Z1070⟩,⟨Z2172,Z6832,Z2172,Z2172⟩,⟨Z3222,Z7653,Z3222,Z3222⟩,(R (R Z4612 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1092,(R (R Z5813 u38 38) u102 102),Z1092,Z1092⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6873,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3257 127),(R Z7732 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5195,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1343,Z6154,Z1343,Z1343⟩,⟨(R u108 Z2497 108),Z7136,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3591⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5354 u38 38) u102 102),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1536,(R Z6442 u118 118),Z1536,Z1536⟩,⟨(R Z2776 u38 38),(R (R Z7276 u82 82) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3876⟩,⟨⟨(R u26 Z875 26),Z5596,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2025,(R Z6754 u82 82),Z2025,Z2025⟩,⟨(R u127 Z3063 127),(R Z7512 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5079 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u31 31),Z5960,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2340,(R Z6955 u88 88),Z2340,Z2340⟩,⟨(R u127 Z3291 127),Z7781,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5215,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1396 26),(R Z6194 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2537 113),(R Z7190 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨(R u79 Z660 79),(R (R Z5386 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6494,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z2852 127),Z7334,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4168⟩,⟨⟨Z970,(R Z5670 u100 100),Z970,Z970⟩,⟨Z2083,Z6781,Z2083,Z2083⟩,⟨(R u116 Z3115 116),(R (R Z7544 u88 88) u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5134,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1236 26),(R Z6036 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2367,(R (R Z7051 u82 82) u118 118),Z2367,Z2367⟩,Z3375⟩,⟨⟨(R u65 Z441 65),(R Z5274 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1479,Z6290,Z1479,Z1479⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7215 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3737⟩,⟨⟨Z714,Z5407,Z714,Z714⟩,⟨(R (R Z1761 u100 100) u102 102),Z6598,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2953 113),(R Z7400 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4224⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5760 u38 38) u100 100) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2144,Z6808,Z2144,Z2144⟩,⟨Z3177,Z7593,Z3177,Z3177⟩,(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R (R Z5163 u38 38) u102 102),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u26 Z1295 26),Z6110,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7100,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3506⟩,⟨⟨(R u15 Z531 15),(R Z5317 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1503 32),(R Z6366 u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u116 Z2695 116),(R Z7241 u82 82),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3829⟩,⟨⟨(R u79 Z750 79),(R Z5468 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),(R Z6710 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3014 u90 90),(R Z7451 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4288⟩,⟨⟨Z1075,(R (R Z5794 u38 38) u102 102),Z1075,Z1075⟩,⟨(R u108 Z2176 108),Z6839,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3227 u118 118),Z7672,(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z5828,Z1096,Z1096⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6902 u82 82),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3261 127),(R Z7739 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u72 Z285 72),Z5200,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1370,Z6166,Z1370,Z1370⟩,⟨(R u113 Z2525 113),Z7154,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3614⟩,⟨⟨Z618,(R Z5374 u100 100),Z618,Z618⟩,⟨(R (R Z1549 u90 90) u96 96),Z6454,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2806,(R Z7289 u82 82),Z2806,Z2806⟩,Z3882⟩,⟨⟨Z938,(R Z5615 u100 100),Z938,Z938⟩,⟨Z2030,(R Z6760 u82 82),Z2030,Z2030⟩,⟨(R Z3093 u52 52),(R (R Z7520 u88 88) u118 118),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5086,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1176 u88 88),(R Z5974 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2345,(R Z6990 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3298 127),Z7793,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u72 Z392 72),Z5220,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z6204 u82 82),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2541,(R Z7195 u82 82),Z2541,Z2541⟩,Z3680⟩,⟨⟨Z689,Z5390,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2875,Z7352,Z2875,Z2875⟩,Z4186⟩,⟨⟨Z975,Z5693,Z975,Z975⟩,⟨Z2122,Z6792,Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z7556 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4480 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5149 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,Z6052,Z1280,Z1280⟩,⟨Z2384,Z7067,Z2384,Z2384⟩,Z3452⟩,⟨⟨(R u65 Z450 65),(R (R Z5278 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1483,Z6304,Z1483,Z1483⟩,⟨(R u113 Z2633 113),(R Z7220 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩,⟨⟨(R Z718 u80 80),Z5414,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1770,Z6616,Z1770,Z1770⟩,⟨Z2961,(R Z7404 u88 88),Z2961,Z2961⟩,Z4238⟩,⟨⟨Z1046,(R Z5773 u100 100),Z1046,Z1046⟩,⟨Z2154,Z6820,Z2154,Z2154⟩,⟨Z3196,(R Z7632 u118 118),Z3196,Z3196⟩,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5170,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1299 26),Z6120,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7108,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3524⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5324,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,(R (R Z6394 u88 88) u118 118),Z1510,Z1510⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z7247 u82 82),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3854⟩,⟨⟨(R u79 Z754 79),(R Z5472 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),(R Z6731 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3018,Z7460,Z3018,Z3018⟩,Z4300⟩,⟨⟨Z1079,(R (R Z5798 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2181,Z6844,Z2181,Z2181⟩,⟨(R u63 Z3233 63),Z7693,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5841,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2300,(R Z6907 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3267 63),Z7753,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z320 15),Z5205,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1387,(R Z6176 u82 82),Z1387,Z1387⟩,⟨(R u113 Z2529 113),Z7169,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3618⟩,⟨⟨(R u79 Z645 79),(R Z5378 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6464,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2834 127),(R Z7309 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4126⟩,⟨⟨Z950,Z5628,Z950,Z950⟩,⟨Z2047,Z6767,Z2047,Z2047⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7525 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5093 u38 38) u102 102),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u32 Z1184 32),Z5990,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2351,(R (R Z7039 u82 82) u88 88),Z2351,Z2351⟩,⟨Z3320,Z7829,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5243,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u76 Z1430 76),(R Z6220 u82 82),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2549 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3690⟩,⟨⟨Z694,Z5396,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7358,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z4196⟩,⟨⟨Z982,Z5703,Z982,Z982⟩,⟨Z2131,(R Z6796 u88 88),Z2131,Z2131⟩,⟨(R u127 Z3153 127),Z7569,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4512⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5155 u100 100),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1286 u90 90),Z6072,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2395 u102 102),(R Z7084 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3460⟩,⟨⟨(R u26 Z478 26),(R (R Z5282 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1494,Z6336,Z1494,Z1494⟩,⟨(R u116 Z2678 116),(R Z7228 u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3762⟩,⟨⟨(R u15 Z726 15),(R Z5433 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1813 u100 100),Z6640,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u26 Z2981 26),Z7424,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4250⟩,⟨⟨Z1053,(R Z5785 u100 100),Z1053,Z1053⟩,⟨(R u108 Z2165 108),Z6825,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3210,Z7645,Z3210,Z3210⟩,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5182,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1303 26),Z6128,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2469,Z7117,Z2469,Z2469⟩,Z3547⟩,⟨⟨(R u79 Z556 79),(R Z5342 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1514 32),Z6404,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2738 113),(R Z7253 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3861⟩,⟨⟨(R u15 Z762 15),(R (R Z5477 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,Z6742,Z1978,Z1978⟩,⟨(R u127 Z3045 127),(R Z7490 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4310⟩,⟨⟨Z1083,(R (R Z5802 u38 38) u102 102),Z1083,Z1083⟩,⟨(R Z2214 u44 44),Z6850,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3249 127),Z7699,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4664⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23584 ok23584)
