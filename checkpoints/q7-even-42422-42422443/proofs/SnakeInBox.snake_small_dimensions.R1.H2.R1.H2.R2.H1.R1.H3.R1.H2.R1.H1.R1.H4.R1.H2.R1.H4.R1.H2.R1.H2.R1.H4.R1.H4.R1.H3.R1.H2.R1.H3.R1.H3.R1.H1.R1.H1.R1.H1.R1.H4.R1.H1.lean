import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s32360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 1319067) (lf 105564056027200) (lf 1319067) (lf 1319067)) (node (lf 4899512329) (lf 900805693018800156) (lf 4899512329) (lf 4899512329)) (node (lf 7986798631) (lf 9002677715489687502856) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205138888510980100) (lf 3408241) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 164933992267788) (lf 7084252365015470014480) (lf 164933992267788) (lf 164933992267788)) (node (lf 1504262753983479822) (lf 8855401021365870575662) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8855513644349823500462) (lf 7748515293456293724172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 100066497314840) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098981675319574676) (lf 8265105194513416765456) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441649815) (lf 7527172402059630149686) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 107764756545596) (lf 16846315739) (lf 16846315739))) (node (node (lf 5972893717) (lf 878304193998700596) (lf 5972893717) (lf 5972893717)) (node (lf 8389107741) (lf 1080973869248479256) (lf 8389107741) (lf 8389107741)) (node (lf 51132995575837) (lf 918844280784126024) (lf 51132995575837) (lf 51132995575837)) (node (lf 3440913) (lf 7969939303522319876164) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597573) (lf 3408207) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 981897979403911246) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 1008892084881096732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 7231970428395444469768) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 6715425569931664982032) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033483997203) (lf 837768495059386420) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662547) (lf 7231871355800711905300) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 810737553593761820) (lf 5570453523) (lf 5570453523)) (node (lf 135252212498582) (lf 85770228695064) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332287332425) (lf 8855446061760190873654) (lf 53332287332425) (lf 53332287332425)) (node (lf 114852675792886373586534460) (lf 129755660517446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 98964368424995) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 1008923970718318616) (lf 565315) (lf 565315)) (node (lf 1585320401323098144) (lf 963880279742267464) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522845) (lf 120960372670546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 981902379597906006) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7527091332868290822190) (lf 1679437) (lf 1679437)) (node (lf 8389501035) (lf 81373255860236) (lf 8389501035) (lf 8389501035))) (node (node (lf 81000833945388945089052676) (lf 107212047581200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 8264961079325340647440) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 900818889842688052) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676543674628493180980) (lf 8117459186528457113620) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190542357) (lf 981874339434151964) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648923) (lf 1008905279020367896) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 1008908577555513402) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 134156257230956) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 1008913531129298998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713432342661) (lf 8855220867485170778140) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 981896877275037772) (lf 1892581) (lf 1892581)) (lf 3359023))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 783705503086870544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 864786794288775214) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957302001868) (lf 118756651761676) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 1140973575) (lf 1140973575)) (node (lf 4094074931) (lf 900799095949033488) (lf 4094074931) (lf 4094074931)) (node (lf 102762089264516544363790356) (lf 8855401024664405458996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 97867943788586) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 918829992434565166) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723839311931) (lf 102262903357464) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817037) (lf 8855355995265201438784) (lf 53332555817037) (lf 53332555817037)) (node (lf 3285391) (lf 129753781469226) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 1080971125435793466) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023109831) (lf 7084387479601361141788) (lf 127008023109831) (lf 127008023109831)) (node (lf 893029) (lf 8855446079352376918102) (lf 893029) (lf 893029)) (lf 3391803)))) (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 1269903) (lf 927851487487967304) (lf 1269903) (lf 1269903)) (node (lf 110514274869385) (lf 900805695703154716) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 108860778528776) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907719) (lf 3539313) (lf 9731907719) (lf 9731907719)) (node (lf 1360112928808026126) (lf 8043483056850111528976) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 131405532717199) (lf 1080959576402952238) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194349) (lf 120955675049996) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 107215269134360) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 1008885489690476560) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068102) (lf 8855337975369133785142) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846119099) (lf 129754989428796) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 900818886352863267) (lf 1269787) (lf 1269787)) (node (lf 106115557138589) (lf 963882476215304216) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709890977997) (lf 918844283468480584) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522835) (lf 9002983993249698086980) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1597575) (lf 3539279) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 1080977171206242382) (lf 15100813469) (lf 15100813469)) (node (lf 129206509478091) (lf 8265123215508996046876) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 7748515291257270468616) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3473789) (lf 11476885643) (lf 11476885643)) (node (lf 1433745) (lf 7527082309176361648144) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 864790090139303988) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 8117333085738890510356) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 837759151358033948) (lf 12013707411) (lf 12013707411)) (node (lf 4362526745) (lf 927837185984806936) (lf 4362526745) (lf 4362526745)) (node (lf 12691792317210304249880) (lf 7527136375461634375738) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1007727) (lf 1720402) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 837769597188259894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 1080983764853276696) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 8855446071655795523656) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473695) (lf 129756868477016) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 1008926176385433690) (lf 12282355879) (lf 12282355879)) (node (lf 59929625469003) (lf 819750798014988334) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389533805) (lf 7748299120674179547148) (lf 8389533805) (lf 8389533805))) (node (node (lf 86321394720901) (lf 878297594512916496) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945179827) (lf 7379535378184181071888) (lf 133602945179827) (lf 133602945179827)) (node (lf 46734814781461) (lf 8855355988668131672116) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615604) (lf 120956211920916) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801187861) (lf 1080953531236483100) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393243) (lf 918834384642424856) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733373595) (lf 1008908579434659898) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657838145) (lf 8117414160427787976742) (lf 8657838145) (lf 8657838145))) (node (node (lf 86322065875085) (lf 107214598537270) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 7379508363183486566428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 981897974504915022) (lf 1876131) (lf 1876131)) (lf 3506479))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 129205167022219) (lf 864770297587499024) (lf 129205167022219) (lf 129205167022219)) (node (lf 130305886871693) (lf 8855337970971087274030) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211023) (lf 6272640659568023879692) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412501) (lf 8855337954478412857360) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 981883683135504436) (lf 1761367) (lf 1761367)) (node (lf 140753999134936) (lf 1392682) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 3691192343) (lf 107214061338670) (lf 3691192343) (lf 3691192343)) (node (lf 4094124061) (lf 105558753935384) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605909) (lf 927847084676726848) (lf 68725718605909) (lf 68725718605909)) (node (lf 3350935) (lf 107764756545596) (lf 3350935) (lf 3350935))) (node (node (lf 6936696433977169445004) (lf 918841539252813888) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7896134315035445444742) (lf 8855274910680699322396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693637) (lf 1080983765658763354) (lf 7315693637) (lf 7315693637)) (lf 3375425)))) (node (node (node (node (lf 548871) (lf 3195211) (lf 548871) (lf 548871)) (node (lf 2214830105) (lf 1080973872671359048) (lf 2214830105) (lf 2214830105)) (node (lf 972888033719779464) (lf 8043699236229295472668) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584145481) (lf 118756383326216) (lf 7584145481) (lf 7584145481))) (node (node (lf 13490069641) (lf 3277173) (lf 13490069641) (lf 13490069641)) (node (lf 11745452199) (lf 6641611572038928285712) (lf 11745452199) (lf 11745452199)) (node (lf 130855776895118) (lf 8264961099116549947444) (lf 130855776895118) (lf 130855776895118)) (node (lf 7986913395) (lf 93468420816916) (lf 7986913395) (lf 7986913395))) (node (node (lf 88520417976457) (lf 117658683621400) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633159703) (lf 864776894657298456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 8265060179407863906358) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329366109) (lf 115461874925636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 927848737702264884) (lf 3959644179) (lf 3959644179)) (node (lf 103916332548252) (lf 112158508154904) (lf 103916332548252) (lf 103916332548252)) (node (lf 123160135155916) (lf 927851482723237960) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326229) (lf 115462009143366) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 1008911880453062800) (lf 117660831105108) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 1008892086760243228) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 7748524298456525225992) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 1974465) (lf 8264952072126085890064) (lf 1974465) (lf 1974465)) (node (lf 981902380672499858) (lf 8855301945472603127860) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 103364025614356) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 900809546141335580) (lf 12013756563) (lf 12013756563)) (node (lf 171527438237720) (lf 1080959575597105176) (lf 171527438237720) (lf 171527438237720)) (node (lf 15101272265) (lf 8855337977568157040698) (lf 15101272265) (lf 15101272265)) (node (lf 2105591) (lf 1998964) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069837) (lf 900827140072210486) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 131949717749784) (lf 1613893) (lf 1613893)) (node (lf 1153045214430691488) (lf 8265069198701746569292) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3211559) (lf 8117540285406610391122) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15503646887) (lf 119859854671962) (lf 15503646887) (lf 15503646887)) (node (lf 51132458639373) (lf 837765193840148526) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630988) (lf 91268860657676) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 702640716170477700) (lf 878301992559493136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 7379562399781945344016) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 8265069185507607035956) (lf 51133264076821) (lf 51133264076821)) (node (lf 13798700558169410289718) (lf 9002956945263654748180) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 83418980840614172431630340) (lf 878300895061114926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126003273486450858) (lf 1080963973643681816) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138003407855771) (lf 7896107289032050409536) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248952545) (lf 6936777505910978658346) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572230797) (lf 918836589504331834) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687948871) (lf 8043591149838238384156) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 1080981565829988436) (lf 1892515) (lf 1892515)) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3260777) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 79170474541072) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629901) (lf 8855355985369596788782) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 93467883945996) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 1008913528579162128) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 8855355968876922372112) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713788998) (lf 7379535399074901999670) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17181884632) (lf 134151828045866) (lf 17181884632) (lf 17181884632))) (node (node (lf 14429642899) (lf 1008901984982138926) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 1080969471201902616) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605853) (lf 1080969471202066496) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260681) (lf 8117540273311982485564) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 107215269298240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 7600923335263932383260) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 6567671468958578475016) (lf 16443547845) (lf 16443547845)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 112161125793868) (lf 2214797329) (lf 2214797329)) (node (lf 118760746287240) (lf 927827290783072284) (lf 118760746287240) (lf 118760746287240)) (node (lf 197919610028104) (lf 6567806576947399835656) (lf 197919610028104) (lf 197919610028104))) (node (node (lf 5033271307) (lf 3277175) (lf 5033271307) (lf 5033271307)) (node (lf 16040452263) (lf 783705505637187600) (lf 16040452263) (lf 16040452263)) (node (lf 50033618231379) (lf 7527109350565335220276) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 118757188632596) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 10939760664) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968320663) (lf 963856087935844376) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 1080963973643927606) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419772) (lf 134153572876356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 1008905283517022260) (lf 10537361547) (lf 10537361547)) (node (lf 12953559201) (lf 119852807913496) (lf 12953559201) (lf 12953559201)) (node (lf 121510666272924) (lf 1080973869248577608) (lf 121510666272924) (lf 121510666272924)) (node (lf 3375389) (lf 118760812511306) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 123158389325908) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 810743596075876398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613))) (node (node (lf 1946296333) (lf 89619861889040) (lf 1946296333) (lf 1946296333)) (node (lf 32439284441139) (lf 7379517363785671557136) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 900818887158333492) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724936101522781798484) (lf 8117450179329202356244) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220629) (lf 927848736091652124) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281258) (lf 918833285130780696) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 67626206978123) (lf 918836586887086138) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 129756868477016) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 963870386754863158) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681079912863791333380) (lf 7379481341585722294300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1080976068271833164) (lf 942181) (lf 942181)) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 1360008) (lf 123158389555296) (lf 1360008) (lf 1360008)) (node (lf 12249124504285601153036) (lf 837765196524503086) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131957302051044) (lf 107761535320076) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 918820095354028164) (lf 878307490117713936) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 8855301925681393827856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 981883680853753908) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023607) (lf 97867675353126) (lf 2023607) (lf 2023607))) (node (node (lf 99516339626117) (lf 878304193596047406) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 918836583665713176) (lf 1548349) (lf 1548349)) (node (lf 1126020867820175514) (lf 900825486912454720) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 981886984287633466) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486189767) (lf 7084369465202851627036) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990851) (lf 119855089664084) (lf 1990851) (lf 1990851)) (lf 3178809))) (node (node (node (lf 13745036271621) (lf 3195245) (lf 13745036271621) (lf 13745036271621)) (node (lf 7315218445) (lf 1080943082922508304) (lf 7315218445) (lf 7315218445)) (node (lf 1062970472097464460) (lf 981880382318870574) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 103363488743436) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 107212048400400) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573461) (lf 981863889644453904) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 864791189650931766) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 1458226) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 95668451377198) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311901) (lf 109956800512024) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057741) (lf 981890280205271104) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195149) (lf 118760409858116) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 1008911880586788928) (lf 221207) (lf 221207)) (node (lf 48933166964745) (lf 8855301932278463594524) (lf 48933166964745) (lf 48933166964745)) (node (lf 974951) (lf 81372987424776) (lf 974951) (lf 974951)) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 1319063) (lf 107215269625920) (lf 1319063) (lf 1319063)) (node (lf 5973286921) (lf 8043681221830785957916) (lf 5973286921) (lf 5973286921)) (node (lf 6912794663) (lf 93467615510536) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143286557491204) (lf 3457393) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351139265865924620) (lf 7379400270195359711248) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1504262753983447054) (lf 963865986091106350) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1974385) (lf 9002893890470824935436) (lf 1974385) (lf 1974385))) (node (node (lf 10035172900632860393480) (lf 102265520603160) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152566751380) (lf 8265123208911926280208) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804250415255) (lf 7600959378354602573878) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315707) (lf 1540156) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214797321) (lf 864790088797028387) (lf 2214797321) (lf 2214797321)) (node (lf 106115557187765) (lf 109959484866584) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718556701) (lf 7896125307828606435400) (lf 68725718556701) (lf 68725718556701)) (node (lf 3457297) (lf 8117513256112264724548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 6510092321) (lf 981897981551394894) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 1080949679992766492) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 7305757404690416893960) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 6862999522521609830416) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227623530515) (lf 7379562419573154644020) (lf 63227623530515) (lf 63227623530515)) (node (lf 16443662515) (lf 7748380189865518874644) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 878300893853155356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986125593821334) (lf 810743593928343576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287332377) (lf 1008906380411404342) (lf 53332287332377) (lf 53332287332377)) (node (lf 1056891) (lf 1654858) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 98966986260532) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 1080981565829988376) (lf 581699) (lf 581699)) (node (lf 12987084341976316444704) (lf 8265123239698251857992) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 3359007) (lf 129756465823826) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 1080981571400237142) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 819750795330633774) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930661) (lf 7231790286609372577804) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321394720907) (lf 734172510832263184) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319406406267060242) (lf 8855256889685120040976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045651) (lf 918833285667848244) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101521842143284) (lf 7969903248337021779988) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46730922074117) (lf 981891931620196380) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001394393267) (lf 1080962874132037656) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 1080966172667183162) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067521) (lf 6936741474914936373286) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026932878649893058) (lf 783712105391308828) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925349) (lf 8855446073854818779212) (lf 1925349) (lf 1925349)) (lf 3408175))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 810727101253746704) (lf 102816082649227) (lf 102816082649227)) (node (lf 112713566560397) (lf 7527172397661583638574) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 120955675049996) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 927848735286345744) (lf 3154255887) (lf 3154255887)) (node (lf 3557187605) (lf 7896107262643771342864) (lf 3557187605) (lf 3557187605)) (node (lf 102762974726248130400632852) (lf 963869284625989684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 103365502009386) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 927837191689322542) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094124085) (lf 900825483422728216) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057755) (lf 918839885421969472) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293443) (lf 134152364916786) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 102265521143866) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393151111) (lf 7379535384781250838556) (lf 118211393151111) (lf 118211393151111)) (node (lf 958565) (lf 1008923972597448790) (lf 958565) (lf 958565)) (lf 3473723)))) (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 1237135) (lf 109964249694280) (lf 1237135) (lf 1237135)) (node (lf 119310502125705) (lf 7600977378459460927516) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 111059801817096) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004103) (lf 3424627) (lf 13490004103) (lf 13490004103)) (node (lf 1360147563759878182) (lf 8264843985735028801552) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 131405532684431) (lf 7379517383576880857140) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952557) (lf 129751768203276) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 109964249595928) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3691405351) (lf 1080943083728535568) (lf 3691405351) (lf 3691405351)) (node (lf 972895731106496662) (lf 900819989354315830) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1130536563082215610) (lf 134153036005436) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1946378259) (lf 900818886352986164) (lf 1946378259) (lf 1946378259)) (node (lf 105565801365684) (lf 981896874993221656) (lf 105565801365684) (lf 105565801365684)) (node (lf 123709890977949) (lf 927851480038883400) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195157) (lf 8707854102468317904964) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3162451) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 1080977173353726030) (lf 12953329809) (lf 12953329809)) (node (lf 113813212455051) (lf 8855419025868775440412) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726059) (lf 8117450172732132589576) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 1974447) (lf 7600869285471334072336) (lf 1974447) (lf 1974447)) (node (lf 133605361377491) (lf 7896071253637961613364) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 7231925398996240449556) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 14161191059) (lf 14161191059)) (node (lf 4362510361) (lf 95663149137944) (lf 4362510361) (lf 4362510361)) (node (lf 123709622509769) (lf 7600923351756606799930) (lf 123709622509769) (lf 123709622509769)) (node (lf 974959) (lf 1769560) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 878304194132918326) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 119855089664024) (lf 1630403) (lf 1630403)) (node (lf 123709890961569) (lf 1008916276016054344) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490079) (lf 129757136912476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 11745419399) (lf 1080983768276009050) (lf 11745419399) (lf 11745419399)) (node (lf 51132458688525) (lf 7084387489496965791790) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194637) (lf 7969660049559096819724) (lf 7584194637) (lf 7584194637))) (node (node (lf 112709673787525) (lf 810737552788455440) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816485367955) (lf 837748701165731856) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158293) (lf 918833288352202804) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 134150351650836) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 89620667662364) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 100061195714584) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139035) (lf 7527172407557188288576) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105585) (lf 7748515307749944885286) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186389) (lf 864793393975787578) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878448541828) (lf 7527082315773431414812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 1080977167783460942) (lf 1925351) (lf 1925351)) (lf 3522863))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 837765199679471754) (lf 900799095143333904) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629957) (lf 900815591307804718) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 91268860657676) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 9731956875) (lf 9731956875)) (node (lf 4094074901) (lf 900799098633388048) (lf 4094074901) (lf 4094074901)) (node (lf 48934106587207) (lf 8855446060660679245876) (lf 48934106587207) (lf 48934106587207)) (node (lf 17181884660) (lf 115460130095146) (lf 17181884660) (lf 17181884660))) (node (node (lf 5838675991) (lf 963877534318641198) (lf 5838675991) (lf 5838675991)) (node (lf 8389107771) (lf 963875879145439256) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294557) (lf 963875879145603136) (lf 51133398294557) (lf 51133398294557)) (node (lf 3383707) (lf 8117450201319434911804) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 927847087293972544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 837755300919853084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1080987064193646688) (lf 7852564549) (lf 7852564549)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3244363) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 1080973874818842696) (lf 2214830097) (lf 2214830097)) (node (lf 110514207752328) (lf 8265060165114212745244) (lf 110514207752328) (lf 110514207752328)) (node (lf 197919610028132) (lf 120955406614536) (lf 197919610028132) (lf 197919610028132))) (node (node (lf 900799099506311300) (lf 3309941) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 6862972500923845558288) (lf 11745452175) (lf 11745452175)) (node (lf 130855776862350) (lf 8855256909476329340980) (lf 130855776862350) (lf 130855776862350)) (node (lf 7852679251) (lf 107762072190996) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 117660831105048) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 900805692213133336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 918834387863830582) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 118760409858116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107127827) (lf 963877534721294388) (lf 6107127827) (lf 6107127827)) (node (lf 105565801316508) (lf 1080977167783411736) (lf 105565801316508) (lf 105565801316508)) (node (lf 1008927827197264028) (lf 963880277192114248) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3375385) (lf 118760544075846) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 119857706909780) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 1080949680798302236) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 115457848393736) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559947) (lf 3473791) (lf 15944059559947) (lf 15944059559947)) (node (lf 1974417) (lf 8855247882485865283600) (lf 1974417) (lf 1974417)) (node (lf 1089988771729391762) (lf 864790092823658548) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415253) (lf 107762072190996) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161240211) (lf 900827138327379996) (lf 14161240211) (lf 14161240211)) (node (lf 171528109326360) (lf 95665833492504) (lf 171528109326360) (lf 171528109326360)) (node (lf 123159866687688) (lf 900822188377571386) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105583) (lf 120960372670546) (lf 2105583) (lf 2105583))) (node (node (lf 51129505521685) (lf 927848737836482614) (lf 51129505521685) (lf 51129505521685)) (node (lf 46734412161093) (lf 6641611578635998052380) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652128) (lf 963882476215369804) (lf 140752589652128) (lf 140752589652128)) (node (lf 3309863) (lf 9002984000946279481426) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 1080987066810892384) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 8043618181331607306286) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 93467883945996) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7526974222789667537028) (lf 837759150552727568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 133603213598867) (lf 864770298930003984) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610181) (lf 8855364995867386429492) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023667) (lf 8117540251321749930004) (lf 2023667) (lf 2023667))) (node (node (lf 83418980840616371454885892) (lf 819750800632234030) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003273486450842) (lf 100063880069144) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1126020867820241098) (lf 8043681241621995257920) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17248952513) (lf 7231925411090868355114) (lf 17248952513) (lf 17248952513))) (node (node (lf 121508719730843) (lf 927843788759089210) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217785703672605851654) (lf 8264952078723155656732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 117656066375764) (lf 1990891) (lf 1990891)) (lf 3326259))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 963849490866044944) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097464516) (lf 918829989817319470) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194319) (lf 97865930522636) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950764785684) (lf 918813497142902800) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12617969311018801217558) (lf 837769591886659638) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 17181868248) (lf 103366038880306) (lf 17181868248) (lf 17181868248))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 105561438289944) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555767885) (lf 105561438453824) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293449) (lf 108864805060676) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 963877535526600768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4899528773) (lf 864776895999770652) (lf 4899528773) (lf 4899528773)) (node (lf 134156258156740) (lf 7231754255613330292744) (lf 134156258156740) (lf 134156258156740)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 4362346521) (lf 113260637093966) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 927827293467426844) (lf 1663051) (lf 1663051)) (node (lf 197919610011720) (lf 7231889363602151653384) (lf 197919610011720) (lf 197919610011720))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 16040452239) (lf 8264925050528321617936) (lf 16040452239) (lf 16040452239)) (node (lf 63227757764691) (lf 837768492375031860) (lf 63227757764691) (lf 63227757764691)) (node (lf 111830139851395719213236274) (lf 120956211920916) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1204243) (lf 13087244312) (lf 1204243) (lf 1204243)) (node (lf 100617260679318) (lf 981870486713761816) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332287348809) (lf 100063880314934) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 1622086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 1008913530995081268) (lf 12550643867) (lf 12550643867)) (node (lf 17248559293) (lf 123151745450008) (lf 17248559293) (lf 17248559293)) (node (lf 123160135041180) (lf 109959484964936) (lf 123160135041180) (lf 123160135041180)) (node (lf 3391773) (lf 120959835799626) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3473751) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 131952334995540) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 8264952088618760306734) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 134149546344456) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42333143965709) (lf 107215269134371) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439150206995) (lf 7527091316375616405520) (lf 32439150206995) (lf 32439150206995)) (node (lf 48933972369477) (lf 8043681235024925491252) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101522781798452) (lf 9002893894868871446548) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46730922074131) (lf 89620667334684) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104750433446281242) (lf 98961684070424) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 51133398212635) (lf 927843786141843514) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754267586798) (lf 134154915053656) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 51131384569869) (lf 963877534855512118) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115941660810297348) (lf 7527055294175667142684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 112158508220492) (lf 942183) (lf 942183)) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 131952335093872) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 7527136368864564609070) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080994218402152652) (lf 108861046964236) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918820095555379332) (lf 900809545336029200) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8929061900174174208146) (lf 864770301614358544) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995510293) (lf 1008905279020630068) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 1359910) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 864786796906020910) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026805) (lf 102260219002904) (lf 35738222026805) (lf 35738222026805)) (node (lf 1126020317460381850) (lf 918839882737614912) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 107763548586026) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 1008908582051905594) (lf 103914654638221) (lf 103914654638221)) (node (lf 113812943986823) (lf 7527091322972686172188) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990819) (lf 1080987063388209236) (lf 1990819) (lf 1990819)) (lf 3309881))) (node (node (node (lf 40133315338245) (lf 3244397) (lf 40133315338245) (lf 40133315338245)) (node (lf 7315365901) (lf 79173158895632) (lf 7315365901) (lf 7315365901)) (node (lf 8707854107422429315212) (lf 1008901980485746734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 8707709956493916209164) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 107212852920344) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859460757) (lf 1008885487811330064) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415315) (lf 8265006136212335362102) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 120958225186866) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910037) (lf 107214061666350) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 963880277192015896) (lf 4094074909) (lf 4094074909)) (node (lf 53332555702301) (lf 1008911877969543232) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326221) (lf 120959433146436) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 1008913531800387648) (lf 221199) (lf 221199)) (node (lf 4899528713) (lf 864776898684125212) (lf 4899528713) (lf 4899528713)) (node (lf 843847) (lf 7231790284410349322248) (lf 843847) (lf 843847)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 1319055) (lf 918844286085726280) (lf 1319055) (lf 1319055)) (node (lf 12101460469257547055112) (lf 8265042150715703230492) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911047) (lf 103363220307976) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205143287027277830) (lf 3482023) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 164933992415244) (lf 7526974222785304559632) (lf 164933992415244) (lf 164933992415244)) (node (lf 131405532717255) (lf 8855446057362144362542) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657969261) (lf 108861046964236) (lf 8657969261) (lf 8657969261))) (node (node (lf 1224988445433233416) (lf 107214866432024) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098981675319574676) (lf 981863891926204432) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164807) (lf 900819986669961270) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 118759872987196) (lf 16846250203) (lf 16846250203))) (node (node (lf 5972893705) (lf 864790095440904244) (lf 5972893705) (lf 5972893705)) (node (lf 106115557187741) (lf 927853678659469336) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718491165) (lf 8265060189303468556360) (lf 68725718491165) (lf 68725718491165)) (node (lf 3490065) (lf 9002956971651933814852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 1008919577168183374) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 85770229153820) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 7084360451406527102992) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 63228026183699) (lf 7527136372163099492404) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 9002758786880050085908) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 10134659219) (lf 10134659219)) (node (lf 4362526773) (lf 837765192095219736) (lf 4362526773) (lf 4362526773)) (node (lf 48933972287513) (lf 1080963974449463350) (lf 48933972287513) (lf 48933972287513)) (node (lf 1056887) (lf 120959835799626) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 98964368547892) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 117656066375704) (lf 614467) (lf 614467)) (node (lf 1585337444088905760) (lf 8855419050058031251528) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3408159) (lf 134154512400466) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 117660831416406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710789) (lf 8264961095818015064110) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194661) (lf 7305577262904345001996) (lf 7584194661) (lf 7584194661))) (node (node (lf 112709673787531) (lf 878287698908119056) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619602099) (lf 819734305340571664) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 7896125296833490157620) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662517) (lf 115458653700116) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801155093) (lf 1008895937198424092) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399583387) (lf 98964368424984) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 102262903570490) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969249) (lf 7231889380094826070054) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663780156267462668) (lf 1080971125167358006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 918844288368394372) (lf 6862999529118679597084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990885) (lf 1008918475039309900) (lf 1990885) (lf 1990885)) (lf 3440943))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 819734300642705424) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629963) (lf 900815588623450158) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584211051) (lf 129751768203276) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 89619862028304) (lf 5301739535) (lf 5301739535)) (node (lf 7852171315) (lf 8043681215233716191248) (lf 7852171315) (lf 7852171315)) (node (lf 102762974708232082422267924) (lf 8265123228703135580212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896665) (lf 107763548586026) (lf 16577896665) (lf 16577896665))) (node (node (lf 98966516703364) (lf 927848737299611694) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064504349) (lf 918839882200645656) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555816989) (lf 927847081992372288) (lf 53332555816989) (lf 53332555816989)) (node (lf 3318163) (lf 9002956961756329164850) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730837) (lf 900825489529700416) (lf 121508719730837) (lf 121508719730837)) (node (lf 127007486173319) (lf 7527109337371195686940) (lf 127007486173319) (lf 127007486173319)) (node (lf 827461) (lf 8855446081551400173658) (lf 827461) (lf 827461)) (lf 3506491)))) (node (node (node (node (lf 155655) (lf 3424585) (lf 155655) (lf 155655)) (node (lf 87971266216078) (lf 963880284506996808) (lf 87971266216078) (lf 87971266216078)) (node (lf 119310502109321) (lf 918820091528314908) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1114120) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907717) (lf 3178869) (lf 9731907717) (lf 9731907717)) (node (lf 1360147563759878158) (lf 8855139796094808195088) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 130855776895174) (lf 7527091336166825705524) (lf 130855776895174) (lf 130855776895174)) (node (lf 140753663541484) (lf 9002956940865608237068) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956877) (lf 113262784528408) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 783712100156669976) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068054) (lf 918834385179476022) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727732084845) (lf 111063828348996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 900827139937992756) (lf 3959660571) (lf 3959660571)) (node (lf 864795044787683484) (lf 1008918473160097816) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 121510733389981) (lf 8043708267617806041160) (lf 121510733389981) (lf 121510733389981)) (node (lf 3277077) (lf 9003002007648207601732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3227987) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 113260637421646) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 981870488995971100) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 9002893888271801679880) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 16174817455) (lf 810727103401459728) (lf 16174817455) (lf 16174817455)) (node (lf 120410953375891) (lf 8043645206227906461748) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 7748434233061047418900) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271735988248) (lf 981880382318559256) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 15101272279) (lf 864793391358541882) (lf 15101272279) (lf 15101272279)) (node (lf 1720445434587955310) (lf 1802332) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 15944730714125) (lf 864791194952532022) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 1080987063388209176) (lf 1663171) (lf 1663171)) (node (lf 140752589652184) (lf 1080973870054113352) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522847) (lf 134155183489116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1080983770423492698) (lf 15503581351) (lf 15503581351)) (node (lf 59928551710733) (lf 7379535394676855488558) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501029) (lf 8707529812508821061644) (lf 8389501029) (lf 8389501029))) (node (node (lf 112710479126669) (lf 878300893047848976) (lf 112710479126669) (lf 112710479126669)) (node (lf 133603213615283) (lf 8855274904083629555728) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133264076869) (lf 927840484922605620) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986896983) (lf 7969939277134040809492) (lf 7986896983) (lf 7986896983))) (node (node (lf 83418980732527781374738436) (lf 107212853706780) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260109995) (lf 963870381587218456) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 7600959383852160712768) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105569) (lf 9002893904764476096550) (lf 2105569) (lf 2105569))) (node (node (lf 121506572230805) (lf 878307492936286266) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 7600869292068403839004) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 113258019848270) (lf 1990887) (lf 1990887)) (lf 3162419))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 918813493921251344) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793800333) (lf 918829987132964910) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 8707610877302113878028) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 9731956871) (lf 9731956871)) (node (lf 7852236853) (lf 918813494458548240) (lf 7852236853) (lf 7852236853)) (node (lf 65426915254343) (lf 1008905280899776564) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753999134936) (lf 118758665027626) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 5838921751) (lf 981880387217866798) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 981890277923356696) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 981890277923520576) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 120958896275516) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 927848738507571264) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466154191170060422) (lf 7379562406379015110684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 76974940848136) (lf 16443613413) (lf 16443613413)) (lf 3440961)))) (node (node (node (node (lf 286731) (lf 3260747) (lf 286731) (lf 286731)) (node (lf 4362346525) (lf 109964250021960) (lf 4362346525) (lf 4362346525)) (node (lf 972888033719779464) (lf 8855355975473992138780) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1621357445350457416) (lf 129751499767816) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 7379481334988652527632) (lf 16040452267) (lf 16040452267)) (node (lf 1071970524325265550) (lf 819754096549871668) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679219) (lf 1212436) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 123158389325848) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 918820090991050776) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 963870381587464246) (lf 53332287348821) (lf 53332287348821)) (node (lf 68726792364093) (lf 120959433146436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 981883685752750132) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 113258019799064) (lf 1581121) (lf 1581121)) (node (lf 123160135155868) (lf 981894675970031688) (lf 123160135155868) (lf 123160135155868)) (node (lf 3424537) (lf 120959567364166) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 119859854393428) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 7084360467899201519662) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 118756383326216) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946263563) (lf 3506559) (lf 1946263563) (lf 1946263563)) (node (lf 131954281660560) (lf 810727106085814288) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 7527172400960118521908) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329415221) (lf 7748515297854340235284) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161436819) (lf 918823944650850332) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 864790088797028376) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 918836584202731578) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 129756465823826) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 100066497560630) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115943860034904130) (lf 6862972507520915324956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589619360) (lf 981896874993287244) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326247) (lf 9003002015344788996178) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 8264979110216524578862) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057823949) (lf 97865930522636) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918813498284261508) (lf 878304191582781456) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6863008549520194945170) (lf 8043645186436697161744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 927840487606960180) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 9003001981259928535060) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840616371656237060) (lf 878301994572759086) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126003273486385306) (lf 864793387331960856) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 990912328639266970) (lf 8265042170506912530496) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17248821441) (lf 7305712387385840779306) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223348365) (lf 927848738104918074) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 8855247889082935050268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1008926169741606996) (lf 1925315) (lf 1925315)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 4093992973) (lf 981863889643962384) (lf 4093992973) (lf 4093992973)) (node (lf 990904631520952460) (lf 927837186387722286) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 8707664920497642422284) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 11745222791) (lf 11745222791)) (node (lf 103915996995733) (lf 927820693713305616) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788950) (lf 7379562420672666271798) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056315) (lf 108863597101106) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1080959579020197934) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 918844280247222296) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057749) (lf 8265105220901695832128) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326217) (lf 111063828348996) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 981890282822516800) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 7896071240443822080028) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 6509830169) (lf 113262784577614) (lf 6509830169) (lf 6509830169)) (node (lf 50033081294923) (lf 963856087936303132) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 93467615510536) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 8855220860888101011472) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834460741651) (lf 8264979113515059462196) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577896691) (lf 129752305074196) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 3422724115) (lf 3422724115)) (node (lf 135252212596902) (lf 1008892084880637976) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332287348761) (lf 8855401025763917086774) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672121417788) (lf 115462009143366) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 1080962877555081268) (lf 14698127515) (lf 14698127515)) (node (lf 140750441906336) (lf 131948912214040) (lf 140750441906336) (lf 140750441906336)) (node (lf 1843297) (lf 8265105225299742343240) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 129755928952906) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 10939760724) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 8855247898978539700270) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722712141) (lf 8117513223126915891208) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5167521805) (lf 131952334995523) (lf 5167521805) (lf 5167521805)) (node (lf 63225878437907) (lf 819734302656217104) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327403610195) (lf 8265042163909842763828) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936101522781667380) (lf 108861583835156) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 29139004465171) (lf 107212853379100) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104750433446215706) (lf 963869282075574296) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12765696388745191374874) (lf 963872580610719802) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105473) (lf 129757136912476) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 981884785264377910) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115943859833552900) (lf 783712102706954268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 8265105227498765598796) (lf 942187) (lf 942187)) (lf 3391789))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 3959808043) (lf 131954482577520) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601103884) (lf 864786791604420654) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131957302051020) (lf 1146892) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 7527172381168909221904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 1080962874132299828) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 118758396592166) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 878307492130979886) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575931) (lf 1008908577555300376) (lf 4362575931) (lf 4362575931)) (node (lf 1810525) (lf 7896125303430559924288) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 108863060230186) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 1008913531397734458) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 819740899725983772) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 123153624596564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326265))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 164930771042316) (lf 6420169578360718196752) (lf 164930771042316) (lf 164930771042316)) (node (lf 1062970472097415308) (lf 1080959575597416494) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911023) (lf 7305793435686459179020) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 95668450738200) (lf 1187857) (lf 1187857)) (node (lf 103366241173652) (lf 1080943082922999824) (lf 103366241173652) (lf 103366241173652)) (node (lf 119311441748119) (lf 8855301946572114755638) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255332411) (lf 129754318340146) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910025) (lf 878301994975412276) (lf 1677910025) (lf 1677910025)) (node (lf 8389107765) (lf 981894675969933336) (lf 8389107765) (lf 8389107765)) (node (lf 68725987057693) (lf 1080969472007602240) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375377) (lf 129755526299716) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 1080969474624847936) (lf 188431) (lf 188431)) (node (lf 5973286981) (lf 7527172387765978988572) (lf 5973286981) (lf 5973286981)) (node (lf 843815) (lf 7748299118475156291592) (lf 843815) (lf 843815)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 1269911) (lf 927851485340483656) (lf 1269911) (lf 1269911)) (node (lf 119310502125765) (lf 8855337961075482624028) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205143287027277828) (lf 3506545) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433647) (lf 702640712344371216) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1008901982364893230) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723052) (lf 111060070252556) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784716) (lf 105564055535640) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134153036538004) (lf 8855446040869469945872) (lf 134153036538004) (lf 134153036538004)) (node (lf 118211661586583) (lf 7896107283534492270646) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 120958896275516) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054144109948558278664) (lf 864790088998453300) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916399665309) (lf 112155823800344) (lf 103916399665309) (lf 103916399665309)) (node (lf 105181121517887267174711324) (lf 8855355999663247949896) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3522833) (lf 8117540277710028996676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 1008919579315667022) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 8265105201110486532124) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 107761266884616) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 1581231) (lf 7379508356586416799760) (lf 1581231) (lf 1581231)) (node (lf 102157552558725185994768402) (lf 7600923348458071916596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 6567806583544469602324) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 878301993364799516) (lf 10403094675) (lf 10403094675)) (node (lf 3691421721) (lf 918829986595848216) (lf 3691421721) (lf 3691421721)) (node (lf 53332287234073) (lf 7379562422871689527354) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007735) (lf 129755928952906) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 107214464319540) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 1008926169741606936) (lf 680003) (lf 680003)) (node (lf 1585337444088872992) (lf 981894678251782216) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3440927) (lf 120960775323736) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 1008926174237950042) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 8855256906177794457646) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 81373255860236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093899) (lf 783715955024183312) (lf 112710479093899) (lf 112710479093899)) (node (lf 100617462112403) (lf 7084387473004291375120) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 8265060178308352278580) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 118757188632596) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004465157) (lf 1008913529384468508) (lf 29139004465157) (lf 29139004465157)) (node (lf 138001394393259) (lf 900819985864507416) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 8855419042361449857082) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969217) (lf 7305676356389798494246) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 100066497888310) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412634141899923931268) (lf 7084360458003596869660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1080976069077368908) (lf 1876163) (lf 1876163)) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3260771) (lf 13355786375) (lf 13355786375)) (node (lf 129204361715851) (lf 837748699420622864) (lf 129204361715851) (lf 129204361715851)) (node (lf 121509793849485) (lf 8265042160611307880494) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 134149814779916) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239495) (lf 107212048072720) (lf 3154239495) (lf 3154239495)) (node (lf 33538661834773) (lf 8265042144118633463824) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400518164) (lf 8855419039062914973748) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17248985305) (lf 108863060230186) (lf 17248985305) (lf 17248985305))) (node (node (lf 1237015) (lf 95668451049518) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 927847081589604376) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 8265069192104676802624) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326211) (lf 7305793462074738245692) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730829) (lf 900827140743299136) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489772093634) (lf 837755298235498524) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852630117) (lf 1008926171620704346) (lf 7852630117) (lf 7852630117)) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 1318945) (lf 981894683016511560) (lf 1318945) (lf 1318945)) (node (lf 118760746303684) (lf 7896125283639350624284) (lf 118760746303684) (lf 118760746303684)) (node (lf 1108016365720617126) (lf 115457848393736) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13490004101) (lf 3195253) (lf 13490004101) (lf 13490004101)) (node (lf 1360147563759845390) (lf 702640715028725776) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 113813011087502) (lf 819754093865517108) (lf 113813011087502) (lf 113813011087502)) (node (lf 1990771) (lf 91269397528596) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 13086916632) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258007) (lf 810733698323546136) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108004270018969750) (lf 7896125297933001785398) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 70926889558125) (lf 1605700) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 918841538447507508) (lf 6107144219) (lf 6107144219)) (node (lf 105565801365660) (lf 1080976068271767576) (lf 105565801365660) (lf 105565801365660)) (node (lf 123709890863261) (lf 8265069196502723313736) (lf 123709890863261) (lf 123709890863261)) (node (lf 3293461) (lf 111063962566726) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3293523) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 113262784905294) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221707) (lf 8855446047466539712540) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581201) (lf 7896017190651223769104) (lf 1581201) (lf 1581201)) (node (lf 1089990970954113218) (lf 8265006135112823734324) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 9002812830075578630164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 14161207443) (lf 14161207443)) (node (lf 171528109342772) (lf 1008901980485435416) (lf 171528109342772) (lf 171528109342772)) (node (lf 14564384969) (lf 900822185693216826) (lf 14564384969) (lf 14564384969)) (node (lf 2105595) (lf 1933420) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069845) (lf 878307492667850806) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728707) (lf 123153624596504) (lf 1728707) (lf 1728707)) (node (lf 123709823844512) (lf 927853679062138956) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162407) (lf 134156257230956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 119857707188314) (lf 12282290311) (lf 12282290311)) (node (lf 59929625468997) (lf 7527109347266800336942) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389501005) (lf 9002677717688710758412) (lf 8389501005) (lf 8389501005))) (node (node (lf 112710479093893) (lf 819744752043212816) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816619585683) (lf 837748703850086416) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 8043708256622689763380) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 8117513229723985657876) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237074) (lf 810743601377476654) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 846779546229620890) (lf 1008906378532012056) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 900825484228100160) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105537) (lf 9002956955159259398182) (lf 2105537) (lf 2105537))) (node (node (lf 103914386186381) (lf 900827140340645946) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 810733700471226396) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 1008923970718318676) (lf 1892547) (lf 1892547)) (lf 3195187))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981793255562) (lf 927820693310210064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886822541) (lf 8265060175009817395246) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 6567806579146423091212) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 13892722831) (lf 13892722831)) (node (lf 7852171285) (lf 7896125277042280857616) (lf 7852171285) (lf 7852171285)) (node (lf 48934106488855) (lf 1080962874937835572) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510779608) (lf 120957688315946) (lf 16510779608) (lf 16510779608))) (node (node (lf 12282159251) (lf 981891932828155950) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 1008911876090232856) (lf 4362575925) (lf 4362575925)) (node (lf 51133398229021) (lf 1008911876090396736) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211529) (lf 129754989428796) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 105564055699520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 7527136358968959959068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 6124949611188743929864) (lf 15906676933) (lf 15906676933)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 1080976071694614604) (lf 6509830173) (lf 6509830173)) (node (lf 118760746303624) (lf 918820094212669468) (lf 118760746303624) (lf 118760746303624)) (node (lf 197918938923080) (lf 6272640657369000624136) (lf 197918938923080) (lf 197918938923080))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 11745419407) (lf 7527055287578597376016) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 7084387492795500675124) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 115458653700116) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715081) (lf 131954482479128) (lf 10805715081) (lf 10805715081)) (node (lf 135801968418983) (lf 85767544340504) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603593) (lf 1008906378532257846) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672658419804) (lf 129755526299716) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 981891933230809140) (lf 10537361555) (lf 10537361555)) (node (lf 1441222253865304096) (lf 117653516222488) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 1008927827197264028) (lf 1008916274136907848) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3473689) (lf 134153707094086) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 123156241842260) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 7527082325669036064814) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224444023324234301610) (lf 120955406614536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466419) (lf 7084369458605781860368) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 7600959377255090946100) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329169461) (lf 7969876226739257507860) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 927831143905607708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 900818886352863256) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 8855355991966666555450) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 134154512400466) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 107214598209590) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926090784102505085681668) (lf 7084333436405832597532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1008918473160163404) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 9003002018643323879512) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 1368201) (lf 123156242071648) (lf 1368201) (lf 1368201)) (node (lf 12249124504285601153092) (lf 8855274920576303972398) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080994218402152652) (lf 103363488743436) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918820095555379338) (lf 864780748316999696) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8929061901273753084066) (lf 8265006115321614434320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 963869282075836468) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023639) (lf 93469628776486) (lf 2023639) (lf 2023639))) (node (node (lf 99516339626131) (lf 837765199141748782) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126002723126591642) (lf 900822184887795736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126020867820241050) (lf 8855337980866691924032) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162371) (lf 103365502009386) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638229) (lf 963877535123947578) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393167559) (lf 810733703155580956) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925283) (lf 1080983764853276756) (lf 1925283) (lf 1925283)) (lf 3424567))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315365931) (lf 1008885487810838544) (lf 7315365931) (lf 7315365931)) (node (lf 1062962225558880396) (lf 963865983540953134) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 9002812825677532119052) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 89619862355984) (lf 13892706439) (lf 13892706439)) (node (lf 134702859460787) (lf 927820696397660176) (lf 134702859460787) (lf 134702859460787)) (node (lf 12618104419557713690646) (lf 7527136373262611120182) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389615731) (lf 111062620389426) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 927851479636181016) (lf 8389140541) (lf 8389140541)) (node (lf 53332555767837) (lf 8265123235300205346880) (lf 53332555767837) (lf 53332555767837)) (node (lf 3178765) (lf 115461874925636) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 981891934036115520) (lf 270351) (lf 270351)) (node (lf 5973286983) (lf 8265006121918684200988) (lf 5973286983) (lf 5973286983)) (node (lf 909415) (lf 76974940848136) (lf 909415) (lf 909415)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 4362346513) (lf 963883583041880142) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 981870486714220572) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 8707628889501600137224) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 783705508321542160) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026200147) (lf 8855274923874838855732) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 134150351650836) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 5570207763) (lf 5570207763)) (node (lf 135252212596886) (lf 1080949679992307736) (lf 135252212596886) (lf 135252212596886)) (node (lf 48934106505241) (lf 963870384137617462) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852565098911132447113276) (lf 118760544075846) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 1080971125033140276) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 8322187288) (lf 1597507) (lf 1597507)) (node (lf 1585337444088905816) (lf 8855401035659521736776) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3490077) (lf 118761349382226) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 13087244372) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 810743598760230958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 9002956938666584981512) (lf 7584194667) (lf 7584194667))) (node (node (lf 5167620109) (lf 89619861536784) (lf 5167620109) (lf 5167620109)) (node (lf 92487031301390908245950482) (lf 7896026197850478526480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 8855337974269622157364) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724904574675183108148) (lf 7748524305053594992660) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 981883680853491736) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191309338) (lf 981886979388637242) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658067569) (lf 134155183489116) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 981891933365026870) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907840344261) (lf 8264925057125391384604) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 8265123241897275113548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 702640708586242064) (lf 32438747488267) (lf 32438747488267)) (node (lf 121509793849541) (lf 8265006131814288850990) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307833233612) (lf 115458116829196) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1140973579) (lf 918823943845543952) (lf 1140973579) (lf 1140973579)) (node (lf 1482805) (lf 7600959357463881646096) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 98964368687156) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 129753513033766) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703378) (lf 900827139535339566) (lf 98966516703378) (lf 98966516703378)) (node (lf 35738222026781) (lf 1080966172666970136) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817045) (lf 8265060184905422045248) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227907) (lf 120957688315946) (lf 3227907) (lf 3227907))) (node (node (lf 121508719763613) (lf 1080966176089964602) (lf 121508719763613) (lf 121508719763613)) (node (lf 118210990497927) (lf 819740902410338332) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 131949717749844) (lf 1876069) (lf 1876069)) (lf 3359035))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 164933992415274) (lf 6641530507245635469328) (lf 164933992415274) (lf 164933992415274)) (node (lf 1695823) (lf 95665833803822) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 107761535320076) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 107214061027352) (lf 9346855575561) (lf 9346855575561)) (node (lf 134153036538034) (lf 79173159387152) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804250415303) (lf 864791192335286326) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 134152364916786) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893641) (lf 837768497676632116) (lf 1677893641) (lf 1677893641)) (node (lf 68723570810909) (lf 1008916274136809496) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556749) (lf 7600977402648716738632) (lf 68725718556749) (lf 68725718556749)) (node (lf 3408145) (lf 134153572876356) (lf 3408145) (lf 3408145))) (node (node (lf 1288047087359016974) (lf 1080971125838446656) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 48933166948361) (lf 7600959364060951412764) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 8117233999950018412552) (lf 7986798663) (lf 7986798663)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p32360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f2216ac23f05a90b6611f82d8896f0ebc25b44b1875e12c21f6c3ab07d90b7611f82dc85af08fc16b42db847e0b6a139c23d04e50fbe1d583ee87d70eac1f543e787560f9a1f4c3ab07d110ee1d6843a887b0eb421e44b5875e12d2855c6731f9d3c2e1d68f0aa1330eac84c5065847a41920f9c23f03e542a60278fdea14f07940af50a590ae1e5644d87948f4b1e940ff50a38aea41f2850c0430775427e82b83ba907b217441e47d791361f5a752c06904193a867508ea4a13b0a4c052826ea1371e3c449460b8c161baa7f6c5ef1fd90a8e39d82a304194266038860d07dd425e07a80f100690eee1d083ba9e971d242d14ea3a10a1a32259c3af09653a867508ea309be3d2a750c4cb098e3a8284ac3750aee41f2849c18d038142462658f82a11f085c846c85f03821e863fa87a0a0fb088c83e508b832a1bfc844c4990a79421e8378f111d26131478a43c980920f22842c6710cde1772841c2170aee168a840c29104d941fe76a8f8d09923ed27a7c3a10086054482b83ba89671ab42594f4d8dbe0f742874ea59d4a3d3c2648f4c896704d4259507d8e92168c8068396a0f70eb431a85dca0f3012c3ae43cb809a0f2a3ddc7e70f7541de09584b4a0eb0b7401a826303460d52839c60b0c0e1cea15fc239057d41c61d7812b096541be8378e9709823a6a837c4db09923cca836c3af096541ae0418ff990e61dce42887728f833fe43e0506981c60a3a833c19b03dd419631a80ad04e1418e2f28616a0c319f433c85dc876f0e841db505f8ea216d282ecadd01722ff282dc7350e5e1bc282cc5e907791ffe42887fe8f1f21443c7505790021e463f38790a0ab172c2e6870aa0a71cdc1eb848ca0a305240e0504f81de1242826c755045e0e72825c7550b65412633580e30519411e34390459146229444050438e82088c820c377072d40fe33586490d0d40f63a285a4a0731d5481c47cd913a1f3281dc6490c96371281cc22f0b6940de0778118a06b04d425b50338ede1fe2818c5150a3a2e1a817c03d077140b61d5806b01f20fba815c5150a3a2e7a814c19d033210e2813c661006a065c10650258fd2408e45887c0a04316940df901f90aa1e6e452879aa03b3fe440f40db8c5a1a0206bc0d70036036a80bc0a308753df680e8f7d202e3dd280ed01d088e1114745501d9f3a114c743501b83f6041a80cc18f0a7d405e22684451cfd401607c9004a02b028c21e5013a0263df42288e8aa027113c22a8e7ea0233a247d584531ef5403e314865aa01b1fc442dc85d10b5402e02580090069402637f81950675401e384873a83e71ab409a82d883e307c410081f2a007180c02f83d48edf227c3b746f390da185a377c6f30e621bba7f7c045022603527f1c0d11fbb07240ea820c90f70d1410647fb8ff6225c43d411183b6044406847618ec22244360480f8dc605dc18f48058bb217141e5c46d07951ed6265811f02a51ec637181770a191e3610b81ff0b461e8c45888528ecb21f43c6416583fe211445287a482bf059400e815e8ebb02840684759875a18d4056843a8e1b178c3b787730eba1d9444788730d7e16ec30b46b98e0e0d420b1c0a1052209ba03dc15b0056002408a80d08013049c092820c8007000c7ee8fe30ed60ea401b83cb0bde3cba003c7cd113a2232001c70d01c601ec07280fd01ba00ec7ee8e951fc60ea401b80090006400c22084631e46187c21088110eba1ec440280071fde3b6c78d823b00e2058c0e481d5018e1ed20b1c4631e46187c220800300121084408875d100a3fbc78d880f0eb22234436846d1e5a1784803840702c63cac35c8f30a00f2ffc5dc90058cfe1242801c03701b603540f080a120033ba413b8f029fff19fc24a46b9899e1c4435c4ffd84ee3bba1e2c3a907891ed6106812500691da63b487b49ff71ecc404c85110113fe6458887e9fef22744074ff587520f2a401c7591005001e00380010bfa09127f3c803113a21b2386c0fd006e06ac7ee8fe30e1a036c3b5c46f1e5d1c367ee81ab01fa1c34798816380763a5401b80d11fce00ac13b816305f63c0a386cff508823f747f184631e46187c001800901ca1084407875900763a540d5807b01fa07ec0fb8039006e03447f3802b04ee06f43cc876b115e1c327efc3a91fbd3fd67ee81ab006e03f406d470d911a21b42f086170b7617dc2fc870d0d760b7c0b14ff38056058a7f8cfe910211f763b487dc9fdf002400085fb07a53fb623583ca9fd7185c437c75d10dd1ae630b85bb0d713fa63ae88049fcf03440508ee89fcb0ea41e44fe3807a3c3a7f0c89f0f613f7e2f883ca9fbb00e472e4fdb8252058a40bc765102d1ebe44e87ae8f6f225c3db470f8bfa185a386c70f0e1a1cb27ecc10b1faf21643c1c8850f0519860b881750069197633085c30cb93f560b9816f00693f4e07181089fa3193c05e84589f9f109c2484fcd83f61bec19e871d0fbe22c44504fcb8112023401a4101817204027e4c23b053a09aa7e3c203040e07ba785c199033a10f277fc205041207ba168c23b0b9a0b4412a4ef39dfe3bca170cf0305c23be2779cef31e153bfe17682e11dfd3f163978fc383360d4a779c2e51de53f06034806d04193ee60268fb89f7f012c0b14fbd874213541db4fbb9f763ef401c8e409f7b37e47ddc03b007e37b27dcc4630795) (ReplayFast.packedGroup 6 0x1f928dac7e10f8544260c686fb2212070a868c64921a1227642c8729113946ce02580d0a363063c29e51af84121562430c86f10c106460c8833aa35b1dec400418b827a062a8d5c617235321bc3fc51a78452451a8d2c04d1fd9468e0238fd30069468680c85a2a33f01241e2519d86ea460a8cdc635092146663cd81c2a32f011c0b05195856619728c9d03f1115464641c8856a31f0f6c249518d84b60d528c5c4690cb9462623885b2a30f211442a51858452163c8a35183872e070c8c0c79f0fe145fe0728106a2fb19a407288b4a2f7191c8a8517990b616928bbc0c9204d45260c69148a2eb1f043435173832e066401a514986da45228b8c3f7090545be29e84bd0e2d45b63509070a2d70c5416c5169841a0c5415247a78f061e9a8b3c241064120864228820a2b321fc34347878cd6038c414881f0f0e1f2c43f9158a2cb19ac071885310b2408c3c1888322b341248ac8106a2c71b6c39d5161883a457e3368480a2bb1c0c1a986a78d4e1cea8adc66d0519456613c8686a2af1fc442d85a6a2ab18cc13951538e0e0d528a8c0e30cd622d287ac37921e9453e0718106a29b15f43a085a4a29706348a4c6fb0679451e3a885b2a28b18ac136514387663dd28a0c5f11fc944fe3a1913d872e1c7489dc87d0fd544e612e833ca26f20e427b513580fa0422872c19d21c944ce11190c8a17b42f4343513188361202897c0b9224944b602683c4a21b1d1c886512b83f6443a894c07d0a4e042c893cfd70b4d4496071825d020e4124891d0230ef944867ea8320a23f03a4241511d8c9222d288dc57d203d4466384855a8317062c0e0501f842e02e4856901f10b207ec3c18106a22f166c2ac51158d9e05b427b50c78cd2431a889c0e507f6120a888c0e3221f0e5c867810685a71c0c0cf82d306ad443686a88890d0d442e3cd87a4a2131c74883c7a1115944160ca86ff0679440e83a8106a2030b3c18d50ff884e155287ec26f06ad43ee3a085790c9e408681085a4a037406c0e150f98bde0f0a87bd0cf072d43d63a18396a1e708a42c785b2a1e306742ac50ef8cd21202876c60d07d943ae1048118a1d3063c2b886f90a7d439e3f388aaa1cb109c2ac50e3845a16ca80fc217203d438621580aea1bf109c80250dd844203943348687110e216c3c288270b4e0424241851300ea0f3420850d18e7e434485650bb8df6222c335825d10fe408c3ef90bb05193f3637d871d1f9a2284811828ca1b7109c86cc1a70e12156286bc1410381435610a90d2a1a3215442c887d11064342869c747072d434638e87290d0d433e3c287f0a19b0e5c14287bf0fdd432e3a48396a03f42b480f81c2a1931d241cb900d0b49431e0728480a18b1e0c08450c3831a070a860c0a301b142fe33483cf090522263f98888a17b42dc2d350bb83f60cf2844c18f0df2422285cc5a5216f216c44350b591660422859c81f0ef942c6336828ea103042c83ac7830f39416637c853ca08b111c787503fa08a1c72817c5a320431c7480cc87d10a9404e85690119fae04227f1c0a5015a12427ecc221017a3f642d24fd380c2018c1064fbd8aba16ca45bc7630f5122d6083868711671e1c44448b18ce61a32457c3d70a1d229637c901891470394084489f8e8215f42d1489d91061a1a44dc1350d5a0b6a13fc7bd04fd179e38d85e70e39226611f907480f7012c03d489780963f8a448c2172041222e39f903e910b404c80841018426040242ec23b21010e861d0905890a30e848174111808a04420b1c23d02c5098611b8260884b0e942124849843e3f4a1eac3a307a9091e11a8246848b08d41224421874a1082161c23905850b0611c82c087730e841dc47f580863ef21dac3a107690ef61d083bc87a70e8c1e944a7874e129a3d1c7f50f45048e3fa81228fe71fd43f947cb8fea1f2a3c3c7f50f0d07fe42e81fe8f3f21743cf481d90ba2072413c85d104d1f9e42e88488f0b21743c240178fce005a3bdc7e70ef51dd63f387748fa71f9c3e9476390a21d8a417c851105d220e4428882904b221441247c7910a1f1a3dfc8850f7d1a6e44d869a9067226c41947d591361f5241cc89b1071203644d880c90fb22944514845914a2112418c8a51061206e452881a8fc322943f047bd914a1ef2432c8b110c91d9e4588766908722c44214835916220d240fc8b1103d1f7e45887de8da321f4368486b90fa2242420c87d1081213e44b884e9027225c409483f913e20fa3d6c89d0f591d5e44e875690572274415472d91661cb2434c8b70e59219e45a872c90cb22bc39646d191321b4234dc88b0d3516fe43385be90c721942df486190c616fa3d6c8610b7d1eae43585be8f5321a42df41ff8f5607fa3d3c7a903fd1e8e3d681fe8f131e9c0ff47678f4607fa091c7890245005e3b380168ec71d8c00b475f8ebe005a3adc75b002d1d5e3ab8016a15f013c7fa4423874a108a254c3a70951427611e909c9fdb0ea47f64f4b84463d2a1e4c3a907910f2e1d483caa0f708f483d5077875e41da856c221207940a61d69028a06b1ab481a5015875a405280bc3ad202d400e1d19002900b0134402426b847a09aa137c23d04dd09b611e826c9f730eb47dc43c787520f1a1e1c3a9078510fe1d6843e88730eb421c4437875a10da257c3af095d095611d825484e308f41384fc9814a)) (q (ReplayFast.packedGroup 6 0x18826f4cde918654d1e015801b02b94d162be8dd4a4a30ff492891a9077137a66f485651bd54d0e2f6931ea6831004428533f8bfa185299ec62b04e11e9e3d38108894b1d5c25287aca67703941109127a24e04227f5cfeb111d4ce609482daa66f18ac32c50b7a16e1a1a96bc53725ad4cd6351812905f20b6a1e9c05f0c060f4a941c04d0bde4a0a3b0c7610ff94abe2e092aea66711bc854533188d64cbe2f790aea65b007425852e3a5c62002995c0ad0c6a10fa994c6a305b54c9e01180d0a64b21f438c5323867e0e2a990c12902c12e9e18f8321059209442ee4b1b96364c845d3857d17554c862b28571175d4c7e35186c8a2b703a48ad531da0ae053241fc83f0ff144ee89d871aa63704ac25b5319825612c281ac3af20694c5e3148436a62b019c1f453138cb218a423a51838e821c82895c5850176084c39f83792256460a988cc250ac6307a918c709034e0d5289ec7430df244f2876c07121d92c6e58d923116394c3e3a586f0a61b46a430a530b825e41b2875c20121d54c263a690e2a60f1ce434653058a62417a981c5371b694c06315865ea5ff0a448ff52fd8c5210ea97dc63508794af6024804f0be24af474a84cb1e614be6978874b0e754bde2c8819d0b354bd62c8859b25e706742ad52f18dae14ca975c29104dd4af695e8e94a5cb026430f92e4a57b00dc7988e0d05de047c95e88930f1e4baa95ec5df25794bbe1fd8d80a5db0bbc9768693112a1afa976c2ef023e1e44975c17f02a14ba62fd83fb0c2d4b9e7f0875aa5cb113421052e38f220542970c453077148ce3719232a5bf0f9c1f7806708314b76066865ca5b743d43b387e8a5b308548c152d782421a6425452d58bda1b22969c6290cbd4b462008082a59f17b493c528f88ce4a3a3e9c2c10f571f4c3d552cd80964b2e095815ca59314dc25446bb911a1aea7a7c17f08023d3a963c01d00560352962c02301a94b0e00e802b01a54b0600e802b01b14a962e292a4a57f01d412c52bd8d261afa948c46925214aee7fc8614a57317ec30a52b78d4241b295ac02500320bec0b052b38ba609ca958c7f910de418a957c5cb0cbd4a4e136929304d520ee412883aa553170495452ad82520b72955d2610f8241a2954c5cb0cad4a9e3149016a54b174c32f52a380b6020a950c019004a058294fc05b02fe020a94ec2d705aa17340128254907b20f4433486190c2185a310c6210f594a6e3118420a53300747fa52878bc60ba4943529781d207fa943c695250d4a56306807104a94a4e2e5802304a94a463149014a51f150480a528d89f24a2e03383eca513026c3118422a50f135c35f52858be20f2a941c46f1fe94a0609a86ad05b90f1e02483c6a4ff01347fa527d88de0f1a84dc15121361afa93dc6a305ad49e635086c8978b2f1c5e2836117ad49de050826aa4eb17bc23583c2a4e70fec2fd805b07a949c62f883c8a4df0fcc2fd9062a4db13e4838526b82560582934cb3f0ac62d12933c5f124cb10341e44c8b99162cdc1948ca2a4c71a5435f52618cd61a1a92fc6fb10c949763a3910f843e443a353c6ab0d4d496e37d871ca4b31d448715257845a417a8afc0e922bd49560b584f6a39b158c37c8741042e45341bf91cca3b7088407291db0b4d494e066822503dd49461fe9062a49f069c3848556a39f1d048e7524d81d603b401a52438e9a490a925c18d24931bec19d504b845e412a923c7410ac61692922c41d1f35490e11485b0a48308b42da523f8e9248ea91ec22122fd48ee11085a6a2970e0412e914aa2130db488452399faa00d4163831ea46f19a4343500b814208f4805503b8ae215ac6ee4dc3a07637ac3278dc2a46b1924390523382ee1442918c563164148be37c9020832f065c0f4412f826604bc106522d8af215ec2b08c2ca457192c5d852298af215ec2b98c24a44f05a40b58d0e9a8f1bec37c8d46a44b066c1c381e8a4471d0c37c856d227948860cd820ca43f162c2d9518f81ee19cc8c7521d83360d52216c19d085a15628b5c5750a4641f2168c2d122d5486e3a286490df2158c38e521984920a928cdc26f0cee466a865c2230fd2432a90bc67f01f2124a90ac19921c303cc870521384ba4412908c0c7085611d2907c1d7001148360278160a4170cf4904d203072d481e111825d06ba1bfc0ca90cb240b0cf4901c7e10fd5480605091fea35746ac1dc51ff8c5609ba8fec223219547ee3ef833ca0a3063c2b59050a3f31bfc8da489d8b0a191c39f8217229a227481051f784261cfc05d917aa2b321948ac501b84261e143cf901aa3eb039410991f3a29a47c67eb8106a2fb1d14110917ca3df1e9c08351ed808a0342840d081037947868f081a105a947860f991e105ad47ae3198270a3d304fc10881c0a3cf1be438e51e5a36e07028f1c7350dba1b8c8388556a3c31aac2ab51df808e024a8eec16f063542d607190b51115476e24091d9904a21628ebc2b9201147462ba821d23a147560bb850ea3a715d486851d18a46473e2d191cda0321c6a7e6c25d1f9940863a09020a3970ebc1d68554a36b097482491b50679472612e9048a38f10bc0d28558a2e319a43be881f22e146f621391bca38b1adc0a48ed4a3871cfc1098649238302e445a5137a26e208a8dfd0b3021146f63978733237715641048490a373441c0e151b78f3e) (ReplayFast.packedGroup 6 0x158c65d54b58aca15dc6ca545982fe3b1a981c60507cd01ce01380230032093c7ea80729a0f05ac0b48d069f3f518ca2c435b86b60dc41b98bea9f332dbc1088bf69ef33e647bc8f9f26063e9aa41c5cf290552ce39b8733294552c6316843aa95f027c04e820ca95b013406854ab8032006c07d54a980d60faaa53c62f04dd5296054820ca94741cc12a54a183920362a4fc207063d527600c802301b1526e025949981b200ac0ae5497847a08fc4fa8f271395474637d836b23a152560b383228f1b15940c7878ca92718bc1364f9d883a3e72a48c589249d523e0318178a91b19243258cca9f870e1c1668fc29d7f126475f548ba5be103a202c405099213caa44c3cf0b4e476488f5487804e0faaa42c5cd0ba61a029d6c351275a0d4a759c14107663acaa41c5d50d0152062989240a8ff189432c483b907642faa3ec19b070e0b141a9547b847608fc18e54798c5e4d32a3bd24b06da06348f2547581d242fa9bfc67b26fd51ce706817f1d2951c62bb81410b4242968528186a8df008401780d8a8db163c87154678492519aa35c24927f551a6025815ca8cf0b2418e54658e661ce436286eaa8c70ebc1d58508a8c308fc1d786ad0bb9517e29786f0a8bb074406c545b904e42faa2cc6610a1d515e24c8f90a8ab006412a54518e825142a29c0fb041951462bc859ea11b148410b857721195076287941d0a11513e052826ea89b41b42ad544b9ef20fcc7c9482190424582a24c2070a21511e0a28141176551160c6879b26d944de074816d226d510e88381c08f4b1f843d254418df60ce28d0d1a124b544de1e786cf226d50fe0a081c4a87b06742c68558a8771f7c8a55439867e09b2a1bc7850fc9423684685a0a86b215c41984e2a86700ac01280faa8630b144075183a342460aa17c16d09e950b6a17942d17a950be09f814119b950b60a28c22a11f423c2d2542b9e623a541748ef8a853019c24754278e661ce437554258e8215d42d15137a26e120aa11c49909e9508639293caa83f1b3c27b541d82e212d29c4c02b03324e22a0dd3871e1d50661038322a82f1dbc3ad5415842e430e1b490c2a82715642a981a120d950463a285a6a81f1d142cf540da132104aa05ce0d08023c3aa04c51d1ba1501e02d93c52571501618182cb071d500e0048178a80304c410653ff834e067c25a53fd827e39329fdc17706414fe629686f0a7ef009404953f583560e4a7ebc52724753d767eb81029eb7080c2874e1d9eb63d741fa8e1ca7af04c49eb4845908a1faa8dcc18f2372479a9edd3db0ab1071e19f8302838b07140fa81c6a7e7156c2ca53f1867e0e3a9f7cd571a120ca45c053ed83ce0e4a9f5c46d07894f0e04f93c2a7d3079c23953e78092024a9f2cdb90c9236ea9f1c6491ac54f86324864b1b110ffe7958f0f07fe3832793c1a706ad3c367868f271e2e110c79e5033a066021a9efc059277d4f760f380d0a7b7069c0ce8390a7b301bc28083eca7af0d0416d532780324c9a9eacf3105ca3be276cc2e91db14f0e0e780d09013012c9e147b38f6620248014e0b888a382a9e9c09f039e03629dbc01b276d4f4639987390d8e1baa9e7c03b1c0d4f361a28270a7970f3c27b53c982520b629e3c1e701ad4f167fc8080a78707840ad93c180560342792c24906413c367928f1508923c32792c445089e3c929dfc03d01024ef68198850a7770a7c34053b9814203529dbc02301254ed602280d4a76708940f453b180ce0faa160c695023a0b02986d30d07714ebe08e936aa75b02a413752518bca49427a7c5e51e9d44a610c9128a757178c35f522f8ac648ba955c66b25550b4603682d0a46b1cfc91a51d18e82474285dc36b2175444610f9110a38b160c8e2537b84424dea9d4c11323d94e9e2f68658a5931314964503b8aca40ea8b0c0e922c14e361c0911aa193088486450898ad642220b9c17327194e961ba90d4a4970db4925521f8452487a216c58d085943d610a90f4a29b085c8a650e58b1a43929d1c38b07264e860cd8356a68317949a0539f809a118c860539d885603cc24751d58dc647529cdc58b234d4e662d291d909054e5e0ce855689571c04255539580de0fa29c9c207040607aa255c19d095616342ab53918c0a0faa9c7c06b04194e361278320a7174e2c6cd852317054e2e2908527173d4e260b081eaa70b0894076820c9c4b38941fd93851c4d38969c493851c494e262008f72a70f0fcc78d538587e638ba489c6a705b5244648889130bb94e0e10a821f0436297a9c0d381270632a409f8b68a70705240a08b34a7032c445e3814517e5444e33480e50fe21e14413911302114dfe33b85dca6fb162421391bd0b66080410285590e6e12429bdc0e323e242b28cec2170e9246729bcc6490e7e1a1a9bbc0e50cd2120a9bac22f0eaa16c22a4c0ab0a9210f29b9c0a104e14dc611280cd206d4dbe113839ca6db085c0e052998962171494c536b8d2a0afa9b4c5f124fd4b2608f92c8a6cf0d640f4536583c241e29b1c2fb26a54c469888c20a6c317b499b535f81420a44135535d867e0e429adc01d1fc94d662098532a53f00ec94f535783c246ca9aac4cb0d7d4d4e0f0815ea6a3009416c478b8ede1e2a9a7c04b02c14d36050826ea60713042219302a4fb17bc026927ca69701347f25349a5620ed2310c2370bc2))) (q (q (ReplayFast.packedGroup 6 0x12a634984a89d5b3d9475784c71d593d9626f84c91ec9403e2f7900eaba315f410b91cea11715a484555cf80fa061a8d8c56b2361573636b8508834306940d05587808a561aae5c8ad0e315726380959f0ab1571e11685aeab8b1234ada8490ab8717b432b55c18d3e1a849cb55bd834e446425995bcab7f3fd47be55bd8e120d4a456c8ad0fe60e5a457c6d70a5e22baad0c40f2b42105aaddc5ed0d193ee62f88fb8ab7317c41e155b7839a0572acfc3ad0bda567aaabc7330e62555a0d0c1a1006956d610484870ab556ce1129036ab6312342478739041614428d7c48d091e1cdc8d755af819a11d288cc1a722311c0638087050bb956b63398490ab5703bc24955a9809e3f92ad3c01f00620572ad2c0672999568e3a685acab4301247fa559f8c521772acec6890e7520be4178892a51b102c94653ab85de4eaaacdc6732b331d2c34646e98dae1ba2acbc0a31fdd5656012815cab27102c8ef559185ea057aac7c4692b1b028c06a558b80964b0c0ae5589808e4b2aac3c0a300695616012906cab0702740518490ab0304ac01a557f8ea216b2abec751116155ee02785ef08c23fd2771c04b03c63b8a34cc699057d55e6201861aaaef187c2115191a822464427b4fe38ce63f8c8ff55758db21cea97dc0ad25f555be038956eaae71b5c3755571803e00b406a4f599f82095270dcf5907f6386aab7c60d07d547ae1a391eaa3cb06348f291488d4b1aa4352873a9e23130c7884f33898e3ccaab6c211042629b2ab5c69f0d3a1ceaab4c213070202e40e15567843e41028e0c2132381480e0ab8159212d0ce69018338aacb087c1ae8396a16303a4858536d86f24db2ab1c7f110b648eaab0c6d50da61772aafc66b20d1557697886eaa6e718ac9b9555b8e9e5552aacc6d72aaf0f5c457820b092554fe15a80f90cfe54faaaac38926dd554e3a2923aaaa30f5c90b40878dae143a042c08700020212aa7c387243955363a685310b59552e314843eaa930f9c98195478c121ceaaa2c47908ea550e2f78fe4aa8308ec152553fa00a4194152553d843e2222a9dc5c11fc954e603583e8aa6f163c8c2904b056954d610f8396a27744ec1cb5533843e1d1c88983968f8319ac34387c1051d54c61d683a90baa171c32c8472aa435484246552f8d4212baa96c58f2485521e2e89486aa5754ac6518377198154ae1b7837d1ab154a63348888a1ef43dc085552781ca4972a92c5c10b961962a91c3e72a430fb40358490a9a7084c1c080b92371520602783c4a41718c421b4deb8c4e19620aac35d04ba1d1c3358155051a07dc0fd920a82ab1f0c81187e10fd20cf40fa90d2829f1d342da400582aa00140a74de59bca37ac2b88c2e85a304b416853bb8c5e4eea966c1e3259951ae10c94d2a8cf1b74a3353fb8db251aa88fc66d223d3f0e3a694808ff71c0c7e146e38dc64fea216c705085912961d384a48fa708e43e943b58ca21fec1da50a5843a4292a8fc0451dc54306a8b8f2e9dc7119c8604e579cb209e47724e539cae09ec13b8e529caf3b8c72b4f7387fa0fdc7b9539180ce4e42a04d4091bb53fb683284749d0f01247f6444388863a1aa83c56f0af63752740c4cb1d013a5e74b95071d3d3a5e26384df1d2d54760218e94aa2b545479c4f919f220fec719551b845a40daa07c1411d6142de3a290b7281d5026a048b9d2a3314545d154098a46502285cc74521721a1a9ddc6072775545e2428e5c9dc709e413d8ee2aa27544c6f655159dda09e4730551384f2380a94dc45f2961222644490d29beb0fcc6fa4889911253a204dc09b253512fe25f84d11f693b3e26b84cf097a3b3aa88c2751c05543e02f88b6aa1b3ccc74d84cb1e7d53e618394f905fd38b679784451e4538067168dfb1bfa131c7004e2d9c5a137c2648e3e9c5b38b42658e28aa0f132479b46c18d261b02a67cf111d26132c78c4d9d9b3a14645bf448584f23ba214fc29f294d036e24280daa067214401e90328d5b1ab4a6754e7aa0e2fb41b48d269f33539c7cc550b84ba214c811915aaa1315946da550786ea0d745f155058c9653a23f1c7e30f8e456a7ccd4bb1f313d86606852316293a2e7458f6f04ea3d82694c3691a513e8e24c8fa2aa0704bc2585501803e00b406c54ff9d9e131c75c54fd8282061a9b6c18f0aca4db2a7dc21b030d53e6094815ca9ef097414554f584760962a79c745217953c6111900d8e92169c80691fca9df11c408c54ed818a032c7ea4ba7a8f62e9aa75c20304160462a74c7470d0d10461d583a90821539ea5d821b042a2c72a21c6fb031a510aa72c6f9031e15c429e54e38e6e067ca638356a887510c38e54e190362152a6fc1a1222d1d6e437875aa9bb15e42d244e5892e1392a6dcadb06fe2a92a6cc89b2465535e02f8246a1af160c86b54d58c8e496a1b2c36506ce2feaa69c21b04222a02a68c2230b4d52f643e87169d4b52f47528254a99f04d425a4f979efe3e5c1fa8e3aa93f0b14a4f83529eb73d6c2da54cd808a024a9ccc74127310dc61b8837306f229fa1b8ca8f06e22ad2a65c2010b65516611485b49c6b516471a42c985921abaa64c37923714ae61f992b8a34315f48d054c7825a5002a62c5d10bae1a02a61c60507dd530635182d8a97f03bc24754bd80da52caa5dc223042e087458854b982e648e2a5bccc1197a) (ReplayFast.packedGroup 6 0x42240b490dc914b2424b3689ed035600cc01083ab075e496492b8fc30b1214b44f389f102ba27dc4f98141079e3afa410c9e9114a208446c89f1035600cc1d480211f86279c484815d1d6520861d783ad28de195cb3689ed104244644e6807912ba03a44f48585042602ec88148a5a8de195c1d583ad2cc627ec10b874113d2161403c895d075a0ebc4f685a510a6215440f879b10fa45848af89f722322734a6c844d2cd120864fb89e90b0a01e44ae841d10422292a37c9e903560ea41d6946f1ef959b61d583ad2cc54ac6958966d129959ee0488412a28727a41d483ad2286279a978c53325e2144203cc2a900f159e630f9182acef088485c5675875a0ebc4e79119141d46e64d389970e7e19241c091b8ac03295452c8a490e7e5802474c8d1246623a2b39c53126e959c6462966711d901e61538078acdb29642b28a50acd719a4a7952b1a56215c42be8a48a563251c2b1894294734ac42c1857d14714ac649e8575128d37ee49e8dfb12651e8642587a123b3435c4845103a20602eca6c50ef8dae518a86ec9af246627ca713c8590f0648f245dd66713ed127613d923c80f30aac03c4411940616244fb86f9230a24bc0c789f10aba00cc1d480210c7211c41c080b92ad21e643cf8843115614f438f815d0996131c721439fa30a00bc1d48021075a034423a4079873e01e44f48ffd13da27fc33488d92ce259ac20888870c961a1a208c0e50f0a209c08390ef0176107449789f707a3162cb33439f80f227a446c8ffd13da27fc1d489fb0e8a0e7c32590dc873f23644f391d913e61d1433480290752008436b946301262424289807d2252476c2238e2680f327fc7fe89ed11b259b4b3a967313f61d141108075088219a445d839f07520eb41f884110a2614bc2d390bd23b627cc48489f110ae214c42c863900ee01e4419881f0f064ddc91e83d1016202642f08617256211ec436855d0eae04ec24e84e0aceb01d4b398531082159ce4f3807d121159c639f8a02acdb3ff44f689ff0cd22364072966d140559be36b852d28c559b6b3581090f0a221c9bc566b84322422b34c36d24b53ff633f8ffca997273437c911913ed3ff61d583ad01f212527c3c205054938f61d583ad0ce61252715cfb11f0e131c7db4dff9e0e3ff479e4dfd87520ebc7d88f8709923b4a6fdc8fb07e200a41d48021118a024c03e8dfd1bf638ac2648dfe9bf713142608dfa9c53532c8e54dfd87520ebc6fe8e3d09b638a2b33c19d2395599639b8494acc719cc2465661a47a448c8ad565b87560eb407180e52cb554c68c29530acbb0eac1d7816902d659727ffc0f91ffd597e16295d8acbb26dc9198a30acb728747ff8968acb30aac1375657a25a52040f541c7838e0c1ab2ac58318250ce637d8338aca7007400d81d30351153639d854d2c3559462328490ac9f1b1c377508f842e1594847564d86c2496ab25c57d042e4082b24c6090dae4a2a9c8c6732721591e116814eac8b1894313873aa8a752bca2956438d6e148c2ba8eaeac8350b458f814916853da67b68f6908a239e2b1ac74d28b1324e649963506520c9c6584de18a463782b1fc1712c6158f635084b4ac771ce439986f0886b03cc21a56398bca178478b56378e9e57b2b1acb43064a2dc267ec1710a19324e6498b51065633f2b19c6090dae0fbab18c6d70a1958bea6f8596a54f11a4953562d80860ee2b15c0ef01d610ea79dc5e50bfa4c3274ccf3b1e0a0bec74c4b6996b62da221ac435092158a644d880ea98719cca6152bd878a4af41e151d981ca146c85f91d92aa5589e3a6852d24814d0634a82e5057d427e84f8004a56310049589340ac4b1504356562387ae56aab10c60d101e0952b0fc6310a8e10f2b0ec0ad0c6a09bab0dc6a5096958662a3920aac2f17c436456158d42150425a50f7843e0dd405c90f6ac27433c08250d586be4352a6cc18d06da070a8dcc57123712f16a6c880e86cb170c2e986c886b72f141ad836517c15846650835d1965583e23690aea2631fc4413866901ca44c407287f10fde1e144418107246e02c431c8478ac1b15e4810560b8d4e0b7284dc693023e426ab04c00902c1581e1a082dcab03011cac04105820a07dc0855605840e0d4a273c5a309ce20c442a55f58e86063c2b892d8a37f087c07291bf26ed14fe2d291870a7d2d6e5ad95f4ac0714c481c4b5b854e2cac1578a7116b62c5c05c8213229e1e14443888b173d580632494d2abff157482554d58e7e5352afec6b124692d6e5ad95f4abf717042e686c8abf30df48684b5b973e1d3c113839d070a2d6c15390bb165557de058917cabeb0ac45ce55f38e9e4dbaaf8c26b294b0294a5255ef81c619ac8349123021157b636c86f0abd7149c2d355e98e8a579e8b29552a25f084c89755e58a8612baaf1c67b25155786206919e8d33048434c5045a08a3c8aaefc629087957765b28cf7064e3292a01d4030419552e2eb85c90cbd46b68d680c088fb11d4aa5847c88a7114c79755db8c96193c6ef46578baa171c32b5541847a5502a00c16f2802576636c831e858f0b1c18d52e7a2e607a272bce571e2d09169738244abaf1d0c19755d582265332ae9c21b043e29da89bc66d226d543e6068dbb0afa36da15fc5fd0616185c43687af0f9a091c00682bea30708d4a874f6585f6057a757c7412305)) (q (ReplayFast.packedGroup 6 0x23e44d7948891cf1b6419047a1837e1d3c46285b1127a0ebc1d6911900f206fc3a788c50b620e0c4be8021005e00cc0ad835904223aac09f82af01a237f40c788e70f4225ec47c80e301721d9c3cc81bc9bfb23b405c8e4091cf08440c7857123d21e64b2e88e71bfa1d9a756c7410b453aae10883af075a44641d59233037e0e0c03c89a7132e25444c98571031e05ac6fd82af119937ee071910b2ad125f64be89b704220c9c15782b1119a267c05c91b892fb248c1938926918b0e149b745b1837e0ebc1d69119006600840ae897d07064134a5e85950b62050474d45b1921e00cc010815d075e0eb488c81bf070641342ca85b10e9e0e74115820f00f2253448f8943128e37ec46294250a5e215c429893f1072408c24c816b09ea1cac3679069124e0904497497d837e1d3c2ec85c70d9225f4750c6d90dd525f62ec85c70d9200cc010815d00f200a41d485cf075e0b6412a8ea112fa0c9c18589231d5a0504755497d8bb200cc2e386c9004205744e4892712fa1adc0a08e9ea99308ac1ce54bda97a157c2bb8942a97b251c2b58a4889c7138c41887c2914300f44504dfb806600840ae8dfaa9130eb41d788ed223223524ffc3ad075e27faa3ac38728df09bc1a75463891e238aa0bc3ab075e275c91989aaa77b593480c8f4aa30f0d648264a03a30e280c4b252598aa6080439785b293e703444f95257a82e020a8f8c499285d47661d483ab2cf5472e334866b11c63ff446451878cd219b44bb4fe79fce4ba28b7c74106ee3d2c80c91e6a2c318e489f5157936201f44684e2787560eb4713514381ca038c49c8ffd123d440e4e7807d11a943be11095e8a1bb59b44cf509384424042846c7412ac6559a7f0c2230e82455c8214f9d8cda5222505c0e501c6282a7bbc36d21253d761d583af136648cc50f48e987560ebc47447a187560ebc0b581690f413b0e158865892d70eac1d78955246625aa760c20106a93afea5e88549d731d243a18a589d6f08543a394c89d670de4afa4e298cc61232713c0ef092920fe294883f076d37f606e965a94630f3c88f4a0b944e3ff44b9490f946237f4505890b0a2e243a505c5190a3e282a6fec513147128c628990ef1462144c2ec85c70baa173c488852514722832520c0dd091d28e61d483ab081d280e3358a2a93ff275c88c8a4093f708540c781c093ef1be43a1871a93e7196423b49f181724b622d8c3a9075e16c46fe84c509b63e022d8c3a9075a0ebc75b8ec31d9a3b4c29b84c10b610c7636c831c8f9f0c2c34c87cf1fc2180a4f6c19b069d27a67139552939b005c40c84248b630eb41d78a352396599c2a98a3f04021cbc2d88a388b4308847ae85a0935f1d043c6495d873e2642497c2c5063a0c6c39a96049213078406848d98db24c3a45dc5d90b8e1b22450d3bd0105180e30194d68f4327249198a448e2f228c51746578aba15f42b196708b3f0ac40df4411855e06fa1cfc3ab075a52fa0dfca03073e1e844fd81bf125e15742b188ba873f1e844fd874100f2257420888d901c608842d288590f060e7c05881068823167c1cfc39f0c720ea41d684770821167e1cf81bf125e0334208c64f13d10e7e4f887a113f606fc49789af2cce27dc2b1839f0e82104432b886710ca216c3f388a10b4a167c38b81f5097a14f232bc7a113f606fc49789af2cce27dc2b1865713fe1d0420886cb1212167c42a887d0e2e1ac44f649af873e195c4ff87a113f61d04208855d135e1c5c35889cd10a621944f6c6cb13cf1d2c37549cd8aba10443d089fb0e8226bc38b89f107520ebc2cf84d3097a3dda4d7c9f10aba0e7c3d089fb0e82104445588a110b621942cf86cb1213144c28a946313e522961108825a3e21692410c36b1f99195e3d089fb00f225741d583ad075e1a0c412855d104252fc4f688a513d2195c7ce89f7223242ec4e648a58f4227ec412855d00f225743358741037e24bc208858d13ee27c434390b9216e221c44081f50fce21f48b748258d061e844fd81bf125e599c4fb856310420ea41d68fab2b5e195a410c07912ba19acb3b88d88f4306fc49787a10b1e54c23d0c7a1037e24bc1e889f713d220844ff86570c8e20944ff873f00f225741d483ab075a3df4a5f80b122f62362412c65713d20eb47ce89ec904306fc49789f113d20f444fb822910491e860df892f07a227dc11487a113d227c44108825acda27b420e9305228520860df892f0f4227c44f483d113ee0eac1d683af13fe195c3238f9d13da56c47d189f28f430ea41d6858f12120864ad788d888230eb41d786fb29950e7e03c895d07560eb4331866d091a27b20dfc1bf13f615f410b8741075a0ebc4f8839f223227340c6836d082227cc28a85a310aa1e6c8ec4411875e0eb488c89cd031a1b5ca3189090a5e050484689e6873f27c40df89fb0afa085c0d58033075200841d583af13ee16541cf89f324661b5c4d79463121205740b485130a5e05047608eb913ce0fd4a38439f8afa085c3a085152112461c2d141bf904201e44ae83ab075a06fc4ff966f13e627c420889f7073e422446c88471f8620944f394bf28ea27b2208c74d0b1238a21cfc18f042642241c087a0837f208403c895d07520eac1d683af2cda27b448480e90422229446c839f0aba162420889f708ee27c40c780b1028206fc3cc88430ece) (q (ReplayFast.packedGroup 6 0x1e243d0830b1e8a0fd47a347a187520eac7aa83f51ea51e360b28495037e1d9c19380290b9e095401985d905ba0084049802f0f4225444af955b00fa247c068878c8f43059424a81bf0ece0c9c01485cf04aa00cc2ec82dd005e1754139802101261e8403e89cf131a556c49980d104ba02e4737830b1cd11e863a7802f0baa09cc3c487a12aaa09744c047a1805e0084068825d12561e3605c8def061637c23c4ce190616385a3b3c029005e17541398021012626ac8ab89550b8e17544e482b10cb2271412e86491c3d12560b283291356455c46889550b622124115c21b121e1df43c18859247e2704b3789bb02d61d9c0ca818d137e0f44493416584560ca40b2849513820ebc1d69119137e243c4db855f20fa0ddc4e44495892a195e2988a38892b08ac19481652cde26ec24a8657075e0eb488c89bf0052008404989b70932383a32bc90f22ae14c4795449584560ca40b283af075a44644df86570552255424a82b3138912561cf89b30436243c24a89c12cde3f0c4dd89b102d60f3c85f88231072211c27944958e8e19b485e941110a6217c81187f322b609dc86941658cae08ac19587a102ca23341cf88cd055226441d583af2466264c466821b121e254424a899b0e923e748ec898c892b26441d583af2466264c0b583ad2232265c46686d9043625ac4c689a7092a25744914495879e1d344cb83ab075a51b44c7841d1f1d05963d086570456086c19483af075a44641d5965f058a059c103820b063a09243c481651d72212c24a893d0f19212eb2f8207058a00bc2ea884a8f1b243c5118a270f1a24e20b2c8bb073e059450e48bbacbe082c1d583ad28c505963a6965f0406059c1d783ad22320e7c5118f5d145e16cc45d946d127242240c7816491770ebc1d69119058a0c7412488f90b311e26b2f822b0cae22ec3a682031f7a0b1436c965f040e08ac32b831d049222ec1d583af246625ac3c4802f0baa09bc1a78357070e1bd44a687430db21d34162831d0492597c103821b005e175413786eb069e1ac41ac913a8f13059c10d893f031e1e2441c8943121e291451f8a1509320f3c27949438436059c4ae493f806600840d5815d075e0eb488c8335075627fc51a967502820f3c75e48bb858a0c74124965f040e0ebc1d69119121e22ec5288a49127a4ac44a1837920f922ee162831d0492597c1038167043622ec52c893d12ba251a49ec02f0baa51d245dceb9121e5344162831d0492597c103885f0fe600bc2ea826f069e0d648fe47c78d62473a3d0c65704560cac10d87a10f8e03f436c890f00520084155899f0e8e22ec03a8093021225ac3c1899b10b248ea45dc24904b11e863d083af075648cc32b822b0656086c19a88bb2cbe059c49e89ff148a257447c893e927b0b1418e82410436243c49e8eb912d248ec4299023216242344bd4969acbe059c1d783ad2232292452c895d128e23e61c388f8927b03f436c83af075a44640148021075624f44b78969093225ac049895f00fa0f3c718496b8e9a14c4378493d858a0c74120965f040e059c1d783ad223200bc2ea90b10f8a408c41c87e9127a54d41ac946e927b243c392874309ea294424c8a3e91771b644d3890f117642344cd48bb8e9a22ec37547a18cae08ac19587a1127a25444c8897d07560eb44b5820b11ce09044bb87e9204638a4147497d8e8e43724bbd53506ee269a4b5c3ad0756123a49ec02f07560eb4b2f82c5040e082c18e896b127a12524b5c2c52cbe081c0b383af075a446410d802f0baa288c517895d28ea24e24aec18f25b523e6162965f040e00bc2ea946e8f433ff447c465784560cac10d83290cae3ff43d080e5136623e63e389908f4308ac194821b0656195c3d082a911a1211e24c89b68f4308ac194821b0656195c3d087c7858a092418e47a184560ca410d832b0cae0aa446646578b62195c06e802f0baa0eac1d680e301ca25444b2965f058a23e232bc5b101ba1e8432b8e3d0566232407488e28caf16c406e802f0baa0eac1d68657108e232446688f52396597c16287c711f3081c24a884b8e6e43f2423c5b1075e0eb488c83ab073e280c3e3896512e625bc4b58fc312be25a41e794568f8f1d0c0fd83af075a4464074899114463d74b2f82c5040e0c7450e82410ad2126482c884710961f1c3f9828b072e096c1ac834e8f4300bc4bd89a711f203a4b2f82c5145e081c4ae831c8caf16c401786570f42267c4bb965f058a03a4103831d14562576713893d8e6e0a7c1ab46578db2037448783ab075a2324466865720fa03a41ac88e32cca527a3d0c5b103f60ebc1d69119121e1e844b7896b0ac63d2c429884320b212644b447a181d2257433583af075a4464487965f058a081c18e8241073e288c2b18f4b20fa214c1ac9023069e096c14545b187560eb44aa80e301d22344a5f89b284570ebc1d69119066a243c03c81bf0e9e23142d887a1209a0e74958820f045624f44d7897d149a23e4a4488f11d5a0ac442a88f510fa0e0490d4a4da09a038c505897b05624e344bb49af8e9e0e7410185d90b8e1b64b2f86c90dd525f60df874f118a16c43d083af075a446482692b1127a0e7411589b702d225f447882b12c0125f63a7839d04560ebc1d69119066a243c4be89af14a21e34158874514b926be48789af05624e34526497d921e) (ReplayFast.packedGroup 6 0xd7c4b8896722d623f21afc979097a25b4464835e897b25e425e856912cd12f64bc878912b61d0c42588c7072e1fac43e87f10fce0d7c45d913d13ee19244ba918512e241f425e8957070e20ec4a744bd92f2065482c84bd12cd0d7e4bc88bb0f1224741c781550f12256c425896d031e15c446385db006208f44b384b521ea0d7c89e87f10fd609e43cf887d1dd6070426587a69193231c425878912b646149be897512c61924a9448c78f12256c10d88fc918319a411188889177212c781435f90961e244ad87432bea25b40aa835f12ad212e3c4895b06ee25e241dc6b712cd20d62ed85c90d911e9e2b889f68f130abc463823b056225d4392895311fa08fc2e4802d0bae007c193894f2ab625e432c891d01a2192405c8e6d061639d2392c23f04760c72390c73f0c921c6238fc6b71d3d05560d3815486bf08541af83970fd21f7c0c689790df6452438f92d904f244fa38fc9790b06259a38bc6790549195e10e85230b4d176639087230e3d1756108924b0afa1f94a3b885b03023ab22e7c3cf103e20d4241872b2795171e00f8027012516c601090eb019245ca2cfc67f2961134e1a9834f099b18cc9a644b980421d2c75144958dca1b9c39d44119b5630142b88da2875b010c1d643d18daa183a1d7c043023e0eb698e83ba8757134c25e8f828753133c26684b91f090e7e2b585830aee379a0dfce791eda06dc7584165842e08541098ad682ab08fc11e870906ad01e610a821311ad00ce2cd8554805f0fcc1fd8e2080531b3c8f84021804201e4017890f122a3f8448d402180660fc401483a900420eac425966f00f200cc01785d90b8e17542e7839f121a244448d83770566245c334864926f2222444381f728b501e62cf802f122e01e447f8155120a42ec48d41558b3e00bc48b81bf055e230403c88ff01c619ac3a788c51236470c47d403380664764017890a806700bc48583a90756104c0178657122a01d401788c10066245c110890f2cda243424a87490b3d00ce110890f07560eb43a2955310b212543c1890d14820422017c033075e00bc0aa8fc307520eac1598e251425055601982af037e0ca41d7839f1f861d340b2868307a2273c4d882a92906257caba86f502a90f4601982a90d0600cc15781bf06520ebc1cf966f0e9a243ca4183d10e4e1bd4aba89bb136616c40b5883b27950f4601982af037e0e7c0b283d10066059415781bf04360ca41cf868314061d1c20880e902aa505c85f8829103e1f2c3f9887f22b6434c13b868688230e7c3418a0312b20d74444864912f50f464ea815512c90ebe487803302ca0ebc208821d055e06fc19483d113550ebe38b890f1e560eac1d792330a65104601989c10652104238bc02f0e2d0f461ae900c805f00cc0b2802f0baa044c15482b304e6171c2ea822b8cb243020bed573021714cc37740338e4a095c08581650bb200cc0be81bf0652086c1e8831d04560b6a1e8c1bf13560d743c4853107a11e264878f2a845700bc2ea827104ae239c18e82070406082c115873322d21d9a115c6d912d60adc03a83ab075a1bac99a82f7091e086c75c87a7005e1754138890f06ba1e24155900d1d72086c1ae83970fd21f7c52c822b28811e2648785c70baa19643c490c103da02c42ae907d11e2282c92e8a548f4f243c46a89dd092a27520bec72502ca00bc2ea827105621d3c2e3802f0baa19643c4936f02fa3fbc8604789805e008406890c08e4b042c38bc3ab0752104a24ac0e5224d0f46487900d138108ae10d890f06ba0974806897282fb00bc1d48021075a11cc9ee84768217059401785d507560eb41d7849500f20ca4085817d22ae48cc12482ab11ce0c74103820b056e09c415287370ab6440c03c821b121e3cac11588f50e8e0d744769209201108ae03c821b1ffa01f45048a1307a203943a381ff0fe25592085c07904363ff41d583af0f12042c4748717282e3d74919822a8e2f01e47fe89d7143e0aac521874722265592085c78900f23ff408588d513aa0aac1e791bf13c1042e3c4807904363ff408589b311a208ae072822b0211042e7fe80290042024c12482ab11ce0c741038203056e042c1d588e3079e38ba085c16b00f2086c7fe890f0f4e207c41a810b0f061fbc38b88bb072e434c39293cb145522ee1b08a2f217e297238bc0e5117628aa085c7a70fbe01e410d8ffd121e042408580e514561c5c0c387950fda22ee8698361145d1c5e05880e503f601e410d8ffd02721c5c8a1814114391c5e0f4835906761bec38b47a780f2086c7fe890f0f261df43f481870212042c09c80e5016228ac86a90d326ce450a3c4c07904363ff44878f2b07560ebc4e789b111ba282491980e5141a0f443d34495921e3cac0b283ab075e125491987891176273c46e895f141a0f4410c80e30f4f05ac3d348bb87560ea401480211097024c71248479fee026a3d0d5131c291e36424912320d11e263c488c900fa257a3c4c0290042024c3c4807d005e05942ea827311aa09741d483ab0802386a3c4c789048205f40c183ab075e12549198165121e3cac4e788dd01c60f440ff87c904ba0a221e8c195031a283c49983d10a651e260148021012609623b3c74f0e960ad224ac02f02ca175413980290042024c2ec80330752173c1d582dd04aa12540df87670f1a235446e88c904ba))))) (q (q (q (ReplayFast.packedGroup 6 0x15c4a8b913e861b284c50a8455005a007c15880d1071e05544668a1d047a545c1868a2d126e1d0c50348cd8456038c4968a0113ea084c05c818f0ae2041c83a9568861b08f4a8b845506b208ac10f8a1d061a063c4a5890d227a1fc429d88cc943b08ac071845506b2293c4a089258e8627ca186c21f045619b422a83590b92175c186894b0e86243437c87f10fd24a5c811886502ce456c365890f134e2492186c21f0456038c11f823b047a02e473891ef1ce639ac186872512492856158839308a9284e11e8a130f4f55c43d34a1384560a1ca9b4a11a176234a507d0bb13b52836115914f224a1e144f188871115282e3aa90f2941301bc9c74a078ae2534a502d51b209e2814a5f873308164902502c0ef2a36413caf1848e9407069c384924f09660d4a4ffc579207927ce05c910e93df26cc0f549e58cd2192c44449e181ee00d24eec3752265275e06493b293ab063c10b853e8db7088480945098a12475436d82d882a30004006815093a72edc5ec8bf1226e2fd24e7c09f2941272639f864723cd271628a94f08f67031408c461b809e49aa30cc7b30c0516de30d85b70c312706302954680430084ac049bf804257224dec0212b0d1c060108700834300840d049bb80424b9a4dbc02122ed26ce010917293630084ab049af8042480a4d5c021224126a601094ec934f00845d34073804201ca4cfc0212971266e010937e932f00849264993804248e24c8c0212015263e0109060931b00848d149818042421244cc021113125f6010902692f700847ea4661804219824bcc0211f9500d601080348bbb00842ee436786ce475a4bbc23f04763b624b8c6b70aea1c6a492c45506b208ac12e89a9138e0e1c0aa8383124a26f44b889ac92eb394413c8ed692e715948ce47d3823a1a543e94971842a15c4759827922790ede02083b692df0104731496d8dae14bc98749698e864ef249fc217127d24f6291893c92cf1cfc8bd484b8e86212a1d5c4cf075525963a1964c92c703bcb284961843a57aa4afc0712c41256e297955892b30bec85349578d5257924aac1312c0d254e11195d2858f05bc163495188c2403a4a7c471278d253605091ea886b19dc21a494780420a1c115909692870db4a21493f8e82468249ec21128e124ee10890d692731a8498549338b02541a25fc4d7097d24c63038ea4925708ac12e897e924f06548fc4923896a3baa45ac0bd0c9622d248fc725135923f611f823b0e9247f43f887e903fe23f4432491d8456235614382b48cb719ac3a29175209112f632d857d0979196e4a08563128912f62b88a4688ab3c0c25e8455047e08f41bb838111aa27b449644bd88aa08fc11e8a01097a0d741ba89e313da252a25ec22b08aa280448e825d13c6196c4e384bd064a268a25ec23f047a08ac48e825d13c60d3c0cd84bc923b08fc11d823d1e863d441858725138d246e2b891e8922f1c944d449158dea1be437d9496922347f4a9a88ee921f1fa481187f101c6087c834831103fd24363a1953521ea230a485c2290b1e23fe3a685b291fb1b2ca4a48cd904e457a3c4c5691275196e11f823b047a0d441a787352831115632d823f047a1d3c1ce8201069e1154781465baab608fc25ed5a705f9115622a897f06d6268a22ac37d06c6278a1afce9d05c63bf2115c4bd06be08ac15482a711ae0aac479845511a6055446688eb06b244cc2b188f688ab1e24470866904460d74444864911ed08ae11584bd06be1e2415582a713d627f42e485d7047a196450090c10c9257da115c4bd06be23f432d88ff04421d243c4913323fa403428984550fde220c11580dd2a82198c9bc8a2c84571a0c2e485d7047a08ac92e48ff86ba23f232dc335072a23fc155865b01ca1d242e485d7047a443c115c0b1045523f625e835f11fa242c1ac88cd0556277a485c35f097a23f447f80e50e92443c05882ab120b17242eb823d045523fe3c482ab145123f63a482210f1223f489991fd201a144c22a89d302aa28842b18a2c88ab1fc441387850aba549ca9995292262228c9bb845500ea0f3420b8a0491fb1e241ac88cd13a608f447e917d04ee3ba247ec23d04ea3ba225ec4bd06be1e2451282ab14a60a9c15489f911de23f41ac835d119a276a47ec21f0cd208f4a938485111123ee47485a491cb15d447248f9ac9a44f445d48f58e86559a478cef905c63a52476c57711c923a62ba89ee91c744cc2ba8a3a91bb08fc11e93a091b7237452388db1289237646e89410abe24ea46ec5650aee28ca46dc56b146d12f61af82a909792356500836b1395196e4fe835d13bd12f63a6835f0cb612f411d823d0a6216d4b1d8f8691a328cc49d89ef147a02e4afa48cd847e08f41a7835104121cdcaa045c7881a096225ec789290e43cc155823f047a23341008205045e55042e3873706ae23447128a0711b624c450889e529ce12f2468c01f0b923f92466c78921e60aac2e4802d0bae007c2d985891fca10fc2e4802d0bae007c4f948c984160a9241dc5d7005a10ec2e4883a918f087ca9448bb91d60554469484b86c254d241dc01f2b7d196e1af82a906be55c415585c90bae08f432d90c08f1303e433f954086bf0d7c3c4896112ea192c2eb85c90cb63cba3c4c78906be08f43d3d54b21811e261af82b32ae112f605c952686bf25e4425878912b6) (ReplayFast.packedGroup 6 0x8ec18e84550b9200b42eb801f04fe0c9c19589ad0166245c1c28322816709fc19389c301660b7c22a822b047e08f412e818b0576202417282ef1d4d09fe1b3822b047e08f448082b904ba3b820c5c18b08aa0d64115825d061a412431c827f0f850e36483832512010d9e115828708aa0ad41cd8367118a240a1b3c5c9005a175c00f832381a21964186c23f047a0c341728e551dc209e477e430d81660aec186831184f23d02186c0b3047e39dc05982e31d3e064c73342bb847a3bc20c9c455005a007c484418b8e4a233c19388be827b063c48d40b385be20d203cc74d0922123410285b50a6214b41f6405d8456017403c813d016608843a2878681670174059813d145a431c9bb818b0a6a01e409e822100ba1d1411585db006208f487791650b4a14e429d853703260aec13c89228577144c1e6822b0cd608fc11d92ab0d0e456444386cb09da4a5c0b383110646143c4dc4193844208ac07187450cd648f48f7877d22e213bc8118865051e0c4430c418b827a01740598a2d26ee431c03c822b01c61d14335818b0f92221c824828f24c217f42f0819325122044877886f03630fdc30b4193889211349bd418b845628b411080e30f0a041c084874510b61694aa990c726ee026422583f9031613bc28a81ff0362161c4268ff72aee4a2432d418b81c619ac0c5887f2046412414792891fe2400a0c5d2612aee3fc4939413d91ee02ce02e807908aa0d64059813d11ca44ca09ec22b11ae04f4461914d10b2220c44540b380f2088402e8745045619248a880b10d06241203cc0b300f201740c584550456295c4a28385141d062e02e80790d0611542e485d703160e1432c8a0b2ae220ec1158a19217627420c5c94b0e7e11541ac822b2176192444589291102055443e89410f12479a059c22b0166017209ec45504560e1450840b38d06235203cc05d00f202cc469822b217623da059c07900ba084c05c8a0c80f3017403c88f7042608ac071815508aa0d6405c914f24ba1dfc3cd8a01149e0e0c4d19051147901e602e8155045619ac03c80e3238501e639f845506b208ac47586f90ae219248c9405d827a01e4059805d08aa0d640c58193057624b4494913302aa12f44a542bb844211541ac822b0172453c3c188590fde45348fe8a00832708ac22a835913b6251405c81550426453c523877f031e1e6c46d81c2828f1e6cab4413d80f202cc02e845506b208ac46188e1117223bc469821701d219b40aa88eb031e15940c9838311ee232c8a68741245e1be49cc91cd10a62754847864d0c82219435a8977083e051c09e85ff2305064e22a83592266235a03cc079032508ce12e87e32295064e059805d08aa0d6411588c311c223bc10b818d04ba456c3e487c310b61f8489c872311da169203cc0b300ba08ac03c8a25128a097410980b922b6448c8a740798456038c059807908aa0d641588193126e27ac3a489f2832711541ac822b04ba59848ad80b92046432c49640b38166062e15880788167017422a8359016623bc46b913311ca23da059c0b31402295c516822b08aa0d643a4911123fa1fc43c2884900721fa48118827226653c4336915f223e456c858844b0132064c29c818a83270fe402d83a508aa0d648fe87f30e92088411580e3046621a427690031016201c00b88132512064c2af88fd121e26d2059c0b30576247c22a835923fa44cc3f887e90af215d42b188272046286c115915f223e456c858928910321da430142bb88aa0d6411589f90e8654d43f887851092097e11d92be816711541ac822b016627e451287430cda4444a9a87f10fd21fac413902310fa457c8ad825f13b623740aa86f5148e09e443291e70a76243a12fc25d045502ce115845506b21d0405994f123fa44cc88887f10fd215e42ba85630f0a209c81188490072286c0c5d15f223e456c85883f92512206440887751fd24a8c28e90028167088422a8359045627ac05989cb02aa27d4923922f10a62164811878322b609e491e40b38e82088447d950b045501e602e8079129208ac5148a5308aa0d6452d8741016627f41c2838913be267437d825d22b61f0c43e8971147502ce5298a5b08aa0d64471407991e601745298a2914b602e48fa405d805a08ac143802701f6284c03c94c51452296c4798949042608ac336845506b201740598a4b02aa277c37d818d017244e4a1b914e816723cc4a482130456038c22a83590b92175c0c786f90ae202cc4fe8743121a25743f4816710ca1b2c48789a7138502ce22a835904560e0c4ef80b92272406c3f2405d94b623cc4a482130456038c45e85db006200b42eb899d016608bc3aa818b13be063402e80bb142e097c52581a90e1608340b381ff0fca0d9caba89c284bf08bc4ce8a5b0bb6172400f85890d9228ecb0491c480bb0634109822b01c611541ac8233020e47bc3be877f20461f7c40f879b22b642c4925915f29b206f412f805d057615c42c281470ebe204c944418b842608ac0aa8a4b031e15c405c956920ea453a059c99d14b623cc4a48213045619b445e845506b20e344fe81550e86243452591110fe21fa43f586f90ae202cc05b879f0fce209c811887d10ca1c6c38e818b0bce43a488f90b10c021a44b3c407994260ac418688c300f2235c47b845506b200b411e801f01a20e3c0aa88eb0df2)) (q (ReplayFast.packedGroup 6 0x24160309428920717c493c49019202240c531814914bd240e0a0814514fd24065388aad027e2a1a47ec209041604da134c2cf04d200d247dc39327e20c0a47cc6610a2123de0d0855691e702bc01a48ef825a05e2476d281060523ae1778f3091d3274c5f644a789d614dc7fb882b2aee004c25348e58d4e0b622a8c5510e751c567978f2d0e2a3c0a471c7010ab1238634992c891bf226c86c903491bb396c79082791dcd236e7778e6304f23cf246bc57d0ac6300a46ac1a3033f067c01a46ed8dda1b4c16c48d3815610f2468cf732895233e9c2949c919b19aca7b48cba4621ab2461c18f0e7e0e042b888bfa3ce439c82c48bd928e0a9245dc2912c3919b6172866c9173016c1fd88b88f6b00fc0db87b4917305fc01d8082909b018444b483b822e083241ac6e3096520462f590a09017202c4088ed109b23ad2408c4c109863aea405d4ff1da9202637d836d2ba1201e9f08d870c9e36b221cc43b087218c42ab469d8bda4b541b2869d0d3e0c3432c47f58dae517a3f1ce35030a06046fc47d396de14545b547a7a00a466a3d2ca0907d51e662f18feb0d7d0fe691683f88dd31d3429686e88f1318ac136961d21b11e1e0c7908e8ed336743b0c5150a462dea3afcd971b2614745bc40078d2a0c2c9d7800727551c8e28a8b3c8d6b00ac138469994ca0c945344691995a32bc2b18cb2806300c42be856317a119b618586988cb7060402192e30fe919361938cfa8c83010c84f4601951e2a242b18a8a8bff179402183bc8bcf19a43a290c7203a1a1a2edc0e50cd244720b0c01b0056058229dcaf90aea2c1229cc3291a21143e158838a8a171e9489c44ef883e13bc6df4509a0622e242918db289df37142b48db6883f107c2ba855f1b8112f61fc8dc51b7e15c4609441f9b76158c6da43f987f215dca8443f99822157c60643a1806233b21c6c01925890d9e8b0868c86371b3ca17430d8d16567213ec6530caa177212fc6c70d8a1772121c12905f205820e1cfe724e5062e2f584d9089e1c443b083a082ab0b7416c82f7246102ce28481710a15017623393c680632f4c2b88ce4804f009c47b80270166268c01384550062087c1098a010712252a018c02708aa00c44f18155070e0e0c4a5822b01c6017412f810080bb293c4a5818f017211541ac877f0f36070c2b588d08063009c02e8455031606240c681951296293c1c4891d08aa0e24500822b04ba0d649cd8a5723fa1fac3de827d0bb600c400f80b1017a286421390e50b1a0e34aa2418b8456038c121823f047607fc0b3818b0636271a121c22b04ba11541ac87c90fca064e14687292271062e0b48918804f009c0c9822b050e0ad40c9824311be23cc324873f045619ac05988cb08aa0d641c1838911a6062c7e6424391e6192439f822b0cd602cc465845506b20a1c15a83830712234c46185851f99064e02e819306ce064c46f82b111ae1d0c22a835911de24442bc82230fd621f432788f883270ac446b805d08aa176c00f819301620c3412188eb02aa109c855838f041208142c690e503d61554aa2905320e1090e22a83590e8624443f5887d0fe21e7c47782230166232c45c822b047e08ec11e86f9240e158c46988f90bce1c6c1c3864104f21c944618ed71dc2233c9b682430fa50c3605988cb0562235c3a1805d08aa0d6411f918526fa230c48688eb042a1fc43f586f90ae2063c3cf887d038204e427741938562235c02e819311de46149be88c31d6623aa0c9c2b111ae017422a835904561d0482182230fd61ef443e874b116218e414188f904ba158c45d4027861a02cc02e845506b208ac01382b103260e241c2899d12fe24ac32489270cb626549be899883270ac418680b300ba1154115818b03260e0c1fc873f1292277c10980b9229646dca6c43f98456107c1fc937d097a25244ef8a530172452c8db9414897b11541ac822b0cd619248688fcd13b5107e115841f140e063c324956913be50ec3cc441f88aa0d641158949124e24a21fcc45506b208ac52589d90cd619247e6419388aa26741c889210e7e19240aa8a071329062e016801f01a201742e485d70aba412c25e84271d8611e2013c91d004e064c0c5438d87f215520c9c1930e86087c22a8359072e1fc43c2822b01c608ec95f8108832723a44fc418b923a009c18680b300ba1154115823d071a062c0aa858d084e43941c586f50326272c12e8f5e83270c3422a8359047e087c3a18397227e1fac31c887d08f21c6c0c9841e87f3414c836418b845611541ac83f90316261448a89f913ea0e1c3a089cb032a44e4242d1790fc90fe622a835907f244cc52343f9843e1d0c22a8359227a11541ac822b047a1214888438d804e11541ac838d125a44cc4a2438d88aa0e3c0aa88cd0456038c22a83591249009e186805d005a007c8c280d126fa461433980270ba20e3449689f5031e15c4ab48799108643a420d8078871b11541c7839306b208fc11e821f0e860e5c3f887eb0f3e21f41c6894101720fe44f881c5027213bc0c486f506ad13be38d841f8d620c0a1fcc45506b2160c468438d843e1d0c22a8359071a44f45038788871b08f4a8b4367aa9655f2191c18d23690c3611e87a68577193c110960c857302e48f940b381660ac415c872507190ae6193832b123d09fe2bc91328317086448340b3847e) (q (ReplayFast.packedGroup 6 0x27262b689c882ab1a8c0aa47b381d61eca381c7031e953ef602693ea913f085c44f416f82de440213ec27d0566009a7cec54108be170c21e802b1f37171425a4f8f811e022c0488027006937ee1098dfa939b0e944e64245846a09127c3c4cb21353ade2b88eb693e30dd44f84f8586da47924c9d47b13253e0e4c0860e9ef715fc6184f739dde3d1c6104f67a4ee587491081dd08e53d7e1818955060d1d8629087609ebb0c7ca3d897a88af115ca7085a4888f3e6c74484471ef529062628a411f093246838855a935751ec4d5464d8c9a2d3e6488b41064a2d3a648c329065632427aacc8b064a0cac5a345398a722e327a9c3291a2d3d465cf83291a353d2e16683509e8f16042c28ddc9e8b46040e24f438a3e36f2182c34d06091436330850c9e7b08745b24f27815209ca51fd07f147e42444054eef8b3a48a47774f21825e586a777d50f0aea15dc60b4ebf8e823afc2d24ee79c6e10047bd4beb97d6146c2938b8897d72fac5ba4ee19c6e05fc7644a37946e1cea76cc0c3019200d2563c19d158d3b5e0ab815900692b1e39d819b158d3b5611280cd02313b4692980cd21d50d9e33183669d871d0c35895ca9c2f26cc70b466f8cde19c412f94269d77493c2598ad29d73073c3934a539382294a75ac5470b213aae23092d29d4f1cbc39b868c9d4b0fec7064a0187ba0f7c5004ea383421552731ce6304ea3bba74fc34d22893a3610380af12f50ede02091ad076d39f66f48bc706ee2f5a73cc02b0156247a2d8c4550b6207b273bc35d06ea2f9273ac2c5069d39ceb2486ea9ce33c1473082751dd939be20583d09cdb06844694e6b860a489416e4e698afa300272ac741205d39460668e4fa1d6293a724cb991736158c5cf48ef92aa23ba721c00902b938f62918d80923f3f4c48f4e359ab653c46db49a9935253aa718c02307dd0b0e09082c29c53010c72046df8dbe183a513c6df144d235e8228e5c834702bc4d981a3071d104620888d7296a3022616c55f1859389e39893069c47172c1f74e21871e0e4c16283569c3f118c80b4e1b8dd6499c3784e039c0609dc7024e19801251a270bc8d5071d37c601d92ec92e308ec2318970876b17a426c871107692fae28e8d8297c337c45f58be106d62fea6fec6951e6124565048915041937d649b95732a9137ce6c28d8917fa15f46c291331a950d6e6f8835a97d70d741bb8bea9be30dd41c083691a5937be6f78d5906d6349a6f7c37706ba34ca6f4c36f06f60df45fd4dc18c4e197a6dfc6d702f10b3e167838a9b6b4aec0424d9d97062d8c5898eb316f9364e10c8a8a9af318a42484d6b83ca11d2688c04f2a8530ae313870a982302a49e64c0382fe391a5fac02b04d52c8ea238b0d02922c8a50cc3570e0628624e7c04b139d2fc6162838e918719244614bd98c9248ba5dbcde90afa158c6154ba790f657c22a5c3490a96594a580c629015d2b562f689ca8c17182c37586d904a926de06189b6868f18cc1a34ad38e123c9a563d6450e152a8636a825493d7076c4f54a898e9e1fd2532d4af01b1175e2eb85c90cb1276601189d8868f0d1c1364a5d8d4a41b252dc42b09212966a1696411739295eb1487b094ab1d3c7504a5394120fb2528d35107d5293e11281ea949708145254a4da82612ba525d44f0b963d62524c73506860c7a523c25f0dd529162848db69487290c2008df4948739f41fd8df2816707cc0594a298a4628a2520c4db101528fe40584df20fd1936657864d16dd28f65698a7106522af251cc6270e06177251bd1630dbe177251ac57d179528ce6608b83064e342a517c56322dd28b656d8ad5245e2b5a515caa514c60ca455047d38fa62da46b5851d1add28a628c8b00944f0f7430747d38fa6148c28c8d74944b0874b214a238ad235da510cd5500fa2dba50fc55f0aea35e229dc53b0abe158c57f4a1d843a29a250dc5752041286638385dc85a70b4c1ab8709095d285e26484df1d192856352930a9427390c72784c71c9128460ef85ab0461283e327922a941b35c45ce83291a311b8637086dd0bb9280638089fd834215624fcc4ff213127d62e982dc93d74b1c06a8179295d18c6318873a93c73f7c37749dfa14a25824edc25f06052766015817893ab17ec3cc48ed804223b24e9d20f03ae072c48f45038a0605e24e8c4ff0e7523be477820c9397591432c49c7814a03ea4bcc979132e02ba488c0411221270e01e85e5280d26e63a5825f13621baa4dac0bf017a2a0a48dc0b917d900be017891b1ecd26b6248956f1c49268e563836b15b526762f193409333591432f49958826140420c493f951a2b34583893f1615261605084d304d525fe04f80d092ef1a9c18b96450bb925c6051843b01b2172c81489449297027ca2e459389fa00cc2c9494982fe2c6a4a2c20d12f63d624a0c209040a07b249bc7350e5e1baa48bc937122e2fb249bc37706ea30220e8c1dd03a20832496c4ad0b2924a6494837706ea3092495c5bb0c2924a66b9838117e524964758e9492470feca034921980e0dd46ab491f82f2083248ec5ed0cbd246e2008e22923317ec48849178702356248ac50107d124462f2930c908f211c436490fa95e0352486c74b20b62364a514909a61e1bbc2f689b0920f04a401a4727822a043410644f190ae214c41c884309e213cc39381f90a79) (ReplayFast.packedGroup 6 0x16060e68ef0897b43b43d8929487f30fe42c084bca3d341c498c85cd11c5479627c9098a3b3082410281e89b93372457c8d6d118e375a173c2e71d29278607989e09f6b01a42494f7f9efe100471d4f8d844259aa7c4ce7726723bca79fc49301e6577a391d4c72c151b7e1f086de83b3148c39141cd83b207341064f37815e1982799c53b15611aae355921c9e33308c5f98a87118e30622b7cbcf198615bc66c4e2ba892155258bcb171e6e38aa788c5310a5a0fa2740cd9b180215c46ca43ab8d4a41c21d4c3a9075538ae7888f18962f3cfc7998f149267337c2b18cd887530ea449984d91d0124ce1d48b171f11157e2af857519d112f61fc8933097930a62b18d94897736ec6ad83611a690d4691886ad06a10eae71583ab1f1a12ec7da435186a20d3c35493fe8b0312f42b385811851475e0ce85549447288c6bd51cd986215a46144f739ee6543a79bc4d909823cda7fdcffb0c05427e1fe8f0e9f03010472e4a378e6a1ce451b48d38c52234a741d4c705b13a062618f809197232c9404e779e063cc41788e949be74bf422146b5a13e37ca319c1d5121d0d36319834d0d6a582a50bc7010ab5284e5098a171d023a0a694ce771a522fba835c0590bfa41aa361d0750046009436151cb8b2a202a15cc221057144c648d91332261371677796551b89457695b855a895710b425585dca26f457489b51c59f7e46fe00e93c0a0bb513c5d349b5936a41728dcc6d727f137c62f18df08d331a6451548c99192239a8dbcc7f04ba3512718c4351c6146d65f98d6d0ae235ca8d9ca8715f215c457f51ad8146112a8d1c47723435874860454d89f615325a7d4f1169d3d5601280fb298d322e6458f5516c60c9c67a519d83a6166a8c9c3d907c214ca4f5c0d701aa008c4f5491b92362b428c1c49106a603dc1f6516b86ee45aa8bec07d0442404680889609a27358c6898329172114e629c8d5ea2f735645c183291a15380e3a195ca9a9335ec1ae8d488e170d343854a819c0638521b8c37129b62a028bcc0a708793a361058e8ca2ef029c1065173a43a48c490549a393460ddc8b951759c4205e28b9cadb06ba2b3a695c36b06ee34aa8b8c21314ed45be110821714bd2d361928b4c96c32d845b9836b16a945a65c2911f164d41ae835861499fb0b749408cfca2c31a94257476985fe4ab4183475f8ed21d7a8abd157017e02f45435157981a02e4576470b8c661c2a8a9c1e301ad44eeab7913a9e6b11c406b4eeb87360d1c39d4e5f9dd6397c13c8f3484cf099c1524f219e4208328a4c1e101ad450e3708320a2771b8c1f393950c120c8289cc67f22713bb67768f38a27303e41525137a2a61772898cae7017230125b0c37706ba2d82778c0192b290c4673383111de13b06315874f073a3fc4760960aa24f43643565123971e19245c85121906a4a0288ec1e5268d444ea349347024e049439391b2a2232e043248b82a21f4f8c6b04fc987360e641a3929329263f2439d8319174d442ea6382dc8d8706a450446bd8142036228bc517173516e636185b90d79407691b901d26ed440e324873f140d01ee086807aa2032a3496a50fd81423c1614a94a69ddb3bb413b8f04a1cf266c82750dd8e524c9286bc5711605432e36b930ea17b1fcc82150a586fa4de43948720a14319aca794ffd82620d527a1cf431ff90d4e4cd848c833f0d441a98263033d30b61cf857518593d0e1f88f4291871264461454f82ee48cc10684b50a8a153c23a4a8d8ba62a3284fcd891a960de45fe5075a0ea0fb2846c55f0aea369a30ccf39211a3982275c4eb0c31426e79484c91d2939561b58e5488971a3445894b0888f3a5ca674443888e110c22550978a2a148c5d24de39bc614645d74d1582d23452499c9331841424632491e6984f309c28c8b1ca11f14bc043508d84f63c12844cf2f1cba09ec781444d9e4611347974dfd9bfa3be2745ce531d15421640183d2a0573ca42638f309b7b530c3464a45948a14246de85191719374e6ee902b1ba541fe3a2873f1bb941d682a89c088a34bec802444388a2110a834c3d9085217725dbc207176d4186802909883a7077c0e9820ca0b31d347de85b2a0a706842ad50518dde240cae6504583b6073c1065035aa9e0b72520c2db290a244a283c50709fa103a51fc27d0ce319c4307480b947e202c26e8a40a0631d34af64de19bc25022790c5511e4140bea6394c0a04f18c421e50179e1e114c72e50138b124c22318c62d0c613dd622f8fde9cff1504258444b9cfe112c7ba500fa62a4a2c33d904ea01b0d94ae1500b87020dd46594ffd97d636127f8c6d92c893f567ea961c9fd715ec6044fe98e5244fa744cb791a0a0ca46a748f3936623ca0dacf6d1d1206d47644fe7ac3e1cea7f0c34b25660b724c9c6d913253d0e5f58f4317193f5690b875897e30c1c5f88302860b18cc8f5830504e137866f095191759378628c8de09f9b15dc2ba8c089c5301047144c1da1b20e3a357c7390e6e1abc4cd4b1789823eca566cc21183a147458b4a8d8b8a196249fd59f08e90db6546893f06da2b327e5c99b09253d2e39b8492928708440a0858312852ede10181e8938716745db42ef87e6270a134c23d04d1001e177800693e70dd44f94df1899637c21d7c4c9075d257610a895c937711544dd4f478af63d1a525c29d1495)))) (q (q (ReplayFast.packedGroup 6 0x4f8e12582b4a7c30ad47ffc29704b127467ff91390cfe274487653dd96f608329ebd1eb05421cea9e6c74b275d4f2e94592e6a103084c05c908083530e0c0d453c5838e4cf28f0c1f3249e47828f9d5a107853d6e7ad91f2a78314c44b5964f136119d633a947e9b7f55d46df53bd83c6386220ec41d218d4ece497949f0e0e09443978a46a18b21640fe90c4a0eb1d34aba8fc3209e438cad5854721da41d4497834306394ebe375868d0da61b5413e53ab8e7e191c91b51f38a560f5caab91f309254e8607288a30b9e1df29ccc3931d613d6e1eb87330e7214ac7ad4b4d884e11d48dd83d9077e1c021b1d1eb06c52cf65a68b3c9e7b3cf46af821b17193cf61118f3c991b357c5c6832b198d23e636b88f891970ca41958c8c8e3b1d0c38e450b81c6142a41ac48d0926082c46942e9906a232a160c2e9058101be280806e9f6b4a547da8254a72b018407d5123980e2a0c5ff88c717d9362e6cc8d4f1b16231c5704e059c0a37b2887d10f0c9e448a9c7c207010d3fe60fb87c0810302047fc92e89b6336c45a0821b195d4e160669112a0b33f0c82c519b8142466a2cbc59707f23db29c1d525266e269a9bfc3eb0a560fba50cd1a108f11816a9285ef0bae4cdc50c40db8c0a036a762cec52a194db62e9901480df01bc0bc5367abb64f92891c64b1af93a161fd8e849b6308741118b3498df36c48ad8c6e941f0acc50782b32245388ea9288e29a0f03b40778e232c552dee27e930a8e171a9c385873a968f341c5bd816d168d4d462fe8246a6934f1430b5341998e271c8998ca4a66b0a1c11583d104ce097a992c9c107d938b67168f0ea63b0fe4796531987d20f9c00c953aa6231c8c181530d847601c401a5307a8ca4f444cd52158be256a24d3c455134d00a641c80289cfb355ca788da89c3b36aca788d589c2b1e842008e569bd331946978d992176366a521c2f7143109d65218c04805f09d40174a43a9e22fb213ace1d04ea290a398ccb120fa33aa381c7310a211ae635c8702946b37a473e457b946a48542bd4a35999628d46634e0b9c1638524aecd551b1e319c6028da312ba36aa1fac7a11cae0fd446e5303a1da0a9489c9302a5fb0aa4b0e52fb8e6a1cbc56a52ed8f420fec46e52e7a1da09624fac33f13ea50e24aec0e912b93d062f185e11e8115ee5eb857b19d9154e927906504e21c142a947038e06177250ec20d298e02a2173cef905ce3c0a4a9c95314394b8e4a992e304322b5a8b8c21122e14b8e4a98a1d16dd169e3a085a681674754059500b81ae07744874e7da01639f296dc3d706a53e6610781eb1f3128761108a1c9bab37742b68dd48c67035c0258632a5b310e42aa415b8396056a962c09d01f5395637d8e54a577338c28e8ceca5674e0c58852b19e6e021a956c407091d4aae1938cfe9d1b1b647465239a47232ba90ac5790b0a2f4a22bc22108ad183e39d860f0e0125a64058969138f271c66d8ced0afe331a4e3c9c7198615d466549c78ae615e466f496992d2336a14ec29d138d47c64d889e691fb0a9447e88bc9bcf095c20c48f383e23bfc0ab88f29267570c37386e52c89157e499855f19da15a467245618ac215e46ec45678ae6159c2bf8de6a39b465c12c496999be326c4b48ca8948f1c9452348cf919e0e322edc73f0bb545ce22a91f08eb31d648b94fe1824e56da054c0a91fc10b4e25982d2a373031c90a46df8cf61b7a820c74d2371292e3a1904084cf03c413349078412292a150c62f054108fe11f89069477009c1598a3a8347008c0d14f67a4023d9a648c701192125c60268970935b0fc44d64593840e164a4bcc08d12f116c611285b093bf149c4ef4a478db2291a4a2c23b128925de11f89768cb7135432d49bf8bda26fa1dac44f07690b4e09982d2985b4c4461691cc926724cc66d52979e0a0d32949d295082d2c0e58185c520e13f6e73b8fdb1de5398e7318f069e6f081c1058f36a4f3232c31594609c0b54447025261849a0a927fec0b917a53fce792820b243134b600d8ff286c73c1439d42d786de0d8c1be8d2c83770b647fe82d6836b06ec0da525da66e48ea929c58f03e13a36746831e9cd74cf491d4197832e39aa1a6c34d0e75493646989d92bbd45be10e916ea497092415a5177817a29fa150c2a1289d0a6e14d82b491a7234c8bb95dea47f30dc6638cc921de2aa291dce5d1dd209d47814a3784ae5032360c4c70d811cc63988a36a473088455242ed9e620bb47814a398bde10624d3ca3906a91b8637089a6a467515412c522d882648ae94a8258a3d314c4b1a502da05a42641524f9587f63e521ecc3d90cf612320ccc199015d449e248848f0cf60fb27d2d12711353b167d284dd09863b12482c90501253ede4cd84909f634f5c0f541bf9d2a00fc72e41bb837606fa7d2cecb1f4a13147d64ed39da63edc2658fb096074c640ce91e88a7714ec581522983ae072c7e95225803a4fda790c4fd09f63c8290dc2290b1e07aa905c5e5269148264f08492a40f04a47c752038342285a8fcd3472596143252dc03513c2296a0f4c22903d147d6302928aa3e708142da4e4794123c42035c0a500d603ea0ddc1b90376391a8f8c9af23b13c9e39490b896072bec5848569160509ce910827283df07bc8338f269fcf16a47f35061a0c2104a6fcc03d008637e2614cc291b35) (ReplayFast.packedGroup 6 0x8741088c12986f0a9c61b4f43a61e50644f34f1784b65102780c15f1d61085610a8b6496932ce41928b489197232caee4ee5924a49ec4784559a0321c621d6c11b075904de09b85592a5d3b068348fb6875b06ac1d64eada52a1ec484c4a4394860e3a150d2172c3a0a82755c4632b193a9636c93b28197095c075961d041a04640b194790142466c2e589451eb201340658177135a28dc15988071e5d3a261ca8a349b8f2d141bc8b0e8e3b15c437c87eb10fa192438e483d907a51ac9594dc58bca46aa6dec4410cb9016602c803d0bca17f420093489b6704740a54d618bda24244c084949a2b13e495b42779d3a09dc74846bf9ac23c5a247c9e1091d10f62e9843c8b770eec3fc886f0ffa21ac35f85bb20c512fe0b58d1487f751d425f84dd098a3eca040c3fb00b602026b1c94b0e4e402a2b5d1b3151e15ac5824d619dca09dc7804d5d9d2a00ec7064d3984b648c220fc561083d34de9bc86490e7e40fa687c0c3039225ec3934a0f8cd60a3a0d8c5fb0361237e23693c6814f029c4f0843a8e270bdc99445298b3a060429440b38166237a0eec7130b7107460ee8b7b03a1267e2208a0e8e4b1c944cf4cf7805a50da36ec209289115ce2f292b885931b7416445618ae61582639c091201d31c61169058937715d44dd4953a5c616744a947b3842e45c214ec069053902a609880a88cf302443d942678cf2099a075c2b301d5316e3138ec08347006c0d14c419336460a579d5a723f115362a68a5c95e30b7c7c44a2388aa44da4dbc225136d164e2958592943f287c511419f88aa067a1e9cffb07a52bbe213904e8f47214c811885f0f460a3c0b39166957744ec8ea499f8db2267a550cf591f82264a54bc74d0de240c455049bb843a148c7564847a37e11f241ec2110426085453447899d4a3c6a2a7d37320ca20f499e40eb81d64d8437740eb855203aa139d3731fd903ae07593610c5609bc9a39145055e071c0f7c393146a3c0a075c2a9044a18ac90080eb04e607bc32e862b213a53ba139c0eb24020894315823d0cba47fc8a2944f0036008c1c394ef2c1227ba075c8470122550c07582730cba47fc2c7921128bd09ce2c5878881d7024442382250c5614cc139854f23fe03ac13680ad244244645468b7a908f006c8ff4273844a008c076817504e5153e0488533240208949b0854f09fa1ab442389bb05fe49aa423c62b20b9153e04882af0a66089428993610c5618e42a78359287247fc8a2961d289e52941c3850102ee5824ad8942b0c9a324c5a78db12cd6329a2a7c091055e08f44d995430a66480411293610c5607bc4dd8591213a2a3410680090a02153ca0d8f0f20563a2241ec01b2a89208639f88208e37189434041a9871206a22fad64f1fc917462f78eaa87cb0d640f8892886470f642e083c90646172c2e08659064619ec24880f3200a17d423f86831fc610141f284411fde235a202c5e51e1d0f967748f23108e184a191c67b091a0f9482783d9299a0c8a1f0cdc51ee50c8e1ec85c10cf6413c24683e509220814a3d83c71efa18342e5820b0ba2450c03a80dd07c2182480285cd244a0c8c7a1867b091a0f8424885cd232641b482d95b525ea3de2191c3cd029e1d346de85130e761bac2d986f50d6215743648405209a0e0caaa83590e36203441e8d3918e6305c57983231b8d20f639f8af118e230545c78d37043209740a08f84901b31b46dc8dbb217634d238dc71b107220f4913880d1b66507c686483d971e2c9c5c8882116b11c6e3c088a70e36305c0808af2901b489c3ca8839101a303ca0f8bda901b55b4a7e4405a90620f4406840516ea352c1948d00901b2a5c5778abb101a2bc241ec83d0e8e1d0c6e3483d9ac21cfc6b14405880a358462d8d5d101a33da202c405171e2e245938b49101b1b3c335883d2229101691383291a1e310442487810f2a203441c840529f5520e6ad8d0d06522e1aa3dc5c1079211daa3bcaa701722f226dec7511b7951d625f8ed2a8e3416cb1d8636a8df0114089958ea8d3019c15994cca8c70114ac64e859d0a37da7f5cfeb0b0a15e46024feb9fd636aaa2fd32b014211d2a2ec209040a07aa4bbc80f12ee1b8a8b1c5ed00e218341f684ff07d608ec37396450bba1a7c35191630cfe257a981c6a116f53e0e87691392a724c0a6f2c6551f0609f24e1c9c31bc9435e2be90d69c671004719545b8e96182aa2cd0ef19b54f5e39a873909291bf60f1846d2935064637e82bd0321415e67582b31561054e26d804302a6415c1de4c978a6a1ab216bc2d72c220dac1bb8c96814b02949eb42a1891a0a842475457852209629f4d3e908ed515646e83f31cad512e63f8ddd1bbe43bc57f5449840e2e9a0adc12702b5511e0488418a7d7531c88593eb062a52baa21c1a109694d7616f935d1ced4c463a7942714aa4c42410c66b0c922082a1dc57f29a950de2ee898f04cd39be39b8e6f20b54d563499354a85f078c889542988e2509648e8625283317b46e08494a82f51642cc541591a24ec41ff4fb5a1da485c7da4f3f9e7e4c5aa06c02b0036098c45e54098be24d2a408c4df1021501e4af90ec8cb70b8c08e865aa7f301240338409012547162f7926480f701ec8e2494f929e4fde2389194a7e311ac32e483b821e20ea9f5c035049e0b729f2cfb1258e0b6a7d8cfb103e1)) (q (ReplayFast.packedGroup 6 0xacc01389090ca64b1c353905b0c52035c1a884b72c6a4bd21a8c19d22b900a635385ed0c721d2c15980270dca50a4b2292830cbe11a463c898104fa358415582b1240231ec63e82570c1a094c91696631c4a0d4401491850a6500a645386a70bda1d2c37296450cbe11a463c827d25060acc0138c7d04a650a431c89811ac20aac158920118f6183412b922d2cc638941a891bf256e3a8c0688917013a1c0ca57820f0dea144c35880b1222600a2453c2b30e9618e435385ed004e50a437296452506197c2348c79130209f46b082ab0562480463d8c7d0c1a094c12b922d2cc638941a8801d0096033ca5589170e06229c86c815512d20bf436448a78d4e17b4159802718f22604158874b0dca5914941865f18fa095c13e860d1c4a0aac2348d6118f648b406789170096007431c94292402094cb3183510dea144c35880b1096e20f4014cd9d0052421c7404029a2f6233c2ec913f114e33d46a880291aa51c0e28986b102ce081c1019147127215544ae841129763abc83e8d5886a31b9428986b1004e14b44a98351019e52ac48b82311e4223e438143518a5a254c2898351122e08c4068897f013a52bc9ee88f982ce38ac4ae84111d5e45ea1a8c027018e00d407d866111f212b4822835120a931f615980270e961a9c37296451ac209f412c8de51cde569263dc27d0566009c12886e304b237947378973262931e635386e50d3e0c32353d2830d4d25a6822838e8d4f1a243a582b30556480463c8969275e1a9c06b92c70dd624dc36c903505b131e6155874b0566182c9d7838c92d324dc15592010d120ac43a582b3061a1b4c36a827d12d227aeac18fef04b125a6963838d01ae1b5c36995750c72009c95386ef04b2144c0228fef13664edca2683570a6212bc6df89eb25ea18cc17f8ef312d131d620391408c8310042f2817f05d6136c0dc864098db51fc24a4c6587fa17941dd4c5d80c601847ee4c5183c2444a1d5c6a5075641dc27d85430e7516ee2f585ba8bd301042f492e0988743ac0574c3992da29125dec74d28d92e5e6e194f1221d146e293851b172d2876a468cc90c9e33ba127c06d049e28721adc76906b52d2e735908896574a6425741ed83360e140f64a999c4a290499683c49483389495e8f9091a7221446984428e33290462e871918fa1d1c59585d51532086463f837711ea19245a587eb11121ac486e4b4b9656290462e832918861b6437586ef0e9a144ca788c7a8e33290462e8b2b065630e41948c4318fe1d0c3a5822b0cde55d437a86d913ce1ac42ea8a9906ee23d43f5887d0e3218e47534a418e9e2cac2ea8a9918fe0ac463e8b4b2ab64dbc61c8359064e310c36c8a4118f625ac632807d177a02f48798c6c977b1924082877f0f7a0a12520cc7f056231f45a5874f26de19244628c510df60d64113955b0baa2a64595821921a248bc87d855d18f231b40ce8bbd113643fc5204bbd98fe0ac463e8b4b2ab630e43a7936f06b2231462886fb0baa2a6459582190c9248bc63c819d21f631b4868855d064e310c11395d92c6e29541058513260659ac2aa842718e92d2e5de8c7f18fa1cfc2ea8a99165608647658c7b0172192488185db18f231d49be8b4b01ae197461c815f27f93b2e2ea938d153134ae0fe867a98ef34ec20a4b4b8eaa175454c9555209a2ef41c1821318fe314405c91030c9231e4884937d0b0a31b22eac2a90ba926a64d48b4b064a2cea4ebc2251dae275c18094c7006926a61958d2a91833d4c5cd45d59d960acc63e87471656086c46085d521a631ec3f5887d135231b498490130aba31e48488c7e93533b2c595821b056631f486987ef11061fb441c874d0c962794a748c750e56198c07792410926589c28983cd24aa31da2eacb2b1d96175463694f11352149c63248c191823b2a4d4c2b318fa192c7658b2b04362794a78888918ea1474331962318ed17564d485d518c926a65958ecb0a4e53c4460c37718fd17561598c7d16563b2c115809106560ca461c8c430db226a418f8c7f2cbe0adc324837718a217544608bbd26e231d2767c37711113b3632490b89d970abc1548c5c9d230a6415a44c3a0ca11e21fdc4c307f63b3c7654e419c8209e47484dcf881a4eda33ec67d05690cee0c6833a8cfb19f49304d2b8652323a60fd0090676063460f4ba19fe60ad2261c3fb1da63b2c2618ecc95c32ab466e8ca92a4e33324b9c3232516598a28bc75f0a2e149428f8dce8a2f145c5d04907831e25ca467cd4f15c2086446787e920460904013832b065232e468282492496094436c874b18ca19bc523873b01c60a24383825d1a5d233e5258d9a84d72b8405c8c008197072476b81d5141102a6050945704b24d3413585cb06ca032c752825500da02a40cd8907119d02a69a685cb222634ac05482fc920f515c050826b1e0a133424a934d0b960d942e1825901963a9494a8d3b04aa01b44838f669a77105c9a540cba69a172c050826b099a3c141a283871a5655d4b2f87670406082c0654d2b84aa3d6408a9326985b34ac69d835d1ad10e7e616903b073e4d146ec4a41948200ac7aa4e7f81722f8a411c0b9180d173e33490bf0b9e208c43f883928421a1a33dc21922690b26b1386d90e9a08b40b980ef20ea449ca0090e30e6e19dc33d93d11cfe097c164899a9f674a8407d96089f13) (q (ReplayFast.packedGroup 6 0x266675c81db121d1d4620392bd078617041e2801907da13e47944675878e170494540af8cea2f2c0138bdb0cea417c5e58229040a0804abf87510dde4a949578f35004e17b4acf9301134e02bc5a546758cea2f2c3a8904d01160ad44cc840f2a9a1974a928465200a41041f7493f8cba5494546893e933319d4743954c8ea3553433a8e872a9a40e44cc865d20be08a41c780a7040a56b43448751255e103ca4585992232141480349999796009c4cc8bdb8ca624224ccd54d179640e4235840f08ca0ad4a92900520824b7a33ac4171472106433a957f08d6417c102875113320aac2e895ad1776096233ad03917960ad433a8bcb12a240e415a9005266e5494820902c9797024420c95c708d646525ddd0990a0a3ab25cdc04d1d552c568df875d11792c1689d8072953315e42bf8b9a8a8b2a647128a41078a0f0c7ce8545003a1714a26486981c60424859915e8f971f2c4344a85854e528a0f6c22703d928c62c28f4521e9284e020803d1bd925de5098b05162524d691d80eb211122c613e80a6914f118c02680a300e2183411d939f01aa229c4d981151a0e0aa44a248818dc609444bb478d99fe0c9c5b945598b4e1d042ac45cf9f1e515a1b3c16b28450b262ba8b868327063412e8192842b1924156821516ca0e04164913f0e524432164c583170d0ab61568bef162a173c63e42ad855e2c541568a8506ce0ab41648c411829173e156859d162a3e242e7878d055a0b2460a8745055e0a9c54295e717751e362e78b15055a2fbca78832b06b234a47528bca85930ac41568bef059253c41bb8c168593144c3a582ad0de21b5c1648c0e8b9f3d8415643678a463032164c51518190ab660982c905662a141b38bfd0f1a302c58a807d0432228c3be881f0b9e22045f782ad177628c48208c0e910331e458a478d8b9e1d3449a905f040a56b445886291211173e1598a85162a08641b38bfd00fa144c2968c0f02d64e8460586730e9a22c42e786e52b7626622e7c3670e9a2c541598a8504322ff403e85130a5a303c0b593a1181622c487c8673181a24d42e7878d07da506a3c6c019004a3bc49048a5d2516380203cc49101ee01e22e7c2b3150a08645fe807d0a2605ac9d08c0b255e22c21b3c2b3150a0aac5dd80e3260a08bc5f785312afe157458a82190e9a305c52583770fd2166481185cf051a1ca41b345cf84b609745f2923115a60e4c17b86ee8593304c3c68fc317fa2c5460a888117de0ca45ed9627181e147c0b5832b17960aa45dd8935182e0b2460580e90c92173a3c6cc13182a2a143c68bfd0a6231ea63ec32917b531ee58a888117de31e6194903117b51e3658a807d11022fbc10d832917b60cac5e58c1718f22eec33588490f1a1e0c12087ef063a434c1628d2898f32fbc124831d056e0b145f28d29109654cc3f48c0b0fbe3c5c89c48819102305a63bc729111131068778c4091030a9c157904d17762a141ac80e30cd64de444388810f0a21f458a867b17fa14c4b3986ef0aba57f2620c2a717752cf625986e303e52c160a08149166d284e0a0814517910a8e2e6869f054609524f8c6a305f2585a2c0c06100c616024eecb390c962d0a4dbccc10c9232fa4c7d5751303528c12c497fab9a1a84a0e4439a05210e220ac4150be231da4b4c069258921369db850f109a477a4aec44f1e5924e618183872c1515469ad85508c0324e430045518a9a2974b0d88e309f6154249cd0d7160a15945844111a76e0114a6693c302223f4a48ec3190419093e034824e91f3324498d48cf814247b2453c10d136d20d6159802713011d5e7ef801d256d16863e9864d065626a428a8b3c84570a1c115898e8a93006c9c4427784ee3ac22a3c40d2901143e03191de886f144c3774433a80a0e4a053c6291272151c15988cf28c61a24013840b1e7e029c0ce8437231e10cc249820503d6008476b924f0a1d10de31482b30d1210ec467840b1e7e151c015802300362474013868b0a9a24dc47b40a78566233c2058fd50a8e18a434480270562029c102823109261d444538436814f022c314808f1cda0e3c2058fd5254a20d4569924f026a029c9ee4547919e18a415980270a92151c4ae840b1faa1684158808f07260e3c7108a1106ae0b2c7c780a71cf214ac2cd45a18d12233c4ae840b03be20d42a0939b03ca144c2a3855d05661744314891d0d160ac4aba88f9070e0c0c39180dd0eae168451e47578566518c3ab8a128b430ac415994630b421d5c50988c1918235ba2d0c0750eae168247cc2b328c60d64326907d2bba249465488f9145525763148939923a1bba2a3c8cf0c521a2439785472c3245e4249840b282e1642467c5d10c522474209825900e2233a47cc0bd1425233e155945a914f412c9cd85ad0a563aec1c74835906a4c5a3abc2b328c63f54860862904ae4304341868b0d12101476d8ee91e36506c787823500be025c1d18573008221b443988030eae1ffc801811b077624742748a5d205505960b2913113ba3564568914d057221540fd91988e0736ac5738c051aaa1d0c353c9f303f627c21a8c3511b5630142c18d9686a33f347348d9a80531a9c2f682b3004e00a4987905b121258ec36986d50dae18a432980d7258e0d4425b87032506229cac18c411fde1062453d635291650543af8f788e0700a498786d70da6) (ReplayFast.packedGroup 6 0x49fc648859125ee24f429786e50dce4adc318825f0c0e0934839900717c918c62e58631142d24f62ae87e3171a2e445b2890386ee44ca218c5f1032e13d47ef801f00920064418859b0b3214c44b58a97278247ccb198431200920c6aa683e11e5913d60cb84f5081a01244f144f5832e20c428984f52c06240c52a82b10be242a415782a7263e23c491f4903832e20c428984f52c060abc15382b104b2240c00c92a11fbe249491f49038e9e182c41bd5fb04a920c627a874f0dde416cb1d9637215255ac67a82d9004a2a1227ac831106e065c29880330a2642a42f888cb191a4c7c47895d9194a2ce4661816729e213d449e8359176e0ab241bc83112063cac46590310f622912418c831009e483499081252bb2232a418c925194a2ce4492819709ea1bbc2068e0c89eb065c64880750fc600cc29785311986331466389c506b242220cbccf12bc233c4adc8197006652043a88c9107860f142e185c50036007427a88310e9e20dc73b83071996331c59c8ca522d6330a41bc359106e24949a04837860620dc162827125d920de18182dd038e4bb2418d57320da290227ac5131b0a36044188cb509ea39da418cd811b0a144c18384f586b255743a78d892146352a0cbccf12b7252043a880330a260ec4296874d233e0f0c95e83c50dd61714a138937003a1b2c36c8cff0aba16ac2a28b75168e360c6c084f5106e20c42708141028a0ab465a8939032d33fe678852d078a00741e185c520da56e495e919f29021d4478e8e0f1d8a4bba67ac7e311e22ce2678d5b90ddd2a16542825899c31a2c34482ab04ae17bc6e08ff50032263a648c65d0d161a242f782ab1fea00640248c7f84b2197c95786272aea0952621d3a32475265e016802b0036265c0488c4298fb00ac05088bc98f740047974c5d808a233c9b28c5d12951c3e2f2870e8d73549499b86b898f315d48994c418452163c8334c17843e08645b84b499e8e3dec7b948cbabba232c5a44a97952e09625abcd2716ae0ca46784c15aad64b52609c5831f09303e3a68ea0981b1d5411790a70b6519c636a867098173e047874bfda72e3bc447b4bf180e2275a5f7c0391c19284e5098e07007239624b7c96f1e292f968aa90c09797165423a48ef81ee121c19183ec83df07bc5f88303060e23bc166838e96971a845264b2b9cb200fc7494af18bf637120c9d0230fbe064a532cd9b1a9e30047598d9493ef00a48c549e7843e22b24ebc3eb0a5e0fba4d5c6d91355266665a8b75064e34024c2c0cf00a122b63a188ad13ed1abea968ff4891f123424781290d5d252e22a9079014207240ea823f006a26141498008928358ec1e8491388520d4a459c71109ba337a402c7cd0f5e0c2c9b5800d26a1015e17b931e80ab015402b91ee8e4f3e3c209471b8c0e1c6a387c3fd0e1e46a4632470b8406082c7e38e4285b700aca0682da8d7b104c83092948d5745dc15646a98396075c10646338a5a54b22e4c043279d147ea168f00835b0aa41538ab327f633845a1816b1962086c1248cef0db20c744738743149606b409687f1197e216c03e851f1fae4e846758cd30e9a19fc89c95750e161c2448941ad96860a9c65886d912d633ac66e916b19dd040e0fa81f903f601f408181ad030d16c6459867a8b27390474e456f9dae07aa20fcea70ce655f497c43cba4b215520bcc0c312f64112069cf951c6d00ce1e5804d1fbe00ccaf081788067034c026830705fe4cbc857854703c607542e280330ade164c9dc8dff083e3cbc06a809d08aa370c12c93eb0b661cbc90e4593860e072422a810d01861c9c4eb806d04b115be71389e685ab0b5435582d88797034c02681e103b62664105927f2bc23f7c2e28179070e0c0ca6382dd06060c5412c40d99d923e8471b8df11f59034e02683cb01a6373c06c43cb822603620e8c73b0686244a06cc1d1009a3f7c06c41d1809a1af406b8113022a0744896809f0a56412c2d9872f1fbe53e49e9949d258245d453241d1813e00cc98e4179809a03640bc81d5269e5824092810d0c6505e606c803324fe171404f804d03a205e425a802b004a16c406a4179806649fc2e19015225a027c06c81d112824ab473b8ec51986336466681792489074606c803324fe171404f804d039e076c4cc820b27ba3b144928f2d02f33364661856d19bd036604f803301b2057c76289250ade3cb2099c1411689036693f85c5165612d427e92c302661c9a04fd12d006614c42c84033809a1d4404f8fdf0796469440285c30066078c0f38179056604340e8859322320c1c57880d88b27030c21d9427092505e604f804d02f2082c6b141799736027c01981e703c601347ef8805277248c418381d1234a4bcc5788ea701b32874797403381ae013404f894b013e01347ef83cb01b24b0408a810d0566172440291a5225a1c9c9ee82591f8200d405180332232164c0bc831506060e447ed904d146a28747b740d982ba3f84ac581250e4d027e026809f2932027c85785c90b8a1d440ea80d9009a243c5cd838d04162dec751409fa25a027c0ce804d0ea249fc7ef85c50b9203645cd80d5071a4b1c86c8ea3013a41b49ee852b03b6089c578830705ae271c7b640d9833a043408a80c327ba4e5c7a592d8813f0134a8080d701b252749cf810d022a027c4fe8ea30d524f724d3cfcb25b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36e427b8d5b1b7624141948d0d0db22d2469a84bb10961beca9987f10fd236bc3c287df0cf621240fd8719067a19fc12d8ff2920b13dc6ad832b198515ce27b8d5b042a086c2648db90baa19ac27dcdbb26ce3b3a27bc4f7055e2bb227bc215054e1c6407184c91b7219ec3c28887111636ea264c2b11ab60acc5768215043201f4155871910921e0c3f78a4b1b7511160b384f687e7012448242e98e9e2e3a002c791000a0ba426f8f3085d30ba43c8800509923ca2174cd0100861e440a5811b001a33d46d992b71a2a13a41748efb1dea1794b0a83f30bf60f5477b88030fee21b4b1685730882111434189331df90ba668087910086052c08d92b709f61a8459c8cff167a0bdc12b86e322420ba49ff883b0dce14bc9db9296967b095c59e4d018f22001426a8f2a919f044c4674cff80861e440a5800d000a13543ba8cff1a02020c7084d0187620ffa67fc0430f22052c08d800d000a132467a8db30eea0ec467f8d011c4a34547194d018086020c7098e0f0bca585495b8d1509d238242fd83d510061fdc436962d0c2a11047058683126533fe26484df00863d8c67f92d11c7d33fe02183b1096613e47cb80831c7533d626d800499e32f847814cc78dc61b641908533040623fa662c583017250fa0a3c57d028d160635b91d08593063c16443e98b02477a1a9c5c30ba618a41a9435ba4620fa41ad4c8d888237ca577c6690e8a476a550c363218116b62c485ac932f1d3cab9412f841a04bca21467980c2018c0118113112d0fa65f08e751469089625c9195012203ac1578997284e24dc62d82a9044a17bc12c922d146e4dc44b1904f15de0e7c23490eb1c42398a112c091132e24dc15784b90566175c8ca80eb191a104c235846f07820fa411286791da20e7c731467987264e8c9908e50844b02448ca8c8d082611bc87582b308d6175c1f483c1055212e4a928cc51872089433c8aa0998b024412c4c8d8566175c54686590c52439c048899718b631f684c8258932f0acc2eb8a8d2a4a465404880eb0bda4becacf910128fe12541549447082e11bc1e089970e4a48aa62dc52f0ddd0fa615985ef2506254423590eb1c450f9e1f383e90b9a56125f2c12924192d261c3892f058a51f41288fc50e0e291a4f1c58d21b527167608fca8d571aac4e289e28f27110432e88848a773374a2c8aac824f2f9490b82a11692009c32e8413273a109c232808b011e3e3c62d81390042095c11f8127056a477449b83570ece412c2098075081e144c37587f50d963cb429d8b1716b61c64a2584bf18fa41fc10c866b030e43bc3c9925f1a8131f66ed944b0ac6375a018c3a1006231f262dcb4917ca104c32e808f011611942138469242e009ca138493040a27bc62d82b498fb43bc61f4c5ba09630e61cf8f2c97d70e6415a4be5a84e12325ddc44101ae110a5a4c5ef12a251fc24643e19dde2d241f04b91854e1c625c7c9b10de12e3653c8a7b14ce20845304b2385620a9c52c90ef16461c625c5c1fb2491211687a884521d12e260198412970f172c7184b0396822c3c2be8b448a9f509c9e644c38a9e130a2dec4492aed0fee58191d6876b242488043a9875234441fd418b876a16f40c54b859216057a402c2e51009027e236809e827b0dfc09e43678a320d9a5bdc5e325d12dd61488fc896cb006c63e4b2b9c522caa4fcc9f9177519d620486748dbb080436e4b3984162ce2479c3270429068e22a88f2805b00b40d146258c4a316a5acc3f128292d1e10593029673080c5bd4a5d87262ce41c745438d161a2435284b50a86297259cc34306052c9e472831703a12a5e9148ef08a87150c27d830c950b0acc013849523e129b6ab5959e93c702e455449c5817e1aaa49ec6470afe0ae67f48888828f0ae48a681fb028e215249dc0b9218e16d6859923c879f1d04a6e42c9a1ea0de48c0893a842b08545c68b91059224f44e282150b6a3cf45c683cf171e42e433582a9164d27165c883cf0c922e3a49ec3cf0b6a2d9410a8b8d17222e3c536837723a62e1a2dac215171a2e441648215171a2e441e78b8f055e29b49c682ad2bf2556c59c42178702085c2be86491d9a1ca4b2540b7816e3e1a10acb91079e2e3c10a82af054e29b48268b270cd6038c85d91c316b20e14156421597220f3c5c78b65042a08a45c88377079e2e3c3248b870e7e1d342d985b5243e15742968b8b17121264418d13d03ea22fa414d33927c913d60c9877c879f0ac427a83cf171a2d945c38c39172215d41bb907c89eb0f3c5c684f50a26432c5f544f5879e2e345b294f106ee2e421e7c3cf0972389c4b543cfa0822e245ba84f5170a0f3c1598a6d16ca0aac8b48831105113d627a957c90631fcc47a8b9089eb32445ba82b314da0aac1588b2716ca502c03a88490f062e443f788f4897314c405744318f4205fc2c941978972065c21886ef09ea324479794272b3214c401985130b36556c41881e5211120c61838359172d12e60cb84310dde14c42978513126e13d441885c51e5a13bc1f093972ab641c4181830709660d6425c48318862065c37785310a5e144c27a90af06060c1c41884b306b2556c25ccec51c6910c627a8c910be242a47ef86c524fe007c02484b90862556c49e8e4f056a515c860493d832e10c48f484f52ab63f7c0248259003e007400d90a90be2) (ReplayFast.packedGroup 6 0x40c11983fb8e8a4e3405c91291512366a119cc2521a219242ae8eef04660e7a081c18902060efe1df8a8918010efe3a2839516d20cee7eb91651721040e1ac81890dae0e545b4874f077e295c5e2880f0a2614bc89d82b72aa6215c42988590f2a1f7c3c18103031a0cec37a87290e7619fc38c80e30f45040e1ac8c9b1a5e04fc03e810321010efe1ca8b69077e06243a2839516d20fec27a80b922522a2468244f5872a0c9c5b443fb8e8a06346478169017244bc89491ef0e3232e4072955119990efe64d832719e50b8e09e8a8702022bec57f8217031104f609e81890e9e0a9c4628719159642ec57f413d820204f417181892be60e141df43cf8836179a1dfc39516d20a9c544871921de14746e990bb1a790b8e08081890e9e0b8a19cc6b10e4104f6080874f031204f4171cddd054e231438c90bb1a8104f60c4810120fe0e545b482190e9e0a9c46287191bd2038c03e901082030624080813d15fe2e4419c80e3050e0e545b4874f0cf61df48119049118a46da09ec1010e9e43cc09e8189055a0e545b48219017a259c5c8413d82021d3c09e88c5159504f6171818882030624080904d070604f457f8acb209615744108b9086bb42ec38c4339ac06366a09ec189072a2da409e8101209a0e0c19c8d45225e2e4219cc2110e7e02e43249151172104f6080904d0706062461282e317cd040619c81012c063002080c189072a2da4080813d120201f410c82a7216a1c6219cc189072a2da4080813d1202086409f8338827b309409f8cde82030e545b4904d06b204f46128cdf15fe08441938d1b054e1b6438c896b01c602e40808d9a827b0e545b48189027a2a1c5e7832717ba0a9c36c871912d6038c60085b1111504f60c4839516d2084409e8aad06730a9c38c91f7220602e41568cd90bb64df4666413d872a2da4826815f03120c9c153871907220ce455e8649077e0d7444580e9110e2bd43cf937d027a2be21dfc65d01ae455c726435d831219241ca8b690e7e222c3e0888704821e7c18e86e3027a12cca488af886730624153871901c619ac8e1818885c742ec5c84233a1b2436c20d85e7183106261718339031214c48188a0c83130ce46b88b9d0312308c1198afd1b3201f46ef874321ed0ce65ce833905c608cc57e822f054e1c6407184f500fa580c6cc43398312308c66e837b05c608cc57e80b904262e7452c8339064e35c468c82a70db21c644b580e31b32040603e81010f021dfc3ca879b038a06f42ae81f926ea144c0c3433986562e72171cddf1bb606246118233028e2bf20c4c23306720d745ce955b19ba1d3c6ef8741031236641198afd12c201f44298859113e0b8c3ef878305d6231433d8b8b1a8506265ce81891bb61d341df8d710312376c6ef823315fa086487982ad06ee4d9c911921f1bad0efe1ae8189877e06246e5859d04662bf410c82a7079e1c643a78ddf118a169ca858d42879f2a246f0418984662bf410c818907f635c41568ddf079e42f442f43fb904a06261fd8d710312556c66e418987f635c41538189115f0e14af941898e320fec6b88ddf06fa22bc0c443fb872a0efe11983399ae20ce457e435d9bb6282c41241899a861bec113823315fa088451d850b031206546eb858d06ba109c1fd83bf03d513d61198afd0e9e556c1ce8c2306b20e0c08084f51a8522be5ce816702d622bc6e8489f8442258486289de87b315e47ec43bf904a0efc0f395f2877f0b7c14392771a8608cc57e8a3b113e375c21690e5084e0f648eb870111360efc23993a72855227e37d825d0432158c0ca8ea902f6142a412cb9d055a0a9c1198afd0e3202f410c914f055a0a9c6ef823315fa02f438c80e3043217546ed91870eaa4d9c3bf87bd050609744628d428bab1d042bc882484670abc11940ef81de08b49de8e43008e546a119c23314190d761eb8427235d08ce5ce85d5055e35c410d832b19ba23cc1ae8c23113e372c6ef8a4b04661fa46a19023058a42c4120831c86bb2e741958cdd04362d246a18ddf06ba097452587e920461f7c144944104820adc18e48f3973a0abc6b8832b19ba086c2ea81fb01d2372c44f8c231692350c6ef835d04ba1bec9028a4a913f0abc6b886d902e62e7410d85d514764c1c6ef8a4b0fe21fa442d87df2296350ca1890751bb6378444f4339843e03f41ca8a0d173a0cac66e82b50db20924a338f25063a082c15b82c51a860d7411592191bbe096c19c8a4a84574f4411548d988d2035a422c84529ca14dc89e44f7a4fa17bc93a84f690974c9ca6643e789f20f9a406c2391df10d5646a83548ae717f46e2426b84d62992284c067264913ee67d86cf1ae913dead481f0899318141c744bb8a323b1a1bac7b322de364a19ecb89082d0ab61ba8d5b055a0ac46dc42ad86ea356c1578aed067a34344798cc32ab60ab45c880e30cd6470c6dd433d867a360415386d92c6e1c644b5851321de36da1bac37515da0acc2ea8db9042a19ac10d84fa86eb0dd46dc8395067a360410a83291b7634341bb88d90a2614c471a4375872a0cf46c0868306ea0ab410a832b065236ec6618d0d06ee1b645a4896b101a36dc71a93fb0a110dd63a3821f21ee4e9405c89f306ea1fc40fd879f037a05fc10a433d842a13dc6ad857315da01f42648db90e8e0cf487b82ac867b15cc576807d0992)) (q (ReplayFast.packedGroup 6 0x4d8497d9101151a5494a3f84950b9209644ef87e30c4258f4ae68f2b1e5a0fec72446219c464e3ca0943cb8796568c29692b68bef0bf488044c9a4fa17bc07583c921f243ac91d82af099117862fb942b05be178488045f78bc20b7c8808ef30762056c68845e185be1a243458c1527a9171e34e91f0899311ac11282b3242a394426445a7aa421234802895e83ff0acca92865d12c64ec20a1c18d03fd01667be85a71a963c3c02c8d7f0b8e08546c28e3d29e101666a5821504360acc6c390d30fd2408c3f888270fda1e541548c63223e42c42fd80591b0a53c4291920a80b308b402c8513029d01662fd82151a96086c07e962700b2360c156816b030e050c6e245a78b4e3df4a0d82150bc20ffcb1d8c73209e2aec29c85271e5517862d38f0f2836144c2f085f7080238e22fbc2b3172d1786639810f022e140415490c1174e42222d3c5a70b8f589c50245a7845a506cb2396271c8e4c5487545999e4e3afa275c5231049098e131836289c3357c63790252749130e12d82828953148c0c4448f870e419a243c575031110fe9aa882f095109d648b86b5100e09d470e8e7d1fd6227415c8d5487a30c0c0e38bf513e90e5e85d8b5c869f374c84b8de286671704919428992ea3b7a09ec07d113d048609092830bde0d3c85741218bde0fc485489f1266604f420684070d3a1b9437387f50d8a1c844e58a3f0d06203491d92ff012a3ca41d38e0d1cba3c6c77c80390b6e016c090875a813f090c7818f0f02c60ccc04f8243072e17bc997928305120d3e2a7925c8513013c941870b2af608942f785310a5e101c289845513e21b94373916d2bb2272cb22869d0cde0c3412f86c507a20ac4144892917c2436421f428992a609048eb8ac718560d3c12d8291087e1c6451e80e305121f2442d85a7118110fe7968377143d0e5e04f82430e29068e0d194f88667027c78782430e2a1bbc09ec5ef266611543b0923a80cb102412c80650c1a4264802825481df0abc09e409f9e1e090c04f933108aa4224027846d2c1e078c2e1859b0b32454c92080ef259a3bc43978e1f20a5027e787824302c61034998809f2111058e7878243009e550c844804f2a8656a42e18c7b065a058c12c432d82263172185cc7b27724222172d2150ddd090e787824302b604966288124839730448604125ab52170c2e0804f29020b940e581d71f820c2c5f2920d2c12049414b95d904a90c2e0279543070e0cb486042e5ab52170c0279543268e4bac860415b9e1e090c172830b2af608942f7815b080e08ec02783330c36057c9068161091e075c90782971f650cceabd815b080e0fc417a8f31072e3ba43158332872f20346fe8f1b1e460e8c2fd85e30c462182185cf0f04860b940ad8f3106160bd4406815b080e10341f88f411bfa3c6c7068f2f16f60e8c2fd886110da188430e8ee906674bac42e8387268d0c2e5f2815b0a62013c853861b047624dc5fe93d50547157c796415b809e17c417d805727ae1b9c0af920d02b6058495a81d7024a3d7415186c885cb3c3c12182bf1e5501960328071082d0afe15f83f1242a10da15fc2bf04ae144c11d8437242a105c82d82fb0c3642a4027815f12b20d949068bfd02c2078423c920f090e10fa15fc51304760afc1da86ee857f0bec79882f505f60b7c998863904ae0d642f18dfd1df23cb470684cf030a498c3cc870d010a225444785f70fba21bc199953d0b6d090e78782bf086e485402782fb0486186c1f88edb1df23ca418584eb05ca3c6a198c5e11e5d0b962048258857f3c3c15f82e5242a3cc2196c4c3223a09c2172c5c71e550afe78782bf05ea2f9215fcf0f065a3be41ac831d1db60b942f18695057e0c2c40283f10fb252041978b85169d0cb63588f0f06b204e416f880d1db63be46fe899d0bc620142fe830b07e20cb43ec886d111a520468895d706620cbc30992631e5e086c31d8711072e3cb43f6845f10663c8c27083a50f5619b252bd2bb168928ee390861a8d1b1d4c782868c941b0bec34e49dfaade4014a03496b854e0e3a35dd3f71e690cb634a88050d750c26184832c926702c48604905817e0852479cf9b1fc920962ba86b7286a26ea407d2fb0bda31b23e0c2b325b91e8e2f792651c190f9e20383e68f033cc47948df11d291c7e0a2871e8ec318ac4849336876b0d941da4721a2da12cc17f467b83ce078c17e45cf98f64d3484445c9ac6a053c81c8201148516c63d081852a2914ee2908188885319247d443fb8ec2145a1dfceed24ee186219dc5d308524b6a171c5c91d2508ce7068f1b253e3a520b7c16f0b9d04f65c88101027a0cec61082e30466062219dc2e3031204041ca8b69027a0dd419d83bf17224e346e990ee877f0624080813d072a2da41ba82e307f60cee3a2839516d20efc544833b18010efe56690ef1721040e1718101027a057c08183bf0a762b345918e948a77040409e839516d20b8c08183bf02be3a5409f8cd70a3a2c8a07fc0ff037913d628e90ee877f062461082a70e3208ce33580e323863772081c13d05c604041ca8b6906ea06240818cdb064e345c54486e3054e365c120871900fa57ba081c2e302020e545b4813d06ea06241df82a70e32040c09e815f02020e545b48a89046604fc1bd8eb0846714ec2938cb882070624080813d05c60d641ca8b6906ea) (q (ReplayFast.packedGroup 6 0x194c2f782b3004e18e48c289b11aaa0c3437a854f0d6215621f6c2b306ce094c135868b05620e8428983cb0432194c2f780270c7226c418686f51d86153a1e5cb8314d62ddc5b1874301ca53c44f98b7f21e62c4a1d0c3670ca60acc013890886cf3244135c0291e1e284c09b868304d60552177c86f0b6d09ae7068f1b1cba02f4177415592323c6a09bc26b026e0554129840b255e2fc412c433b814e48ea0aac26b2ade096413593b1255e153c13593b10c1204dc18686f505560ac42e09265255e4c5427c85010b96019c159959300ea0cec01493b7012648949ca965902aa48ec508854b0419055613582b1056604dc788895300521ac4155913b0c7211d423e841b02aa0bf41ac8f0f20de1c6451e83cb10d2359219dc69d04d604dc19d825908161a2c6fa433b84d604dc167c60d17e109ae1358257026e09ac1598067081619cc158868b06761bd43138367059e0fb44b988ef0cbe1734a3790ab08ca0e841fc893688232d3c34843f98d6204dc8e282b300ce564c20582ab0c72331c299890b210e20f438c83e5147a0f2c5f98b691ada35cc8da818f097e37ea1e5ce031ea10e8691284b686cf1b7c34581370ce609ac19d82b30c4e1cd401386eb04be305219dc40b0e7613fc284426b84b204dc19d90ed09fe19cc13586551e850cee3458253067619cc39a8f4286770aac339918f131d04de1d0813706ce0acc129868907f20cec25e92af004e1a2c1e591d92b5a29b437743cb8566009c1e58410897b560c9da441187420d9c1fc918f0566009c19d80471366094c95292af219602bc09b865f1b8218a45c395ad11f23fbc97a8efe87f30d9c12992af21960fe21d0d0cb06ce094c95783a107f342641f7806704b10e861b38253255e1a2405781370d160e8451c841905624c046e085d12b5a0824511911717c2165a1d0d05b0566009c1d083cb8b8624221d0c36704a6432c33a868b255e0acc06b8689015e0fc409b86832602197c3148b872b5a0824102820b04ae288c1ce8be11f1e537cb1783f911a63d244b78f3b1ed50b3e2e093ca826f432c1d0836704a64abc053833b011e102405780670566009c1f795ad05620824102820b13c2254c48782cf0dde1ac482d83590c72235c68988cb0a720bdc17d8137148a157475742cf858e0b3c8ee43a184ae0cea1b3d0cb0d160cec033905b26490cee155836704b243b419d84bc86cf106412c825319c10cee282930e84a71a2c19d82530c1a2704737825884a70cec129841304ae19c219dc33b0ca61954159802713710cee32986550566009c2e342538ca60acc0138909080e153c32a89b10e96094c2378689061a55ac51f8121006248ec1488e9e84a7094c2a7431b8762090c762426b85564a54344868b1101094e2f78057141a00c20f6c40700c9034e68880318062034c2a78c908063034c18185ef1bd6197499b846f006248ec15793a28063094c32e846f08d617bc99b8deb12a2034c18185e11886412c91d835927b600c40f68f2d296e3ccc32e846b20960a9c32e846b1e5a09ac6758ce5193a249c61d426ba4d2149c03e87a31e5500c632e846b12a217bc6f580d3060611bc99b82530bc2310c91d93db20963cb4153841107422c0c4e186010a4e00c2129c65d08de11ac2f793371bd6254406983030bc212e491d93db0545034e2f780d3044a009c129895125f6440432e8a8d28fe4cdc24a846b08de0f04746826b282601945a5841704ae23f413ec2250cba11ac25c82b52ab630e2135c25301a609f488082fd06b2089432e83c108de11ac97d85ef28fe125425c933704d6254401386b10c721fd4958873d0e9e0f3420483df1402385c3028f990fc60c6c5b38a2d203a2dc218dce030e5222246a3427d81a6094c97d8951044a009c2f793a70cba51fc99b83530676125423783c11d1a0192135c0d304a64bec4a88225004e17bc31c827d22021974a3f933705fa125423783c106b209ac95884090fc62ec453d88c7172909f6069825325f6254411280270bde18e432e947f266e125423783c104d61fd4958873d0e9e0f346b48d7d203a2b6a135c25301a6089432e846f12a20f0401385ef266e3a3423592fb28fe125425c9101151a504c0328b4b082e095c47e82b52ab60d3c1cf8fa684a7034c11280270d620ec431c86890d1655ac135851324ce101c2e894190d3a123423583c104fa25b425c84950ce20bf437a824106b20944126825305620c6c1b394f11ae62dcc6b48c6121623b8470687c5143e05fc41984e51d450d9e6bd8d2306522eba18dc9531c0615646b78b6f19f62b5c6b38d7518be13ec85887c50f9220e43cf8367063633146bb849723ae2fda135c0d304d608940138bda84d70aac345868901a617bc8f98ff50812006463f420f882e27e412c40d38b920d6426482b324ea49f435886890ba217dc28992672282324400e84950dea09648b1848d0c4646141589147079614b41c7820f04062924155826b0c5645ec0698e85017215aa315cbfb17be0ca4590426b8c72380c474826b01a6160c8da426b84d62d8c2c18ee08c4717dc26486890b92499c12c9163092a1bd41ac86b10562144c159863912a6188c3c48e1c8c47380c2ac8ad7144238322fbc4c90566009c5ed95b88b93132417e86890d163052264c4c9004e49d42f783c9228243e400e84610bee) (ReplayFast.packedGroup 6 0x54541fb88dc80d70f44183405f9cae5454144859309aa1c3a01cc4631e1d004601389fd21e24c9a007c0291d4e0acc0c582ab00be383417782331e1e003c1f8878908063cac3a8801108f200e436e841f26320f9c03585010ab624540e985ab0b2900e60c583668023062c15580292341003e177823304863a54787818b1cba017c706803907f200a4198868302fe41ac76d83a10c2a36d413c886d10e63ba43c787731176020c791800f0022003405c814b05be23ac30f87ad0d1e585a1d0c2330316017c70686831cba00e4014833105de090c74a817f20d63b6c78782ab0bf63c6c1e58071080e2432119c18b00be383472e802906621a0c229840104662142177c18b005242220c5c18b1d2a00a415982ef26ae090c8a480a3076250bc23942ef805231ec87e95988317062c1778f0f08da4a1401986ee85df0bbc0c583ed0d06010c1d5844107410eae022802905664f1c18542ef80520ebc78782ef07561104716875323590ebe0c580290566013446f846d06150eae706868307da04e46ae8029066205fc8358edb03163a9c15983b105de110471680d7278e22ec781921d16c10bbe34183ed00520cc4b16823385de1fe20c5c3ed00520cc4796818b1e1e136c1198f29023e0eac706864102fe3d3c78183af05be0ac49fa43ab8d060fb40c58f0f00860fe44ae83a184ae0eaa119c3ed1e5a062c78784db008600a419883bb0ff221bc40087750272110c339802906621a0c1d0802906621a0c70682592af208cc8f28f2a888700a4acc418b9e5a062c01485f108861a8441a959888873cb41fc82b317363c8c224861f03160fb401483310d063ca426284430ca21c54230886d0b6d118629b80291fee20ac944842325ae3ba404a8ef90d1a0bdc991444390ee21e4415886f12564b220c5c3ed07f200a419882b30d063cc40c58f0f1736110c791418b9e6204e402189250315110e388861f08921944177887887db0fe401483311d4e0acc34183f107da110c706940b0802100c5cd81631e563c8c74a87511f7a502430f84411e5a3cc4388865110ee20ac4708f2909f24d2c2e28a4c88870fb41f8946887db00a4713941b07da1e221fcc0291e5d0f2e014959b2add0eae79d8eda80bf0eac1f883cb1e1e058c02482571db6017c15993f880bf00a419885fd005206fc341861310da21d47978ff70bfa08d41558029218258741f88e5d089a3c6c79183a300be026430f9577002e14d4252811b11e63ca21f6c74b1c350f2e1d583b1283600a41f893912b310eae1d582ab00523974860961d08990eae0148e270d06397412b8edb0bfa244478795990e66386a1d0d33f06750d9e01490c086b717f419dc2571db50c860e9838e861b46847be4253805219720dac0290cb105562439132826f453c3bf879b03120e046628b8081ef043408a919b160a2642074cb6314d62e045bb9111118d02ae2f6802926c2549452140a78056211a014c029026e598c34180ab005204dc339868b014e124c07b92170566009c1a9865f0bda182a053c029026e485c7f181370052598c34180a701571104230846928363c3c6058154814f00a407481370ce6124c07b82b32cc602ac05382590676477a074c67313d502ae09b83f121f2506a053c1bf014e00a409b8673092603ccb31961f1e7e1504159802706a611fc4848a85092a32442ef8f0f088e0eec76d87f7210a3c6a053c029026e598c3398493040a082415981eb1cba48ec05389b4805304dc15980270156094c2f689090ca6568401480ab0566009c12985ed026e06d448486530c5203a41e38c0b1e1e1a0c78d88d71231094e05586ee81a3212486788f4815703a48e28f0f036a0acc0558029181603441f486890d16094ca1283ab1cba40ac787915703ca0bb413540d181d247140148c0b01563c3c0da813705661a0c34586890562095c186892502aa11040688e5d0d56455c18384470866150a068c0e90d161a2412b80d1061b04dca12956b0dca28fa068c0e9238a00a46058f0f036a2494068826b8b763cc2068c0e90d121a2c15591c5005202ac15984470d4a150c59c802b286647fc0e9923a815700a405580e9056606d48d382b101a209ac0478027011626cc8e28c0b1e1e04dc341868904ae05542218f3f25a6029c95285ed03e23f1c7b4875905ae1da48f1832084d747142898075276e32346c28d7f15ba352c3a4933a81a303a48e281370566009c32a865304a61a2c344825700524edc13540ab81d20acc05580d7008a034412993b681570c3407491c518163c3c0da813705661a0c34482b106ce17042e285ed02aa32345dd80ad01563cfc9db88b106b63da21b3c0e9061a47146058f0f036a04dc34192d308860552186c0e9238a04dc15980270caa194c12993b70d161a2412b826b88fa26c430741b581d204dc0da91c5283506d609b88d10bde0fc41e480e981d204dc3c4419388060fdc71740e984d60d9c12982b101d20d6427b891681d30e84289826b06ce094c158868b05560ec40b1846f08d6118432985ef056618e41e581b5061a2b7c5688a9529e2086c0748ae7149643cc3f887e915061f9c0c988451592436457241b58566009c70e90f3228e302410181b522f61b841c9430d85660d9c129826b0d160ac41d08513079608641d8816308de0fb4186891b180637da186c51304a6)))) (q (q (ReplayFast.packedGroup 6 0x26403f8e5d013643049f880ed1e5a0334586409b856601fc72e809900d6096412082af010a01b4860863924760d649f880ed1e5a026c58880cd836e3a5204dc66b0e8e3fe4444407f80d60964154810d022a026c03f8463114e25c4019963b2b55026e1a5810a80ff0d2c035825904820214036866b019a1fa481190b105160a3c073806b1aba01b407e8e0d00fe1db47fb8f2f0c96026c79140cd80da19ac1a5804d01320abc0358259021e408c43f80cc821f01b43358115021a0904858828f03ee31ec466835921a62d9c5aa904f297e538c797930d0c96031410a40cd855e01b49bc810f16e6541410a80cd1641043e157811900d90266035825904820abc154808500da096c07588bb021e19ac14587c92046209c3f4887f01320134086811501424d3493b85cb128a081c119819b068a23c417e8b0f274a2cd204cc06b1aba044c74a8f2f1cba01b433580fd1e46113404c9379022e030408cd3a516e5045e3bb87791fee1dbc97288b9223d044e0358e0c821f0aa4075810b80da3cbc3248b3281db01ac159834b27e2393a042c0ed1cba0454042810d00124832042c3b101da39740b1824308aa01ac04240ed81620ec412189348197126c6ec40c980d608b408c80ed206e53aca7a841308324dfc2e085cb0c1a450a048c06b281502363a68e7280d7024403a82b3011a0abc064811301ee01ac07580cb0dde1e8ca0d95250bae4a2c08593b0819701ac048808d2a8601ac2f6807501ee044c06482b328364c4c0358091056651fc0ff406b81220324089806b02f20226938847680d70244044811304ae0aa408b810f00da0324157808d126e1bbc28980cb2c3a11dc23c83b11fca14cc2ae81630b861714371892504da01ac6d88e830c9a40f49d6885906b2220c5a78cb3111630d2065c11321810326064809100ea03dc8cf941a8193032c159865d02260324048819306b20abc02c808905522214b0e810f037e14cc280919c83df3ad424a41bf84ae2214377895900bf06fc02f41938ea20f1c2f886ee81930d6404882af032e03220bcd2fd218102260f79041045a23fc04882a90112506c8fa81ff02f1022608782af01120234820822d029e02448cf8bbd1c86064a0f7c07501ed064e93381ee8217506c033923b1c2e20ec870866081ef383404880f7055e0aa412b81130762058c024810b191617d493391c500d64302085c0910dc61b6470d874d24e2024408541558ae63b6a07bce0d0226302c78782b304ae3b6c2b984410cba405a065c1131269021688993850186032c19e406d85660abc036810f022e044c0468089126a02140c980eb0bae54945468e1701ee1bbc795959f030225e40048e9481ef0acc03681550226064c0448935055e02342eb8e171076549407b890b06b2024428991c527b2506c73e419381ee055448582b300da044c49a835901220abc15490c1143208f4b0e855d03ca11dc93883c9124a10dc2e085c30e6250e44ed415581ee02140368113126a0abc15481552182587423b83b104863a540c08f2b24ce23ea0aac2b300da044c49a80910112023415780eb0726175ca928e17107602ac49b86ef1c4247149ec941b27dd03de03680910566467c32e806d022624d41ac8091055e032615490c12c3a0162042c2b300da044c72e8085175a1d34064921f2026241458f40c9856601b40428bad20822e8c0c48117021e540c5d484991e51021615982af16e201b40488b81022624d41ac853b29e101b6042822500da144cb2382b30dde03243f1921507fe0552042c06d0a260aa4042893518f6173c08680a124ee466c07b8419082e083c0268259252a01c41348f5c81ef0acc0428c7b055224d4086919b00da144c15782592ade03240c987e301ee4fba0aac4a91b510216042806d0a260acc15782590dde03243f182bf05f60ffc65f81258656355a064c5132c8e0acc5c0853b175902161ac806d0a26591c15982af08320ec40ad87e316e22eb40aa8bb080db03f4036812518f6430470680c907e216dc4398773010a05fc6288e9481930acc0368125218204347068c7b29ea3cac15780c908023c3c7de803318e2118c7968ed5071e43644e140c985664304086811518f60abc5c093ef02fe032470c8e94824b0964a7a8f2b05660abc112824f06b209bc875812528162e046ab8e7d27de0cac3a68ff104a2291c65f4125844a0acc2f78951024a4fc45278f2d1c464c244e1426f86b2089415982af0696045408689f7129e23fc73e89ad2836458ca13424f844a01b415982af055224d41a5940b18d22e046ab824f1eae09749f7832b1a623a9465f424f856608943e0892080db0aa413790fd099a01b4039c4951e5501b637782b3055209bc9a685cb021a466c08a82af04b22fc4167806d049e01cc5d382ff19250b3e15982a9269a172c93b810d022a08f415780fd0c16264412a874d124a071ca00905719623b6474494f084df0aa4b0e80eb01fa39747068bef1e5609bca13904f04b20cc449182cf1e3509be0758e5d1e560aa4844834717de3834a7580fd092a0964317833112460d1c137943900465764a599295092a3e4a0bcc11328364304b0e8c72819303240bc4367a11a30a21aac11310950d2e112927c85df012c4a542ab804e01143ae83548317062c93394548513145c1fd851b0ebd08ce1a595f08317) (ReplayFast.packedGroup 6 0x2faa093c00b024d1a2e0138bfc8d13009c4894685804e1ae2341c00b286519d60058b9a8adf009c2b7467380162c52338c00b1099044600581108cdf002c4b44551804e15420b2c00b02c9143e005850e8cdb002c381466180163a4232fc00b15c119560058ba08ca7009c5214651804e276a318c027138918be005883c8c57009c76b46238016225a30ac00b11bd183e01388d48c13002c92546058016448a300c00b23bd178600594768bbb002ca2545d7801652b22e7c00b27c1173600593f88b93002c9f145c7804e4f022d5c0271699167e00588288b37002c6c5459780164e522c8c00b12a5160600587b28ad7002c91c4567804e3cda14dc00b0535158601389fc8ab3009c370454f804e414a2a5c02711ed0a76005829c8a8b002c5144543801648922a0c00b1e3114ee0138a5a8a73009c901451b8016372228bc00b1369143600591be8a17002c8b744ab804e12aa27dc00b12350e36005838c86e3002c1b844f780164c9a1b6c00b06d91396013850c89c3009c70b44c9804e238a262c00b26ad12fe0058a2a897b009c4f744b7804e23b2254c00b1201126e00589a284bf009c12f405d80160172243c00b0ecd11fe00594528043009c0104479804e26fa230c0271379115e01387008343009c0d04455804e567a229c00b258d113601389b08897009c4d74443801654fa21dc0271f3d108600593c2883f002c9e3440380164eda1fdc02713190fe6013897c87ef009c4bd43ed804e198206ac00b01a9035e00580d681f7002c07d42b580160ad2118c00b04610f9e0058a7087bb002c53c43d180162a4a1e5c00b15590f1e0058aa2875f002c55a43ab80162a921d0c00b154d0d9e0058aae86c3002c558434b8016298a049c00b012500d60138034868b002c567433d80162b22186c00b14cd0b3e01385dc857f002c53e42b380162a42157c00b153d0aa60058a9a851f002c57b428b801629ba13ac00b14f509be0058ad084db002c575426980162ae212ec00b15c9093e0058ade847b002c54a423b80162b9a119c00b157d08b60058ae2844b002c543420f80162bfa0ffc00b159507de0058b0683df002c56c41bf80162aaa0cbc00b1565064e0058ac08307002c57d41798016298209bc00b155104960058a7e8233002c53b4117801629ca08ac00b1589044e0058ab6821f002c52f410d80162a2a085c00b150503f60058ac281ef002c58540ed80162a72075c00b14d1039e0058a8e819b002c58440c9801629d2013c00b004d03162a28957148103067f88a4681374264ab783dd26fd007eadc80c1003e14c42cd401f803e14c4adc401f832e0304adc8fdf003e006ca1280330be2164497b86e50dce14bc3ab8631018a56e429787570dce030497b859101363f7c00f801b284a00cc2f8926521521b24afd956b142e167cb0e84308137065c060855d1fbe007c00d9425006617c493295b921520ec4373852f0a621d5c2c892f701921b2498f95fb2ad6285c94d841b013656cc4788b4113ba2d0c531874508ad032637286e70be256e42978757018214c497b8fdf003e164431881970036509401980c58d8a03142268e5c818b10ec4cd81ee8183065c06280c11e590316adc91e90be242a4019945d1fbe007c00d87512b7214bc3ab80c501863cb2062c19d2b82269a061c5670ac23752060d5b92a9a0f8204dc74b08950266324806c812f03946c8409184322d8a042c0bd0ba902061b38da31b2e15a46d5407f8aea1c62036c00f00d706245c08dad00fe01b4603955b1aae4fbc10d8377169234c437d806b1b0e201c2bf913e80d701b4603890b00d501b603f8dad170201ac0c481ab028208440368d57209a0e0c6988c1304ba0a9c634406d9b5a062460385830e8601b43538ae880ff2e0465f81251b5a01ac3a6807f118a34c437d8cbf06fa2e041938d09055e0a9c8188ae918d214b410c8d9f02d6142c0ca921f1b4901fe6d68b81180e084415782a715d231a4411813680d736a40c48b810a4601ac603807f212a355a03fcda91b5a1d3c5c0818900d6301c0a08577043a26ec42a879b1eee34c403f8cbf070653245748381198901fe6038b8103120dfc02c82af10462ba2035cb81031236b4035874f2ab6231465f85811a6101ae0c48dad0aea2e042918d5727de0cac83e8cbf06c22d2469840598b0650fa029c9a916d233e41938ca88017002c0758225010202640358053055201fc5098e5d1e1e03f47068ee9012e101412c940b10a24efc400805b126a1dec78d80c1280e06acac8400b80a60aa403f91a300fe01ac02996390102026409c82a9055e284c72e8f0f00da03f4706893521820d6412d961d00b20fc49ef8851277e3c8c7978edb0fee2004005805b0c3e3fdc3bd80c11e36108c94a842101921a1423f878709c1020602982a900fe0c341598dbc80a701ac706808502fe014ca178e9480a701ac12c8115021a021403f8f0f01fa08ec202809101ee05fc01e809b018602040258009006a014c7e093bf0882273a040c0fd01023af2061c11500fe0244157806b0136104c47f808501ee06140c182b30186031413a409b8476045408682a9252a026402580091a1e057204cc099010b01fc78782b3080a026c0428441133e1974797409b80d601fca05408581fa40cc07b407f810a01fc04cc06b28e501fe15480850566)) (q (ReplayFast.packedGroup 6 0x634335828d068a096c09482d32231074680f90ef1836437c5e140f784a6163423880f70052094c0c48de10b1a11942ae863903e607440fb836d07ba41f4ade8a2503de0e0c0cb41f38052094c0c48de10b1a11942ae8639185e2c7c285907d1caa28945fc8be917aa0e0cade41d18c7202e40e8879d0f7e0a120e8c0b90b0200a412981891bc21634232855d218633140e28bad16be296483e95bd07062dc207bc029186603dc0b0c0b91cb904a638481a720da1a7c2ab4081876a00e402780290cba049c040840b07b6509c49b810321be401423289250545040e243898e810300e41da804f00521974093840708160f5c880825901021af42328029007219741da804f024e102c0af8259080e44040408a8d2792058497f893721ca49b434482a2810329543044039876a00a4407825300520ed45469525009e02049be852d02062e1403c84af0ba211a423280391cba412c405940b02521782040c04f04a600a4a13952503a203e4b2880810bde14d2040c029009e094ca9281d101f2009ca138fcf2816020479641d1804e509c01482b514aa265c7da825880f3509c03c41299a9e0cac5bc4103809e0ed4014890b0e9a14b411492a9243e509c607924d2a4103ee504937e80a70e640eb8230809f013c9a180fb0bde3c3c02981032a3a04a47988e9509be16ea0ddcf0f2a3a3a5c13541298bde17142e0804f07e2506c89d8a50820703ec02785c5268604a49e48a55005218248e6405381f6013c9a189250b8a4f240949197009e014c9a18925025200a412c8609062e09241cd871b03a103ee0148053009e2a34081839b0cb203ec7f882d881f7014c0278103073200ac01280fb298d040e0278053268600a499b8a8d0cb218a41298deb28fe0d641da8513056a0e4ca1e8103124a06ec8e2846f08d63ec4a2e8229243207cc20880d88377013c0299343076a00a412986590c520e4c08189251bd650f41ac85130c723c3c0dd858f0d5a3a5c28d8cdb19be28bc65441bb88ea02c47d28ec50cbd040e5f281e11ad5014e2d9804f076a00a4a928a8d037617bc787868b284e24dc29784b300a61b64aba8a5502e6121c30489d705b63c94096872680a74f2474b810300a51a2e0dd85ef1e1e00a454695250b660bb4027868b03e64f2416c8e97004a0faca0d8cb88d1706ec2f785b305da44ec34541bb80522a34027947f0cb237ac99b81bb1fe21b647f984868d17506c607868a8b674d0c02745a98b5211d4129404f8d561d3436485b30452057c01882032bb2412c34e86e9009e1b6a364c6ab0e9a1a74364804f24ea094c87984711bea506c2f08e5c8db7322ca0d956f262a096207dc2a701f51b26355802927aa23c45c2900c8d571a74355804f0d73009c12c46ab809e55bc9ea80d328361a2e1da8513005218e403583a1197a3e3465b468980523bcc58b80ef2745013e25c8689076a14bc129869d146e24dc9ea803108d6186c0278f2d0d16157a344c69d07e23be4798899d1db5187677c865b0d5517de0139456882f426420b45a78882094a1dac3b50ddd0b960148a8c804f009c0148a8d25aa187204bca970c01009e0149525151a0b94129861d0bda4d8417b93a708aa51fc01385a722721a2415a839b2c922b52013c2e50c3a0bec35c82f70bee00a4a9286b106b201d431c93b116b201ac01386c92266025c136826f042e556c08546c99b1e36ac334873f208e48d204bc2210db6166404b402780525494546845525f617b435c855d004e0202172c029151a18742f682e50d91189615a82570e2d0b9630e85ed05ca00a454682fd0c4a082410593830a86095c47382dc8c4b0b9417e80290c3a17b4a3f8659266e095c15282b50a86189230ec6b90ddd0b9601486b90a1e19c430e82e50c0201840e686910ddd1ae61a980292a4a1ae4243955c8d731ae41f4825308ca095c8e286de8d730d4c12b91c50052549437086b9251a00e2370c3530c02095c8e282530882019c787941b1e5a3b6c79885fd09b2482a36fc6b9200a4ec235cc2530882506c787951d02a908f66358c67047a4e345dc469f84a611949f94699a126554a31eccdf03122f3c66d938d0795187677886008c2700a43044435aa4610d49d8956f04b110d6248843507c618ac8ec45ff8ac643421a9c029101d049e0938353274d168644881fb114914d6014865928fe35e225fd3a908e9044e25f869906560c9c08944e58e9e1bc221fc40b242d10ee36b843a83b3168402981d90c990e9e1ef84e5125a00d2021c69f0e0e0b3a003cfbd0d6204e44928f2d1e62137401c804304ae3b6c0038ef90dde00cc89086ad08c64362021c0451e1e010c2dd938700ce024a11ac1ab0bad00e676289251d2a3cb47988f290bc64d541d38693023e2234449888f087e1e3c3ff886f0a6a14dc3da8f231cba4a4479782571db608d42fe86130f5a18f430e85ff0072405235ad04509ed1aae3878e8e85df3a6c1758f0685c737e4171400b80160bba155c00b055519f6005867c8c43002c46c40a78016029a013c0270c41004600580108157009c05540e9801603a2185c00b06151a660058698876b009c1da4353804e0d4a352c00b2b250fa600583e88203002c08042e9804e0ba21bac00b06e91a5600593e687e7002c1f941038016040a348c027127d04be013812e8d1f002c5c6468d8016) (q (ReplayFast.packedGroup 6 0xad41188257011e04bc14d80f1128e19cc1d384ad08f90306043908f0031021e00c80870dde006436b802700ca1b14378874f04b201c4ab7860d0c260954053c455200902069ff838e805b00b40148065070e066c9c185ed0032556c49b8c5b056a17dcaa7402d80ca00a4016955b056900b61538253005a1634238846b08ca019400c808122e64fec0149525151a1da42f68353266e51fc32c86d712fe0a946f384348103006401493fb005a2a3403281df03ca0204149936122160c0a040c253005a11ac23281e508e20064040820b02e2159c0cc81d11309020601681e504a611ac2388b2b003200a49fd8a8d0882074c14b808107e21b5c2978cfd1e1e3cac74a84d50c39020601480270b9d00b6129801900ca0204060802901ce51fca9284ab0cb218a4079802d151a019412981ab05be110405384b50d5a046c0188f2d1e1e10140a98e94814f006412980a708ea379c067963f1179029e00c825308de0f042b39630805b00a454681570896056483b88bd0f62095c1258419014e18ac237802d024103ce297801881cf17b462d80188183094c04086b9052e0a64013806505be006406080e70bbe17b4079849307c646e431593fb06064a04405940b03dd03ce013801909d255bc70681c31e35039e013801904a600a432c862908ea3c3c06780c71e5a0fb431190451c1a3a543208f02818300a41d8846f12a2034c0b19005272607c4ab783890c264a0436b8510810300a499b85ef04e5019600c804f005200e41eb8126803300a400c806528fe37ac04084950769020600c808080cb00642f68080803b0e0c1cd83990d8500660148a8d003a030401484af00ca556c077859501ce444c00c40e786a60c1c18d880a803300640328353005224dc060801d2ab61654a1382531de24d1c07391c50816049c23e40e7803a0a9c08140658dde00a400c95250182007412993a708aa556cb1b8595014e039c0328b87097d039e014840f054e09f2053c259054e4a4a00cc0c1095e00741298027014e17b43a7955b0b2a0d4c174905b2c6e18a412c82a72946006427b9544814f14cc00e80c10052556c07785950751007601482b50052029c01382590c12515c013825308823e0c0948029151a030412985ef08d6034c7f2801d1bd60b74796954f073d029e1298029014e095c14885c901ce03cc20b8353005228dc1d8846f12a211ac1e0815b034503ce0738029014e17240608253200a10ac232862b1871039e01480a7052e2a3406084af07e20b7c12980e70c6217bc2f681ba81cf00a40538257151a0304257841706a6095c3c08e0c814f00a454680c1095e0fc416f80e70dde09648e281bb018200a407386ef04b210fc546822b014e0a94995808b238a01d42c88513095e0fc4129844102720cb45e58475035618ac0e681e5012a50340b38f0316c230b472e81871e1e1e5c81583b70f06228a053c0e70dde096421f808f238a0fc40608253128e03cc2258595014d03ce0148a8d018212bc16f81ba81cf00a4546822b2a4a17b497d93a7092a4cdc67b87172272082410280f5005217b499b825304b200a4a92948b08de3a1c2b780ab24750306073825302ba03040e080f30342069c213842f146e096417f9207060d069e0148a8d126e504a0d0c0e70052549454692fb08aa504a079c0292a4a2a34129804f21be0ad48de839d0102080423c40c182ba039c1298029038203cc0d0840b18fa109c86d90df08ea0ad40d3839104a6039c0ae81c121be46f4060922c834f00a4a928a8d039e0e2423c80808343039c0ae81c1082605740148127009e094c07381c12a4a2a34047808b034211e40f991c70a963e3c0d39071038e0b4a0f9c0292a4a039c546815d011e022c0d08479126d07be787951d04d503ce0e0840f0382379c1da80292a4a07bc39b8deb0e1228e496f84431f9e16ac1c480f3275107be0e080292a4a07bc51c92df011e022c213856083df00a4a92947f0cb218a42168475237613dc1f741c180522a344a885ef1bd6504a0d3ca3708261c9c047808b058e12dc2a5415d81ce00a4546815d0c4e18a4a09415d8052009c32c85ef04b243b40138253088204a6a0d8f0f1c1a00f45788f1a81ef18a42168c1c81cf039c0148a8d02ba070483884b3004a00ac00e952501ee4b3c12c899305fa069c12a40e780522a340ae81c120e212cc07380f786060202073c25300522a340ae81c120e211ac2388b2b004e0fc4259858d0aba110431c86b1259e04a417e8359071e03dc07780e70bb222a444181a59e1e4de43338dc482bb05740d281ef03a33e3c013415d83e60ed40ae825300522a3483684650ab64bec0e841ef83e607bc12941f382ba094c0148a8d20da11941a99427126e57140e8804e82bb094c0148a8d20da54942c6846b08ca0574778804703e614cc1a98413126e509cae283ee83e7094c2c6815d008e07be235841905123caa0e8c1c104a6119488c8029151a1634181830705ba0e3c1cd80c18052549406041c184a600a4a928465004a007429c85ed126e153a0d3c25321be013c094858d12d504a61298029151a163423281a702524464ade8383059641c4055830281cf094c2c6847101ce30c40b080cc81cf094c1a780f70b1a11942ae86390a161d14b3585a310a62154811879b03a2039c13a828f0282437c0e082af03f6) (ReplayFast.packedGroup 6 0xfbe007860887db003c30243eb801e17721f2c00f0b9d0f8600785c887bf003c2cd40db801e036a1eec00f100d0f6e0078c9287b3003c9dd43d7801e37821e0c00f0d010ede00783dc8757003c5ea43a9801e327a1d3c00f17d10dee0078b5e86db003c61e4351801e2cc219ec00f19a50cbe0078b928637003c61742ff801e348216bc00f17590b560078c8085a7003c68e4197801e065a163c00f16850b060078cea856b003c5d142b1801e2d42152c00f163d03f600780fc81db003c07642a3801e315a14ec00f19dd0a6e0078c84851f003c5e0428d801e2ea2144c00f188d0a160078b7084fb003c6194273801e3322134c00f176109560078d248497003c6444245801e339a0bed21502f908ee14993a281370f84878809a844b035c822850125cd07de14e8fc1123a528a0deceed030209da0c7d1031b1905a607286690432041c2ed877d0efe330440f879b0902106c0b48c0906f604fc03581bd038a063c2ae90d91b4d05a610c85db02d222bc6994169843244941538c6a80d708646048d33017244940c68c6b23de05ac0b48da127f6342a014c25300321d3460786eb0d9600a41ac8917188237ba014c02900d645ec39f803904a6006431c80e903e609bc6a680910cd2176c8ac84fb0df6163c114848f16ad07ce1948269118e340a0dbc0d90dde0064014941b056a14b47c140d98dde00e4129801900521744941846b0bde56a482582b5200a07cc2f7815b0032094c235904b2b52074494180af024e00a431c874d0aa23b1406c8e9507ca06dc2a041f382b605741728019045251740f592191ebd07beab794a90549077e00c825308e20d4cad141d386a600b20e8d2831cb9073e3778f752b45071e206804907d218042a386792a89070e33b86368377162c501417b8a4a573a01fc17b178e00fc1d5800f196232cc0728669238505ee65483ab166a086401f800f196219a4072817b19661cfc45a890b194905ee59a83ab0432003c658803f0cd232bc65985751d9900fe653803f02f63d6c29891e919562cd4654938102be12ea0bdc1c10ad632bc01f800f196219fc59a817b12b6437c90b8cab195a0f340b5851d2822215c41c84f3093232a20bdccb3194a0eac05e800f1962192c2b58caf13fe15e40dd885521a21ef41ac82d71a720a0201fcca30072003c6588611007e1d340bd8ca9007232cc651800f196208a48798ca50376191c1d9857f0b160674b2b8f8a82f732cc0078cb102df0e4c51a86491edd00fe59a8cb3007e32a209dc24911cd00fe1d58ca3195e149c007807d19621a64071873f1fae215c3eb80df01c204f4894803f02f608644c189870aea04ec12287630fa21f6c19786491d9a39542cc872b05820c4a056c67f01f2092490c9005088602b40b741c1801e0ad20ddcca5196207041298cb30c8e06ec16b8f6e837706ec6528cad196232cc0e38c350756440c5e381c104a611440e189ec838f0eac05e896704322cd20e1d1390c120b542298e8a838332b4659856d0c8e1cfc1d5835923ce22a43df80bd050906ee65283ab196232b4653841d103e21fc9d58cb2834f16d49bb41a3817a110406b8e5c80cb019472b41a18b9e19f20ccd4570569060e05c87450b4105d661385150a462c62077c2b101dd05c62f586c082cf051427540c38e820f6204dc0c309dd024610f809080e301c404d416580524fc20aec029266d056e014947e82b30bdc9a1415780ce1a920a9c203168d04be01492fa825300a49b0412780525492090c2df0769046e81c8018820712e400c40af8bde00648e280af079103161f880c481ef24e418340f586f21c72079c6530725039e9ae942a81a700a434840c185be3b92043c3791461020673f833c80cb164c26f8310805b02bc00c40279cba44b47874019803203cc0404019810200b4032801904a600a41a980270bde11acad48659060e3cb41cf899701ed009e0408353004e144c016801904a600a431c80871c4a0f3427c80d3031241fc0608c21044a43bc80e87191832437c2ca839f1dcd0306014802701020d4c04380191c4a13e406981890182083c10b818281a73c3c7bf84c71c65030678780810032009c0438e2509f20d4c0149525005a18e405c82131cba188427b911307d63a5c802818920fe454438c4087805a0d44014806b0102144c1298639010e11942388e5d018242dc3358669047a40146c8824f028e2ffa060cc05017208ea043c02d06a23cb2040c0290032020410580872a4a030432c86290406081c12980e708d6034c26485350d5a1e94ae640e78052021c00c80812a4a009c0bb817504b2095415380c1010e009c040820b005a00a431c83ff0a6a0d4448b860502ca19b2060d64f00c9021e00c8081005a019416f825307e2021c2379113018217b428381ba8183094c043846f003202046f3802904164cdca3f82a50181021e0148019010e030654482b4810f094c00c8081010e0fb41e08029041605c406093370cb2379c38b40c19f1e28e2043c08100ca593c105820700524cdc58086588103021c016825301020304965958907821062060d6310031020600c96310052021c546802d00ca00640738a8918b6030404080aa818300a404380190182141451c933700ca51fc32a8f4d24f20bf2073c019010e2a2406080870812006428283df07ae00a4546802d04a6))))) (q (q (q (ReplayFast.packedGroup 6 0x41342f6815d03820b940ad80a703dd00760058019060e055c12c852d21d9002e00c863906b2002c08d839b0732412c2ae894f02ca0b9412981271cba3c3c2328a0b0b1201041a9810300720b7c1c18c2b004a4f6400e802309f213fc1f1873b0916008410696530126502a012d41b00da01ac040873f24b622a444186870cc619a4246824f031e2ffa011d37f01f6008c01281a8804340ac135400b8206002a00ac00704b1002e00a835300160704093802104ae02bc89c93b1283600dc014402184a6110400581c106b2006431c80d91e1e0234035806d1c1a00f40109217181e242c1ef81a501d20fb42c1888702fe07cc3cf84fb038900860108018811b0064a0d80218dd23e0a00ac01904a654b41da86ef029e004e10080aa80170704a2b8019038204a42018097011a4f1490b804e800f00dc003840b1e36004478783f100422bc422082531e5e00540058e94800f3cac00380131d29001e01b802d000e0cb401dd36318f500de3388e95013e002a010c03d1c1a022c12b8edb1e3600f470680072a3a00dc1d8840f18a200849a380c706a60c2a010c021047e3ca477c82e10f9d00561d8803a8017001c0058f0f02725474a0d8f1b0bf6005479784050c2e37144398e2d12ba1ffca8f83bb21365894947867b06c900562d38dc4802704e40058f0f2a3a135484f8c650ffa1fe4420886f002a004c019d26f1e35005629480188027060403380131e5a002c78784d5213e101400a8e2d00650056a8f83ad08c1004e0058f0f09aa427c28980131e5e113c0194013805a5752005c007250600449428f2f06623cac79684d1001649c47968f231e560fc42048f1b036221b440180131e520054274905b16950056801833a80271124253400b9f72001e04a8f0f0cea005479880951e1e002c7958e9509ae4a0c79785e31e46001c2048f1b036221b4438882b10d64a1c0098ef90c2a3cb438888e10b723ca416f80b2800f025478780151e62001c74a4095876202541f880cba836027e03395d4812b005474a8f3109be547449285ba807738b4771895c80670d6c90540158dde011400a8f290256562493581d5039207841fd872109fa52ba00ac1571e3600547988693222607540e481e11fa60bb430083f113a9005600a8f3109b240ac9668f2c802b3cc4787809f0486058c941800b08123d047958f1b036221c443582ed0b72133c37e8f2c80273c0c73b81dc8023002c9338e0d2506002c9338033009a31d4a0483f100263cbc6ae8463088211b40088f2280270054005940907e2013463a92670be200cc2318e951e46383478d83a500b6004c02b880d1df20474478817f0076066492b4013801600cc3b584631e46187c0268c751e36499c706846d1e5a3a54a0483f108823c0c0dc817f05d622e401d876d0026047408f8ff708463be464b8f28802b002ca0483f1009a31d4933803308c6110423692830ed63c8c70680119e360cc42fd86f30bf64a0c198861f074a3cb41d88243013e200c7fb927309d228ec79485370b7a4a2400a80951dd21eb42a980ca80173cc494183b10022090c88981d5039206bc7e0800b18f506be0198463038e0962008c03308da3cb474a84dd0066118c220876b1e461c4430f80111e52238429b882d1026213c21185870333025411a401180661dac231846d009a4a0c0cc835905e231ec45980a1060a0c0400886ac833300cc3b5871109ba118c23685130162066482582a707d506661078189038235cc80295271b99052e0cc829c807700ec0a5878b254506661d78ced13d233520b5d62d100205ac8194169827e02e40b4416b817200120b4cb210c920a9209fc2750c920eda04cc09900d503fe5cf86490311020e7fe836080ab21444008775027e06cc0d7903300aa020a035cb83028636ac136806d00d603fc3aa904d118a0d641c18c09198228cc05c813f064e05a41538c6b02be038c0b58a0f0f921e7caff81c482d71b640b99041209a1d54462824107a60c741a193251c8a0d5412c40ff80d609b40368d5922f60cac6608b49058a302418e93a5048209243f48c6b2046557a035c26d043201b46998455181201ac6ac917b29ce43543f687f10fd21e548118d9b033205046d0816b0a3203fca7d406b88aa050c6d5904d07220a9c0358c6a88ab34cc13681431b5601b422a8755209a0d641538c6b124e487c6d34455828636ac699826d00da35648bd874706561d3436c8cc11bde0704ab2846f1e4a519c3f5820b04561ef490c90f308a911be05886d9028636ac13680bd03820fbc6c48f25063a163c7e382f5272511561ee84c280d7050c6d5826d01c601b48268383071201aa0c6c2870381050e0c68b8304da01b40a18c6b030a43ba0a1c2a7028506360a18b8300da09b4110938b28221a6442b81fd0f2a061c6cd8141028a3024aad8cc082874e2c036874504da35640c690f71812167470e917b028654aa0ccc26d00da1b8c9fd82412abe31aa0c6cd59170616748bd832b030a330470e891702872d246f740ff8f3e063407f8142801f003c0cc4451801e18920d0c00f0341112e007863c815b003c05640e9801e03a2080c00f0201062600781888887003c347443f801e1e4a21ac00f0d1910be0078c168857003c342441d801e296220cc00f0a3d06b600781ac882f003c4db4411801e1982203c00f1439) (ReplayFast.packedGroup 6 0x30c0428fd108ba037c00183a508020a0411b82610f721edc3ff88630d660eea07ec083016600fc1bb827f268103ee1a58083016604dc08085790c92514485b885f0cd603f2059c6490106085c044801901663dbc1bb836b007e03ec09283c7044e040c084821d06950426a08966b214253cc42b81bf05661cac41c921701f255441e69221088a0d9a081c0830696040629183ca8167020c05983a1069619243a2821d12c2149c42f90a101fb1fcc1599043015d03ee04980892be502ce3248093011200647b783772be600fa04fc58d033a040c0f840938106024c5eb809f0aea112a04fcbd70e8a088485690d122ca03ec51a4093810602e49c6809f19d2241c2b2803f26f6024a04fc0b301064e3405c8745084e027c65090d90aba1684099844a813f020c9c68369013e407a059c083271a02e43a28cd501ca229404fc57719bd02260418359011206ac04f8217075e0e4480f855d0af6159467490db21b2335420d893a813f02240418197028e0a72044c0fd032e020c04f83ab053a0d641c283a90df60aec1398741011202cc1cd82a706da04041228563090a484a080d0e50e6a06242ba905b0a261f1c37540fd81fa0ebc07e80830e8a0224059809f07320d6400c8101070a32841538c3f0cd6038c493912522ca22d467480b10b4a332c0ce855d084e040c0f5410197ae03f604480b306b2020c324922f01fa43442ae810117a20e4486d857a8203027c1c2808306b203f48e9810106ba326a080c2a7013d03f6044808306b2192404f8125070a0f1c37d8a1b0795022604f80830442065c0928385075e022415382b28167027c1ac80830166065c0df81250cd20e141d783c70df634dc2ba83ca8167020c11080b301fa0eac5e68669020215747668bd68203020c1d58bd7072219241e790d881fb020c1ac80fd020233548e98ccc8203020c07e8745013e0e14110839b0cd2039445a810101620424665840719324de4a7986fb1106144c39686cb0de1042607280830e8a067404f839b073200642c681eb0206106c57785e70c92020c5a2917d00d61fd452b41038aaa186c23d410181fa027c1c280830442176c6509125012503f604f838501060d641d4833d053a03f42ba818881fb1d0407286fb04421694452902110a609e4811915b054e0db2059c0830442027c1ac80b301fa0ea419e8245053a1bec0ca80e50e82491c2b1922f10a6229413c91fa81fb020c07e8cd50bfe333a07ec6690202221c07e937919d1040604187450442216c2af85a481fb039433480830e8a08843f2888726f248dc4d089a51942191431f81950dfe4414804886704f21a5c2fc814b034e47bc2df84ed061e1b4207dc2a7176502ce1ac838507562f445ec8bd6815b050c4b08b44813f0d64041803f23fa1fc442d87490716027c08990c91352029e2ba86571689027e1ac803f23fa1fc442d8223038206b41f786d9063a504419f85132c763fca041c0ad013e020c67682c106c219ac071888b2176470c43f8c9d17a6408c9b7819b20921cbc8c64083858233b4324873f06c2029c64e838517a6020c1099151013d029e16080a719d902be153803e815b2d0432683ef015e4afc05640af807e0b043a38361043232f403e8ced21ee19241bb8a4b03822f4c15c88890fda1fc42ae87290f2a1e147018109020a1ac40fe80b10dde144c0c3864d02721b649c98f24815b00fc1b080ad0f061fbc47a8cec815b00fc3268361043221244518c3b015a3342053d0bb013f0a9c61d4095872a0702049c2a7187d022685d83c680cb1d54826822f2082412c15390392c06040404a85890b1e0194235846d0126027c22f80a707e602242a184030b2e0f2452a891f0b86072a053c25921da4bb41a386dd054241cc7ac83d92ae9027e2ae806b013e026403680a716262ee438f882117920e0c5f140a780da029c11688c304b9029e036873f0172281c726814116f9027e372914100362a82032d04b012a163cb019041209a019435d811125ce506c03cc0991e5d019604a9039054e01941a991a280cb024c04a81012c061d54153822f209641340328039024e11941c183032622509c03c868314aa582a032c4772c3a019204ad0392c060a9c0498095003e57841e283c314aa0cca049d6030eaa0a9c825904d07d230340498258812b580c81c904b20820254053941b07ba027a053c4032c9247d494593151fce0c8a04fd04b209a107c12996032836027c28b8e64813f580c04a84030a861d5412b904b209a107c1299039020241041c488c50b1612c422386e50e26409c18e8f7d13310256129904b2c06410412c90ed018a0f747974093aab60bec778860a811b284c1fa88dd15e2395a040c299078101062018258807b1ab4b1e8302806f094c7d5403398762cbc1938c4480430edc0cb832701f9001e0108441081610341f88f0f000e3c6c6058af0804b0064232904a8043094c2068f0f000e3974020840b07e2179401083b90ff221bc0194021881a102c2208021218231ecacb841f1e1900862208fd51efa02847f7401d9e1e302c0aa400b8206007400c800b2a5a094a005c0250d76002c01b85ed004100de00e86ee804b0074ad180188047007400c92752b450076005801d250617bc010c15d2475007600c800b209a0074129941b1e06242c48b401d8072049c00e800b0032)) (q (ReplayFast.packedGroup 6 0x242c10a403f84d2062401b82150b0615d4152890b05ad00de01f8269004e00fc02c82d7044202f401b85d5050a038c153835080b300fc134864f004e02f403281c1085e0a14525837724461fb43f887eb051a1f5c3c287bd10fa45fc141832f04b619fc07c91392432090482082b1056a05b43678313056e2b4c1bd89650afe062201fc027034600fc03b802700b201f41ac864b017a2dcc10f8747219901de01f805900fa01dc39f83590c96009c05e90410106021c5b68b6916d615b44e48499115622fc3c281fb03ea041a041c74d243d01de01f805900fa0d64325807680fb0a9c1c28065175e0e5c5974059abe6192c22080590006020c1be807c810f192c013821f244624f45cc40838006192c220825316e60dbc7b740598c9600fc2208059175e094c8208ba5173e01f45b087fb037612bc7d18baa80fb094c7b740598882094c32580591edd01de2c88b6f15320ae202cc44104a60704325803f06ee2d845b787fb0e9a41041158b6916d606ec8b08fa316d9013eaad8002807f192c2ce80191e5d009e0278275076e03ac013803f0192043c07a90f4809f09d409f83b70e7e009c0878381007e03242b891e71152220c02c403f807e013c2c4904b076e00fc027937d051619a4013810f04ea0e0409f80eb0c5e2222027c03f00ca09d4013810f042a161409f80bf07ce0e041db80eb038218bc52589e5010e1fc43f5828b103a21f480292350836137c22d403f804e043c08c83b7042e09d2013c03f054e00fc3a78275004e04644628077088500fe13a803f00060df4013804f01d501de2ba83e680b3222c1538178804f0194013403faab603ac13a8377007e013e02c83e6807f242c01f804f209a009c01f404f807e0e24013c3e704ea4104013403f842a046413a80372ab603aa01bc37704fd009e09f8117004e0c3401f874d076e43cc10a857f287622ac3f3908b0192162c01b4027807e03ac1db864900b208a4013855d0afe15a410a80c913c610b4927807703763aec1c3909d0006013c98586b70d423eba03bc0270afe0854075803f0c660162013c0eb007e016482080eb007e070402c874d0452045c01380c90b16436475d924f0c6a427414a8a14804f0edc3248499004d016663c8118807f0ddc0754027876e1cfc41880ea8007009c01f80650005009e02c800b00ee0e54013816f17ad009e00180272a9a157402c80830e8e1a9a02cc07d00ee020c14e83ab06f2024c3f880890f3e09cc05d80590311024e14e807707560de43a1953501050226013800300ee0eac14e8089048a1624aa640898fe21e7c1bc8571083a27ea03ecb45058e009c00185310e9a01dc041821f161e371c87a912b0fe208543cf87e72a9a16b42ae8b3b167e0ae480d86f913ce27ec8d88643016d01de00191e9004f009c001890b072a00e4044816f004e01dc044874701062d1403e809321ee2f5a013c0770106027c6658cdf076602f4013409f80ee020c04f8b3b055a01f447a80bd2c25027e0418089043e005c00184070106022410f839506ee23d444487eb0e52232c43e8339181d01de0418089043e0e546608077196a32e4a95893c80ef01dc65b8b37000633043a6937d21e632ec5e482c9197101de59b898913163304044808311ea03943348747043e1fc43f487ef0f0a209c44188a3090648dc03b85fb0c8618ec43086170dee21b443288030d9a0f52044c08300da0b1c03e829d072a0f6c0d680d106d9020e0448083026d022604480939216000a044c00300ca0dc4254815f2731020e0cb8003075e0f2c032803f0696086c00bc3771279000e0418003002e00fc044829d22d60622044c003058d021600c9088802f000c044874f053a0b1c9b783ab07021062001c003010a020c00b8417075e08843a28b45015a44a4293916504f653c40578c3e802f021404183af04421d1404f90ad22ca30fc42f87f310b21e0c66f8003168a148c00b8ce901263354aa8921719c60f3424c84f081270ebc24e91fd015d005e04283af0006523404980890106006400b409f810a337c1d78003291a024c04182210e8a022400c855f168a029c2919165187e005e86f8cd502962bbc058841b013d000e0418085075e0884001801721de59ac61f8cd5138e437c2af4017810a2d14041852319bd000e04280830e8a02240018017044242b48b280b3199630fc0358093054e00fc5a29129027a0ca40588139192a2edc09d40b38106005c85696770cd2198c394872b04421d148b28003010a02cc3a28c3f19aa332c86f9551242e03e46748ce3079a12448c8841b03f214fa059c083002e59dc33482210e8a42b48b28085187e3354aa88a56802f02141d74003810a020c1d78745044242b4b3b80bd1fb2215c429885510be459439587290cd2199c33288a50fbe210c3de881b03f607f406f80e10006116422e83a50802179407d80c30a7a10944e68819102e02cc3d482bd0322005c34d40c3874a030c21289cd1fee205c3fb87a909460eea07dc2370501030e25287f70776128424f88b6802f179420083a5018602cc1408237066e005c07d8425102a3fdc43587f702e2204409140fb8a7a129444681708187206444a842502e214f2059c7bb04c20a02042c0830e8a192405980fb044203f44e390ad21a259dc2cc885522ca0dac33386650bc61ef440d8c37017a) (q (ReplayFast.packedGroup 6 0xe3c56989ad03820d6401e806d0382401404c806b009a097475b826e809b01b404885db031d00f60368bed0216549c8028bfe807700d4002801f00764fa41c7403b800a00d400f93e903820a440028009052e004c5698257001e00d400f847320c214ac2ca401385ee01ba007c00f006a379a007c009000a004c12b803b0522003c021927680270064129847102360ed42d79243002500ee12b8009003e51c401d964f04be0ba40d0403b8012001412b905b00760f9403793a280770a9cb1b804300f6000c12b8035001249ec94a835f1c4a0262002c03d00864d7c004803d00f601543518257006a413400c963900860e5435f8277009a1104540803b02fe214440087dd00ba0b7c00281ab0a1a0c2416e405d80864ca4af9850c80ab0bf41738002809b00f412b904d003201ec13b80a7150100f600481df007900ee54084010d7d00d6941803b006a00f60e0829118f500d601d803500220024942928300860a9c93b83bf037a37fc13b84d116b500ee00493690012004401d803d04ae58dc2f88011252a34ea01ec2a700770134004801f03820f841f782571ffe09341489141009a10842f88011082a03cc0f681db018e0fe201ac009250601ec0e082910075002601e807d00f60704148825707ca0fbc1f0801f222601f40ea81c903c60024a01803504a637fc8208937013500f612b801f007a070420883e107de0f94126829100aa07840f39045004a04b404f872f0dde004401a8253004a18dc2f9946110163c341564035819e031c01a405598a2009401e8393071e0b3452e805500221bba02ac1c105220934208801f001618dc2f982ce807b007c153807b00860e6c1cc802500aa0824105866f013a017401e86770102035c2eb804b129e17cc2ac8390807b00f4040c389011100f603d8025054e0e6c1cc80550412017418b873b0dea0944337809d01ba0adc0218359003e090406b850d0bae2c9c01e8081003217cc22b8595009502069be81890e32283c3e187e1183e351469f81ff22062f9a01ec065003217cc22b803d23950176021929d12620e24286960a80ab01ec01283990736010c1538055041a0c54498872280ab0e6c15382070d6a182a025c47320960062012c3032856000a00fc01f0096015400c846908ca1744069904b0dde01f420883e104ae014402e84330a7601c4209802480bb08a425e405584ae007c02e84631e1e007c02e846700aa020426d8f2c8103012c74a405580963a5400f805d08c658e4220804b05c6119c058940b001b0ef440087911c1a3cb40bf88a1001a054402a814c80df0fbc1c981db205d01a61c4809280bb22ec860404b9176002c8608c7b01461312012c469004a11942e880d3283600a200fc8bb003e035c02e825700963d9412980a8803f095c02e80690e72104431686070532020406d82271e163d64244820d02ee0194272801f26b101a6025825700de0f9414b80690736020c39a86d92945020e056806f040a0174025825707ca0e6cab583850712167c14b806904160c7c41b406f815a012c12b805d015e028c22981e1208a020c1f7806f0fc600da037c153087201bc2494083809602bc822838d054e0e6c04187350632528a041c04b07361cec041905a815f02b4025825700ba094c45d88db006e10c42d890a905f6483c0eb86e70dca15242a68e57164e409c569838b01de130472f40ad8096095c12988bb03ce0794054c431006d012e12b825311762a0474580a301aa012c13b80a782fe00da041c0d72ab6024a02ec0a90146035402580d708a6565c45d807d00ba076c041841107de0f9404f80a70e5e000caa783032502442c9cb936c810702a405180d5009601f406b83890105029e05180d50096114c02e80a6815322ec12990c0814f0b7ca1582d923c210f204fc0f700062c9ca154079882601e201bc0370429024e04495f300f6010c07780030126226c0a995d90181024e0f38011210d0226041807b81124d4caf9807a8113556c8894087800e0d52021c043070a0e0c28684f700061d3c7df808720b6022404983572c6e53043764093919e02a407340898e9e081c3078341054e57640228980810f010c1c2874f09ee024c043820706920d0415395d91301021e0218093070a0e0c001850d1f7e021c044874f14aa24dca1388e506ad024e00381108113010c0088385070614347df80890e6e1c243a7806501de586c2ca90868113010c1cc82a704b2090435883850706000c2868fbf010e00442898065003213dc06b8357092a0b4423f820d01ba122c24480ef082611cca0d92f112ee1574036823d092e138c5074087929a233c05080e704b20a7c24a4083924a000a02cc399295d010eaf99113054e4134286807d0e9e0e7410084d30086000ca60963700b251e4266849480b348c42ca839f05dd010e03e84f70d8e010c0549231209a165402c404384ae0aacaea8e6f008501f673b8307000501de61890ef04f9016600c82771bfe2524540403f804e09a402c82a5017201dc01f828d1d660194142403f80ee09a402c82a50702009c05c803f006e08542c4901b0fe223d4825828480ef09a402c82a5004e051c16b4059807e09a402c82d700ee240c142407780b209a43a7955b000601dc37d88c506f501de0c482690d6e0df416b8027044200fc8e783d70a422a240364059806e) (ReplayFast.packedGroup 6 0xca01ec6490e7e250c38c40398536003c54480110dde58dc16a86b105121474404828f064e013a00bcc59164a0f4400b8c550072051c5da4039802e01340018c552ab6312c8b58718802f01943a68c5900722ed4879806518b21c641e88c4b043e0a8c00b8c4e8073312c1e890f50fda1fc43ca8785007a313459280390e3100f61e882a3189644ac627874d043e14c42d68c53007a1c62026cc55009a312c1b9807f226501361e882a318aa01348e98718809b0d641bf95f31769012e0768217057d0106110821d004d00f687a87f10fce1e7c1bc85830df222b44fd84cb236100ee008800e8073050410c8d2b02f500be2ce8027007e2c6c0c140138e8a15dc841901f002621541a28141288900a6335873f0df61f2c8e44025842608440134023a4625874ade401f961a0a9401390ef1639006ea32822a802700fc2bb901f004d00460038008801f0014008801b0382008c3a6800f07260e3c12c801f004a099419f85c1012e1942007c023003607040078229002658d42968f83121623fca0d919f0189004e0118229029e008c114801b03820a4c00880290b863044106800504b2004c2a18fd30db2140a014c0230022003c002825900264994b24941a804b098c132844c8047003c0028023004a0964938909e804b10dc011c011001e001412c81110a86100c014802500460cfc13885cb0ba60b7437186d902e64f2c34a941a804b006c0e08293000a0964008850f0d52014c43d838e8047001400d801104b2100c088802923d6070414a80730049006e00d802300f600a200dc02f004600441cc874f001e001401c801b20b61bc412c88d10dae142200dc2fb0dca0d8c052801b2c1100e6017874f001e002c3759427132e17cc36986d520f6548ca0d40318706000a017c0230e9e01940be4023801200441cc80230e9e003c00580050092386c34a85cd0222100c4d586d300c601847e982a7174e25540c580248047007c004802300221d3c007802f08060d8a00fc009003e0042017c6e52c922342011c01107321d3c0078937132e1bac52a86d3004a2554529941a8023003c0118009005e0044065402f804600243388055008a003c00286ef2c761a8c01781c116ca26ac2a195d505b2019c2fa88d0805f1d3c02196370a86582a014c00b2181008e0059088803f002c08890c080271d34002804106c5003e04c800b1e5d003663b8e0280130964002c00b000a1ac4006803d00960092002c023000a430400780130bda06d400f800904a640140e9956f0882074414b8023000a396472d85fb06a6398408d925108a2284a009c00f000a399a004c0350011003e0048005001e004c01183111d160bec03281c107c20fbc1c982972082274a011c03b0011004e0078013001200e4011829100620132011c00f0026002401c8005003e095c01182fb05f217b490a812f209a3814215815b03824014ab7802f1bde125407481851ce1008e0078013000a0024377801f01b216a40328937038206dc4e880288027012c01180128097002414881c1209a00c46064013801200141888e8b05f62e1485485311bcd003e007803d1266004c011c1d31e61004e798800f007a0024002801f0d46004c02582570be240e40d082cf00a2008c745405182b251c2025c00f007a00242ce8005003e2cac02581591cae164ca8a83fd09aa06047be883e8097003c01e8009000a007c745904d1ca6094c0e083ef24a6095c80283ff00da13ec48b81f301d1004e01e8013009500f60048291007a013682681c080970024002801f06a63df412b904121da0232009c005002601f406c8311007b00c419f8b752645004e00480050be2015c1a980650e9a1b94745841107de0d32007c009004a003c16f869d0026585c032874d082255aa009c257000a003c1af8009002610c401dc291006b01940e040138012001400f803702d2163c23d400f804a0154002800304ae003c0288031006a004c004800504a6046c1f084e1243602aa01ac055000600c4007802504ae0d4c0028013803e3df40094031852207041c18b74802758e400285931c2a1e84218816b1cad003e02a80030062003c0e0838316ea24ca007c00f001200c400282571f76007c14885930862004c8028070802700143d088dd25da0e8c02d88b90ee23be43b28239023a36cc05a9256801f00c400781c1052224ca007d0390013004c007829103822dd41c28383067e000c0048f051a5a23c2004c0090026003c14881c1252a0e6c1a39574802700140424009803200148448009001f0064006c0052181002614882a1068e1b740e0843507b20e6c0fb8eea800b0014007800d001201a406b4009801a0a9c01d800500120034021803507360e64009801f27d21434389804b001e021c01e895f009900f6002800f0b2a00340218391010e0e6c1cc8013006a00f4306804d9c4a01e201ec00500120034021850d0e260e6c1cc801316ea003c6288035003e14cc3288a370e0a070a01dc005001a00d4004839b0732004c00f93e900961434007808718a21624b1e8f0f1d2a3834797817f213603fa009c0192312094a006c00b03820a5c12b8005001e00d400f801301ae4114006899520c1003620f963918a20b8c05882251c4a3cb47878f0d1d2a136c0064013800a00240e0829700260a4412b8411006a02c400f803b27d2)))) (q (q (ReplayFast.packedGroup 5 0xbe17d8002802b0d640048075000e095c04780150dde416cb1d86b1006600bc01a80392646017a01cc8f1000500d6004801504ae023c0e08007071658eca0689ab0dde0e4c2e685f10d5e41440ec8f2a802b002412b80150012070412b808f000e1bbc17b800d07e20bec80b8034801b001c3778fdf001a3caa01bcfaf1df2267476f40359e563a5477c865b1e1d00ce045804703820e4c1c5940d1f1e08fc11d920e805f02c400181c107264fb45b292431356164408983db020a1dfc3c1878510fa1fbc44390d3214a1e32006c40900921ac4003802d2c76416c4a0933504be10ec006952d2a9a053c0e78203040a18dc132832119e100362c8834f07ae1f4c1bb8649001900a6aad80ef151215140ba8023800a008c12c4025854e005a011c025001e0064008963703562a2415380172c76058428693a90046523c02c4025801e004405c800503560704047963b0ce63972011c005008a233c33981bd00f6070200fc2a70025005e009803f0cd6009c07196030e9e2a2400b80110de21b2c00f8baf0e7e19240148b5d118a470458e401f951200fc013801321de0d3c013803f06b20e548e98b68802f580c3a7936f072a005c00f817516d1005e3a780110de21b2c01f80270032004c05c8017175e19241c080291cf6010c5ae4017804e004c877938d069d004e01a81c1002e004c1c180030046003c0088b332c6e0c9c62440238046005c009838506b2009458683512236009a011c013002e010c1c18385066a0d640128375001e1c641f88741000615d40a289bb0a461adc0b38a2502be215c8e784e7064e1f5437b80230022392a011c5e90fee0bcc3e682c2802f005c01c81390382009401980412be600dc2be800f15121c640118595070200bc00885231ee100e6012803303821c6402095f3006e00e49c6804a807300fc1c0940e806f0a3c324800f00221bbc38c86b10aea1662019c1c1004a092caf98745055e2f0c59980b90e3215dc0a085a0804b025462f8039004a025462f8037070200ca01bc025012a317c00982a90536006432480431cf602e4019d5f3177d009638c809518be004c154829b06b20e141c18bbf190e000c05c858302921adc0e291072469005e0e080138026005c012802706a22cbc59982210c921c6437d836b143500960098025141600da012c0131666009c1a88037161a009488180b9165a176c9be8b28802700cc009803980ca321a009c033002e092c00983592be60da45e14013801e2a240198c830a3a0044b1b8c49064e000caad871900262f0a019c0170066003c00886ef0d62474438c4033802e019401c800f002258dc01e8bbf2ab6) (ReplayFast.packedGroup 4 0x13c00780ef0d62005c3fa817500ee001c87791d1074e00c40218618800f000c01180ef02ea0064214831a8007000c01d81210dde58ec0078015000e012c009864906fa3c22003c18d07de0c7447382590d46017404783f680070024007800d002a001c047808b04ae0634377905b0006018c3a680511f1e006c019805b00a633c200dc0551e0601140988be103d243cc06a4003831a095c007808f000e003400a86ef005a00e4030801b01160fc40158003008e00d44ec805f00824d1c0e6843f003900d60c6805b275208c474580351c85011e36b8af3144e015c02d402b8b2200e482d800d002a01d40c680551e06011c0158135008a04b4b188b61093606f401a90650f4e30b445187830f0a2164443804907ae3caa024c49b0cd24de46a4834f2aa500b600d8059063a239c0338049014200cc5db8cf08027004c19592aa80272dcc1928b52801b001c01640038006003400940679192004a00dc0130036000a014c0290005005e143801680430b7c01040638b8e000a030d64f0005017e5b2801280bb0b7c16d801280b718ac00140598e4a000a02bccf70025014e0cf801280a3099c009404d9d32000a025c2df07b501264978002808f226400940458596000a020c0f1002500f617a800280731b1400140358526004a019c2f90005)) (q (ReplayFast.packedGroup 3 0x7c00b800100222a24b1b8d1f09ea348a000c009002a00fc00780110016001c000864f1e720c9c00c4001800a096401f8011000a001c19380010033000c544963705a6147417f400187e23b742db85fd10da1ebc123860300023c7c2b984091e250056001801f001e0044324800d0432004c0c290b48027002c79c400d804a000a004c0650005001e00180650006007c01d8007001a000c004800f002e148c0c4820f0c92000c00783f1000a00640c08e9d002601ec84440139d3a00bc01e8036801b00ec7954009819a000c377804f001e009c07780290d6204340a083810099001e00180230076007c00c86ef0e9e) (q (ReplayFast.packedGroup 2 0x24009864900150036b1b80028017000c0078011000258dc08a40098006001c0008027064e003c28e8009151208ca004c003001e0044b1b40058006003c00880012c6e064a000c003001e004481c8001001e001c193800c8003000c0028001001e0044b1b8254800b000c0078007003e005c1938003001e) (ReplayFast.packedGroup 1 0x1800f00220004003800d0041000e001800f002240e400780110002001c0138327000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32360 : (runProg 6 (evenMask 217) (s32360,get4 s32360 0) p32360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h76 h82 h84 h86 h88 h92 h104 h106 h116 h124 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u28 := (R (R (R (R (R Z7231 u18 18) u40 40) u82 82) u92 92) u104 104)
  have u52 := (R (R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104) u116 116)
  have good : Claims4 f s32360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4550 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u52 Z1834 52),(R Z5150 u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u49 Z2609 49),Z6747,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3827,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z4757,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5496,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2855,Z6995,Z2855,Z2855⟩⟩,⟨⟨(R Z374 u24 24),(R Z4070 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1337 u92 92),Z4890,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2224,Z5608,Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u28 Z581 28),Z4376,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u22 Z1520 22),(R Z5018 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2366,(R Z5754 u106 106),Z2366,Z2366⟩,⟨Z3394,Z7754,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4630,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1894,(R Z5174 u106 106),Z1894,Z1894⟩,⟨(R u49 Z2707 49),Z6829,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,Z4813,Z1171,Z1171⟩,⟨Z2090,(R Z5531 u126 126),Z2090,Z2090⟩,⟨(R u113 Z2946 113),Z7058,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4134,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z4920 u76 76) u126 126),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2253,Z5647,Z2253,Z2253⟩,⟨Z3203,(R (R Z7263 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R Z4417 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5043 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2476 u40 40) u47 47),(R Z5778 u126 126),(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,⟨Z3458,(R (R Z7819 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z4676,Z917,Z917⟩,⟨Z1924,Z5434,Z1924,Z1924⟩,⟨(R u22 Z2762 22),(R (R Z6884 u18 18) u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z269,(R Z3976 u76 76),Z269,Z269⟩,⟨Z1260,Z4834,Z1260,Z1260⟩,⟨Z2141,(R Z5550 u126 126),Z2141,Z2141⟩,⟨Z2990,Z7141,Z2990,Z2990⟩⟩,⟨⟨Z472,Z4170,Z472,Z472⟩,⟨Z1479,(R Z4975 u76 76),Z1479,Z1479⟩,⟨Z2326,(R Z5689 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3267 63),(R (R Z7292 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,Z4456,Z694,Z694⟩,⟨Z1751,Z5099,Z1751,Z1751⟩,⟨(R u113 Z2525 113),(R Z5810 u126 126),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1049,(R Z4736 u76 76),Z1049,Z1049⟩,⟨Z1956,(R Z5463 u126 126),Z1956,Z1956⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6912 u18 18) u82 82),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u28 Z1289 28),(R Z4861 u106 106),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2158,Z5574,Z2158,Z2158⟩,⟨(R u127 Z3062 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4334,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1504,(R (R Z5001 u76 76) u126 126),Z1504,Z1504⟩,⟨Z2350,Z5722,Z2350,Z2350⟩,⟨Z3324,(R (R Z7472 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z714,Z4504,Z714,Z714⟩,⟨Z1808,Z5127,Z1808,Z1808⟩,⟨(R u52 (R u49 Z2542 49) 52),Z5857,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4560,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1848,(R Z5156 u126 126),Z1848,Z1848⟩,⟨(R u113 Z2634 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3832,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4763,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2019,(R Z5507 u126 126),Z2019,Z2019⟩,⟨(R u88 Z2889 88),(R (R Z7018 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4080 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R Z4900 u126 126),Z1341,Z1341⟩,⟨(R Z2236 u111 111),Z5614,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3166 127),(R (R Z7246 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4381,Z618,Z618⟩,⟨Z1538,(R Z5023 u76 76),Z1538,Z1538⟩,⟨Z2376,(R Z5760 u126 126),Z2376,Z2376⟩,⟨Z3410,Z7762,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4638,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1900,Z5183,Z1900,Z1900⟩,⟨(R u113 Z2732 113),Z6842,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3877,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4817,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2108,(R Z5535 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z7078,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1400 28),(R Z4958 u76 76),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2268 u60 60),Z5654,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u63 Z3238 63),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,Z4422,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5048 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2492,Z5783,Z2492,Z2492⟩,⟨Z3464,(R (R Z7825 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),Z4696,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1932,(R Z5442 u126 126),Z1932,Z1932⟩,⟨(R u22 Z2768 22),Z6895,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,⟨Z1265,Z4839,Z1265,Z1265⟩,⟨Z2145,Z5556,Z2145,Z2145⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z7154 u40 40) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z478,Z4178,Z478,Z478⟩,⟨Z1483,(R Z4982 u76 76),Z1483,Z1483⟩,⟨Z2330,(R Z5704 u126 126),Z2330,Z2330⟩,⟨(R u63 Z3274 63),Z7349,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z702,(R Z4468 u126 126),Z702,Z702⟩,⟨(R Z1762 u106 106),Z5105,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2529 113),(R Z5818 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1069,(R Z4740 u76 76),Z1069,Z1069⟩,⟨Z1960,Z5470,Z1960,Z1960⟩,⟨(R u63 Z2814 63),Z6917,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1298,Z4865,Z1298,Z1298⟩,⟨Z2189,(R Z5580 u126 126),Z2189,Z2189⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4344 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1508 22),(R (R Z5005 u76 76) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2354,(R Z5731 u126 126),Z2354,Z2354⟩,⟨Z3328,(R (R Z7690 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z718,Z4520,Z718,Z718⟩,⟨Z1813,Z5135,Z1813,Z1813⟩,⟨(R u49 Z2547 49),(R Z5867 u126 126),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u15 Z759 15),Z4578,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1866 u104 104),Z5160,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u52 Z2653 52),(R (R Z6759 u18 18) u82 82),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u84 Z186 84),Z3847,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 Z1156 88),Z4799,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5517,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u49 Z2914 49),(R (R Z7038 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z390,(R Z4098 u76 76),Z390,Z390⟩,⟨Z1361,(R Z4910 u76 76),Z1361,Z1361⟩,⟨(R Z2241 u111 111),Z5621,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3194,(R (R Z7251 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),Z4392,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5028 u76 76) u126 126),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5767 u126 126),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3420,(R (R Z7776 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z4652 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1911,(R Z5189 u126 126),Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6850,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4822,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2131 u106 106),Z5539,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R (R Z7121 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z4150,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u28 (R Z1418 u20 20) 28) u60 60),(R Z4963 u76 76),(R (R u28 (R Z1418 u20 20) 28) u60 60),(R (R u28 (R Z1418 u20 20) 28) u60 60)⟩,⟨(R u124 Z2285 124),Z5669,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z680,Z4432,Z680,Z680⟩,⟨Z1712,(R (R Z5055 u76 76) u126 126),Z1712,Z1712⟩,⟨(R Z2503 u111 111),Z5792,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3500,Z7833,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u84 Z952 84),(R Z4708 u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1942,(R Z5447 u106 106),Z1942,Z1942⟩,⟨Z2774,(R (R Z6901 u18 18) u82 82),Z2774,Z2774⟩⟩,⟨⟨(R Z294 u86 86),Z4000,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1274,Z4849,Z1274,Z1274⟩,⟨Z2149,Z5562,Z2149,Z2149⟩,⟨(R Z3042 u60 60),Z7162,(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨Z483,Z4316,Z483,Z483⟩,⟨(R Z1495 u95 95),(R Z4988 u76 76),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2340,Z5711,Z2340,Z2340⟩,⟨(R u127 Z3298 127),Z7412,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z706,Z4478,Z706,Z706⟩,⟨Z1782,Z5110,Z1782,Z1782⟩,⟨(R u113 Z2533 113),(R Z5840 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R (R Z4744 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1970,Z5478,Z1970,Z1970⟩,⟨(R u127 Z2837 127),(R (R Z6939 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4036,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,Z4873,Z1307,Z1307⟩,⟨(R Z2210 u47 47),Z5588,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R (R Z3122 u92 92) u116 116) 124),(R (R Z7201 u18 18) u82 82),(R u124 (R (R Z3122 u92 92) u116 116) 124),(R u124 (R (R Z3122 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4354,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,(R Z5009 u76 76),Z1512,Z1512⟩,⟨Z2358,(R Z5735 u106 106),Z2358,Z2358⟩,⟨Z3355,Z7723,Z3355,Z3355⟩⟩,⟨⟨Z722,(R Z4528 u106 106),Z722,Z722⟩,⟨Z1818,Z5140,Z1818,Z1818⟩,⟨(R u113 Z2575 113),Z6718,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4618 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5165 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R u52 (R Z2672 u20 20) 52) u60 60),Z6780,(R (R u52 (R Z2672 u20 20) 52) u60 60),(R (R u52 (R Z2672 u20 20) 52) u60 60)⟩⟩,⟨⟨(R u1 Z201 1),Z3855,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),(R Z4806 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2084,Z5523,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R (R Z7048 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4118 u76 76) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1387,(R Z4915 u76 76),Z1387,Z1387⟩,⟨Z2246,(R Z5635 u106 106),Z2246,Z2246⟩,⟨Z3199,(R (R Z7256 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4406,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1646 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z5771 u106 106),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3451,(R (R Z7798 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R Z5424 u106 106),Z1919,Z1919⟩,⟨Z2753,(R (R Z6867 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u22 Z261 22),Z3895,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1236,Z4828,Z1236,Z1236⟩,⟨Z2137,(R Z5544 u106 106),Z2137,Z2137⟩,⟨(R Z2986 u60 60),Z7133,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,⟨(R Z1469 u31 31),(R Z4970 u76 76),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2303,(R Z5679 u126 126),Z2303,Z2303⟩,⟨(R u127 Z3257 127),(R (R Z7285 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,Z4446,Z690,Z690⟩,⟨Z1735,Z5092,Z1735,Z1735⟩,⟨(R u49 Z2511 49),(R Z5799 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R Z4720 u126 126),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨(R Z1948 u40 40),(R Z5453 u126 126),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z6907 u18 18) u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R Z298 u86 86),Z4008,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1285,Z4856,Z1285,Z1285⟩,⟨Z2153,(R Z5567 u106 106),Z2153,Z2153⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7175 u18 18) u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z502,Z4324,Z502,Z502⟩,⟨Z1500,(R Z4993 u76 76),Z1500,Z1500⟩,⟨(R Z2345 u111 111),(R Z5716 u126 126),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3318,Z7444,Z3318,Z3318⟩⟩,⟨⟨Z710,Z4494,Z710,Z710⟩,⟨Z1797,Z5116,Z1797,Z1797⟩,⟨(R u113 Z2537 113),(R (R Z5846 u106 106) u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3581⟩⟩,⟨⟨⟨Z152,Z3811,Z152,Z152⟩,⟨(R u22 Z1086 22),(R Z4748 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1974 u104 104),(R Z5489 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z6985 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4048 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1324,(R Z4884 u106 106),Z1324,Z1324⟩,⟨Z2217,(R Z5601 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3127 63),(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4366 u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1516,(R (R Z5014 u76 76) u106 106),Z1516,Z1516⟩,⟨Z2362,(R Z5746 u126 126),Z2362,Z2362⟩,⟨Z3373,(R (R Z7749 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),Z4538,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1827,Z5145,Z1827,Z1827⟩,⟨(R u52 (R u49 Z2596 49) 52),(R (R Z6731 u18 18) u82 82),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R Z4552 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u52 Z1838 52),Z5152,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u49 Z2610 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3829,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4758,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5498 u126 126),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2859,Z7000,Z2859,Z2859⟩⟩,⟨⟨(R Z375 u40 40),(R Z4074 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4894,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2225,Z5609,Z2225,Z2225⟩,⟨(R u127 Z3163 127),(R (R (R (R Z7241 u18 18) u40 40) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u28 Z582 28),Z4377,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1527,(R (R Z5020 u76 76) u126 126),Z1527,Z1527⟩,⟨Z2367,Z5755,Z2367,Z2367⟩,⟨Z3395,Z7755,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4632,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1896,(R Z5175 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2719 49),Z6830,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,Z4814,Z1174,Z1174⟩,⟨Z2093,Z5532,Z2093,Z2093⟩,⟨(R u113 Z2947 113),Z7062,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z429,Z4136,Z429,Z429⟩,⟨(R Z1393 u95 95),(R Z4952 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2255,(R Z5649 u126 126),Z2255,Z2255⟩,⟨(R u63 Z3232 63),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4418 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2477 u47 47),Z5779,(R Z2477 u47 47),(R Z2477 u47 47)⟩,⟨Z3460,(R (R Z7821 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z4684,Z935,Z935⟩,⟨Z1929,(R Z5436 u106 106),Z1929,Z1929⟩,⟨Z2764,Z6891,Z2764,Z2764⟩⟩,⟨⟨Z275,Z3978,Z275,Z275⟩,⟨Z1261,Z4835,Z1261,Z1261⟩,⟨Z2142,(R Z5552 u106 106),Z2142,Z2142⟩,⟨(R Z2991 u60 60),Z7147,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z474,Z4172,Z474,Z474⟩,⟨Z1480,(R Z4976 u76 76),Z1480,Z1480⟩,⟨Z2327,(R Z5690 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3268 63),Z7296,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,Z4458,Z695,Z695⟩,⟨(R Z1759 u106 106),(R Z5101 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2526 113),Z5811,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R Z4737 u76 76),Z1063,Z1063⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨Z2806,(R (R Z6913 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z4020,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1291 28),Z4862,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2159,(R Z5576 u126 126),Z2159,Z2159⟩,⟨(R u127 Z3063 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4338,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u22 Z1505 22),(R Z5002 u76 76),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2351,(R Z5724 u126 126),Z2351,Z2351⟩,⟨Z3325,(R (R Z7617 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z715,(R Z4510 u126 126),Z715,Z715⟩,⟨Z1809,Z5128,Z1809,Z1809⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z5859 u126 126),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z4564 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1853,Z5157,Z1853,Z1853⟩,⟨(R u113 Z2635 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3837,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4764,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2022,Z5511,Z2022,Z2022⟩,⟨(R u88 Z2900 88),(R (R Z7020 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4084 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 Z1343 28),(R Z4902 u126 126),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2237 u111 111),(R Z5616 u126 126),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3175 u126 126),(R (R Z7247 u18 18) u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z619 15),Z4383,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5024 u76 76),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2378,(R Z5761 u106 106),Z2378,Z2378⟩,⟨Z3413,Z7764,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4640,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1901,Z5184,Z1901,Z1901⟩,⟨(R u113 Z2733 113),Z6844,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4818,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2121,Z5536,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z7097,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1406 28),(R (R Z4959 u76 76) u106 106),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2273,Z5655,Z2273,Z2273⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,Z4424,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5050 u76 76) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2493,(R Z5785 u126 126),Z2493,Z2493⟩,⟨Z3465,(R (R Z7828 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z949 84),Z4698,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1933,Z5443,Z1933,Z1933⟩,⟨(R u22 Z2769 22),Z6896,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z286,Z3994,Z286,Z286⟩,⟨Z1267,(R Z4842 u106 106),Z1267,Z1267⟩,⟨Z2146,(R Z5558 u126 126),Z2146,Z2146⟩,⟨Z3018,(R (R Z7157 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z480,(R Z4186 u126 126),Z480,Z480⟩,⟨Z1490,(R (R Z4984 u76 76) u106 106),Z1490,Z1490⟩,⟨Z2331,Z5708,Z2331,Z2331⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7356,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z703,Z4470,Z703,Z703⟩,⟨(R Z1763 u106 106),Z5106,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2530 113),(R Z5820 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R Z4741 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1967,(R Z5472 u126 126),Z1967,Z1967⟩,⟨(R u63 Z2815 63),(R (R Z6925 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1300 28),(R Z4867 u126 126),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2191,Z5581,Z2191,Z2191⟩,⟨(R u124 (R (R Z3119 u92 92) u116 116) 124),(R (R Z7196 u18 18) u82 82),(R u124 (R (R Z3119 u92 92) u116 116) 124),(R u124 (R (R Z3119 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4348,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1509 22),(R Z5006 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2355,(R Z5732 u106 106),Z2355,Z2355⟩,⟨Z3341,Z7693,Z3341,Z3341⟩⟩,⟨⟨Z719,Z4522,Z719,Z719⟩,⟨Z1814,(R Z5137 u126 126),Z1814,Z1814⟩,⟨(R u49 Z2549 49),(R Z5870 u126 126),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4580,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5161,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u52 (R Z2669 u20 20) 52) u60 60),(R (R Z6760 u18 18) u82 82),(R (R u52 (R Z2669 u20 20) 52) u60 60),(R (R u52 (R Z2669 u20 20) 52) u60 60)⟩⟩,⟨⟨(R Z189 u76 76),Z3848,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1158 88),Z4801,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5518,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u49 Z2920 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4100 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1367 u31 31),(R Z4911 u76 76),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2242,(R Z5624 u126 126),Z2242,Z2242⟩,⟨Z3195,(R (R Z7252 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z631 15),Z4400,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5033 u76 76),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R Z2396 u106 106),(R Z5768 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3432,(R (R Z7777 u40 40) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R Z4654 u106 106),Z811,Z811⟩,⟨Z1912,(R Z5191 u126 126),Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z249,Z3884,Z249,Z249⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4823,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5541 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2971,(R (R Z7130 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R Z4965 u76 76) u126 126),(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R u28 (R Z1420 u20 20) 28) u60 60)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5671 u126 126),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3250 127),(R (R Z7279 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z684,Z4440,Z684,Z684⟩,⟨Z1723,Z5088,Z1723,Z1723⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z5796 u106 106),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3505,Z7836,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u84 Z953 84),Z4710,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1943,Z5449,Z1943,Z1943⟩,⟨Z2782,(R (R Z6902 u18 18) u82 82),Z2782,Z2782⟩⟩,⟨⟨Z295,Z4002,Z295,Z295⟩,⟨Z1280,(R Z4852 u106 106),Z1280,Z1280⟩,⟨Z2150,Z5563,Z2150,Z2150⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7163,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z484,Z4318,Z484,Z484⟩,⟨(R Z1496 u95 95),(R (R Z4990 u76 76) u126 126),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2342 u111 111),Z5712,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3299 127),Z7413,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z707,Z4482,Z707,Z707⟩,⟨Z1788,Z5111,Z1788,Z1788⟩,⟨(R u113 Z2534 113),(R (R Z5842 u106 106) u126 126),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3561⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨Z1075,(R Z4745 u76 76),Z1075,Z1075⟩,⟨(R Z1971 u104 104),(R Z5480 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6964 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1313 u18 18),(R Z4875 u126 126),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2211 u47 47),(R Z5591 u106 106),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R (R Z3123 u92 92) u116 116) 124),(R (R Z7216 u18 18) u82 82),(R u124 (R (R Z3123 u92 92) u116 116) 124),(R u124 (R (R Z3123 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4356,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,(R (R Z5011 u76 76) u126 126),Z1513,Z1513⟩,⟨Z2359,(R (R Z5737 u106 106) u126 126),Z2359,Z2359⟩,⟨Z3357,(R (R Z7734 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z723,Z4532,Z723,Z723⟩,⟨(R u52 Z1821 52),(R Z5141 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6721,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4622 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R Z5171 u126 126),Z1871,Z1871⟩,⟨(R (R u52 (R Z2673 u20 20) 52) u60 60),Z6783,(R (R u52 (R Z2673 u20 20) 52) u60 60),(R (R u52 (R Z2673 u20 20) 52) u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),Z4809,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2086,(R Z5525 u106 106),Z2086,Z2086⟩,⟨Z2935,(R (R Z7049 u18 18) u82 82),Z2935,Z2935⟩⟩,⟨⟨Z406,(R (R Z4120 u76 76) u126 126),Z406,Z406⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4916 u76 76),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2247,(R (R Z5637 u106 106) u126 126),Z2247,Z2247⟩,⟨Z3200,(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z4408,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1647 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R Z5773 u106 106) u126 126),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3452,(R (R Z7799 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4662 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,Z5427,Z1920,Z1920⟩,⟨Z2755,(R (R Z6868 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z262,Z3930,Z262,Z262⟩,⟨Z1241,Z4829,Z1241,Z1241⟩,⟨Z2138,Z5546,Z2138,Z2138⟩,⟨(R Z2987 u60 60),Z7136,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z463,(R Z4162 u106 106),Z463,Z463⟩,⟨(R Z1470 u31 31),(R (R Z4972 u76 76) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2304,(R Z5686 u126 126),Z2304,Z2304⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7286 u18 18) u82 82),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z691,Z4448,Z691,Z691⟩,⟨Z1736,Z5093,Z1736,Z1736⟩,⟨(R u49 Z2515 49),(R (R Z5801 u106 106) u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z4726 u126 126),Z1023,Z1023⟩,⟨Z1949,Z5455,Z1949,Z1949⟩,⟨(R Z2802 u86 86),(R (R Z6908 u18 18) u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z299 u86 86),Z4010,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1286,(R Z4858 u126 126),Z1286,Z1286⟩,⟨Z2154,(R Z5568 u106 106),Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4326,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1501,(R (R Z4995 u76 76) u106 106),Z1501,Z1501⟩,⟨(R Z2347 u111 111),(R Z5718 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3319,(R (R Z7446 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z711,Z4498,Z711,Z711⟩,⟨Z1798,Z5118,Z1798,Z1798⟩,⟨(R u113 Z2538 113),(R Z5847 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3586⟩⟩,⟨⟨⟨Z154,Z3813,Z154,Z154⟩,⟨(R u22 Z1096 22),(R (R Z4750 u76 76) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1975,(R Z5490 u106 106),Z1975,Z1975⟩,⟨(R u127 Z2849 127),Z6990,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,(R Z4052 u76 76),Z349,Z349⟩,⟨Z1333,(R Z4885 u106 106),Z1333,Z1333⟩,⟨Z2218,Z5604,Z2218,Z2218⟩,⟨(R u63 Z3128 63),(R (R Z7223 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4368 u126 126),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u22 Z1517 22),(R Z5015 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2363,(R Z5749 u126 126),Z2363,Z2363⟩,⟨Z3380,(R (R Z7750 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4540,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u52 Z1828 52),(R Z5147 u126 126),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6738,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4554,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1840 u40 40),Z5153,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2632 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3830,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z4759,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2015,Z5503,Z2015,Z2015⟩,⟨(R u52 Z2870 52),(R (R Z7002 u40 40) u104 104),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4076 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1339 u82 82),(R Z4897 u126 126),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2229,(R Z5610 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R (R Z7243 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u28 Z585 28),Z4378,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1529,(R Z5021 u76 76),Z1529,Z1529⟩,⟨Z2368,Z5757,Z2368,Z2368⟩,⟨Z3397,Z7758,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4634,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,(R (R Z5177 u106 106) u126 126),Z1897,Z1897⟩,⟨(R u113 Z2727 113),Z6839,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1181 u95 95),Z4815,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2102,Z5533,Z2102,Z2102⟩,⟨(R u113 Z2952 113),Z7067,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1395 28),(R Z4954 u76 76),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2257,(R Z5651 u126 126),Z2257,Z2257⟩,⟨(R u63 Z3233 63),(R (R Z7268 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4419 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5046 u76 76) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2478 u40 40) u47 47),Z5780,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3462,(R (R Z7822 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R Z4692 u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1930,Z5439,Z1930,Z1930⟩,⟨(R u22 Z2766 22),Z6892,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z277,Z3980,Z277,Z277⟩,⟨Z1262,(R Z4837 u126 126),Z1262,Z1262⟩,⟨Z2143,Z5553,Z2143,Z2143⟩,⟨(R u124 Z2995 124),(R (R Z7152 u40 40) u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z475,Z4174,Z475,Z475⟩,⟨Z1481,(R (R Z4978 u76 76) u126 126),Z1481,Z1481⟩,⟨Z2328,(R (R Z5692 u106 106) u126 126),Z2328,Z2328⟩,⟨(R u63 Z3272 63),Z7297,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z696,Z4460,Z696,Z696⟩,⟨(R Z1760 u106 106),Z5103,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2527 113),(R Z5813 u126 126),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R Z4738 u76 76),Z1064,Z1064⟩,⟨Z1958,(R Z5466 u106 106),Z1958,Z1958⟩,⟨(R u63 Z2808 63),(R (R Z6915 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4022 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1292 28),Z4863,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2160,Z5577,Z2160,Z2160⟩,⟨(R u124 Z3100 124),(R (R Z7192 u18 18) u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4340,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1506,(R Z5003 u76 76),Z1506,Z1506⟩,⟨Z2352,(R Z5725 u106 106),Z2352,Z2352⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩,⟨⟨Z716,Z4514,Z716,Z716⟩,⟨Z1810,Z5129,Z1810,Z1810⟩,⟨(R u52 (R u49 Z2544 49) 52),Z5863,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4568,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1859,(R Z5158 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2636 113),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3842,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4765,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5512,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7026,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4092 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1355,(R Z4906 u76 76),Z1355,Z1355⟩,⟨(R Z2238 u111 111),(R Z5618 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3182,(R (R Z7249 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),Z4384,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u126 126),(R Z5025 u76 76),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨Z2383,Z5763,Z2383,Z2383⟩,⟨Z3417,Z7765,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R Z4646 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1905,(R Z5186 u126 126),Z1905,Z1905⟩,⟨(R u113 Z2738 113),Z6847,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1217 88),(R Z4819 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2122,Z5537,Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z7101,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z4961 u76 76),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u124 Z2274 124),(R Z5662 u126 126),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z676,Z4426,Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5051 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2501 u104 104) u111 111),(R Z5787 u126 126),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3467,(R (R Z7829 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z4700,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1934,Z5444,Z1934,Z1934⟩,⟨(R u22 Z2771 22),Z6899,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z288,Z3996,Z288,Z288⟩,⟨Z1268,Z4846,Z1268,Z1268⟩,⟨Z2147,(R Z5559 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3030 63),Z7158,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z481,(R Z4188 u126 126),Z481,Z481⟩,⟨Z1491,(R Z4985 u76 76),Z1491,Z1491⟩,⟨Z2338,Z5709,Z2338,Z2338⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7361,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z704,Z4472,Z704,Z704⟩,⟨Z1765,Z5107,Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R (R Z5822 u106 106) u126 126),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z4742 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1968,(R Z5474 u106 106),Z1968,Z1968⟩,⟨(R u63 Z2826 63),Z6930,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 Z1301 28),(R Z4869 u106 106),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2197,(R Z5583 u126 126),Z2197,Z2197⟩,⟨(R u124 (R Z3120 u92 92) 124),(R (R Z7197 u18 18) u82 82),(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4350,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R Z5007 u76 76),Z1510,Z1510⟩,⟨Z2356,(R Z5733 u106 106),Z2356,Z2356⟩,⟨Z3351,(R (R Z7714 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z720,Z4524,Z720,Z720⟩,⟨Z1815,Z5138,Z1815,Z1815⟩,⟨(R u113 Z2572 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3666,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u15 Z761 15),(R Z4588 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1868 u116 116),Z5162,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 (R Z2670 u20 20) 52),(R (R Z6762 u18 18) u82 82),(R u52 (R Z2670 u20 20) 52),(R u52 (R Z2670 u20 20) 52)⟩⟩,⟨⟨Z194,Z3849,Z194,Z194⟩,⟨(R u88 Z1159 88),Z4803,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2029 u111 111),(R Z5520 u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2921 49),(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4108 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1381,(R Z4912 u76 76),Z1381,Z1381⟩,⟨Z2243,(R Z5632 u106 106),Z2243,Z2243⟩,⟨Z3197,(R (R Z7253 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4402,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R (R Z5035 u76 76) u126 126),Z1606,Z1606⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z5769 u106 106),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3434,(R (R Z7778 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4656 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,Z5420,Z1913,Z1913⟩,⟨(R u113 Z2745 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3885,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4825 u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),Z5542,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2972,Z7131,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z452 65),Z4154,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z4968 u76 76),Z1447,Z1447⟩,⟨Z2295,(R Z5673 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R Z4442 u106 106),Z688,Z688⟩,⟨Z1733,Z5090,Z1733,Z1733⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z5797 u106 106),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3506,Z7839,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,Z4712,Z969,Z969⟩,⟨Z1944,Z5450,Z1944,Z1944⟩,⟨Z2791,(R (R Z6904 u18 18) u82 82),Z2791,Z2791⟩⟩,⟨⟨(R Z296 u86 86),Z4004,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1282,Z4854,Z1282,Z1282⟩,⟨Z2151,(R Z5565 u126 126),Z2151,Z2151⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7169,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z485,Z4320,Z485,Z485⟩,⟨(R Z1497 u95 95),(R Z4991 u76 76),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2343 u111 111),Z5713,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3300 127),Z7414,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z708,Z4484,Z708,Z708⟩,⟨Z1789,Z5112,Z1789,Z1789⟩,⟨(R u113 Z2535 113),(R Z5843 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u22 Z1084 22),(R Z4746 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1972 u104 104),(R Z5481 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2841 127),Z6969,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4040,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1320,(R Z4876 u106 106),Z1320,Z1320⟩,⟨(R Z2212 u47 47),Z5598,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3124,(R (R Z7218 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4358,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1514 22),(R Z5012 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2360,Z5739,Z2360,Z2360⟩,⟨Z3359,(R (R Z7741 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),Z4534,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,Z5142,Z1822,Z1822⟩,⟨Z2594,Z6722,Z2594,Z2594⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4624 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1873,(R Z5172 u106 106),Z1873,Z1873⟩,⟨Z2700,(R (R Z6786 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z4810,Z1167,Z1167⟩,⟨Z2087,Z5528,Z2087,Z2087⟩,⟨(R u113 Z2940 113),(R (R Z7051 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4917 u76 76),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2249,Z5640,Z2249,Z2249⟩,⟨Z3201,(R (R Z7259 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4410,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z5039 u76 76) u106 106),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨Z2454,Z5775,Z2454,Z2454⟩,⟨Z3455,(R (R Z7801 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4670 u106 106) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,Z5428,Z1922,Z1922⟩,⟨Z2756,Z6870,Z2756,Z2756⟩⟩,⟨⟨(R u22 Z263 22),Z3963,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1254,(R Z4831 u106 106),Z1254,Z1254⟩,⟨Z2139,Z5547,Z2139,Z2139⟩,⟨(R Z2988 u60 60),(R (R Z7138 u40 40) u104 104),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z465,(R Z4164 u106 106),Z465,Z465⟩,⟨(R Z1471 u31 31),(R Z4973 u76 76),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2318 u47 47),(R Z5687 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3264,(R (R Z7288 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z692,Z4450,Z692,Z692⟩,⟨Z1737,(R Z5095 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2518 49),Z5803,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u22 Z1025 22),(R Z4728 u126 126),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1950 u40 40),(R Z5457 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,⟨Z1287,Z4859,Z1287,Z1287⟩,⟨Z2155,(R Z5569 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R (R Z7183 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4328,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u22 Z1502 22),(R Z4998 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2348,Z5719,Z2348,Z2348⟩,⟨Z3320,(R (R Z7454 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z712,Z4500,Z712,Z712⟩,⟨Z1799,(R Z5120 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2540 113),(R (R Z5849 u106 106) u126 126),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3587⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),Z4753,(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R Z1976 u104 104),(R Z5491 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2850 127),Z6992,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,(R Z4062 u76 76),Z353,Z353⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4886 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2219,Z5605,Z2219,Z2219⟩,⟨(R u63 Z3137 63),(R (R Z7225 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u28 Z573 28),Z4372,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u22 Z1518 22),(R Z5016 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2364,(R Z5751 u126 126),Z2364,Z2364⟩,⟨Z3392,(R (R Z7752 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),Z4542,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u52 Z1832 52),Z5148,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6742,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4558,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1846,Z5154,Z1846,Z1846⟩,⟨(R u113 Z2633 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3831,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1129,(R Z4761 u106 106),Z1129,Z1129⟩,⟨Z2016,(R Z5505 u126 126),Z2016,Z2016⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7009 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4078 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4898,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2230,Z5611,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z587,Z4379,Z587,Z587⟩,⟨Z1532,(R (R Z5022 u76 76) u106 106),Z1532,Z1532⟩,⟨Z2373,Z5758,Z2373,Z2373⟩,⟨Z3399,Z7759,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4636,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1899,Z5179,Z1899,Z1899⟩,⟨(R u113 Z2731 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4816,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2105,Z5534,Z2105,Z2105⟩,⟨(R u113 Z2953 113),Z7069,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1397 28),(R Z4957 u76 76),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2260,Z5653,Z2260,Z2260⟩,⟨(R u63 Z3237 63),(R (R Z7270 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4420 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2479 u40 40) u47 47),(R Z5782 u126 126),(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,⟨Z3463,(R (R Z7823 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),Z4694,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z5440,Z1931,Z1931⟩,⟨Z2767,(R (R Z6894 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨Z282,Z3990,Z282,Z282⟩,⟨Z1264,Z4838,Z1264,Z1264⟩,⟨Z2144,Z5555,Z2144,Z2144⟩,⟨(R u124 Z3006 124),(R (R Z7153 u40 40) u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z476,Z4176,Z476,Z476⟩,⟨Z1482,(R Z4981 u76 76),Z1482,Z1482⟩,⟨Z2329,Z5699,Z2329,Z2329⟩,⟨(R u63 Z3273 63),Z7298,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,(R Z4466 u126 126),Z697,Z697⟩,⟨Z1761,Z5104,Z1761,Z1761⟩,⟨(R u113 Z2528 113),(R Z5815 u126 126),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,(R Z4739 u76 76),Z1065,Z1065⟩,⟨Z1959,Z5469,Z1959,Z1959⟩,⟨(R u63 Z2811 63),(R (R Z6916 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4024 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1294,Z4864,Z1294,Z1294⟩,⟨Z2162,Z5578,Z2162,Z2162⟩,⟨(R u124 Z3109 124),(R (R Z7193 u18 18) u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z512,(R Z4342 u106 106),Z512,Z512⟩,⟨Z1507,(R Z5004 u76 76),Z1507,Z1507⟩,⟨Z2353,Z5728,Z2353,Z2353⟩,⟨Z3327,Z7688,Z3327,Z3327⟩⟩,⟨⟨Z717,Z4516,Z717,Z717⟩,⟨Z1812,(R Z5131 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2546 49),(R Z5865 u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z758,Z4572,Z758,Z758⟩,⟨(R (R Z1865 u104 104) u116 116),Z5159,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2645 u116 116),(R (R Z6758 u18 18) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u84 Z183 84),Z3843,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4767 u126 126),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5514 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2912,(R (R Z7037 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4096 u76 76) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1357,(R Z4907 u76 76),Z1357,Z1357⟩,⟨(R Z2240 u111 111),Z5619,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3188,(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),Z4388,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5026 u76 76),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2389,Z5764,Z2389,Z2389⟩,⟨Z3418,(R (R Z7769 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),(R Z4648 u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1906,Z5187,Z1906,Z1906⟩,⟨(R u113 Z2739 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4820,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2130 u106 106),Z5538,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,Z7106,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u60 60),(R Z4962 u76 76),(R (R u28 (R Z1416 u20 20) 28) u60 60),(R (R u28 (R Z1416 u20 20) 28) u60 60)⟩,⟨(R u124 Z2276 124),(R Z5665 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z678,Z4428,Z678,Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5053 u76 76) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z5789 u106 106),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3498,(R (R Z7832 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z951 84),(R Z4706 u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1941,Z5445,Z1941,Z1941⟩,⟨(R u22 Z2773 22),Z6900,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z291,Z3998,Z291,Z291⟩,⟨Z1273,(R Z4848 u126 126),Z1273,Z1273⟩,⟨Z2148,Z5561,Z2148,Z2148⟩,⟨(R u63 Z3037 63),Z7159,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z482,Z4314,Z482,Z482⟩,⟨(R Z1494 u95 95),(R Z4987 u76 76),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2339,(R Z5710 u106 106),Z2339,Z2339⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7387,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z705,Z4476,Z705,Z705⟩,⟨Z1770,(R Z5108 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2532 113),(R Z5839 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R Z4743 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1969,Z5477,Z1969,Z1969⟩,⟨(R u127 Z2834 127),Z6933,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4034,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 Z1304 28),Z4870,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2198,(R Z5585 u126 126),Z2198,Z2198⟩,⟨(R u124 (R (R Z3121 u92 92) u116 116) 124),(R (R Z7198 u18 18) u82 82),(R u124 (R (R Z3121 u92 92) u116 116) 124),(R u124 (R (R Z3121 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4352,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1511 22),(R Z5008 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2357,(R Z5734 u106 106),Z2357,Z2357⟩,⟨Z3352,(R (R Z7716 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z721,(R Z4526 u106 106),Z721,Z721⟩,⟨Z1817,Z5139,Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z6715,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4610,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5164 u126 126),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u52 (R Z2671 u20 20) 52) u60 60),Z6764,(R (R u52 (R Z2671 u20 20) 52) u60 60),(R (R u52 (R Z2671 u20 20) 52) u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),Z4804,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z5521,Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4112 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1382,(R (R Z4914 u76 76) u106 106),Z1382,Z1382⟩,⟨Z2244,(R Z5634 u106 106),Z2244,Z2244⟩,⟨Z3198,(R (R Z7255 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4404,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z5036 u76 76) u106 106),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R Z2398 u126 126),(R Z5770 u106 106),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3436,(R (R Z7781 u40 40) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4658 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,Z5422,Z1918,Z1918⟩,⟨Z2750,(R (R Z6865 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,⟨Z1235,Z4827,Z1235,Z1235⟩,⟨Z2135,Z5543,Z2135,Z2135⟩,⟨Z2984,Z7132,Z2984,Z2984⟩⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,⟨Z1452,(R Z4969 u76 76),Z1452,Z1452⟩,⟨Z2300,Z5677,Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R Z4444 u106 106),Z689,Z689⟩,⟨Z1734,Z5091,Z1734,Z1734⟩,⟨(R u49 Z2509 49),(R Z5798 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3521,Z7845,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4718 u126 126),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1945 u40 40),Z5451,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2800 u126 126),(R (R Z6906 u18 18) u82 82),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R Z297 u86 86),Z4006,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1283,Z4855,Z1283,Z1283⟩,⟨Z2152,(R Z5566 u106 106),Z2152,Z2152⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7173 u18 18) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z491,Z4322,Z491,Z491⟩,⟨(R Z1499 u95 95),(R Z4992 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2344 u111 111),Z5714,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3317,(R (R Z7437 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z709,Z4492,Z709,Z709⟩,⟨Z1796,(R Z5114 u126 126),Z1796,Z1796⟩,⟨(R u113 Z2536 113),(R Z5844 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3575⟩⟩,⟨⟨⟨Z146,Z3810,Z146,Z146⟩,⟨(R u22 Z1085 22),(R Z4747 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1973 u104 104),(R Z5488 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2846 127),Z6970,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4046 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1321,(R Z4882 u126 126),Z1321,Z1321⟩,⟨(R Z2214 u47 47),Z5599,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3125 63),(R (R Z7219 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1515 22),(R Z5013 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2361,Z5743,Z2361,Z2361⟩,⟨Z3372,(R (R Z7748 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),Z4536,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u52 Z1826 52),Z5144,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 (R u49 Z2595 49) 52),(R (R Z6724 u40 40) u104 104),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4628,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,(R Z5173 u106 106),Z1886,Z1886⟩,⟨(R u49 Z2706 49),Z6791,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,(R Z4812 u126 126),Z1168,Z1168⟩,⟨Z2089,Z5529,Z2089,Z2089⟩,⟨(R u113 Z2943 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4918 u76 76),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2251,(R Z5642 u126 126),Z2251,Z2251⟩,⟨Z3202,(R (R Z7260 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z656 79),Z4412,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1659,Z1659⟩,⟨(R (R Z2475 u40 40) u47 47),Z5776,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,⟨Z3456,(R (R Z7818 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4672 u106 106) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R Z5430 u126 126),Z1923,Z1923⟩,⟨(R u22 Z2757 22),Z6873,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u22 Z267 22),(R Z3974 u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1259,Z4832,Z1259,Z1259⟩,⟨Z2140,Z5548,Z2140,Z2140⟩,⟨(R Z2989 u60 60),Z7139,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z471,Z4168,Z471,Z471⟩,⟨Z1478,(R Z4974 u76 76),Z1478,Z1478⟩,⟨(R Z2319 u47 47),(R Z5688 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3266 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,Z4452,Z693,Z693⟩,⟨Z1750,Z5098,Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z5807,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R Z4733 u76 76),Z1037,Z1037⟩,⟨Z1955,Z5460,Z1955,Z1955⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R Z6911 u18 18) u82 82),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u15 Z302 15),Z4014,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1288,Z4860,Z1288,Z1288⟩,⟨Z2156,(R (R Z5571 u106 106) u126 126),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4332,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1503,(R Z4999 u76 76),Z1503,Z1503⟩,⟨Z2349,Z5721,Z2349,Z2349⟩,⟨Z3321,(R (R Z7470 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z713,Z4502,Z713,Z713⟩,⟨Z1800,(R Z5126 u126 126),Z1800,Z1800⟩,⟨Z2541,(R (R Z5851 u106 106) u126 126),Z2541,Z2541⟩,Z3589⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z4754,(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z1977,(R (R Z5493 u106 106) u126 126),Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,(R Z4064 u76 76),Z354,Z354⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z4888 u106 106) u126 126),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2223,(R Z5607 u126 126),Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u28 Z579 28),Z4374,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1519,(R Z5017 u76 76),Z1519,Z1519⟩,⟨Z2365,Z5753,Z2365,Z2365⟩,⟨Z3393,(R (R Z7753 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4544,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1833,Z5149,Z1833,Z1833⟩,⟨(R u49 Z2608 49),Z6744,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32360 ok32360)
