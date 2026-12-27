import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s28870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658325016) (lf 7748569363040101335100) (lf 57349)) (node (lf 31338833174537) (lf 7822203205952626606120) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 111057050353700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582645) (lf 936825695555420172) (lf 16980582645) (lf 16980582645))) (node (node (lf 9740205152083657170948) (lf 1008913530592428078) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16443220147) (lf 8265096203806836424750) (lf 16443220147) (lf 16443220147)) (node (lf 67626072694859) (lf 115461539381304) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105000128700) (lf 9003056024455457079316) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10182981046450943836164) (lf 1135024766928781398) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8657510449) (lf 1135030259721961544) (lf 8657510449) (lf 8657510449)) (node (lf 8929278100447367282850) (lf 630578717038575624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 91266713321510) (lf 3440925) (lf 3440925))) (node (node (lf 221207) (lf 1080983764853276696) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 1098983321566609416) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194667) (lf 8560172030501967134728) (lf 7584194667) (lf 7584194667)) (node (lf 3277139) (lf 945866977925742640) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1204363) (lf 136350381572120) (lf 7748569367438147846212) (lf 1204363)) (node (lf 15570641062) (lf 9150422822457658785832) (lf 15570641062) (lf 15570641062)) (node (lf 8929188018558074372242) (lf 945860936248999974) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 7748380189865518874644) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 1080963977066709046) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 1135007169977581622) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6107602973) (lf 945863686705791044) (lf 6107602973) (lf 6107602973)) (node (lf 2056431) (lf 114354578391076) (lf 2056431) (lf 2056431))) (node (node (lf 12282159239) (lf 819740897712504856) (lf 12282159239) (lf 12282159239)) (node (lf 55531042054213) (lf 8855419056655101018196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 7453151213295266594824) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 909820588183650346) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627507527822) (lf 8855193845887406506012) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 663621) (lf 1004413776973873164) (lf 663621) (lf 663621)) (node (lf 16040911023) (lf 666609713080860684) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 7674728338052042227762) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630814725) (lf 1080953531236483100) (lf 9003056051943247773766) (lf 4630814725)) (node (lf 12684976269) (lf 8265096200508301541416) (lf 12684976269) (lf 12684976269)) (node (lf 14295916693) (lf 107764957872176) (lf 14295916693) (lf 14295916693)) (node (lf 16712130805) (lf 909808493555810324) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892968591) (lf 117660831105096) (lf 13892968591) (lf 13892968591)) (node (lf 11585104750433446281258) (lf 9298276005921082507318) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 778331) (lf 108858899685446) (lf 778331) (lf 778331)) (node (lf 1056881) (lf 891820483057057828) (lf 1056881) (lf 1056881))) (node (node (lf 3959644171) (lf 1008898681950502936) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821732469624815622) (lf 9150666047623862812768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 8560036922513145774088) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 8560199070791429079082) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 9297978754052024352796) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 105013292957716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 76973061996556) (lf 140753663541480) (lf 140753663541480)) (node (lf 3506545) (lf 909834881834975288) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13355786375) (lf 1008898686447255592) (lf 1044950569519480914) (lf 13355786375)) (node (lf 1071961176664227982) (lf 9298239969427482083368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650899) (lf 891817741525762098) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 9002893894868871446548) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 1080977173353726030) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860061) (lf 1080977167783411784) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 114356457824336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 114356457701412) (lf 3178761) (lf 3178761))) (node (node (lf 85835946946058649289785356) (lf 1116992771199516696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 44535120437257) (lf 105012487651336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621465828) (lf 9002812823478508863496) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227975) (lf 1044938474622779440) (lf 3227975) (lf 3227975))) (node (node (lf 127005875314855) (lf 8855392004271011168284) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434569) (lf 105013293449236) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 76973062160396) (lf 16846315699) (lf 16846315699)) (node (lf 3391869) (lf 945870276460675128) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155655) (lf 107214597963800) (lf 945859283089244220) (lf 155655)) (node (lf 26940786647049) (lf 9297942731852075089960) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438020456222074355730) (lf 127556167467044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 1044912086612508684) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885787659) (lf 1116999921649516590) (lf 2885787659) (lf 2885787659)) (node (lf 16376103090) (lf 8855446057362144362542) (lf 16376103090) (lf 16376103090)) (node (lf 138003407790235) (lf 134153237332024) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 882796790993436708) (lf 1056863) (lf 1056863))) (node (node (lf 10537312389) (lf 1135026965952036954) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 8855392031758801862734) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 7305541231908302716936) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 9002893904764476096550) (lf 3522847) (lf 3522847))) (node (node (lf 10551960966120767406094) (lf 1135030259721961496) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053962173196812426) (lf 105012755988492) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 8560181037701221892104) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 945870276460675120) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 783715955829489692) (lf 8560235113882099269700) (lf 1597587)) (node (lf 15570641032) (lf 963862685005971496) (lf 15570641032) (lf 15570641032)) (node (lf 5704933445) (lf 1098983323579875366) (lf 5704933445) (lf 5704933445)) (node (lf 16577781975) (lf 7453250299084138692628) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155211) (lf 1135014320695902262) (lf 1155211) (lf 1155211)) (node (lf 3825655833) (lf 8265096208204882935862) (lf 3825655833) (lf 3825655833)) (node (lf 794709) (lf 107764958199876) (lf 794709) (lf 794709)) (node (lf 1958111) (lf 1098976173398310948) (lf 1958111) (lf 1958111))) (node (node (lf 31337759301641) (lf 1008892084880637976) (lf 31337759301641) (lf 31337759301641)) (node (lf 116561454579844) (lf 9150666041026793046100) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040927463) (lf 747672307484622856) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 909820588183715882) (lf 3506479) (lf 3506479))) (node (node (lf 270361) (lf 783712101901647900) (lf 270361) (lf 270361)) (node (lf 663565) (lf 945832893937762316) (lf 663565) (lf 663565)) (node (lf 62129856913457) (lf 7453151215494289850380) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342691) (lf 7748569357542543196210) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10000375941) (lf 1135014318951071772) (lf 9002947967751213940810) (lf 10000375941)) (node (lf 1540236) (lf 8043744278822639026216) (lf 1540236) (lf 1540236)) (node (lf 16443416773) (lf 114362027737136) (lf 16443416773) (lf 16443416773)) (node (lf 16712114409) (lf 81371108671508) (lf 16712114409) (lf 16712114409))) (node (node (lf 10805682313) (lf 131952334995528) (lf 10805682313) (lf 10805682313)) (node (lf 103916399648923) (lf 8855392020763685584954) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 945866985240674378) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 1044942872669356068) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 819750793317302296) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 105012756471820) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129453998121) (lf 7453250292487068925960) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 9002947950159027896362) (lf 3440961) (lf 3440961))) (node (node (lf 10773348921001831055364) (lf 927827290380369948) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967751) (lf 882810540257738772) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663492304) (lf 76969572433932) (lf 140753663492304) (lf 140753663492304)) (node (lf 3277173) (lf 107759387836472) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355901063) (lf 1116999921246863400) (lf 13355901063) (lf 13355901063)) (node (lf 1369155862660497448) (lf 9150422825756193669166) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 118211661586583) (lf 945860937054306354) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 7674755343157132083220) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 963886881576763476) (lf 10403094675) (lf 10403094675)) (node (lf 16980091067) (lf 1080980466318344264) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 1044950575089516626) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 127550597431332) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 123151745351704) (lf 88521223348365) (lf 88521223348365)) (node (lf 12101424440460528091144) (lf 74773166489608) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1117024664621449384) (lf 909801896486043656) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424585) (lf 936856480001851440) (lf 3424585) (lf 3424585))) (node (node (lf 8486322024707362447522) (lf 8265123215508996046876) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7584096337) (lf 105014769303588) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187077582389332) (lf 7674728317161321299980) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3408255) (lf 1044950569250865208) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 116561319460888) (lf 7674737355146901635140) (lf 1138821)) (node (lf 57727112224777) (lf 7822239234749645635624) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361361107) (lf 134153237332004) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147495) (lf 882786895388770324) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403029131) (lf 927841589735833654) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 9298276001523035996206) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 105015977803836) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 974943) (lf 91266713174052) (lf 974943) (lf 974943))) (node (node (lf 954848892909928580) (lf 1117015865977405536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 680003) (lf 8855446074954330406990) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 630578721870413832) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 909818391442309158) (lf 3260709) (lf 3260709))) (node (node (lf 1564833) (lf 6420223628153316507676) (lf 1564833) (lf 1564833)) (node (lf 7315529803) (lf 105012756152332) (lf 7315529803) (lf 7315529803)) (node (lf 7449731119) (lf 8560199052099731406856) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 115455969345584) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 878304192388087836) (lf 1098986069003436100) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 1116985074618269736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 46734814781461) (lf 909832139498405930) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 882786895388868628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1171471) (lf 981891933633462330) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 8265105215404137693238) (lf 3825541145) (lf 3825541145)) (node (lf 794653) (lf 1098986069003329604) (lf 794653) (lf 794653)) (node (lf 8658067577) (lf 111055640920100) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598996) (lf 783718697226534936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 891787497707962376) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 7453367404769078444074) (lf 3195187) (lf 3195187))) (node (node (lf 15100813469) (lf 9150368772665060474908) (lf 15100813469) (lf 15100813469)) (node (lf 7315431437) (lf 76973062479884) (lf 7315431437) (lf 7315431437)) (node (lf 62129454063665) (lf 9002677717688710758412) (lf 62129454063665) (lf 62129454063665)) (node (lf 3342697) (lf 1098976173398786098) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1105927) (lf 878304193193394216) (lf 9003056054142271029322) (lf 1105927)) (node (lf 11142328842871013457934) (lf 9298122875837170237480) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1098995421161226388) (lf 12818677808) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615707) (lf 7453331363877431509012) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970460827784) (lf 138549404860488) (lf 87970460827784) (lf 87970460827784)) (node (lf 7010609527555859234970) (lf 9150566947541339553850) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450596896) (lf 111057922941002) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1157563659344281824) (lf 1044943972181000228) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12550627467) (lf 1116988373152940056) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 630578720997998600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 882780298319101960) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 108856349229104) (lf 3547567) (lf 3547567))) (node (node (lf 88858040197222780681601030) (lf 1080949679992668188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297806) (lf 909832138022010900) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 1044912086343614476) (lf 7718199347) (lf 7718199347)) (node (lf 3375481) (lf 945864778902454328) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666164743) (lf 878304193596047406) (lf 22541666164743) (lf 22541666164743)) (node (lf 12282388627) (lf 1008901980485648430) (lf 12282388627) (lf 12282388627)) (node (lf 16711950551) (lf 1098983324385181746) (lf 16711950551) (lf 16711950551)) (node (lf 8389566525) (lf 7748569341049868779540) (lf 8389566525) (lf 8389566525))) (node (node (lf 14161207443) (lf 1080980471888609364) (lf 14161207443) (lf 14161207443)) (node (lf 1548445) (lf 1008923970718318664) (lf 1548445) (lf 1548445)) (node (lf 1892547) (lf 1098993770618060882) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 91263223595046) (lf 3293461) (lf 3293461))) (node (node (lf 6936696433977169445004) (lf 1008919572671741976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6107553867) (lf 891817738707189768) (lf 6107553867) (lf 6107553867)) (node (lf 7449960523) (lf 74774038904840) (lf 7449960523) (lf 7449960523)) (node (lf 3359055) (lf 1098986069003108400) (lf 3359055) (lf 3359055))) (node (node (lf 1384489) (lf 9150593952646429409308) (lf 1384489) (lf 1384489)) (node (lf 15101206735) (lf 12818251812) (lf 15101206735) (lf 15101206735)) (node (lf 13724936103172250566740) (lf 8560181039900245147660) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 107214061027363) (lf 134148204101688) (lf 107214061027363) (lf 107214061027363))))) (node (node (node (node (lf 1138823) (lf 123156241842200) (lf 9002902928456405270596) (lf 1138823)) (node (lf 57728185999369) (lf 9150404808059149271080) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953375891) (lf 105014500982822) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798679) (lf 1044916484390027284) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476885643) (lf 981884785264377910) (lf 11476885643) (lf 11476885643)) (node (lf 11437512781245968597014) (lf 963870381587365942) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8389402715) (lf 909834889686761540) (lf 8389402715) (lf 8389402715)) (node (lf 2105583) (lf 3758489636) (lf 2105583) (lf 2105583))) (node (node (lf 5838675991) (lf 1135039058432458864) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 9298239990318203011150) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 6567707497755597504520) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 9002947947960004640806) (lf 3211559) (lf 3211559))) (node (node (lf 1826971) (lf 7822176177757792567324) (lf 1826971) (lf 1826971)) (node (lf 5033730061) (lf 1004410478438940684) (lf 5033730061) (lf 5033730061)) (node (lf 16175194287) (lf 945830695786921992) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 134148204101680) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483134469) (lf 963877533110681628) (lf 936857581392625734) (lf 2483134469)) (node (lf 12550758539) (lf 8265069178910537269288) (lf 12550758539) (lf 12550758539)) (node (lf 7852433429) (lf 1098983323848310826) (lf 7852433429) (lf 7852433429)) (node (lf 13872496543863466164280) (lf 1098959680723877908) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1433743) (lf 113260637044808) (lf 1433743) (lf 1433743)) (node (lf 1531963) (lf 9150593966940080570422) (lf 1531963) (lf 1531963)) (node (lf 8389304349) (lf 945864779774967878) (lf 8389304349) (lf 8389304349)) (node (lf 8658034801) (lf 7248216100) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269787) (lf 927833887449874456) (lf 1269787) (lf 1269787)) (node (lf 56630687883271) (lf 9150593986731289870426) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 74774038741000) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 8560181056392919564330) (lf 3506487) (lf 3506487))) (node (node (lf 352291) (lf 7822239228152575868956) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 105013292859412) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991730552880) (lf 882782497342259212) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375473) (lf 936852081955274808) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4765048839) (lf 927848736896958504) (lf 9002956978249003581520) (lf 4765048839)) (node (lf 131403384971431) (lf 8855446054063609479208) (lf 131403384971431) (lf 131403384971431)) (node (lf 12617996332616565440534) (lf 105015306289202) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599019) (lf 7305793440084505690132) (lf 16980599019) (lf 16980599019))) (node (node (lf 114359947870344) (lf 981897981551394894) (lf 114359947870344) (lf 114359947870344)) (node (lf 9224227823600260169882) (lf 954876376337989704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 945870283775557712) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 111057922768932) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 954863182198259736) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 74773166325768) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 1044909887320358920) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293509) (lf 127550328602672) (lf 3293509) (lf 3293509))) (node (node (lf 100617059377319) (lf 8855364982673246896156) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465225) (lf 945860935041040404) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 891789696731381772) (lf 16443662515) (lf 16443662515)) (node (lf 3506553) (lf 936859778536783928) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740061028098481635332) (lf 954870335063883822) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133602945163411) (lf 7822347324439237607470) (lf 133602945163411) (lf 133602945163411)) (node (lf 16644833494) (lf 108864469516344) (lf 16644833494) (lf 16644833494)) (node (lf 140754468946164) (lf 8560235087493820203028) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7748434236364146507923) (lf 1008923975214694486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 1117012562409111624) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1099005860212703327) (lf 1925283) (lf 1925283)) (node (lf 3473689) (lf 882796790993584166) (lf 3473689) (lf 3473689))) (node (node (lf 846763051944411276) (lf 1117009263874179096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 58829979607051) (lf 1044940126038065160) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 8560136001704948105224) (lf 16846250187) (lf 16846250187)) (node (lf 3539279) (lf 1044943972181000240) (lf 3539279) (lf 3539279))) (node (node (lf 57727112241189) (lf 9298275991627431346204) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 107758515421220) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 909804097791148044) (lf 16980549875) (lf 16980549875)) (node (lf 131954482479139) (lf 882808888305942588) (lf 131954482479139) (lf 131954482479139)))))) (node (node (node (node (node (lf 155653) (lf 95668450738200) (lf 8560226102284798001212) (lf 155653)) (node (lf 57728185999399) (lf 7895990182247599030312) (lf 57728185999399) (lf 57728185999399)) (node (lf 102157552558725185994768402) (lf 114355585286180) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 9002947933666353479692) (lf 16712114405) (lf 16712114405))) (node (node (lf 11342520455) (lf 1080959579020197934) (lf 11342520455) (lf 11342520455)) (node (lf 16443138197) (lf 8855392014166615818286) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 127556167467064) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468896956) (lf 1098959680724369428) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10537312403) (lf 1008926176385433690) (lf 10537312403) (lf 10537312403)) (node (lf 1441222253529727008) (lf 1117024657037197384) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1876069) (lf 6124949611188743929864) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 7748515307749944885286) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 1135026961187029016) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 1098953083654496264) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389533805) (lf 882780301003620360) (lf 8389533805) (lf 8389533805)) (node (lf 3293523) (lf 1044946171204288560) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1335435) (lf 136352529055768) (lf 8560226106682844512324) (lf 1335435)) (node (lf 127554691580040) (lf 9297996775047603634216) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206032956583854226) (lf 1044940128051331110) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 747678909252026388) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946263563) (lf 1080971125167358006) (lf 1946263563) (lf 1946263563)) (node (lf 1107989974220161174) (lf 7896134305132256542774) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1024091) (lf 945863680263340100) (lf 1024091) (lf 1024091)) (node (lf 2056383) (lf 127550328537124) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 85766739034136) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115941660810297348) (lf 9298140914424935563348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 7674512142180183867400) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 7453286339975785627690) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 9150341751067296202780) (lf 1318945) (lf 1318945)) (node (lf 7315529797) (lf 936853735249412108) (lf 7315529797) (lf 7315529797)) (node (lf 16040714415) (lf 666609714423037964) (lf 16040714415) (lf 16040714415)) (node (lf 3228003) (lf 9002893911361545863218) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9463472261) (lf 1080971123422527516) (lf 7748569370736682729546) (lf 9463472261)) (node (lf 12617859212) (lf 8855392010868080934952) (lf 12617859212) (lf 12617859212)) (node (lf 134704470319301) (lf 107758515421232) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130793) (lf 936830091722686484) (lf 16712130793) (lf 16712130793))) (node (node (lf 9597722761) (lf 119859854393416) (lf 9597722761) (lf 9597722761)) (node (lf 11585104750433446281242) (lf 1008908577555415098) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778327) (lf 1098987173548294214) (lf 778327) (lf 778327)) (node (lf 1056865) (lf 909834881834975268) (lf 1056865) (lf 1056865))) (node (node (lf 6107389979) (lf 1080956277062172696) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 9298240000213807661152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 747672312182259720) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 909820590465564714) (lf 3350935) (lf 3350935))) (node (node (lf 1315073083908046852) (lf 837755297430192156) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912858300615) (lf 860285395295158292) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507124957392) (lf 1098955282677268492) (lf 132507124957392) (lf 132507124957392)) (node (lf 3539313) (lf 936856480001851448) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11208351879) (lf 1008913530189774888) (lf 9003056058540317540434) (lf 11208351879)) (node (lf 3288719401) (lf 9298275998224501112872) (lf 3288719401) (lf 3288719401)) (node (lf 14430134423) (lf 909832140035276850) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 7674737328758622568468) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 1117005968225271886) (lf 5570256915) (lf 5570256915)) (node (lf 8389107741) (lf 1117005965339246664) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 122609506025552) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1098992666072973348) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 1135007169977434136) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 860285394489851912) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 846751500763332616) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260743) (lf 103361341259824) (lf 3260743) (lf 3260743))) (node (node (lf 100617059360903) (lf 9150539909450900865052) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 81371108990996) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 1098955282677432332) (lf 16309182643) (lf 16309182643)) (node (lf 3416479) (lf 1044949469739221048) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 107214866432024) (lf 1044938474891575356) (lf 155659)) (node (lf 57727649128485) (lf 6863008542915004121128) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410953392339) (lf 127550328922148) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549845) (lf 9003056020057410568204) (lf 16980549845) (lf 16980549845))) (node (node (lf 5033271307) (lf 1135002774548742190) (lf 5033271307) (lf 5033271307)) (node (lf 16376021140) (lf 9150593962542034059310) (lf 16376021140) (lf 16376021140)) (node (lf 1126021967331868874) (lf 882810542942093372) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007735) (lf 909818389160312868) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 1080987066810892384) (lf 117108525670533) (lf 117108525670533)) (node (lf 565315) (lf 8265105228598277226574) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 7453115184498247565320) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 8560181054193896308774) (lf 3178789) (lf 3178789))) (node (node (lf 1319067) (lf 1117024657037197336) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 76972189581324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 891787500258377736) (lf 7584210991) (lf 7584210991)) (node (lf 3473751) (lf 1044949469739221040) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7158066364012550996100) (lf 878297595318222876) (lf 9002956971651933814852) (lf 7158066364012550996100)) (node (lf 1400875) (lf 981877083783888936) (lf 1400875) (lf 1400875)) (node (lf 7852433491) (lf 860290894329774122) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 765693307761541140) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 107214866546746) (lf 10537246853) (lf 10537246853)) (node (lf 8120639543) (lf 8855392018564662329398) (lf 8120639543) (lf 8120639543)) (node (lf 8389402709) (lf 107759388057668) (lf 8389402709) (lf 8389402709)) (node (lf 1958079) (lf 103358120001572) (lf 1958079) (lf 1958079))) (node (node (lf 31337759285257) (lf 1080949679992307736) (lf 31337759285257) (lf 31337759285257)) (node (lf 125357547602052) (lf 9298239993616737894484) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 74770012209160) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 936842186350592042) (lf 3211569) (lf 3211569))) (node (node (lf 6509830169) (lf 7822203199355556839452) (lf 6509830169) (lf 6509830169)) (node (lf 7315529741) (lf 1044940126306500620) (lf 7315529741) (lf 7315529741)) (node (lf 62129722695761) (lf 7674512144379207122956) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178857) (lf 9002947954557074407474) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221601413) (lf 878297596123529256) (lf 8560235117180634153034) (lf 13221601413)) (node (lf 1433647) (lf 8265105207707556298792) (lf 1433647) (lf 1433647)) (node (lf 14295802005) (lf 115461539381296) (lf 14295802005) (lf 14295802005)) (node (lf 17249018089) (lf 1098959680723943444) (lf 17249018089) (lf 17249018089))) (node (node (lf 14026907785) (lf 131954482479176) (lf 14026907785) (lf 14026907785)) (node (lf 103916399583387) (lf 9150539925943575281722) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 945866978798223434) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 107759387836452) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 95662343831576) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 107764958093380) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500509225) (lf 8560054936911655288840) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 1098971775352274986) (lf 3473729) (lf 3473729))) (node (node (lf 1315106069256880132) (lf 954848888547246108) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 882786897200971796) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 882782497342357516) (lf 1990771) (lf 1990771)) (node (lf 3309941) (lf 1098986069003108408) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13356032135) (lf 1135014319756378152) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 927837185985019950) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1044940128856637490) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8560199058696801173524) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 981901280086278228) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 1117009263874179144) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 1044950569250971730) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1099005860212703268) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 131948912115736) (lf 103914654638229) (lf 103914654638229)) (node (lf 12101532530700077023240) (lf 860290892048072712) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1925227) (lf 936823494652919816) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 945863679390810160) (lf 3457353) (lf 3457353))) (node (node (lf 8486285992611741450374) (lf 8855419025868775440412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192777) (lf 12818186276) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724936103172250681428) (lf 8560172032700990390284) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3441023) (lf 115455969345592) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 117658683621400) (lf 7748524331441874059332) (lf 1204357)) (node (lf 31339370061833) (lf 7896026211044618059816) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410819158163) (lf 134148203995172) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 909808493555646484) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476770955) (lf 927848737836482614) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 7822257256844736544822) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1098983325056270396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889000144529899614) (lf 909820588183601188) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1237015) (lf 1135030262339436640) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 9150593980134220103758) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 9002641686692668473352) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 9002920926362240368678) (lf 3309861) (lf 3309861))) (node (node (lf 1269911) (lf 6715371533333206204444) (lf 1269911) (lf 1269911)) (node (lf 5436432397) (lf 860290892316508172) (lf 5436432397) (lf 5436432397)) (node (lf 16175194347) (lf 8560226073697495678984) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 1098993765584617520) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 107212853280796) (lf 7674755370644922777670) (lf 2483101701)) (node (lf 12550791339) (lf 1134999473396187176) (lf 12550791339) (lf 12550791339)) (node (lf 64327135158293) (lf 936853737262678058) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 936830091722620948) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301985295) (lf 1008913531397734458) (lf 5301985295) (lf 5301985295)) (node (lf 8120639529) (lf 9150548930943806783542) (lf 8120639529) (lf 8120639529)) (node (lf 8389402653) (lf 909835989198389318) (lf 8389402653) (lf 8389402653)) (node (lf 8658067569) (lf 114354578456612) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428896601853558792) (lf 819747494782369816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 47834058006599) (lf 8855446079352376918102) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 909801896485879816) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 8560172049193664806954) (lf 3326259) (lf 3326259))) (node (node (lf 1843361) (lf 9297942725255005323292) (lf 1843361) (lf 1843361)) (node (lf 892941) (lf 122604942622732) (lf 892941) (lf 892941)) (node (lf 111225898279995991999184976) (lf 747674506507878412) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3244397) (lf 882808885621522488) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617319431) (lf 92369916067880) (lf 1098989367538319434) (lf 2617319431)) (node (lf 11142328842871013425166) (lf 8265123222106065813544) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1761367) (lf 7248535600) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7674692292762348781588) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836692953890952) (lf 138551552344136) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 9224227824150620029098) (lf 8855446063959214129210) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821457) (lf 122609103372362) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 936859778536783908) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1135002771930857496) (lf 14698111115) (lf 14698111115)) (node (lf 44535120453701) (lf 860268901815189512) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803303) (lf 891787497708060680) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 111055640920112) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952419553314) (lf 1116978477548503068) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125265038) (lf 909808494965243924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 76973062094860) (lf 16577896691) (lf 16577896691)) (node (lf 3408249) (lf 1044943972181000248) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40133852209159) (lf 107214061240366) (lf 40133852209159) (lf 40133852209159)) (node (lf 16308953267) (lf 1080959575597318190) (lf 16308953267) (lf 16308953267)) (node (lf 16711950549) (lf 105015977410616) (lf 16711950549) (lf 16711950549)) (node (lf 114852675792889672658419772) (lf 8560226080294565445652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013756563) (lf 1117009268907638868) (lf 12013756563) (lf 12013756563)) (node (lf 2072765) (lf 1080981565829988424) (lf 2072765) (lf 2072765)) (node (lf 1892515) (lf 127556167499880) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 936839987327270950) (lf 3326229) (lf 3326229))) (node (node (lf 720662262378037388) (lf 1080977167783411736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7181295691) (lf 909832137216704520) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 1098953083654176776) (lf 7181262891) (lf 7181262891)) (node (lf 3440975) (lf 909835981346619440) (lf 3440975) (lf 3440975))) (node (node (lf 26940786663461) (lf 9298167905236374257692) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174948559) (lf 6375800868) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028083) (lf 7674755338759085572108) (lf 139104933028083) (lf 139104933028083)) (node (lf 107214597963811) (lf 7453367414664683094076) (lf 107214597963811) (lf 107214597963811))))) (node (node (node (node (lf 1204359) (lf 123158389325848) (lf 7674755369545411149892) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 9297978760649094119464) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 133605092909203) (lf 882810541465698342) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 81371108507668) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 981891933365026870) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 1008906378532159542) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510305309) (lf 909834883244310596) (lf 6510305309) (lf 6510305309)) (node (lf 2105567) (lf 107756703318052) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 1135039060579942512) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 8265105231896812109908) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 666607515399782408) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 9002956955159259398182) (lf 3227943) (lf 3227943))) (node (node (lf 1237135) (lf 7895963154052764991516) (lf 1237135) (lf 1237135)) (node (lf 893003) (lf 891817738975625228) (lf 893003) (lf 893003)) (node (lf 16040943823) (lf 1044909887589253128) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 882803388063350834) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 981891931620196380) (lf 9002947965552190685254) (lf 4630618117)) (node (lf 15772115115) (lf 8855364989270316662824) (lf 15772115115) (lf 15772115115)) (node (lf 64327135043605) (lf 105015306240048) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417144) (lf 9002812830075578630164) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1695887) (lf 113262784528456) (lf 1695887) (lf 1695887)) (node (lf 33539064422427) (lf 9298167919530025418806) (lf 33539064422427) (lf 33539064422427)) (node (lf 1024029) (lf 1044943978019749958) (lf 1024029) (lf 1024029)) (node (lf 8658034785) (lf 134148203675684) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 954855485616750616) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 9298167939321234718810) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 1098953083654012936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 9002902914162754109482) (lf 3522871) (lf 3522871))) (node (node (lf 417827) (lf 8264961085922410414108) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 81370236092436) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279994892218925104) (lf 909804095509135372) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3441009) (lf 1044938474622779448) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9597689991) (lf 954870334661230632) (lf 1044949470007853136) (lf 9597689991)) (node (lf 855780147877691534) (lf 9150593959243499175976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 860290894866645042) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 7674728321559367811092) (lf 16980599003) (lf 16980599003))) (node (node (lf 114359947853960) (lf 1008919577168183374) (lf 114359947853960) (lf 114359947853960)) (node (lf 1548349) (lf 963883575726948424) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 945870277333106768) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1098989367538040868) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025429) (lf 981884780365135896) (lf 33537051025429) (lf 33537051025429)) (node (lf 44535120453641) (lf 860278797419986952) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 74774038839304) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342661) (lf 7248216112) (lf 3342661) (lf 3342661))) (node (node (lf 96218610196615) (lf 9150512887853136592924) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223439) (lf 945837291984273428) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 909804095509299212) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 945866977925742648) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205152082650513412) (lf 963877534318641198) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133603213598867) (lf 8855364992568851546158) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644833492) (lf 108858027065400) (lf 16644833492) (lf 16644833492)) (node (lf 1153060609606975676) (lf 945837292856688660) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 1135026961187029064) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 134153237332076) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 891803990382542886) (lf 3490073) (lf 3490073))) (node (node (lf 846764701413179532) (lf 1135023662652096536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99740291233317385788735498) (lf 1044909887320743944) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 846751503984590856) (lf 16846250155) (lf 16846250155)) (node (lf 3244369) (lf 108858899480624) (lf 3244369) (lf 3244369))) (node (node (lf 31339370061863) (lf 6715398561528040243240) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033618231379) (lf 108864469516324) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662549) (lf 9002920912068589207564) (lf 16443662549) (lf 16443662549)) (node (lf 89620666875928) (lf 7674737350748855124028) (lf 89620666875928) (lf 89620666875928)))))) (node (node (node (node (node (lf 286725) (lf 107214061027352) (lf 936852083834486844) (lf 286725)) (node (lf 57727112241161) (lf 8264925063722461151272) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 115461539381284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114389) (lf 8560235083095773691916) (lf 16712114389) (lf 16712114389))) (node (node (lf 11342520453) (lf 1080971124630487086) (lf 11342520453) (lf 11342520453)) (node (lf 16443220117) (lf 9150539919346505515054) (lf 16443220117) (lf 16443220117)) (node (lf 120410684874907) (lf 127550328922168) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 91262686642212) (lf 1056887) (lf 1056887))) (node (node (lf 117108525670547) (lf 1080983770423492698) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441222253529661472) (lf 1135039055815114824) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7315726437) (lf 630578717843881992) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 8560172046994641551398) (lf 3440927) (lf 3440927))) (node (node (lf 188431) (lf 1080987063388209176) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 860268902083624972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408036) (lf 7453376393276635529224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 111057922768944) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597579) (lf 138551552344088) (lf 936856481880997956) (lf 1597579)) (node (lf 127554691580040) (lf 927833887450136616) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056095482002) (lf 1044926379995160614) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 9002758786880050085908) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094170578948) (lf 1116992774085738550) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1107989974220062870) (lf 8265069186607118663734) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 745501) (lf 1044942878508122180) (lf 745501) (lf 745501)) (node (lf 2023663) (lf 7248150564) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 954848888546885656) (lf 14429905047) (lf 14429905047)) (node (lf 125908377182341) (lf 8855446078252865290324) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 666607518889443336) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 9002812842170206535722) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 9297915703657241051164) (lf 2214830105) (lf 2214830105)) (node (lf 5436383245) (lf 936825694683004940) (lf 5436383245) (lf 5436383245)) (node (lf 8855513644349823500462) (lf 6936642381429482881036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260771) (lf 9002902918560800620594) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10000343173) (lf 1116982328255512604) (lf 8560226109981379395658) (lf 10000343173)) (node (lf 1540266) (lf 9150539916047970631720) (lf 1540266) (lf 1540266)) (node (lf 117112149942421) (lf 108864469516336) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283625) (lf 945837291111645204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14026924173) (lf 123156241842248) (lf 14026924173) (lf 14026924173)) (node (lf 11585104750433446215706) (lf 1080966172667084858) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778319) (lf 1098987168514957382) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 936856480001851428) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 1116985074618007576) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 9298276029010826690656) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 7231889363602151653384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 9002920928561263624234) (lf 3375425) (lf 3375425))) (node (node (lf 1315106069458231330) (lf 7822257242551085383708) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967755) (lf 105013293023252) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 8560036924712169029644) (lf 140753663541456) (lf 140753663541456)) (node (lf 3178869) (lf 945863679390810168) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13355835527) (lf 1080971124227833896) (lf 1098993765584830546) (lf 13355835527)) (node (lf 7583703087) (lf 7822239238048180518958) (lf 7583703087) (lf 7583703087)) (node (lf 16577650887) (lf 936853737799548978) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 891794097328144404) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 1117005970372755534) (lf 5570453523) (lf 5570453523)) (node (lf 1548475) (lf 963886874261880904) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 1098992671106433104) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 1044950569250865188) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186389) (lf 1008908577555300376) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729796874249) (lf 801715506838388744) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425576) (lf 882780298319167496) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342663) (lf 891820483057057840) (lf 3342663) (lf 3342663))) (node (node (lf 127005875364007) (lf 9298113862040845713436) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223433) (lf 1098983322371915796) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 7305793435686459179020) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359103) (lf 114356457701432) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086818328) (lf 1098981670956924988) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 819747495990444072) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092925651) (lf 12818677796) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 1098955282677858316) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5033517067) (lf 1135014320159031342) (lf 5033517067) (lf 5033517067)) (node (lf 134153036513428) (lf 9298167915131978907694) (lf 134153036513428) (lf 134153036513428)) (node (lf 999919527894007962) (lf 891817742196850748) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007711) (lf 936839987327189028) (lf 1007711) (lf 1007711))) (node (node (lf 14295474325) (lf 1080987068958376032) (lf 14295474325) (lf 14295474325)) (node (lf 581699) (lf 8855401038958056620110) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 7674476113383164837896) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 7748542329347709157414) (lf 3195173) (lf 3195173))) (node (node (lf 1319063) (lf 1135039055815114776) (lf 1319063) (lf 1319063)) (node (lf 5436432453) (lf 860280996711710732) (lf 5436432453) (lf 5436432453)) (node (lf 7449960527) (lf 7674755336560062316552) (lf 7449960527) (lf 7449960527)) (node (lf 3490135) (lf 114356457701424) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1044942872938086468) (lf 1089541)) (node (lf 32438747488267) (lf 1008898681950765096) (lf 32438747488267) (lf 32438747488267)) (node (lf 5704933397) (lf 882810541734133802) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 81367618945044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1155205) (lf 954870335869190202) (lf 1155205) (lf 1155205)) (node (lf 31339772715033) (lf 9150539923744552026166) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510256157) (lf 122608700719172) (lf 6510256157) (lf 6510256157)) (node (lf 9445859000902036996286) (lf 107756703383588) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84626873552489231146975240) (lf 1116978477548142616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1026937276495052932) (lf 9298276022413756923988) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 74770549080072) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 93465736577066) (lf 3244337) (lf 3244337))) (node (node (lf 794657) (lf 8264925057125391384604) (lf 794657) (lf 794657)) (node (lf 892997) (lf 1044912086343999500) (lf 892997) (lf 892997)) (node (lf 62129722695729) (lf 8559955859918876213260) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211625) (lf 9002956961756329164850) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221666949) (lf 819747502097350696) (lf 945866979670638666) (lf 13221666949)) (node (lf 26941189349415) (lf 8855401018067335692328) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416725) (lf 127556167467056) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315284712) (lf 7231970434992514236436) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14027071629) (lf 136350381572168) (lf 14027071629) (lf 14027071629)) (node (lf 138001394393259) (lf 9298113878533520130106) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 1044946171204460618) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 1098986069003108388) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627475) (lf 954858784151683096) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 127556167467103) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487820840) (lf 765686710691774472) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 1098976173398310960) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 981870486714122268) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 891817739512496148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 909804095509233676) (lf 7852679251) (lf 7852679251)) (node (lf 3342709) (lf 909835981346619448) (lf 3342709) (lf 3342709)))) (node (node (node (lf 7305658333200028598407) (lf 878301994572759086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920813158002606098) (lf 954858784151896110) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101255893) (lf 1044932977064927282) (lf 15101255893) (lf 15101255893)) (node (lf 8389566573) (lf 909808495837659156) (lf 8389566573) (lf 8389566573))) (node (node (lf 14161191059) (lf 1008922875703066708) (lf 14161191059) (lf 14161191059)) (node (lf 16980091067) (lf 1135023662652096584) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 115461539594322) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 134148204101668) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638221) (lf 136347495497752) (lf 103914654638221) (lf 103914654638221)) (node (lf 12101532530700077006856) (lf 882810539452432392) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742795) (lf 945830694041878536) (lf 7315742795) (lf 7315742795)) (node (lf 3539273) (lf 1044942872669356080) (lf 3539273) (lf 3539273))) (node (node (lf 8486322021408760414342) (lf 9298140883638609985564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396716473473078771784) (lf 105015306240036) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13724918087124272316500) (lf 882782500026875916) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3473791) (lf 1098993765584617528) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 117660831105048) (lf 8560181070686570725444) (lf 1335429)) (node (lf 57728186064937) (lf 8264961092519480180776) (lf 57728186064937) (lf 57728186064937)) (node (lf 133604958691475) (lf 105014500917286) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147447) (lf 936830091722522644) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624254603) (lf 954870335600754742) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508531) (lf 8264979114614571089974) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510305365) (lf 891820491177246788) (lf 6510305365) (lf 6510305365)) (node (lf 2105595) (lf 936842186350477348) (lf 2105595) (lf 2105595))) (node (node (lf 1677910035) (lf 1135030264486920288) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 9298167932724164952142) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 666607514057605128) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 8560226090190170095654) (lf 3326245) (lf 3326245))) (node (node (lf 1269903) (lf 6862945485923151052828) (lf 1269903) (lf 1269903)) (node (lf 614469) (lf 882810539720867852) (lf 614469) (lf 614469)) (node (lf 16175194343) (lf 936823496532164616) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 127550597431344) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 927848736091652124) (lf 8560199086184591867974) (lf 4630585349)) (node (lf 11745452171) (lf 7822347321140702724136) (lf 11745452171) (lf 11745452171)) (node (lf 7852433477) (lf 945860936517435434) (lf 7852433477) (lf 7852433477)) (node (lf 113643749955258445950943288) (lf 945837291111579668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1171595) (lf 1080971125435793466) (lf 1171595) (lf 1171595)) (node (lf 8120639513) (lf 8265123229802647207990) (lf 8120639513) (lf 8120639513)) (node (lf 1024085) (lf 936857580520210502) (lf 1024085) (lf 1024085)) (node (lf 8658067553) (lf 115454224302116) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330428900450345598984) (lf 837761893560287256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 56630687899719) (lf 9298167937122211463254) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 936823494652755976) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 7453376411968333201450) (lf 3359031) (lf 3359031))) (node (node (lf 303139) (lf 819740898920677404) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1098983321835044876) (lf 1695823) (lf 1695823)) (node (lf 111225344864161882050265136) (lf 76969035464716) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3309933) (lf 891816085010481208) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764803079) (lf 107213658587176) (lf 8560235120479169036368) (lf 4764803079)) (node (lf 11142328842320922066958) (lf 8855419032465845207080) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 65426781003847) (lf 134153237332016) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255266907) (lf 8560136008302017871892) (lf 8255266907) (lf 8255266907))) (node (node (lf 114358739894408) (lf 954876383787122766) (lf 114358739894408) (lf 114358739894408)) (node (lf 9224227824150620029082) (lf 9150666026733141884986) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101206689) (lf 1098989372571549770) (lf 15101206689) (lf 15101206689)) (node (lf 3187075) (lf 945866977925742628) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 100060390408216) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 666607518017028104) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 936823494652854280) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 114354578456624) (lf 3195205) (lf 3195205))) (node (node (lf 88859811084653856798556166) (lf 1134992876326420508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 936853735786283028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 9002812825677532119052) (lf 16846332147) (lf 16846332147)) (node (lf 3424633) (lf 108858899480632) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852209157) (lf 927848737299611694) (lf 40133852209157) (lf 40133852209157)) (node (lf 16308986035) (lf 1116988373153153070) (lf 16308986035) (lf 16308986035)) (node (lf 15034138836) (lf 107764957872184) (lf 15034138836) (lf 15034138836)) (node (lf 139105067245757) (lf 936830093601931284) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161240211) (lf 1135023667417153620) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 1008926169741606984) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 127550597431391) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 1044926379994775590) (lf 3375385) (lf 3375385))) (node (node (lf 846764701413228692) (lf 1008922871206674456) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7181393995) (lf 945860934235734024) (lf 7181393995) (lf 7181393995)) (node (lf 16040943819) (lf 7231970428395444469768) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 936857579513495600) (lf 3457359) (lf 3457359))) (node (node (lf 31338833174565) (lf 9150666010240467468316) (lf 31338833174565) (lf 31338833174565)) (node (lf 16175079633) (lf 105015977410596) (lf 16175079633) (lf 16175079633)) (node (lf 16712114419) (lf 7748542315054057996300) (lf 16712114419) (lf 16712114419)) (node (lf 13086818339) (lf 7674728343549600366652) (lf 13086818339) (lf 13086818339))))) (node (node (node (node (lf 1335431) (lf 131952334995480) (lf 8560199085085080240196) (lf 1335431)) (node (lf 128104447402121) (lf 7822257249148155150376) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361344659) (lf 882796792805621798) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 1098959680723779604) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 1008906383028650038) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 1080963973643829302) (lf 135801968418983) (lf 135801968418983)) (node (lf 745557) (lf 1004413780731969604) (lf 745557) (lf 745557)) (node (lf 2105535) (lf 108856349163556) (lf 2105535) (lf 2105535))) (node (node (lf 12282159251) (lf 1135043458626453624) (lf 12282159251) (lf 12282159251)) (node (lf 5704851525) (lf 8855401042256591503444) (lf 5704851525) (lf 5704851525)) (node (lf 16443547845) (lf 6936642379230459625480) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 1044926380263669798) (lf 3424553) (lf 3424553))) (node (node (lf 1564823) (lf 8043537106642709839900) (lf 1564823) (lf 1564823)) (node (lf 614413) (lf 891789698409218060) (lf 614413) (lf 614413)) (node (lf 16040943791) (lf 9003056017858387312648) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 936846584397103154) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 1008895937198424092) (lf 9002956972751445442630) (lf 2483200005)) (node (lf 15771984011) (lf 9150512894450206359592) (lf 15771984011) (lf 15771984011)) (node (lf 14295916741) (lf 12818251824) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710125199416) (lf 882786895388934164) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11745222795) (lf 116559171977288) (lf 11745222795) (lf 11745222795)) (node (lf 32439015923739) (lf 9150666024534118629430) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1044943972181205062) (lf 1826911) (lf 1826911)) (node (lf 1056889) (lf 909830483788398628) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 963862685005709336) (lf 6107144219) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 9150666044325327929434) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 747672308155727880) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 7674755355251759988778) (lf 3277113) (lf 3277113))) (node (node (lf 1368227) (lf 8855256896282189807644) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465414) (lf 860278798225293332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074449) (lf 936825693676011532) (lf 132507192074449) (lf 132507192074449)) (node (lf 3457393) (lf 103361341259832) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10134560903) (lf 963877533915988008) (lf 9003056057440805912656) (lf 10134560903)) (node (lf 1071961176664260774) (lf 9298167911833444024360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 882810542271004722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 981897974504865864) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 1044949475577888848) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 945870276460675108) (lf 3293443) (lf 3293443))) (node (node (lf 1946329101) (lf 1008906378532012056) (lf 1946329101) (lf 1946329101)) (node (lf 57729259986953) (lf 747672311309844488) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 1098953083654111240) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162439) (lf 134148203675696) (lf 3162439) (lf 3162439))) (node (node (lf 127005338443943) (lf 8043735265026314502172) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965263) (lf 1044940126843371540) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 936825693676175372) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 111057922768952) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605869319544422404) (lf 981891932828155950) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8929061901273685835922) (lf 7896161322331974303790) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 114362027737144) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 9002956945263654748180) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 46731190542357) (lf 1080981571400237142) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094107697) (lf 1080987063388209224) (lf 4094107697) (lf 4094107697)) (node (lf 1990819) (lf 134148204101727) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 936839987327336486) (lf 3522841) (lf 3522841))) (node (node (lf 270359) (lf 981902372551442456) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 105012488142856) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 7305793433487435923464) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 1098987168514752560) (lf 3162451) (lf 3162451))) (node (node (lf 26940786663433) (lf 783718698971414568) (lf 26940786663433) (lf 26940786663433)) (node (lf 63227757764691) (lf 108858027065380) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104933028069) (lf 7748569336651822268428) (lf 139104933028069) (lf 139104933028069)) (node (lf 107212852920344) (lf 7674755365147364638780) (lf 107212852920344) (lf 107212852920344)))))) (node (node (node (node (node (lf 90119) (lf 100066497314840) (lf 9002947960054632546364) (lf 90119)) (node (lf 31339370061861) (lf 9150368779262130241576) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020455122562727954) (lf 115455096930340) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 945832894810177548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 92368171745412) (lf 1116988376039227438) (lf 92368171745412) (lf 92368171745412)) (node (lf 12617924756) (lf 9298113871936450363438) (lf 12617924756) (lf 12617924756)) (node (lf 138003407855771) (lf 12818677816) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 91263223513124) (lf 1056879) (lf 1056879))) (node (node (lf 14295408787) (lf 1117012567442522202) (lf 14295408787) (lf 14295408787)) (node (lf 1441222253261226016) (lf 8265096221399022469198) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7852597349) (lf 7231754255613330292744) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 882796793678037030) (lf 3490079) (lf 3490079))) (node (node (lf 778263) (lf 1117015860944044056) (lf 778263) (lf 778263)) (node (lf 1053955576127045770) (lf 666609717040283660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 1098989367538040880) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 878294296783290396) (lf 9002947964452679057476) (lf 1335443)) (node (lf 127554691580040) (lf 954855485617012776) (lf 127554691580040) (lf 127554691580040)) (node (lf 1744981) (lf 105014501408806) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 765693304271880212) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 1116999922186387510) (lf 10537246859) (lf 10537246859)) (node (lf 3825655849) (lf 9150512902146787754038) (lf 3825655849) (lf 3825655849)) (node (lf 8389353501) (lf 1044942872669577284) (lf 8389353501) (lf 8389353501)) (node (lf 2023615) (lf 134148203610148) (lf 2023615) (lf 2023615))) (node (node (lf 963870385950048390) (lf 981870486713761816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358554259650) (lf 9298167936022699835476) (lf 125358554259650) (lf 125358554259650)) (node (lf 6912794663) (lf 9002677715489687502856) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 882798990016839722) (lf 3440943) (lf 3440943))) (node (node (lf 270365) (lf 6715398554930970476572) (lf 270365) (lf 270365)) (node (lf 893009) (lf 945860934504169484) (lf 893009) (lf 893009)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 9002920932959310135346) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221568645) (lf 1116999920441557020) (lf 936859780415881290) (lf 13221568645)) (node (lf 1392780) (lf 9298113868637915480104) (lf 1392780) (lf 1392780)) (node (lf 134704470319253) (lf 111063492804656) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249018101) (lf 1044916484390191124) (lf 17249018101) (lf 17249018101))) (node (node (lf 14026924169) (lf 123158389325896) (lf 14026924169) (lf 14026924169)) (node (lf 103916399648939) (lf 1135009369000837178) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 1004417079669555274) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 945863679390810148) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 1134999473395925016) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 9298276037806919712880) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 7305676339897124077576) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 936842188229836842) (lf 3408193) (lf 3408193))) (node (node (lf 10773348921001831055364) (lf 8855274910680699322396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 860290892853379092) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731804368) (lf 7453250294686092181516) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3195253) (lf 1044942872669356088) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11208417415) (lf 1116985077504344104) (lf 1099005860212736104) (lf 11208417415)) (node (lf 7583703081) (lf 9150404811357684154414) (lf 7583703081) (lf 7583703081)) (node (lf 14430036119) (lf 936846585403932722) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 9002902902068126203924) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 1135020368882270286) (lf 10134659219) (lf 10134659219)) (node (lf 12685107357) (lf 981901273039798344) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 1098992666073096272) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 115455969345572) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 113254932742168) (lf 103914386186381) (lf 103914386186381)) (node (lf 12101532530700077023300) (lf 105012487716872) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1117024664621465768) (lf 891787497708126216) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375433) (lf 909834881834975280) (lf 3375433) (lf 3375433))) (node (node (lf 6715398561535624495238) (lf 8265105201110486532124) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965257) (lf 105014500835364) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 7453367388276404027404) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 1098992666072973368) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 113262784528408) (lf 7453376426261984362564) (lf 1106053)) (node (lf 57728185999397) (lf 7600878305864728363048) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211795902611) (lf 7248535588) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 846758097832935444) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 107214598111286) (lf 9597722763) (lf 9597722763)) (node (lf 16376103060) (lf 9298239972726016966702) (lf 16376103060) (lf 16376103060)) (node (lf 1126021967331868826) (lf 945860937725395004) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 974959) (lf 1044926379994693668) (lf 974959) (lf 974959))) (node (node (lf 14295408773) (lf 1117015863829921888) (lf 14295408773) (lf 14295408773)) (node (lf 614467) (lf 8265123242996786741326) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 8559919828922833928200) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 8560199068592405823526) (lf 3227941) (lf 3227941))) (node (node (lf 1319055) (lf 1135043453861691416) (lf 1319055) (lf 1319055)) (node (lf 663627) (lf 860285394758287372) (lf 663627) (lf 663627)) (node (lf 7449927727) (lf 7748542312855034740744) (lf 7449927727) (lf 7449927727)) (node (lf 3539287) (lf 1098992666072973360) (lf 3539287) (lf 3539287)))) (node (node (node (lf 872488965) (lf 878301993364799516) (lf 9003056050843736145988) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1080956277062434856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158341) (lf 882798991828877354) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 846758097833033748) (lf 2039929) (lf 2039929))) (node (node (lf 1286285) (lf 963877535123947578) (lf 1286285) (lf 1286285)) (node (lf 66524279136281) (lf 9298113876334496874550) (lf 66524279136281) (lf 66524279136281)) (node (lf 1024097) (lf 1098986074036666436) (lf 1024097) (lf 1024097)) (node (lf 2105473) (lf 108856349229092) (lf 2105473) (lf 2105473))) (node (node (lf 10330320810210796666888) (lf 1134992876326060056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1026937276495052932) (lf 8265123247394833252438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 882780298319003656) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 7305793452179133595690) (lf 3162419) (lf 3162419))) (node (node (lf 1319069) (lf 8855220867485170778140) (lf 1319069) (lf 1319069)) (node (lf 565261) (lf 105012756578316) (lf 565261) (lf 565261)) (node (lf 62129722499121) (lf 666609717912698892) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309929) (lf 9003056040948131495986) (lf 3309929) (lf 3309929)))) (node (node (node (lf 882786900221427845) (lf 878301994170105896) (lf 1044946171472969802) (lf 882786900221427845)) (node (lf 25841409253391) (lf 9150548923247225389096) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470204565) (lf 127550328922160) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 7305757411287486660628) (lf 2056315) (lf 2056315))) (node (node (lf 14027071625) (lf 136352529055816) (lf 14027071625) (lf 14027071625)) (node (lf 102816351084699) (lf 8265123232001670463546) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 111063493083210) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 936857579513495588) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 1008901980485435416) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 860264503768612872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 74770549178376) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522881) (lf 107756703383600) (lf 3522881) (lf 3522881))) (node (node (lf 30239724216359) (lf 1008892084880998428) (lf 30239724216359) (lf 30239724216359)) (node (lf 8191291231262545068174) (lf 891794096455729172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 936825693676109836) (lf 7852679219) (lf 7852679219)) (node (lf 3252619) (lf 936857579513495608) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 837765199141748782) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 963865983540854830) (lf 12550856883) (lf 12550856883)) (node (lf 16711868629) (lf 105015306715186) (lf 16711868629) (lf 16711868629)) (node (lf 68727329366077) (lf 9002920916466635718676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 1008922877850550356) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021021) (lf 981902372551442504) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 115455969452114) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 7453250308979743342630) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 138546787188760) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1044909887320424456) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 107759387836464) (lf 3244363) (lf 3244363))) (node (node (lf 8486322024707295297670) (lf 8855446047466539712540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353743) (lf 97862910623780) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724936101522781798484) (lf 7453376395475658784780) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3506559) (lf 127550597431352) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 119859854393368) (lf 891820485607211076) (lf 1597573)) (node (lf 57727649128457) (lf 8855256902879259574312) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361377491) (lf 860285396503117862) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896983) (lf 945837291111481364) (lf 7986896983) (lf 7986896983))) (node (node (lf 11476787339) (lf 963877534855512118) (lf 11476787339) (lf 11476787339)) (node (lf 11437512781245968695318) (lf 954863182198407222) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 794715) (lf 891820484734795844) (lf 794715) (lf 794715)) (node (lf 2105591) (lf 93465736462372) (lf 2105591) (lf 2105591))) (node (node (lf 3691192343) (lf 1117024662070427760) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 9150666037728258162766) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 6272559592575707807752) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 936839989206581286) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 756690504137375772) (lf 1564827) (lf 1564827)) (node (lf 7315480645) (lf 882782499154460684) (lf 7315480645) (lf 7315480645)) (node (lf 16175194319) (lf 9002947931467330224136) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 1099005860212703280) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 954870333855924252) (lf 8560226107782356140102) (lf 1409392645)) (node (lf 15772016811) (lf 8043708250025619996712) (lf 15772016811) (lf 15772016811)) (node (lf 5704818709) (lf 105014769844266) (lf 5704818709) (lf 5704818709)) (node (lf 13872528070710259515448) (lf 81371108605972) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171591) (lf 1116999922454822970) (lf 1171591) (lf 1171591)) (node (lf 11511308765289750265880) (lf 8855446061760190873654) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 696349) (lf 945864786217418822) (lf 696349) (lf 696349)) (node (lf 1056893) (lf 127550328602660) (lf 1056893) (lf 1056893))) (node (node (lf 10330428900450345582600) (lf 92363808899096) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 47833655336967) (lf 8855446081551400173658) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 1044909887320260616) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 7748524317148222898218) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 7600878299267658596380) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 1098955282677751820) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991998988336) (lf 76969572335628) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3285391) (lf 909830483788398648) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 927833893154439208) (lf 945870278205522000) (lf 2617434119)) (node (lf 96218744414351) (lf 9150566937645734903848) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 134148203995184) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 846758101054357524) (lf 16980599027) (lf 16980599027))) (node (node (lf 114359947870348) (lf 963883583041880142) (lf 114359947870348) (lf 114359947870348)) (node (lf 9224227824150619963546) (lf 9298239979323086733370) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564843680) (lf 1098989367538212938) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3219847) (lf 1044946171204288548) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 927841584031383576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 105012487553032) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 945830694041813000) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260741) (lf 115454224302128) (lf 3260741) (lf 3260741))) (node (node (lf 88859811120682653817520134) (lf 8265069172313467502620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 936830092729516052) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 882782497342423052) (lf 16443662547) (lf 16443662547)) (node (lf 3449251) (lf 1098987168514752568) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 954858789453594670) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308920467) (lf 1135002771931070510) (lf 16308920467) (lf 16308920467)) (node (lf 16644751572) (lf 107758515421240) (lf 16644751572) (lf 16644751572)) (node (lf 141304224719037) (lf 9002947938064399990804) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161436819) (lf 981902379597906006) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 1080983764853276744) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1099005865245966440) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 9002812839971183280166) (lf 3424537) (lf 3424537))) (node (node (lf 846764701413228684) (lf 1080980466318344216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6107521035) (lf 945830694914506760) (lf 6107521035) (lf 6107521035)) (node (lf 16040943787) (lf 7674692286165279014920) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 945864778902454320) (lf 3490127) (lf 3490127))) (node (node (lf 22542605918217) (lf 9298239962830412316700) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429430990) (lf 107764957872164) (lf 131956429430990) (lf 131956429430990)) (node (lf 139104664576213) (lf 8560199054298754662412) (lf 139104664576213) (lf 139104664576213)) (node (lf 123158389325859) (lf 8560172059089269456956) (lf 123158389325859) (lf 123158389325859))))) (node (node (node (node (lf 1597575) (lf 131954482479128) (lf 909834884116725828) (lf 1597575)) (node (lf 11342758024) (lf 8264979106917989695528) (lf 11342758024) (lf 11342758024)) (node (lf 8929206034056162730178) (lf 891817740720455718) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 7231871355800711905300) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 1008913531129298998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855784546461073558) (lf 1116992771199664182) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389353557) (lf 936856481008582724) (lf 8389353557) (lf 8389353557)) (node (lf 2056439) (lf 111055640854564) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 756690501989793816) (lf 14429642899) (lf 14429642899)) (node (lf 4899512325) (lf 8265123246295321624660) (lf 4899512325) (lf 4899512325)) (node (lf 134155989721284) (lf 7305577260705321746440) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162411) (lf 1098969576329019430) (lf 3162411) (lf 3162411))) (node (node (lf 1564815) (lf 8264898035527627112476) (lf 1564815) (lf 1564815)) (node (lf 7315480589) (lf 909832137485139980) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 1098953083654602760) (lf 16040911055) (lf 16040911055)) (node (lf 3539297) (lf 7305793456577180106802) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 1008913529384468508) (lf 1044943972449714246) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 8043735271623384268840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443416787) (lf 105015977410608) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554793) (lf 891794094777892884) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222791) (lf 116561319460936) (lf 11745222791) (lf 11745222791)) (node (lf 11584825526706189451290) (lf 9298239977124063477814) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 794719) (lf 108864469827654) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 103361341259812) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644179) (lf 981877083783626776) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 9298276025712291807322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 747672308692598792) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 7748542331546732412970) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 9150404801462079504412) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 860280997248581652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314385) (lf 1044912086343516172) (lf 141303419314385) (lf 141303419314385)) (node (lf 3482023) (lf 891820483057057848) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 981891932425502760) (lf 1098992666073202768) (lf 11208302727)) (node (lf 1071961176664260750) (lf 9150666016837537234984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 882803389875388466) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 8560172037099036901396) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 1080977171206242382) (lf 3422724115) (lf 3422724115)) (node (lf 8389107771) (lf 1008919572671742024) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 1044949469739343952) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 1044949469739221028) (lf 3326211) (lf 3326211))) (node (node (lf 4093878293) (lf 1080963973643681816) (lf 4093878293) (lf 4093878293)) (node (lf 57729796874309) (lf 860280996443275272) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803241) (lf 801715504221143048) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 936852081955274800) (lf 3211591) (lf 3211591))) (node (node (lf 100616656707719) (lf 8265096193911231774748) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412361) (lf 1044916484390510612) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315731) (lf 1044912086343680012) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 1098989367538040888) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083657170950) (lf 1008901984982138926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12685041813) (lf 8043735274921919152174) (lf 12685041813) (lf 12685041813)) (node (lf 6107586635) (lf 114355585286200) (lf 6107586635) (lf 6107586635)) (node (lf 140754468946108) (lf 1044916484659019796) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10182981044251920580612) (lf 1117010368419266646) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825606689) (lf 1117015860944044104) (lf 3825606689) (lf 3825606689)) (node (lf 1597603) (lf 5460866824533992112136) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 1044926379994841126) (lf 3391773) (lf 3391773))) (node (node (lf 778273) (lf 1008926169741606936) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 74774039224328) (lf 120410416439435) (lf 120410416439435)) (node (lf 1126030764498567338) (lf 7674728314962298044424) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195219) (lf 936859778536783920) (lf 3195219) (lf 3195219))) (node (node (lf 57727649128487) (lf 7600842277067709333544) (lf 57727649128487) (lf 57727649128487)) (node (lf 63228026216531) (lf 111063492804644) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028053) (lf 8560226075896518934540) (lf 139104933028053) (lf 139104933028053)) (node (lf 92369915805720) (lf 909830486070214716) (lf 92369915805720) (lf 92369915805720)))))))
set_option maxRecDepth 524288 in
private def p28870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a270c7a509c11e8e3d184e08f431e8427047098f521382383c7a709c1062638381888e0b1c240c447038e0a062236fc7030311003636f800c8dbb1b7400646d98db20032369c6d30019116e261845a88b3130c22c445d898611721dec4c507790f0626283c0880f0c4420342d385ee0b4a196c3130659425e2649096a23706f488d432f86260cba88fc1bf223d445617b9114a19f1b0c86750f98ae643e2874c31721d1436618b90d8839714440e550df862e437a86bc4c921ad426e17d909aa2a3012c84150898a364222398c04d0e61097617d825c87ab13341ea514f862e0cba245c4c909150ca61898328864f0c4c193438b862e0e2a1c2c31707090e0e18b8382879f13341e743cd899a0f321e9c4cd07a50a8617c82a0854b0be4152441f8632107a16cc2f705b10b4617b82d083db06f40f641e9837a07a20f7c1bd03dd109618c842483cf06f40f3434f862a0d3a235c4cb08d50a7e17c829e85470be4151427d838209f211fc1bf047d0d4618a8350869b0c541a64349862a0d221a5c31506950e1e18b838687130c5c1c444238632108a249c4c90925123e264848e891b132424644918992124226bc4c709ad42ae17c90aaa29b012c846508b809a422a8a5c0d900c607aa8a4c131228f1e5c37bc7d70ded451605c825aa28700fc191471d8fae1c723c6c79d0f191cde3eb8736a283018c0d0513f8b32170289ec23305a13c262f683230eb21f2a710ce211e1144ee37887caa27314dc297864ca26f02fc05e802a86470c2c191511189e2007c0f54a0da22224dc1548a0ca2230ac48884f038cb619f2210c3190841388689b8e2108763c0a89bc433085e387a89ac2fb0172426a814c43b086640a2899c153226302d40d042d38cba0b4a268c4bf09a10cb6023832ca25f14bc2b2512d8b2a164c280512b8f2e1f563eb87d4a2530acc15a82ab1265449e15982b5100144960578178a23b1a5c34f86788843178c2104961a23a258245bc8b7108d3c6e363867a9e13389478d84311e11448e7b88e3908623e4a210c0f70841448643482b1104522de16e88b6a23f0c5c2be850085ab0bdc16a47238e861c8a88ec2b1055228624b0c961054e251288dc05f03d9446629b85330d5909b60dd826ca22f0c640768420a22b197416a511386321082888c2a712a91ebe3d786e78f221b9a887c8590562203a886c045010d442e1528121010d442618a852d0699441e7be8f87076e3e3a3aec1bd0a5e07a2392c75d0e490b5e17b82d6a20b06bc05780d684c30bec13051038a121542880c25d21fb16842ce8500846306e40448230a1f743ec87e83951bd943fe1b18509064543f61cd90fb9bf20eb46f350f98372023411847598f221d6287bc0e1007a10cc85390a301fd1bc63c886f08de71d0c379507b8a7241ea87ac0b901ad43ce35b8302a1e314442b781b90112072c117871f0e1543be32c86c50d5943b60d990e28e5f023411740db8fba1cba06ac0db031e0352069c0bb01a543ae87585150a2240c2875cecb0a1a3b323aac6e30ea909e6015907f04f20a8a874c0950709439e2659081005605140d050e58fce1c9237fc7e30dfd196632c86570a01438e05c80d8a1c315d42d241eb837a07aa86fc095070d41ee0de907aa1b73e341cb8f7e9c03380481290db2035380686f8399072e380286fd047076237ca011c579070e0e0c011865f0a0136366bf8d95072e363286ec65b0cfd436e1cf83971bd10f4626680c107a1436604a8388a1af197c208848ea1ab435481283af1c0143561d683b31bd1434e3a6879b8f3a1e6a868c2a7219f06b418350cd8092424c01550cb85ee19942c986ac82f7132417b86670d5905e60bc818b02f5072628581c8a193026427984f109da08fc0a6802aa18f07dc862c1c7218701ec860c70d0dc71f7c37150bf8b32171285ec1b50e16072285dc6c70cf142e63c387e70de942de36a8752a16b082c0e350b389d2138c1a650b18cda10e42f741cb836a00e40e550af836a072a3d9c7cf0f6542b633785ee8db71b6c3e485eea15718ac09282a286570094008832aa15310cc0708100a14f14540e550a58202428e38886ef8f6e1bba31fc63f0c8a1ab2850c1190c2604d431d909f8df61e743ec509d8b2e171284dc59904c1426608b8615053218ec39a87e70fa1425e32d848ea12b190c32586ac8b930c5c84a45c38b861a642e450958afa02741c3509381d2039c0d043d18b460f4212fc2fb04bd1a0e26685a307a91a0634086950d05424626683d08ebb1f9c3dc46d58daa1d72847c75d0fba1eaa845c31321151c7e3ee871e8f031b6c3c047ad8a460cfa36bc6d70f591d7e36b875e8e630c4c22583288e331c643ef8730a1171474845508d8626146c195508b889e0cb212dc2fb04b51c8638c87df0e414226225908786260cb2842cdb90a3636fa38bc7dd0e2d420e189832aa103047c091802aa0ff048408e802aa0fb196c0a5848ea0f701ac0f650798106021401550778b6216bc7f75075a0ea3f741d88fc0a0eb0e7c1cc8fc8a0e706f400f84f103dd41c621a84291fd9071e0da81c69ec71a7434a814905a93d867b185af0b563d827b1cf630b62402a837c3e707d20f7456f506d80c6019c0d0432f80960cba835d06b20da00bc0198da0a0db41ac68a803919fd41ae0188037007a3402834c1ad0605) (ReplayFast.packedGroup 6 0x175c3064c178e221edc60b87e7184d305e2e79277182d4a0e07080df184249f460b5281884e10ec8688c1a8f5b173c01e90af0e16036c06f826d0e221edc21987ad0bde17b493fc6b10fc149f617b82f924f703dc2f1827ca4f3146c92d527785ee0be42e585cd04fa03dc6105089809a422293ac3f301b149ce07f913b0bd949c60ae8100a4df03fc85181c8983f114c22f8c1f06830d742918055068149b601e80ff2146071a881c3550a46440a88bc45f222d49ae22f92698a5a0d3a933c5d101ca1012932c51d08920cb2931c42708760c9c60d5261a15e497e2f6925d8f6e1c4292dc047210549662e785ec982b082460a525785f20bec92ac05f03cd42661f99098a4a7194c3d252518e6a1d12926c4ef069a4932927c1bf037a0972926c41b08d517762f085dca3b700ac89b91daa49700f40e152498a3a4542923c6cf03660fd426b524584be098411b81dd0a0146e605991b8a4871a5c35285c0a483184c08c845ca47f01f486081c6a47b0554333848ea47702d405b802aa47304ec32982c2a46f186c08d8298a46b0464309845aa46712ec4cf52318e2a1c22917cf7906ae3db2916c4b3131948ae7ca8d9b04123ba2914c20d1d45489e28b8322a44b489410a82071dd14896752820f1f29488e91192251d6e08247ac5225842e084474c52239a9e35bc1058d2c8f331e5c3cc87d50f7a18ec34785b28e77134490d873b0f3d488683f802b04e20a8a90fc43f08d5433604981bf2199487625384a1164d480e1579202a4370abc08b8615053148662a28a62a42f0494235492f893224ba90ac1ab0269480e08b9202a42703d407881a0a423102c23c520f895e12c424b89eca41b011c043520b895e12c4497520987aa0fda903c4af096212a44f252058022006404352038d7646860d591a0a3eb47d45a2520185ee05240d051ff8d2a17128fec5a301820f4a8fdc143058947e63a08746a2cf06b48b345698e7e0b122b3c56709c615a2858c4bf023242c426851eb8b4647aa8fbc4af23eb12ec4f851f3823a0a7a8f8c7750f3147be89b8260a3db0c6418b848ca3d7030413051a3a3461dca8f4c7050ef1479e0a781a0a3cb1a5434c91e3892247860ca9090a3bf1bdc38151dd80a6149485651db846a097a8ecc73f0dbe0b0c089826b0545475e0ca8490a3ab08cc893c0c1224d474e022805b005547460ca80d8a39f011c19451cd8dee1d2418350dba1b63da28e5c7890f2d466e8cd8322a2ef1b248bb41478d8e42fa0a2c145028e41e2873c0ab21cd46a609d91a8a39305140a3802aa3530b848d451c7822e04d28a3c4d1228e04da8e2c6970d3e19fa8e1c6c90cba19fa8e0cdcb072a37328dfc3991edd46f631286aca3770dc48dcc591077d17762ee86ac84a3164412851b78dae1c328dac3af073a3d9a8d9c70b215d46c617186b7060946be3cb91ad8ed20daa8d5c13b2353194c16251a7835a1b0c26851a58ed61e628d1c78908b916ee05881830b75468626891470269467e0258328a3071b048c1519d80de0734111519b8e2a1d6a8ccc085015a03528abc30322ae04d28cbd07f0549465605983c0a327199c2495191815a463e054802aa31b0ccc8c5c61b2313046c22e5187816e03628c2c0b90466097a8c1d17122b216da8c0c23f048d45fe05c9104a2fb017c0f5517b8a5e07aa8bcc119026945de0d884d6a2eb052c24851738a720d3a89ed13d0b6d1a1e0aa8667092116ee162822b04bd16d62dd86870b6945c60d3916aa2df459c8b6c74d0f3613428b5c6c1060945a605c825ea2cf1b0c1825165817244a28b1c5190ac945863de85b8a2a71b0c8a9515f8746372a8aec65b0921456e2c48333078145663a787c2a27b44f426851578df61d328aac33306d5454e1589068a27b1e6c3e05133817208cc894c59904bd449e2d1825ea24311b41a7510b8b22094a880c52f223543fe2968564a1ef028412350d18a360c9a863c7810ead42d61028ea28e471c8c38450b18dbe1e4a02dc05b00ba0682856c6dd0e0d429e0c487a8a133165c1e94f098a263c224b0ce9b0a263a9a3f7c42f1c6109e617c82788fdb0be488547eb85f644023f4c033218d1f9e28690b08fc7145485647e1855e42623efc2f722791f7626491328faf00d487f47cfa24e44823dfd12912c11eb60da90f68e5f15cc397479d861a1eb23c8c03d214d07260da81c88eef1b0c8684023862e008a3a8c50b2169070e0da81c2845f06e4117437b861e0dea19dc30d06750d06186834083af06dc0eb41d3836e074a0eac1b703a907460db81d0838b06d40e244058622101219ec30d06790cfe186833e86870c341a1440186221002204c3110811100e1888402877f13141df47058ea21c123a7c7510e9d1cee3a8873a8dfb1d4437e41898f3a06223a1c79d0eed1bee3ce86fa801b1d0c00647158e861c52374c7430dd11cce3a187328dbb1e4436e46eb8f221baa3c1c7910f051ef63df87bc8eeb1efc3ba476b8f7e1daa3c4c7d70f111da63eb87688f931f8c3f047418fc61d023d2c7e70f491b7e3f386de8f0f1f9c3c347718fce1dc239fc7e70e7d1cd63f387348f6f1edc3e4473d8f6e1cf23bdc7cf0ef51dbe3e7876e8e5b1f3c396472b8fbe1caa3d0c7dd0f411b4e3ee86d28efb1f743be46938fda1a4a3f2c7e90d251ea63f786928f4f1fac34947a58fca)) (q (ReplayFast.packedGroup 6 0x33c2372c2f905f61d7410e81f1183e2fec5ab8bb906ae00d40958cb30dca1bbc3aa843701fd1d5606f80e117da49f460240a5a47e0be417d852f03de01443ae81f1043a307c052929b0a264a745fd8b5717720d5c01a812b087632cc3aa8322a53b144c2f38041038e1c4c3ac929d251604ac5e68357064610bc5ec927d05154a762898041038e1c4c37386f100f22d4c21d80ff01be03845b1927d16e94a6e5fb8b6d17921454947c03302561bae0e387130dce01e2052d23f05f20bec29781ef0eba07c410e928f17ee14545b68033038e1c443db87130dce310400d8051001e029403c85150dd605bc94cc2fd19151bae08884270222110465085cd02b30ad42f640a58a2a2db401981c70e221edc38986eb0036003c5ca9299253602940ac84bb022217bc22085cd19414a6e044808b185a4a2464c52998036003c0c88197084e04441788176a51f0be417d852f03de01443ae81f1043a307c21a851325164a3c92b529797ea0bf45f5528f86ae4a5a945c3ad16f9495e01a83230eaa01ea91fcc750ec70eb464346db8db61d8a652c43519f52dc60dd8b71194a142c2848bf6994b329428b8c0896e306ec5b88b5aa2071af43f0478b8eea1e2a67bc7cd0e2a0712679c2f705f233a6075827c99bb427c0984cbf88a611da630c04118c2071a659c05500f932565c0863116cd2f4601e812b041a48fa223c5d701da111c8894b7196e2307c5e88c95194a2fdc654852319662db41ae8211006632fc0e34cb3983e3254291925703e2310463a85ad0c62311e0e291b70a992f465b88c1f252e2f441d68c0d0082311c5be925703e2321c0e3863118c31c3436b9102988f01041aa8211251e10d41914bdd99660e1a5d5d19b038d2dc660f82f705f20bec5b88bab17ba311c630801b00be09f427785d903d232bc6618b81182207c401a928a98c3311c17c82fb03ce07bc0f8852118c22fdc65481c5197f1c3436b854f197716b46204c6b80aa04ac03e4c6185ee0be417d81ef09de09f407581e703e249f41d68c0d19da2f8402081c90862466a623cc1f05f20bec62e8c6117da31bc0208c4703ce07c40e481f10a461c3436b854f0b5a30ea623c04100be2d8c108928a97bb0bdc17c82fb17ba32bc62e85d904fa0a04010801b03de13b411f824497bb307c1aa836317f631846618cbf072e0a04623928904892eae17b82f9194a32ec6048cf719e631ac020927d0bb209f41418ce901ba2f746418431215e1c4c378875901fe0c8c1d8812b06a62eac5bc80cb19b92dc65b88bd119494a56049823e99670ed419f4bd1875a33ca5b8c2f905f64a549498b71196632bc5b68ca924ae017c0f88c4118ea07bc2d684e309da13bc0e2870b0e1e1c3406d87b30dae15343179299084e10fc2268ca117921744072803d17a20abc13652999952183433592990b0a15bc6164cb3983e0be417d8041075a2df467d8cbf24ae017c1aa81f103de138c27781c90e261c343ac86d70646440c213862f1966183294cc2f705f608fc1798093049132ce351869d05e619fa623c04116e2307c5b98cb324ae0d540f88c4696e3307c17c82fb0a42148c0f7805f16e14a5694a821125254a5660f9295192a4a5e1d68cbea52b4a34949cbf725230eb4606528f80663082946c033251707241ae805521854a2617b82fb250f15f404e823e988f071c3868c470dae48c62d6854e98431d6c3d6c71503910c3601981c883772d6c60f81bb0a06146c28e82fb05f2138c0f481f103de017c17b84e5003208fc273801b04fa4a1c028800f06521eb41868cbf18420e241cd8cb28f5b302467b8c6b087a112c67487ad17b90c3617b82fb047e0c345f48c39186e112c0199289177e072492e87e6861b148c18681b9246230446069289089615bc3d0928b177148c60dc835d0a460c34019928d18e233ec21e856f19e2071c2e89230a51b06e4291830d2512072438586d50f421e742b9856f076a0e1c667528b8f8a1f9a944c5cf0b9a10f4634528797022df45b88b7916ae2d7c5b1856f061a148c0da85cf0f421c2c0e252818ade1e82938c1ef001e420a937c4ed070d06ee5ad83270376420a931c7810ec5062626280b303112f4606f926e8377307c17b82f905f6003c0088013005a0134023804b03ce07bc0f884ed09de14bc13e8bd10375318e0e38c298e261bc49384bd185ee0be413e82fb047e30841c4839d17a1309e38587130da61bc4051810083770bdc17d823f17562e6c5a78b8903760d7402a838703920ed438586d50f39308e3c1871297a32f446598c3116e62ffc631830d0372022402a80df1846492a0ddcbab170a2e6c5c78b9f169e2e245c6830d0376037c02a808d0392308e36e871288871a8c0cb8443091d30863518197087a123a60fc2f905f6306e29c806b03dd2ef601e812b24dd2d6e6138c1b16b61cc45de4c1988be0d3a60bc60108f52f9e1e185c88677148c19d4b5b982e109c60c8c29087610cc60d8c2117ce1c2c36a92811846498c2738329239e004c5ad8c1f2225498e60b8c1924c630a2942c45f250701841a74c19982e109c21b8c1b182b14741934be797ce00f485785030a2e306c92d8c14982f2f9c0da8c1918521e4460c8c17185130669418be7007a4a145ad8c150e261bc407f812b183130565ad8be7182a492a942d2651836309e1d68c26a4ef) (ReplayFast.packedGroup 6 0x8ba2f4c4f517362fa42b784e709de49f4602842f0b9a1c1c5dc827f17ea19bc3c185e88e0f13d493e8c05085e173438387cb0f6b19b42f747078b9a2dc22f4c30b00fa06dc3da87cb0e0e16142f485250b4e18bc2b08c0896e310c43c1c783080e11f41cb90d917fd2dae1268bea969f1c5c0ea45d9814a2fdc2878c0c814b029428b929a86eb01041ba81c68b030bc4147437596d601f20e8c7130de206ee0af810082b3001c0e840a596e60104052927d00fa16040fa815917b22e140dd8be5085e17340e387110e1e2f043db872d0bde0a3c1208bbf17c209342c1826883770a045e382fd1781056603e858103ea2dcc020837524fa071c38987110de21b9c3db8b93037605642ec843119e2312c14082fd191d176603e804103ea071c38986e717261c3c3968759064601f40fa8b4f16e201f427a85d917364a7c62a8c3907ce2e06126826896e3032c021807d039a0bdc17c827d0036021c1108b810c922dc25c0d29f074633ea5b8d27d033a1a9c28c8b710a5a11ac5c04b718d561a745b84b818d3a06445bcc4d708f12d3e03e81cd05f22de45c08649169d056693e843b17462dd407085cd02b203fa5d1c43b01962e8c2e585ed0c5e2ed25d1c43b05ee0be413e80dd174603fa5dac0cb008610ec93e81c105ee0be43df8083174603fc06e80e104fa336427d838d005602546644ba3887649f415a85ed0b9a33641d18cec837701f402081f5038e1c4c38887b70de21c2c3be927d174e0384218810117462ed42e681ba97470a04124458196e602941ba8c21172249f45e28c2b008201f40e68c8319022d9c2188ba300a6495c64483570a3231e4324852d0b0130ae0658c7d0746321a5d1cba3038d308603e81f318792dce0528b9516e62f225f6c1f318812e8e2e6843301c21b9638587130e221df437887b70dc92e4e029812b00f12dce6208b73185a090464582fd18e92dce03e8c4103e600f493e8ca1038e1c443db87130de21c2c3be80e104562dcc21985cd0dc92dce65782810489029667984f504fe02945ca8b9b0489029603e8041014a1f3438a81c716d707cc0fa8c3c814b09fc67985cb050649f40528ba7176a2e4c21787e3175d029613f8cf309ea172c141927d04d62dac5b98b9b014a17bc5d1867118552e8e03e82f905f62e8c6398c3f049a2f5615582b512912e8e2e586710bdd02960528c9305fa31525cdc2f705f64a525b9d27d05062dac67984f50b961a8c0cb85ed091e43641ca8cd496d710d42148cf0969f087c3df4581843e15922a7c42f19010dd693e807d036e07e42928cbb061601041ba828319e6172c0e4870b0e261c4438687a10dce1d643db86d716d6153c5b9805306c601ea2a7c07d0a4a2d3c191854f0b0232925b9cb751702325421785ec96d72e9c5da8b6b17212d3e1af853d0d3a1a9c326807d039a08845a74b6b885e2d4e31885ec969f0be406587bf18f90dd665d927d06ea2f645c2842900820c2c03e81f9169e2d4c61087d6969f010403e81f903921c4c3ac832306be032c5ea437599760104185807d0a4a07e493e81c90e161c4c378875916d610ec3eb832306be0d541ba8b4f16ea032c66c4b4f8efa03842e690a9094a101a1bac77d00fa06dc5d38b4f17462e6c07085cd00c21e84202840708a60dd41a583c3173d2dae020807d03f207243898759061614f493e81cd05ee0be45b58ba7176a10c42ec87d704fa2d3c009801b18652dae020807d03f207243898759061649f45b58bed251230d421887d716e530d6664839719d92dce17b82f905f6024c11f84f504fa006c009853d00fa07345b98c338442021a5f6c30b24fa30d421887d706462d7c1af80cb18652dae020807d03f20724389875925222fb421b830b0a7a1f5c191835f16d54a463898759061601f4292853d05ee0be421887d706460d7c948827d16d74a7c1408b6aa53f2e040658ce496d7006c009807d039a08840438b6716d60bf45b052918b961764185807d036e1c2c3d0856f19f532ee03e81f9038a1c3436b8ca9197601f429281f90a9a4a446578281191631d417e8c40a53b30b494cc24d18814a463188c7499670d746594cc38a4616ac1ac854e98b301ec3d7854e988b16c42a74b8d971a4a245cf4c1f8a46153a5e6c5d722252df6224908696e317142b04b5b81c21b9685481bb8bde129c20340a599120a0c62c407d96b60be417d81bb16e21d7410e923f014a1b945e6807d16af010401a8b5680fb4a4428b82f905f614bc0f780510eba07c410e8c1f038e1c4c3738b7d188a2d8462a835700fa1924646c2a9056a2a7a5bec51705f20bec3ae81f1038e1c4c3738c8c96e74a245b9839716f9323617c82fb0eba08746468b81050a0be417d875d043a0bf45b54c8d85f20bec29781ef00a21d740f88c1f191a330c1ab807a991b307c94c8357050a0bf4646529985f20bec29781ef00a21d740f8807a979b1b94052923f188232bc142929896db13d411f46e5814a48fc17c82fb0a5e07bc028875d03e208743728bf716da2f3494dc51119514a3e3248560979b2fdc9478bc896c700cc37546e585f20bec3ae821d0a5e07bc00d805103e2307c372851700822d8c5a98bcd06ae4312945c2f102e92d8e0208517038e1c4c37886e7086e4a2c07f80df01c22fb403c8b62a51704ac9454bed85ee0be493e827d0bb2))) (q (q (ReplayFast.packedGroup 6 0x72e286856b0b9a0c442c781cb0f41163e07180470e161e44118c39d1a65072e01680e309da17342138047001e0c443be840508a60d3c0e586d306722e546c241cb811634cc05181ca81c7011c5d38baf04d600b40268047084e15f42b585cd062206d428a8bb5215e0384071870b0e222d546928d170e3e1e843db87e321e208c42f785ed0b1e194c35886110fca1d041614baf808e01345d78bb501ca038468c4bb5884e1454007802d008e17342be90af036a15ac188870b0f421df4276840508a60d3c1d98d4d1b16022419c86d2975f011c5d3c3b31a7101c6023802d009a349c0708d3b001a109c0388d9e839742940e54b9588661734070815d08fe42a420386ed8efa1bb25c8c34f1a3d2e3e9318400801b00341934b898cb6122a1bbc57d07110c962828cc3236e071a006c04b008e01340168011001e0c6c28e83250a360034216837696d716b4134824b0dbb091c124856d85ca08fa1bbc37708563a021bbc3770856349a1bbc4e50a06138c1bb856d0dba10ac70e8e6f04220e1c0e383b50e161b545ba8e6707860eac73b471988f6188423a46dd9d06386c73685cd04220c341c483870e161c4c23e83b50daa1df43738b751cca0d3c1e184531cea10241b2800900f515b61cf842b1d050c36108830c86ef10ac6d8400d89ca140c271802d0022003c188800d06ee1b7438c8daf1b4236c40da85cd16d61c2c36a877d171236a42b687a10a46369c1a7845308fe10025c4c389070e11f41da840116ea114c1a78da696d708440e4471989ca140c271831107663a0c70d85cd036a084438c8e65217a148c36a87a116ea0dcc1da83871cd91c6610885cd069e114c0e4839d0e1639b43be838908fa100236ec5031a4a34546938cff0b9a072c38887b70bda18c468d437789ca140c016801101c20ddc2e686dd0e3234e46808b6b0efa1f1469c8b858b9a1f9a5b5c40708fa0e241cf8d328dbb140c36e850316d52dd6291835d00aa0cfa5b5c5cd16e61f2c5b54b738de22a4a38dc5ed0c5e1c6a5b5c5ed0c5e1c6c5a4c7850de62a4e0ae90a88e3717340708cbf08091b762e680e10e36084436e81c68e371c6c2e687cd0bda18c46db471b81c21bcc07f812b1b6d0dde1bb871b1a252266291835d0aa11c6e0708dc304222ef46f143778a060ecc7768d9f042203840168c6286eb46ac35b91f9060500362818375001a419c7758e0b01c200b4038cc2903950036272850309c600b4008800f00e23ba46cd8e09036a1c6c2e680e1005a00440078405080e114c23e834f071240fc827805501160032038c5cd01c2139428184e3076642146878071001a1ed4203847d07120ddc6fb47b5836a1c6e3c284d98e2a1e42038c0e100aa37c41a78453080a1e14379871501fe01c40e3400d836a173407083110da600343e2878509b11c662e680e1036a1e4436ec70b0e221df43db84d9880a17b4229862f08ed0dd673f8e811c3236b42e681cb0e221edc3da42d18c1219ea15ec62b242d093e27284e307860d340e9c019070d074611c815105a106ee0ea82690e5a1c6a0acc1f3038d015e94980a500ae07440ac828d03a6145c020842703762f1c5c480df0e161c4c3be86f10202109c21f84d9191d06ee0208517215e1c4c37881d31772109c06f81ba83a7145c0208bc318b642bc38986f102be1b720acc1d100ae4a4c052828b0a2e0104127824103a62f0c0ac8bbe83a70dd415e81d28dbb109c08080e1087e31a21bac51706e90af606f8041084e01f438587130e2e036c3be86f102021b7414981f5057a09b236ec427087e320426cc4a5175d0af62e884dd00fa075c028805300b20674351819705f210fc07c848f16ea32dc2528043062a22648c7424f80fa2e3c5c28b9101be0a4c0fa81c70e16036c13685d1087e2e9a116c7d10c75074e1d68c6e83a3015c94980a500fa31745ca8bc9045a01f45f6803d03a6322c0e180df084e07420e9c03d01be01f412781d280af4a4c052807d16d6015c62e8b951792090401e80df185a0af426c929903a5176628a85cf038e09b406d870a89b32fb403e41d38bb21c2c0e384db09b209b438c81d28bb31c5c06d85d8857b029462e822d00f9093e120929c845b0a4c63a405796d64a4c0528bb5170a02945c78b7301be2d2428b8041061610dc5c8807d036e0bdc17c82fb052607d45498a65038e0af4126824f045a0bc417987130dba26e45578057034e46c436f8744976b2ed421b8bb882b3145c020807d215e2f145f08bc10e160a4c0fa856f049a1c7c38b8159045d2ed65da8241075a30da5dcc3ad17c12ed61d68c6f00fa0be417d8c51049a29941498c86975f03945c64ba38a2e01048574b8d8ba2101a5c4c07d038e07cc61f4b73971a2dc61cb8bae96d70294143493385260ada3c1c74f0fb51cce39987088eab03b4088470788fe101a2f4c12b126517660e984dd04d9029605285d918220a0494b8bf08bb302945fb85d917d24a243aa45d9814a3034052927d180a17342ec8b8917ee17a46798bb905ee0be413e80dd00361c1c3f3475597fe0e5c6064707885e1734185807d036e1f143db871f0efa1014203845308fa1c1c86c8bff16d61cba383c07d036e15ac27684e1069e149c5fd45e9981a13d45cd8be924fa301421785cd00fa15bc2f4800b0eaa2ee413f8bf50cde17bc3e2871f16d6) (ReplayFast.packedGroup 6 0x1adc8ab52bb8d86468295cc0f303414ade05d8091012a318c83ad217079d376e83a8de11bae0e5c6ed52b5849609a4395870d03894846908847aa567110423552b18a4e0d0a84fc135213e18da957c24d1e2d4ab609282a4a55710f419452a98082071a5a7cb4f0e1540fe6cd902d06ae40fa118c52704614a9e7e18d6b06ae3f3a952c3ad203947060d382e321e50b4606891c101a905f62388566826f1a8434c82d0825b045c0964133826e05f409952a3869a02fc12d52a1a46201ac2d18ca4a53f114c23c529d81e60a2a94dc14d20f14a6610a929783f63a3a948c6bd22ad4a0683b8fe50b5a3f8a931c06703d949764a182a9142d4946088828a9a53084c0fd8d28a2af06a48ab524d9d9637041cc8ed8a48b01742355239960a2bf425989d09d873b0c76c83951d9548c603581eaa45334a40ff8d36980b301451751618d7a06a48b0521d83522e5290bc06908ce0d3a8ffd08108f11b8601886e0a3cf16b481251db8b460fda8e0c1b307ed46ee140851ea36b06a41ef9084a3671aec0d584d0a3630f6c88a515b9d5a456c69651ad822e46828d2d1ad0b5e46928d6cee90b623b828d5c3c900d60d328d2c5ad1dbd463e8d68772a2e70ccc8aa845d0f0e1d9a8b0d21b24a20c0a8adc3571d5d452634c86a50c0615743265147a2aa44ee8d284d0a25700c469751178fa21f6c39a874f053205f41814bb58d762ed25cac303172a1d2288ac1a9210943f607781a0a1e3452426850bd86661172858c1ad214f0f5c84250a5835a4212851c19b01a142661ae8363202d4216361916d1a2d1ebe3d7807a976b2ed4268507d878a1722820d04109a141a630a863a9d870eb41cd8ec2a0831e5c30a8b94a077018488450378faa1eea775c2590b4936e67758ec3073e36e2775c3b1072e36ea5e4c18b032a0342370c05317921b8403d4ecf835e05c2732c3c521bd378e030834c8dd700cc3754dc3a49e476a6dbd0fd2489369e0d591469b431a848ff4c79835642c213cc4fb04f12d4e2838b5298e731e4639432580720c925ffc42d17fd2e4e1008b9280e314140384bbd84322ef2630c50918c1362601c81c69b0f00f40e34707885a1c1a6bec49b2439353605991ba9a770f848ad4ced843a33b264ac12119292056315881485c30b8491c4d1f8882445a68cc1a723611f5e18587d68e5f06e43974791836a1e4268bc6c320d1345605d90989a27132483e4cff8316065406b4cfb86b20d7c7604b7388662dca679d223040e085469b4089811215bc1174bed8a1201045f64ced8a3219248974cd58a5214ac356493383ea24ca14bc615052d15ae119856a9993052c24742ad80ee0ab490a4cc38d4a1a842f2912c997f13c42748560997701a41a54cb78036047c9264ca58a620d32650c065034132560ef82a4991f084c10c922898df323c6378c7906ba31ca637cc8f18de35fc1ac8d80991f325463c8c8f18e532566378d7c991f31e41b2901098e731cc8114c7986c231e2645c35506be3b3a643cc8706aa0d4c82e4c87a0820d7c81d41d58a4a075263cc36306ae40da639c36506b64052637cc6f1b260d546c34c6f86be0d4c6c44c6b86c60d5c78546eb83ee1baa631c4cd0176068262dc1a90261205621f92169027204c40a8500988b0eb41cd8ff29873166c2804c378d321a8433c4c358992479a619c2ab0552261a5b9c03d16e530ae2e7826c8e0f03843834c2982ba309e01e90a5038d1ec63d687b08b1f163c4ef4c218f0e1f42608c03118d5303628e832e97eb428c5fa4bd18422142c5de800917a1302621985ec980b29641ef8a3a97ff057c3388b7297f749740e34bf5807a03fa5f6c20f038d1b8638b86e0975701045d54be98dd21d925f0c50b041631125bec04b16f92f660dc850525012cfe24b8b3e837709340dd47e980a61fa23a8c0390ea10cfe1db833e97931494029820503a92f1e188842f0fad2f0e8f483be977f017c043433f80b2149c19f4b738b9a2dcc854478189ca496a36cc7810db12ee63268478976b44ac31d4baf8b9e17ba5d3c4cb099a1d0222bc43d0659115627a842487772cac1328a868773115c22a83bb0772429a5cac7d50c752e46132895296e744ec2f7498385460a9413981e10a01038e0718b7312fe12cc4c14b738936129c4c44251816609425a4d15101a124be1838927a2c21d2a3f2c34b06921f8e00784e321051d06030834a8c2311741ae863a8b1f279424c89dc8ad7199c0aa82d689b346d48e04339837a0882174c06b22e5072e174911481c7249c497892880e3085c918402d801a01c407181cb008e013468a80e10b9a109c0168011073a34cc1c4847d1692101a0e5c02d00e2072c0da879116e61c4a118c05903a9072e0e580710a2a038c2e6800d084e011c026802d002242bc385877d080e11f41c4847f1a41072e038800d084e173428a802d009a011c07090af0e221edc2f7866d1a49038e038800d008e013407181cb01c20e7469041cb801a01c407185cd084e011c026802d001e072c68a8d21036a145404591b309da15ac188877d0f421b4c202845306722e420e5c071001a011c0e5858f046213641188515008e072c2c7856b0b9a109c01683110f0a1c2420286110672309c3c84611801e13b4229834f01c6011c1ce8d848463011c07182308b1f06d469c41cb81c6011c0e581b50461)) (q (ReplayFast.packedGroup 6 0xbcc172934901324a1c3508491167d0dae89d836a967f2cfc8fa50758ada032c98c80a901064a7483a819323fe1a94151933b044147fe0e080f320f141d683a86990ada032c06484d6a0eb15b404280a901964c6435580c30d5203240d0907523fe13cc27c85a4a0eb166c2cf86ab0ada030c35480c90342032c350907521b211e4231848ea1fb091487e81bf20f14a762b680cb01921a6426b929ca68b1af41815319862a4daa94ec56d0186032405486ab0d524c6465f934509d641e48499375253a06829bac11f08f143f635586a10d52091487e9348967f47dc59f5373887e123a81bc5450d7240da4e1c2df13854dc680285ad20054dbe1328a8ca6db2afc4de84b3156d4dae18b932326d302ec1e74b958d7a2e529b3c0b700d9107620e85e480e3148c038536580aa431601990c4a6c70aac4af521d8d7a4872861c0332186070a9b0c067267527ae258849713d54d7e8b08ab6a6a7482c9ae4c95992a48829a4c577047d4d1628c9318a67b146c98c52e9835e02bc06850a38a620d2256ac18d2145276e27193449363007400c800f03be41fc036456da6a61aac2b681b313b64c9c8e88c6313612b462c1904f072a40b2534c2651291276e9a9856d07e226c24e9c265129515b6352847908f615b405489d30b3602ec4ed8a69264e0f3c235840b071129a64ed89d30b3e15b405480ad015e11ec23c93530d5603345348463087e103c205844118c6055c1728245059e0a32534c2bd0d4a11ac9748223263232fc275908093b7274c2b680a9015a11ec23c9353062a0d1c22f82292632453428c84eb0056041c22849d3a6a626c69a382288adb11ec23c93530d421a9406a8bc907ae091c124822b0aee0b6c9a480bb07920f1406881a3031a06bc4e9846b13b630dc248843d0ada08e46ed828b04d626c499e82b526b926c618084d10f261cfc07182b513622b4415f8ad504ca29a29aec98504ca253a54cc119022e2a629abc2f30bf23c6a13ccc9504f14d4e11485bd0ab64d4c993924726ad4d6e47283d9119d4d6640683d9101d4d5e9979355a3b611e2993c18d264d476e352846b23b60c6489653538b2e3294035821ea6a306fc12353498b4a4d1c9a4467f8cfe2bf2581c6bd0d822c0a9a7c9d1135309944d4534d95d209945364a6f95e60994537534b8aee091a9a4c533044529d653a8265160526c64d8826513e94d0e9a189eea68f1aac35086a90d32335498c934589ca16929a1c26513592b4609e813b15a14d0646e83d9118d2ace1cb8fd8954f2a7c5338ab3154e47c455c44158d421a9427d85e5082a00aa991c4f126454cee35586a10d521a6499d533f8aea0e1a99ecb4104ca2a2a33fc26514e1116e35086990cfd023e048808f03410196032834c87f30fe422d533ba23207ba99cc4fd084547460c591d0a66f09bc0e592b383260a8a90fc57521bd276e959847893a7487c23c46b593b627e44e989bf13e2045c1ef86b4a66b16542cb80d51bc61a948968cb723b648ec0c680d6a64b008408846398bce18e2981c18d2649184615a86108f471cb43d14cdd8c26046466e863aa5cf017409351dba60611aa39dc59923b51b860d592e70f2e1f5435d81170e761b8490153338c1619ea986c6a5192a42ac0928ca5261a11aa998c7430e990da61998119232a1dcc37b87690f1204bc1b4843108b146ae29891aaa3e30f7c19991f109a14b4e2948562a3e347c48ca4c87990e4b4a997c1bd043d4cb627784f50b49184608c861303521af417190f322ae1d243c487d50c214cae9298744a6530a8c150812103d54c9e0cd80d8a64b066c06b532389ee16923c5c78b1a754c860a482e7263f09bc16a531d837a0704150531b869a0af298cc5290ac130e62cf8c3884eb09d416a422d845a4b2a987c1d9261d4c5e2a292d6a62b1044245531380920442988c1d9044d4c3e13982a0a60f1a6435293068dc31b84834530d83820c642f18500a61709cc15153098086021a983c5f50c994c1676883571d9108b6309878704594c0e206847a8c7b06fc0de91448c7318f43428638a06b184c31d4cf399e6084c9114d859b0a40d41b1900ea603124c0c9846a94d70f6c53542ad822e0ab28d1c0b30236468a97fc11922ad4bf64ff83d913f9259e1ed83e512cd4bee0e68220a5f3194c1605115856a44528d1c3330c36468a975c47925d611ea97bc31d20214bd610581f31a811ad635a91a0a5e701bc8d052f19fc63f3c1aa8fc2a5df038461352ed887a11aa643cc87205e0d6480c52e98d4a46ac0f7806708d53c569748f14a5d7102c15e4f159dbe07cc78a514ba2fa452a395c72b0e194ba610581ff1d193a3e10b81fd04123a3a973c6bb09a13d2613790aa9e333d241268f188dc31b8487852e580aa0d045f4cbe900f54b8e13e828aa06f16cc81b863ca5c30d4c76452df937e12dc55651a3a3460f0287ec14d21fa0b5255ec2b505522af296ec11725754b6e6458edea5b306bc63150b9a17204d296bc2ab20d14b560ec8220a5a7321c8134c8b99163b12965c11925954b4613781ca9b033b241048d809b27364c10b820b1a694b3e08b8296a59b1244245814f2225364e76f82091b254b2e199861308b94b260d5873aa58f1afc26852c587d24292961c3f718dd4b061b1835d1d811ebe02a87af183d4afe30a82af0c75477e8ef8130a57b) (ReplayFast.packedGroup 6 0x2194132884a982f182c60b537988d611d29bbc2bd08ed1bae02986eaa45f48bc6ac8d5306aa3542917d22f06ba0d8c7b249fd93fa09945175375871a3a7a9b6ca2f07ba2892801c99f05ba287a7fbcd79118a0fa44644d7987ca0f9c4854d778b3643649b44ae187b62b826bacff71af235d41af8d769fef3fdc1b283631fe93fde7fb8361200543861e590e0996f070465b536b8a22071a875c50f21d54d861ab8f74a6bb3d3c7a883571a9d3dee7b78f7b06ae356a9adc2dd11653de69ad932b1eda0d4c7bc535b9ed23dd41aa8f8a936b0aa44da49278d82249c8b849d987ce0f644ec5355834e2a62976c47b25da11e24dfd2f106be0d647df4921937e0ad449051d985560ad44af506f835a06a44b44c33a0de2bf24aecc3323b2252615a895c914f252445353538d820c1a4a4c2b512914d06300828ea66b1b042db4e358542049a3f7c7ef1c694cae1ac835f1ec94c660d4812ea61b2adc1548984a2db45b4867530181d60442979c3571be1201e15a82ab100d4b8e0d6916f8d8645ba96fc6010c994b768ac916aa5671a2c1624983a63a260a958c2350152091a94ec1ad0352069c494529b88f6103c23c523984660bb412251f58142090a83ac6a1029a41d416c49bf937e0aa449651db84660b94122445b85e6116a8eccc331571229e4538822954f2a9c1474ac185522b0287dd0fb073a0ecc1d7901e83af06fc121405980b2075a8d8d287048d46761728248a27718541578b950a7a045c157913a9f6f3ecc7de83971f6d45d625d84a5096e2c8a8b0c5b10b5e419a8a0c331057944ee8b0919d252143f617282d6a15b1a848ba4d73835a134265bd07500552e4635586a926c245040f741378d424d5c09b912c95c735cc1ab8fca95630ccc7e74aa785ca4b8a551c6a10d4a0b9454fc26f25660b5254cc61505562e5209bc2f3026d29a602c92b092cf062c26b49578ade42b208ac115112302bc820417185e2040c0b844ffa6820f6c1f288ba822b045492384fe8b2b1a8435293008adb259c4b483d912e10956059825489ff045427f85970b26165454c811509fe165c2c98595112215b406780c709fe13a445c895714d21aac35481a10596060254cc6b511234c3423c46b58ab6170a27fc8910ada13fc35a894912ae0bcc90582ab12b92486155892092af092405480c9018643f24a4c2ab101122e60658246912313fc44889690962248a448c56d022a13fc35a8891103224a440d88b90b86165c4b884c5034e161c065895d0c2a1af412488e305b60b944c493452656259245cc0830b2e021435285bd0ab644b423c8cb723224cd2448c56d022a13fc35a85970d7606b44b384d10f2e1e4c3b487d50ee222442e180cb1171238e17982489173165c4b3824905b64292448c59700de14f42de906906da3f944a48957072e46e235ac987096224b227fc6b5056a1ad42b68083022a165c652806f09fe4d4444884e91172170c1eb88e29173020c2cb8ca50b7a2a7a448c56d022a1ad427f806f1122170c06788b891c7238c16d824891c744549488113022e04648ed8ab09173091c12482db05ca2e440c0489183521af49a88597010a01bc29e85bd0ab6238c8508249266a045c16d8a99156246d455144ff8106165c652806f0196170c29e855b112211e427f91db02261af40d49291026a0b6c37d845b0fb24b5c41782e31151224606585c30ab6165c06180c90152020c652808500de43f416d889108f2476445c91b1118922462cb847923b24a4408b889d236a224235ac56d01064cec08a8597010a161c35a82210b7a156c89d88a715c64cd417f82a906022a9a453c2a9114d2b8e35a80832676088406180c92276156c571513b85522292571c6ab0d421aa43529191225a484c83a85e5055217ec96f46b58b2e01bc89d86b491c701bc12482db22ad1ad64719351010a1ad406785c30ab64cd423c46b591c6165c0378ae30b860f5c8fa82db05e60b9412386b50302044c0d281350dee1d2485290f3168947d6471824895c74d440418597194a16f42ad8a9fa6064d52471c0830b2e3294042806f0152032406580c30b86156c89d90fd05b6238c54f8aff15c6045c1ed86c325e5238e2cb847923b2238c8da890ea3b342048ed513b92224d6c96e88a6a2630ebc6fb41d185ca09bc0e850758d561aa407792b8822b41d408a904185e209226efcddf1fdd060635586a9269206048984ddf9bbe0ec47e34c2982a24a6a4e9c1b301760fc406b4115822a06cc83a8247049215dc1729349016a035c1f891f4830b1b04181418181324d2208ad0750d42091c12482e526924a1c04c913b13a6045424882b526ba24ac24d8980822b15b483a824905e60b6c4e992392276091c1729349013202d401292870aee4d44042806f03e21a949a9929d01ae068c0c69041252206140c08187022a045c9b6930b054647d461c828104fe140c28f8329084e30a41f28ad316864d1432991d90e8930a67598ddd1852390a94ec06f0d561aa406781a11723044c94849d393a644ec83a824905e60ad49ae84af1721274e83a824704920b944e992870ada4a04820d2791bb5274e89d9075048e09241729349013202d416d856d00de1aac35483d7019e068408989d314d3049423c49d38d724a449ae89d314d206b42a29040a3eb4d1c2d28533044144ee83a82470492)))) (q (q (q (ReplayFast.packedGroup 6 0x329aa01c0bb07a5431e28990c6969b12f42968535169a1ab2a00c3e7166d4ffe04d8388a7f71a941e5846aa7db0d845bd532581764412629c015004e0442462c01126491eb66bc88c48c4b14ac3128500805b0e9c3d683ed27da00b49fd8c530f0a1c541868c0ea7f7109c21c9087009a2f8a629c3ed27da4fe4677843d210e012c5bbc3a917611eb61d08caa86f71314260808d0ae60dea016d08322a2496c1938b51005a2bca1f6d3ed09c64fd428d83ed074e33d4607835906ca33045bf9285008e018467791cf084e112c9fc8be3010e1e1401e81f10f592bce21e8b7687db4fd49fd851b07da314c1eb85c30b562bca629c3ed0a360f5c62985c30b622bce26184bf15e62bf4236919ea7fb006c08843ed87da303c1d58b8a87db0fb41d38bb087db0fb41d58c52a7f74fd428d83a719e90fb626284bf0b620fb43a853f587424fd206fc0df052630aa863c42f0646431c9fcc4c10986173420046ed8dda42a29fbc0c918c54fd61d38caaa7e710cc3da93e2a7e3025401553ef812600aa9f6c3a719f90cee26284c306754fae1078d86a7d3431c9f153e788de43429f2c42706514f8e26084c301c2100a9f0c0ed00551dee02a833c87db0fb43bd870e84db174413641598a2e05628e5c7650e2a0c3222ed2c723961172391c1b90e4517ce2f985fd18714f7e17c86230d590dde04e8376a7bb0fcc05c909b1a6f01ac69b53db8ab2154c28053058c421932960c6cf0b2e135c0c783d2a0db41b40f74f339e5e3ccc1ae8d449a6334c496093049a6f14e41a64d319a6e34bc1aa8d30a7b313b42728564a4c3145493040bd8b9202f41c345db8bbe176c35653d78c4a1ab42ef846a817b02f412f53d58a5e07b29e9c5d50ba61ab2160d1f905814f4636590bea21702cc88553cf8d9e0fd485f516d8d8206b41f5916c8c3b187c30e8500a79b0b6c14753cb8abe08a29e4c6c50cf14f1e34785b89d470ad4867408188d201a41a7407f8102000403f4de78a36421a521cde71d46083c1018e84944f290c51350a38692428c29a86aca78b33542b053c3a77a159a571cae31fad4f061ab8f70a77f0ba413085a3214544de927802b226e017c1304eff83e6081c77f47258b1616dc39282529cc7398c73953bd843e14bc2b04ecf89de1582032c4ef00c9379e7ac8de71d31290e5228545148505c60c78195015e3b3c0b8810924754eee02683289ebf3d847af53b98c024ede1798680a76b06b48b653b38ab2154c32c53b18a2e10c4070926ca75f14b42b14c5980aa16b428282170a460d7462c4991932209944d053ad8a524a3a4cac2df1329398e72d83551cc54eae16f89f6a6fb2cdc5a184a713dd1cbe397937ca75310ec8cd52f196020b8c4e749bfa5e226fc7e383531fa54e261328a0696e714545b94b9380622e4a775c5771dd54d5e28b9388a61f1b2426b46578cae4d5a985c62726154b3e313930ea55b0abc96751958b2246526c4c5111b11491631592aca46314e49184e658aea39921dcc4c507712f0e2628bc29deb01849224ea39dea07d475152a18a664a823f6c7ed054a010c9814e01879232926f3c1f91de137767ad8f4f076237221c9ce0107260e8c1d583911bcd0e961d28ddd07460eac6eb4ddd9bba0ec47e143a59fca3f241d28de0a74f0e447e053a18366135a9c2c0cb0b854dfe1fa85c2a247004c00d8086a0c70e841c78f66a05f14a428d8562a053032c124501f84361c743a44df991fa24141fd88f0872737e41c983a5203d37e66f6838d1bf13b1e51783e9145939e678a93a09c43026416780f302ad387e00a801d010d29ce0308ca493fb27f4133826314e538467088e209c2f0f9c52c4e119c220d7c70b8e1e96230f9c1f283d91621397e02f938493b312942588b1e87bb27641ee4e1fa0c610c47404e17885e10ec70b81f91cf138467108ec71c2207e4814902e9c2f10bc21d8e169c23384470f81f91cbd1fbe9bf87ef22454e961d483af1ed138c69d28e39086a38c29d2c439086e3dc29d1c26304ce2a0a9d0cea11f1607e4779539f84c629ea9cec5bd01a92726159898687bb27241ee89d09d1f02e40684a958a6607a2544c9bb05ba2a52397c26304ce2a22391c5730e461cba6acce8f1ab124de51882b5126d4e6e4a1826512614e4e4fd8265142d4e369c993529dd714cc7754f1d9ab608447524d439a863c7477481f71b35350e9c68d3903f2350a9c6c21127194e669c9916aa72f01dc09a4d099a120d5468753958a9615245945393a2b24cd29c8cdbf03ee3712681cd0303f2343a97acdbf040a36ca914c1bf04893a3e74792f524514e3e50082651485466e5d185170082466a9c6ce91040a3ba2725ce3d1c9610bc7224d3d841a34f2980c28f26020a229b0c50b20cd35069b0820f03ea35029b0d3611add4e2e10881f71dfd4e2628785091dd14e1e28585110a2e40b2788c38d1e214e1629981eaa7073b841cb8ed2a6c307e469f50b588821d524b0c9610a2a145c7b84feda16a10ec2188feca16b3f2c2198fc49ab342d46ac93611a5542d69c190b51d094e0e10881f71de94e066ac820f1a554dfe891843308763daa9b0c21103f234f2766c5cd0bdd3b1e7638e1108663b326a9cd531ed24dfc6a84d53a6c24dfc1a98d52a6c34d846aa537f86b60d847b2537d94b20994502537ba6f6099c1318884a6f7) (ReplayFast.packedGroup 6 0x141476445af8b5e16c48f345afa04616bc8164f0f8366035a782d1eb0b913bfe7b093709d1329341328a0286a314d431083509c9706fc030831500864fba0eac24d0ade0754003822e9c6b4cc48e04ded9bda3a240ff8ec89bdb082c0f98f049a7b34f410581f31e1d34f676b81ff1d1532be0ff8dbe995302ec05a838698b30c540de853918b241ea64ccc751d0e07fc75b4c7584163bfa62ec2490126091262cd30b0a012eae28b8baa9883046485c9240985b02e4130400d801a0ca2615c0bb0b2e0fcc84845fd87d646bc96345f38be617f487742d98476199416c4b8f971e0d02017c02f18b12fee1e18d3697ef0ddc893838496fb13bc2738560849f093c1e19083001e0044937834c96ef0f0c1a64b4fa3962dd25a6c2a904ca4e325a5c0110086460259ec2a9238d2ce6108928c966b422c14242bfa3f20afa265c4cb23792cc627784e70ac92cbe1f985c89637177413e4b0f8b9a038493942c9859209f22b5c2e50ad5262e55e898a960f01149f04af18d721d243a587d50f7a4f1c31d42d583260b52577c201040a18ea13ac66104e92b7e0fa81f71a9d2b6e69e8ef0959f3fb47254133826606a48e64ab587520e9c6f649e785e205da136c0e504d91a26131868893af155c2ae850093031a7c16a497f89e613ac2b0497d81ea4ce48e4495b8a2e142c7e349138562262a47cce35034123b627684e50ac1236e17c811d25721f6e31182a28fa7146c87f47c9a25a1702142c7db19522fdc28887d3048a236c02b80a518ba30b42b78c410f9201f463a8293038a1c2c142871f01b632bc117800b1855236e3e990f6902b0f0c81d47db988201f40f98bf68fa732a417d82f7250e0e6c64c47c980fa0934616478386360e8486a46918c92458a346c59123451a2615381cf1de119ce28a8bfb1d9918d6354869b0b81181e07084330b9a101a2fdc50b04220c348db88988bef2d3c0e345c7a462030469b4177835e02bc0bb4443a25a171a1bec1712209061e14090aa805b00b4a08846d06fa2b6a0a9c153280d05fe02193f0805b17dc22184c3097e13141be8b0b005a179c348817f030e1a241eb8adf1a6e17ec22f860708de25c458986350f0601bc84f82af248a2a9231ac4c5098212fc58788dd11b640ec29683ed23a2123a303c02d0c0e192423d46078bee0df42fd84bf098a2b7c69b84c316164914a05897105522a922fdc5fb089200b22fbc4bf06fa131456f84c3161600b42f3869102fe061c34489710bee2c4c23d8449102a4fb4a098aa48bef12fc1be84c515be17dc4eb844309862c2c016846f0c922c1ca0280fd24ca421c0268bcf06b62d522fdcc15005917de9fa8443005a2df401693f52116131425f837d09822c3c2cfc14b035e05ca221c02d0a321474271837d098a12fc56f94051bc61e0a1bec02d16624fd41be844307ae4794016851d229e0e9c5bb44438b3e17dc2fd844308da25f2221c37d0bf61b242cf862f088600b4476860c8bf712fc260859f0bee0ad44bf45f7898212fc2fd8af50bf6167c1be84c1097e18d43038b3b0d8e17dc59b46078b3e19cc3ed874f0fa21cd42fd837d0d2a13040bf8187097e181c9a246358b3e19cc2fd837d005a179c34684c1030e1a2425f94010d8e18d459d4673805a179c34886890c6d18d634a87d10fa61cd43e486730c0f0b6c17182df13d22b3c7b1932104d60a5c55a45fb86fa130426186cf15de0df436784c10bf62bdc2fd837d0d921b3c2cf862f088600b4303846d0c19181e01685e70d2213040bf81870d12147428c878300de427c4c045fb86fa1b242cf862f088600b42f386910d1211b431b860d0fb614643a7817f0d1217dc18385b119e917de01685e70d2205fc34485ab0b5e18d22cfc59f06fa00b426084bf0c8e2ce22cfc37d0d9a13043678b3c897b0ad4155895a888700b4a0685fb00590df6a0d84c1097e0f5c1be940915e90df622183d706fa464c22f91d686fb02ec1be8443283600b425f83d70b3e12f42ea865b0bee244c88284bb107917de18b88f9005912f625e802d0886181c1eb859f06fa0c5c2fb88f98a0223b628e93f48bef506ca0784bf0bee23b2303c5d7091e064c0cb93fb27a517de22184bd07ae102c2478193032e4fec356846507a5110ea0d940f005a130425e84c3097e0f5c59788fb11f22c6c4f38b350bee196c3038c3923c60df4280928b07a614d45a68af10d5a0d7c2218b4aa51712fc261941b281e2c6c01689e7166a1304597865b032a4dca4f3d40f283612fc2618b1b09822cbc25d89e7029604340d7928aa83b0fb4280837d0921506e1eb93a0966311249fa4aef95de2cc24bec4c109860ad44be4aef87ce2bbaa0cc1550cce0b52a0bc52d25054fb61b0835b192d1e0ea0b93ed194d18d618387830c69505e1af836516dd505652d8941142a504e157909ea8235034016540f805a109ca06cc1527e92cf659e8af88b3f167c1a283d2a80b50141af8359192d502e642835f18ed2cf61f38b3ca8130f9c84e8b36a80f053c01540d3835e034a8f0c3cd079e1a940cd846aa3af0f341e786a123ad464e245848d0d424782331c15523250fb632f86630a0100b6016940b2812502c01683ed0752501aa05c3a1074e0ea45d8914d195550261d08ca6a80f45445d64adb898a130c56d84c3097e131458583e7248e2c32a02ccbd06a6)) (q (ReplayFast.packedGroup 6 0xad462d80fb08a11b6e28386db0f394a5e3198ecb86260c643058ecaa51b06bc0578e8ea4af162c2c488051c96203a8f8c4fb09d213dc27883150632184c30a8813057a20228d7c6a507a943fe172826f050d32be2c891f098e70c547258d1526f518ce92b8c730c6620fc6578db3120532be92b863308fa46ba568c3150632184c30a90fe8c6731cc3199247197e32bc4238833108615144218313062e2b42945c4c3098223da6c2c313062a0c5c6c2463398e60c4c18c8825123a212408684510bce11b446989010c66491c48d46338c260c5418b86b90a8a18cc3ec878d25963fa44734c73a4ae0c4c18a84bb122a209448e81a5056a1af4923891b08da234c65f89010a8a42841168c7307e2239a8a7c3170632453a939c3150632224c15e88d6a4df133c94f5257895e495c6d984971211495e25784b1109121ee18a831910da0af443d524d862a0c6442e82bd109d485618a831707ae0f8c9b488baa41b1b0c35b8914a3f32204132890ca3cf4d6c41f51e5862a0c5c8f1c3f723af02ec1ea46518ca6194445851cd866646528e5c6c104ca16e28dec5890b1623747258880a377162c47051b7a3f20b820ccc1990d5924ce15087ce8e13145c9544407a55210bc92f42a18c460a821bcc4c30982102219bc62f12650cd62e68515036a00f43c880e10e161c543be8405080e0cd419b870906f21b4a8d7c9152347128c481519388b645a28c7c85d0666216216ac26f05420a7c34f82d48a4f144c92b40598a4e0162521c1d9043d0bbe63a8a4282930bbc0a48176a3030c4c18b84d8a2c7182c3404fe987e24da2772cee51fd2212238cc4750e3211aa8a9c22b0485453e40b8663101544a697a82112721440618a8319022e046487fc89f057a23ea87bd0f712221afc48b50f78d721aec4864fe99fd22452853c90d093624127f4c49b12113c5618b831917113b9677284a70966240a772c83f093220ea765c10d08a13a2613782889cb308cc1214e4b8b460c5418b80c107a9384618e8dc51c02127446c4e018666127447b4dc586260c5418c9013085a39626dcc49d118536ce0a591ec9a2f12d424e8908999f20dc657c0af18b1329613e828898b30c4c18b90fa974f180434049c7862a0c6408b8119138d1a0e060868295af09bc3ed49c7912a0af447446cf89c613bc2a987c88b8f36e492642cb8b8e097a160c2c11dca085475a42c18416081c7f442bf857e0b2c9ee82cb057e1b3c2e385971a6e42442cb82c10b8a1a548948237240a01849848cff0712117c24746cf859644d415f4639a3f24702160c2e923d61d0215fc639059640ec89391eb220214b49418567215609c4725824905b6238c820826b1e9208ac29e806f066211c43678267057e4a744c28b4315a627bc1588374857f0b0456b898d13ee04ec15f9152858312cc49589c722a6194c16046cfa53a1b3c52c89a109662982367c6cf0bfa28cc539c4b3132d1b3e52e899f097211bc5204639859602e49df80610be641ec0928d37224e021c0239309215608dc62c91bb049117ce8f58ca504c115a6356848305d5110e68b87490faa18e422844238e8a1a2c2b443459c8e3f1c2188fe885d7176c21142cb88860b2c539806126120d1412482db05d634f44fe939b0be60f9488a42eb80c24c240438247240a092416682db099e48c45d38741069a32942768535248a2d2c3df82f705da0bac356929d0da2429c2e1444380c2021c0228e1f26120d14165923100de0c545398db30e820d3427184ef248a1efc6578443273617cc667939288870fd43678442999f045c30a81a90d7a333a657c7bf14b6250450a86bd0352185408b8caf282936ce4e9872f1a7b0fcc2e14ccfa13e32be8ab85e7279929ce1a2923118e927761f18a2491f3463c8ca45f3a712297a1a8c497096212a44ee4345859601849ec835085970d1406585f305964ebc40a851b21f51fb61d88399199d0b2e3f685f3068a0f5c918806f05961d04922939b2726045c2388a730e5d0b2e3f685f32736448c0308087068a0f5c918806f07e21cbc165924521fd0b2e60280cb018e033c5d38061069e13b48148b4b048e0bdc16582c711f13266362864d0bfe11d2602c5350c424a0a166c57b059a08fa3f6d2310fda301469e4c7598ea4a6464c4c05868a01841e1834d09da48141c347eda4620d1460287ed1bd93016030920c8fdb032c1cc87ed03e632ba3f6cdc5041636ca2f9c061068a38041f986cb2076170222ec4af0952291a1a2c3450d96165c2e2434580c20d149d784e506a3021c984919d16950d161a8932500c24c244e9929d0e5e021c02389fd2462384422e845f08de0d1222ed39b13fa48c4030806f06620d3c744853502321fb49c98ecb0c3649741f5845c868b48c44fe8061010e011c708835101764c2406b8191264a274c3978e1f221a2e9c18a84750e320d1460290f70be61932708cf151bda31d464c835f252d30164fe86470d8a43dc78a8e1127450d46030923120760d443a0847100de1cbc6028e7927361fb487fd393022e29ce15492ba8b2f165c53950f7932212cc87b4c058e5e27f41ef83eb14f6098c60250f79412099453050b9822e0abc90a417985e205e27b1c6030a3d3d867b089c705c62b5a7b0c2dd275509768f5933f04b93b2e30d81192172462212ec5c904b914169c393571d96) (ReplayFast.packedGroup 6 0x1b6c24b889e827b001436f82b106320c5c331831515ae064c0cd82e7027a1adc55183d513ce236446e849b10691ade00286230d9a09bc15081d9039a2b5c0c693370db6239c43a84d70d6e1b6c1eb83f511c209942c187248db70c5418b8fe8827b001436f8ad70c464cdc18a8319057a1b6c239813d199e0ed418c83170cc600a400b8c59015e04447088832827b044c18c83170cc64a2c0d4879f027a1c0c3c484a7120223d446983fb066611623cfc319062e198c48484b911d51b6e0028623266e2b5c0c98319062e198c4f38ee485cf001413782a115ae064c18a8319057a0c5c33182b90db6217c3cf87a105ce218a3d0ce4b09d213c400b93cf177e21542b187a085cf126c41382e70fbd1e7e0028e4b10b2076413782a08dbf1e7c1548319062e198c44d80b1000a00a400f86df113e131c23881b3024e4804252882e8f4b11cc1fd88948dbf1e7c1548319062e198c36f479f855206a4158879f0632001413782a103b20c5c331885f0c464cdc251886a8f43463c1b88d848f3f001439a8623266e1cd43cf84af000a0c6418b86630f421e94440887d08e6127c43c47a5800a0c6418b86630166237446c8473093e23523d0c319062e198c18a936907e2468a3cfc88d0166239c55181ca8e6b0c5418b886d0166224c9b48c2b03960f5c1f888a30b0e116c906889f04ca44f42c188a88dc3188c15246dba222214413789328cd710d418a8319085240f231dc65d05da3c6a31bc371229d18ce24e89048b5316a425a863710910abe22d85c4800b001431982af0c7620dc6d984a311d518ee25a82ae89ff13fc8dd8874855f18cc1578849000a23d431bcdb31a2d18ce00282af0b5312ec25b88f487ff31147ff83951ff10abe78a82af094a0abc002849d199d0abe1ff85a9120a001447582af06260c5c65f88c3063a15141cd901c8b53241400288eb055e0c4c65f88c3063a151481643ff87fe00141fa9177107612dc475458d8b12162c9398e4b10f513fe2c4859111091206847889887ff001423d42af800a23cc1ff891d055e241c6d984b9108d0ffe78a8907055f001424e88f2800b001427f8911055e0ffc852858d0f9d0ffe00283ff122e13fc4888481111244cc2d443ff800a13fc488848111120abc41181ab0c660ffc13388690b1a421491c85a9800a18cc76588b68b1b001427f89110902222431988a703b2150e22d8c2c89ff00143198f15120e0c4c18a83170d92491c9d083f108da32fc46788e511fe0dc4199900f1b0a032c1d78dee890300143198f15120e0c5415786c31ae61e4c3b883ff04ca245c68a8d4d11c90ffe15786330d8635cc3cf874f000a208c0d58305219e0b6c453860b1d960a2413788b6855f001418a831707ae4da41ed88e482931b1c22d85c0800b16340a480050c663c543358427062a0c5c18c85a9057a0ffc27f83d70c761b6c61584810dbe46cc3cb87d50e6e1aec189831506320abc30a92bf255a18dc2a1835d06c6173c2f790130f8a1df493346db8c6616340a48315063216a415e84ff0c763c541eb92030dbd18ee3198f150b1a1b840a444ff8c660ffc18a85a9062e0c648f086c7057a16340a486bb000a3c5427f863b0a7a1b848d987970f261f543b892bf1136224c6a690bf10f518ee2e183fe8903203436d91b287ff0c5418c85a9057a16340a480050c660c5c65f863b23c20ffc78a848123661b8624b881689031aec25f8f1506260c5418b83190f2e1e4c37b86db18de01bc370881723e2207c40785450b12415482284810f491b8678a90b90dbf125c44d46db8f261dc43cb87d50d76203444788bb022e0abc30a92c9257e480c32a8aef00621b8497291948cab06ac878463b8b1a18cc22d91e48b5311e42c6d247000a18cc23688c11e2a23dc47e8cbf0a8a06cc987858d06260c5c1f880cb11ae0dc4898901c8b1b18cc23688c1197e06cc9878f1511ee0c4c18b83f111ae0dc46c28d9106ae40720a4c0050c660c5418c8ad111f60af444f881b055e052487b890d1d9620fc2c686fb0fb218ec2a288c68b1b206c0d2831506320af444f81170c660c4c09880fb0c1611420a4c1a9062e30ac46e82af022e3c5448184c10b1a1cd490d81cd226a220405986df027a050c41f8149116516363a2858d116616a4765883e8b530b749a2458d8cba15c630590ba87ff0a5c90a88ca852f0f7c1f588e083970c5418b91d6800b001494b87fd0c663c542528816800b4a5c3198f1506260c6408c860b000a20ec0d281cb0dea114407d82b50261072e3198f15252e001441d81a50232130c39a878707fe1b7c09c813b11624b440e5889b04d60abc14b44e18f8a3b321ffc633000a02c43058f15062a0c5c46192cb11b230dc1ea4005800a49bc31982b50232184c261866b084e0c2435e81a9026a427c62090a10dea1bdc37d85070a461e1c3a49235060e0ffc76687c50f8e1edc36b85a90b1a0d542b884e10fee491c3fc457186260c5c32a87a70ae23f022c6c5230612307c0f88c730fea1e8432a87a70b1a22ea2d4c6bd0c26130c18485450b521ea432a87f509c1001630984c30c6619ac213830918b61bd437b86fb0f0e1d243ec923524820ffc02a82b50d7a06a418386370c76085c283852306ba1b6c2f787c50f961f1c37386d700f6307c00285890f4219543d44c5b8c66046430583130632))) (q (q (ReplayFast.packedGroup 6 0x96002812f030611cc36d80290626005c18b8319004a235443a8265045219243f784d9015e0442012c1830db6169c27f8025027a13dc11f80050d8206a4154812f08e60c2426283e1045214f4324812910f621c43f8887902320ccc15d82e7016234ec3b987790ee21dd43b487050f721a4c8aa8367027e05042d986170c3201d4039832112ad0aee00284730052005c97481110cd63712094c12f043e07340c186db0b4e13fc012813d09ee08fc00281a903e211c413282bb0252101a161c0050052005c11492e90c92494215dc26506260f84059910b0e5243943a181890e8a1ee41e08d3b22d6472c1ae8355115e0aec6a24183827a13ec014837304fa0da4154818305850dce1b985a7027a001427484f1062a0c6414882bd0c4611d430281a9056214fc4318563249a215442884990dbe1934963886b0d321e4c16f865303961cfc3b8916f221e4dec2dd8d3a8a7f0dcc09e812f035214fc24c802509ee087c0ec823f0a82099437c82f305e22234259882a8df3092405784b11055150637c916e8a7f231c29f853d0e4646f42d3821f039a076444091f923961ee43e190e50e9e094c8b580b125d2479a29fc5a706260c5498891f9245d0dce002831506320dcc15e862308ea181429f82b1121a0ff4431453f83560c5418c8373057a0a44097813d05621b0c29f8865249a21544288d150232463c88783df195e35cc42587970f2602e42cc87890e7e1dc485e92e90d161a3c41383c105ba16ea29fc005062a0c6415e84750c0a188c1fe853f000a188c30283fd1e2a3b2c482849b108514fe257891a87fb1b2c2af864c86e704bc00282a90d6e4f2c45143698552227a162d3270dc104be00282a9003e005c043812f04420b141b4837325aa228c1dcc6cb227d0dce0d48005003e13c418a831903de0af43118c99241a060c32686990d96072c46588fd11c22214657890c86d30b140978017003e021c154836925aa4f3c4514369800a11cc36d8471058a06a4037836d06e623f447088f1110a13fc1b44373825e4dfa1b4c3d906d10db692388ca858b04bc00b801f010e04f400282a90442073403e84fb09ee0c4c27883150b4e0b1426386cd0db611cc1b981ef26460ee431186ad07ae1b7c3348db306da0f741328f7911a612e445f4373800a11cc36d847109f600a41848313062a0c5c18c92d504fa223c3f9889711262254199831d2026403c80a8f9f07fa0dcc29f85410e6609b21dcc00508e61b6c23886cd098e1b042d38017003e021c11081cd00fa06a427d802509ee0c4c2788315062e0c6411f81ef2646188c35686df0c9e19a46d9836d04ca22e47bc8f891eea3dfc45588c102860ee445d436d911a21e425c882a858b169c0978017003e021c154813d004a13dc1898315058a231c44f92d5047e47e445c8f78858b04f400281a9004a13dc18a8319058a0af431192d5193208fc24c836d0df30b6c122436da2de09941b6888c89330fac90a436da2de099424c84b310fa36cc41542c5827a0aa40c184fb005209f4161c28905e60bc43904183800a0c5418c8c170c0a11d415e889f115212ac44a412f802e007c0438005056206a4154806f027a13ec0148315063214f42af821d0c921c0c360818305860db4144828f04fa03ec15e86e1022604bc37c86f70ed61ef43cb8723058a13448de85b88e470c5418b83d707c20fac9b488dc86db0bcc178836d113e1c8645484b3105d0db60028313062a0c6415e82a108ea09fc22842c58352134447d91f91c96455446e42c38d8206a400288ab111e231c90a82a10dc213440a1826b02261e5c3c986f70e7e4c6407d828f05b60bcc161865311a5060e09e80050552005c00f8087043a06a4158853d0abe1924381802908e6060c44786e103260b1414789e702210b160028473117e0bcc2d44183800a11cc36d84710d820aa40378183112e23a446b858d0dc20f84089831d06da1db43b486fd0f764c642d980fb0b060a3c17989008307001423986db00de04640c188d507ce0c741b6876d0dfa4c6407d80fd051e0bc441a418382321b04037813d06120c4c1f08589066645cc8aa88f90d16185c30c87670eda1da439f87710dfa1eec69d83bd263216e42d9818301f60bf4875828f0e460bc416288ad01fa20c2381c00500de0c241898315062e0c6446588a30ff20af437088fd02261c0c48686db08e62384478833307b20c7447c91731eca3b0480790190c2e186413483730a2a1e8a381c06f004a13dc3618703047e392c14b914711c11c0e18a8317228a221465788e111724da236fc6c525bd1ade15482b1109d116656f8ada880f001431783130632355c6a88d5d1a5625841f1c5cd080d0efe1b18f3886e34f2c0024143828604ec4618db310650b9e189831506323cdc797842f1e750ae62179260827b0c6418b8663055204f444d84c105621b7c0d482f705720014014801f05ce224c22c80b92266228c1b8889f098e11c40d98127112e223c0d081191a7604e48f44371855204f418c83170cc6226c173889305620ae436f84592266228c2c481a907c64b1c3c9877106e20efa22cc84f000a007c27881ef10da1164451855f0441116617388930352001435b889f08e2225c4478119066634ec3b987890f4a116235bc26507c64b1c3c990e50ee2442c12891952372016439090f885cf) (ReplayFast.packedGroup 6 0x3d3c7a88c611d31007e00f8017010e01d405882b9025204bc00f84f103da13a42b18d58825f007c27881ed004a0c5468a913504c621cc436887505ce220436183df235a04ba0e7c025238d04a609482b90162007c03a84f103da094c00f84f103da0c5468a913505ce073c44f82ff1125073e18081cf04350c06440887505ff0f7c128421b84360bfc440421b804a0c4c18a8251219e1d2438e932b04350bfe0128005062a0c6446e910b0e4e1bdc39b923711f61884235881b022606a409a42e7803e005c1fa8087027d094e0128005062a223c68a9135117621cc0598591039e094c39390e50e6e1d1491b8777118211c4463412989d213c42b188cb003e0c4c00b8315025104fe0128313062a359409f8d66857302c403a8865109e0c5468a8859003e005c04382e707ea0ae2173c8551002045c18a8d1510b2009443183df25750946012815a816301d40128313062a0c5c05882ff058a007c27881ed226a0c0417383151a2a00148c7847104a10c060128313062a3bec1ab8ef885ff007c27881ed226a2154447868910e50b9e03b8805039e2022128c005231e218c23784a910b5056e36193b480eb094403a80b190ca207c012801f09d20c4c2788017062a232c043856300ee06b46b2407584a20c5468a800506320af4012862f003e0c4c00b8317010e056c37091110b324f3c23a842705ce01d49ae80b10c0a2b8c2e685130bda1f3438a8ba31d850b9e05c80251176231c83792e9230a20cc45582dd07b642120adc017003e021c18a8d15000a0c6415e80250226066c9938ad507ae0fd40ad913522ca0a6c17392230c92090414442e7804a0c4c18a831710aa463c162cfbf1f9a0e5c7ea415b82b6200442e885910aa212c43181a90d8632ba0adc017003e021c01292e9253a0b1440688bb1182231c43988330d86429487880b302b631e2162c02506260c549ae812f04c601dc95d88808577009418983151f7e0d847e742b9804a0c5418b8d671ad20edc6b54251862a0c6415e8251103e060c15c82bb11c10ae615c890d000a188c0128315062e02ec9b481cb25d20f5c3508843214a0b7416d8a9f11690aee128881f11960c5418c82bd11fa060c15c890d0d8606a46578a4311090ae618a8319057a23f40128005062611cc36d88cb11e2238403a833308523efa0c1c8fd023206a40128005062a0c5c18c806f026a232c37a87870306243423986db11c20ccc85e8fd10d0a37e48ab86631b663c547b04183804a0c5418b818325750946002831506320af4311855f07fa0094189860508ea0fd44df836c835b359c1aa8d6e8313009418a814386ae0d8c7e9413f86a635aa058c02506260c547df8d651d5a08248c74075804a0c4c18a83191fa23f141ab8d6c804b02c403a8025000a0c4c18a82bb027e157c7bc922f07ae050c68a80cb1036203c0d686c322de35cc09e82db0f262014872915304a104fe09f8189019602c48c0418980ea009440f80b1000a18bc1898315062e0c649b48f79101e19241f091071d423e247b485cd00820ae209fc0b100ea0c4c18a8d53000a0624324853d004a207c92b86c101620f5c2dc813f0f820b143cd8d7310350b160588025000a0c4c239881108520b0e2158f70857702c403a801f09d20c4c2788017062a021c15d8563245d0aee0128801054e202403a831506320af427b84f109d213ec4098017003e021c0588313062e3dec68a880f06663dcc1cb8f64852f188c36f4189816201d41898315245d060e1eb9369052d050e0588075000a0c4c18a855f07ea3de209fc0b100ea0c4c18a83191aae3ddc1ab8f6a8253021c91740b1804a02c4094812f9002098c40241298162009409493cf1002099c40f4129816231cc18082ff00ea009427d84e909ee13c418a83191002203c40d821504260a9c1ef836b10120ccc09440b18162001403a802509f613a427b831309e20c5418b812f1c96203c09e881f07c204fc238847310262044199831d2022050606590fa827f01d401280b1025e392c407813d103e0f8405c806f05fe0bf427d84e909ee13c418a83170632206c96387970f261da439f813f0a7a08748aa8c2d04b6204c22d8595045608cc41288170ca247ec405413f85fe0094097813d103e01d4725880f07c2206c96387970f12001427d84e909ee13c496a8809231a204c23786210dbe0094408881b0956209209ec0050d96157c89f412f86020bfc03a8025000a13ec27484f7062613c418a8319100a099440f8d150abe203c1109073057a188c40983fd195e0ccc302881b10220fd49ac92f68163009400280b12796207a094c2bd102502c6002802509f600a4132880501724ba43fe8229043e19240ec91db04fa0a2416182f308e62094259881a80eb2034012c025000a060c23984e909e201d42b180b10c461b7c15885a910b502c601286b680eb0094097800503064f3c1fa9111058a1ada012c183025e00941b8800511961b6c470847111fa0ccc23988f10452192415d8195000a11cc47891ed0c65009600281a90552060c36d8471025e04f401288ab111e230445d814302321624521887304ca02cc0c4872904a6073410f4025800a04bc0c18473027a13ec01480250172290c13e82c2804b169c00281a90552060c36d84710d9a131c99180250d16193c9ef889711261cd408c878b2179)) (q (ReplayFast.packedGroup 6 0x1a260028c28828b00140a24685800a26c2335c0051929198e00291fe8cb3001461c4653800a330a328c0051b85193e002923a8c8300146db4637800a4882319c0052199189e00291d28c3700148c84619800a44b230bc0050fd5173e00290ee8b77001432c45b9800a41fa2d4c005210116560029078805700140154501800a14022c6c259048d15062e792608a7f07040de82a08333065c0cc453389d613cc2b24253874e094a27fc58b239513ee1eb878289ef07cc56f44f18cb619e20acc04102b113a628c93ac862f0c5c6a0427989fa09e2190c40d06410b2607982c8895b142c9f544a1889230521f7c3ef258112660168bd6882b00b464f4407805a337a1fec02d18cd0fee0168c7e87c700b460143db805a2e921e0c02d19c10ee60168cda876f00b46734399805a32d21bec2b526bd0dce27e841486e32c44619436d9aee500a1b4c2b5243909e63138278866b1af498b432189de4c6a18eccfb19150c6615a9290862f08349c54315896e2762189c53317210c2635e92d6860311647428e99040234aa17fc0bb21210b9e29e80168573201c15c88a485a71b2486e42c58552429215dc3a11ff10ae615482ab1041075e31e81d684a70e6c1d98df284a315240d482b1002d090e8948d031a01086e27581bd09e6087c2b141d7843620a40eb84b1248e21fa10dc2f12451075e10d81d703820bcc144421b9116086c25d88288437222c0eb81c105e20a3408684b510ed075e0df81d710520bc4057824283af075c25d888a83af0bcc1288829038206fc169886f0276220c0eb86c10486028440181a70436058437f874706060ad4300888684a30bd491441d7838206fc16d82d310de0b7441480af03ad086e07e860b10ed073e782914483971aec8344189800a0df20c1c5a3267d04f6297821d223504ce22f82e8826302ec93a412fa06a308492041298c82191c356411b9602273c2538af48163418c86d4029800a198433293da804b128425c84ad1675007e6e68f6707623e1200bc6c1125d001618a84f1062613dc27484fb000a009400b801f08e61b6c406880f10220c7423881891025007e08d801e802f046c00b801f803e02c42d391f91c9604f4098802506260fdc094812f1f85005e0988029002e36cc00286db08e2009418983190266235c46c831d07f63f12099c1310052005c6d9800508e238040128313062a0c5c16240298db600142398471004a0c4c18a831711d2235419982c4802f00a40028473002e044436d8471026200941898315063204cc41c8835066638fc7e884311f7d04ce09884b901fa1b6c002847102663c5470841338db600142388025062a239c48083331c7d04c608d8025000a00a418980170632231c23988bf026204444198acf0972180446941318236231c0028473117e36cc6dc40b18236007c01280050162231c23884731182203445f811903524d4c3a486f7026203ec07e883305e24492058c01f07ce00140e584710306007c01284fb09d213dc18984f1062a0c5c099880f10260ccc0589353034e1ff40578dd91f9a0e647df40b18266007c92b86c10e961ef42dc854901622002099c01f004a06a49a9874b0f7a1d2437b8005039611cc23886cd0d82086c0998135039e03ec0898119138e163444b80fd0b72188c15188390a7a1934140912484370094189831500de4d720e5c01f0d82046c0128313062a04f48de881b035244049a987490e961bdc3de81350b720d741b18fbe8307046c00f80250db6072c09e91bd08b624542c1938d0352206a08dc01f0236099c0c1411b899e04f40128183214a0b6c08d821b1c960944129880e84370b6c00f8265062a0c5c43a9369039602ec22d888d20520b8c974882a8237007c267813d004a429416d818304ca169c1da821b04a6094443983f70235094e267813d003e1afc0128005062a0c6403791a11b4e044c07d828f0c8218149bc4251804a133c09e90a505b6007c2d384e9062613c418a82510ac64b0c42a4251800a13ec0148229043e476c32481d91949086e00f8265100a0ed409e801f0b4e0fdc8bf8025062e1ff416e86371fb106261998fbe8307007c012916d242a0942058c1f101620c4c0128f4f06323d5c0f880050c5e19247ae896107c63a6209fc5cd24be4aa208dc11b027d04f609e801f242a231a09ec723003d04a600f800508e61c8c002846f08e623ec0128315062e4da455888dc8237009418982bb06ae3f0a03ac35d1f7d007e00f8075023604a44658221027a41ca094c01f0236001403a812904420ee4839412f863a23ba094c0751146009418a8313000a007c08d89bf07ae04a40c48229103e045c95d818308e22432094c025062a0c4c002801f1f7e046c7e3852303e218bc756895b188d046e002801f004a0c4c2af86491196046c7e58129025e38f4189802506323f1418b8fc1062a3efc18483351d5904be002801f0abe04a44788473121a043442190a709663c5448d412986260014012831902363f14324842b1f95046e0028649004a0c648388005003e157c03a88a30c9200943178315062e0c64478846f08e623f4486881f0c36046c0d581291f9a3f5c7e891890b9a144c3c785ed0dfa1f14098877d0e0d04a603a8005003e157c451846f11fa046c40f8473121a232c012835706a64aea058c025000a18bc18983151eb2) (ReplayFast.packedGroup 6 0x210c6b8477385ee1ab43b988268c4b15fc312488f820e00aa446cfc91ae20d5c7ea488b84e2193a1fac12505360fd423a4889a272193431181ee8df3029c37c48878d1216a40d0431d863a4b6c9708ed09093006442448858bb6444a441c5a908f122060c8819f01a121fe907937c90fb483c4d684bb151921ee43b808f02ad21e63dc90fa90ef033406281a08c530064314486b90d634241b192f290eb274c439c5c921f521c62cc824b03ae0bec365861d0d5921be1548a1a90db26942588a5c90d737946f5835d1a0d21a621b87c6904f19842804629801e209a265c4cb0c521402432c6650a01218e2ed885f8eee444a42ecd6b1fc60d747e7485b82a6124242cc5790d59215636684d690a31c04145484fa53603e2425cead1d6e0d5475748498042049a423c77105152116855847890873f241b08fe4907f358c7d983571f6920ee922847890730d2c6f184672192068241bc5950c9e027a41aca6705522542419c69d0d561702418d03f2132360c1aa8d8a877f3ccc41883bf1a8d20c61aa83571a9520be7948f27071a3caa416c5c9072520a6414869f0dbd20ae0e6807d034216e43c748298c021b1433d482780361bf2412cd391dc20d9477448238d3e1a5432647af86ba1eba2f9c0611a6e17ca410c79b0bba0a3240fc1270341173e30e85ce903700c45ff481788ce0d2a409c4e303dd03ae075802a897b4abc7c6449b897a126c49044bd897a2be2408cbf52495203e40382a4901b054c247480b88b6173a06bc191033e035a404c3ed0915201e34b86a50b892016237880381de049a400cabd26c6262a1efc3df0fbd1ff67578efb03e63d423fdc46f08d61a5c34f86a50d4e17143cf47f98a2a361a3fbd23d250d198e0e086630b2a03bc0d047f59d663d540f98efc84c3426c81782608fe707ec1038e8c87bf1cbc131826713fa0f7c53d40298036007400c85530051121e243819882a305440a6802a8e4b052c39247f187e642723f7c11d01f11fae8d990d31d451f7e3ef87eb145a500c4ee47eb87d60f84a018a388fbf28bc52c83df280628ea3ddc7bb0412082c6ce47d980ce018c0d047d186c608445d547cf8b9a1bd23e5c03715251f26289914285974a8416592308f8f1f1c73e84351cb91f1e214842b1cc11f1604c81a08f773a9c7cb82111ab91ee61c383850af2123a3d4c0cd0c65175612c93488ba718343d485d30baa16f42df86ac8f533b3c306432b8a220712034c32b00d11b3e19586ce82e70cac0b94129865604a22b4c32b0ad10bae19582ea8f4f0cac84a47a586562c6a3d1c32b11b51e8619593d68f3f0cac9e2408f8656023a2edc32b0bb51e6e19593d28f2b0cac851478f865641b23c5c32b27bd1e1e1958cd48bbb0cac2ee4633865618ca3bbc32b2425189e195862680b70cac02d4775865644622e7c32b0b9d18fe195863e8ee70cac86547718656424a356c32b0d59068619581a08edb323c67993808ed7017c10e917a8ecf13bc27385628e8f1c3436b8c1e8e0717345ec46a980660834339469b852609b222ac52f0ac50e2e22a838a8c6b13b48be44cd8a2a2eba264c0330ce5131e2a2854913450e3e4e189d486570e3c26484cd06560e0a1c7c635098e13341fb838e8c6b1aa434d85c10c6a1334264870307061d1c8a6876719a518d626684c90e060e0c1cd83950c6a1d1c8a68cac8e071a6c19587470e061d9c669839519591d9e1d6839b19390e3e1c783a70736331a1c7ccd3071e338a381c4e509f213d48a687028e8f1d1c5d9839d19a51d1e1d9839b17410cae27284c9099a43a41c2832b0e8e32b41d98b988e8f0eb41d78bb28e6b0ca4193800f21651cce0d4913a8d6b1ad430c85c48e03180c2fa8500826f1b1c09b418985e2062209bc1370b8912061a0821909011bfe0958b0e8deb038421884048cbb10f4868465587663dba30ac58327190dbe1b7811717850fd6302828a86130bcc914406980d2328212ac1550cce0b9498f41738c4e05ca0e5c6f502e5069e179916282c314541078cf716a50006000800901fd01b6279852f0a5a01b401540298ab200a4098c3ed02ad04b602480a101f602440748163025a47442df83f507ae062c098855f027214f4997802b043e07340ef81db2626058416d82450456069c0e5892913e2440c4dd41cb92421b0c8d387970f261f548728255039624b408b865484ab269c12a89b6834f4a7417184b105b6069c1848a891576197499943098d7a0c243f087d1129e25c48728254834f2ae45458b13130e0aa405984c50e65058694e870102c21bfc3ca8747234e185426281a715722a2c4c382a901661cce08b91de834f069c4a493448e03248485289f1034e26ea12ac59104a918565528a991625069e35e83090556185488b412d8abe064c09c806f0b2a08743319229053e0b6c09687fb105a211408b8318825b0ae491482db034e058438086ff0dee1d1c9a288a5025a2082394c6a50d321932367c52f037a1464322863f27a615ec2804005800a1b3a393c00523dd1c96002897c8e4700145834721800a275a0bfc00502fd1c76002941c87db00141f64625800a1892381c0050f91054e00281528dfb001489b46f9800a439a37ac005239105c600281708db700149d9461d800a187235fc005232d1ade00293da8d27001465b468b800a260a09bc005026d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c36586430ab248a43b98955040219243d3886d192219b4649401d817a07ec1d284910b7a007413a80af048215642a984f70403080446c83ed241d13de46c914d0b4e1e9c43686eb0966164a100c84d05521ffa0fdc3a5092202f42de801d04ea1b2c3f8875d229a15642a981fb0f4e008c22c8ec283f701f410081fb16c1124600e91d1074a02a436587f10b8a4cfc6d080af04ea124427b920f11b113de36587f104ea02f43ae84f6803b02f4324801d074a02f42ac875d0d961fc413a80cb0b8a02a42b6933f1b4202bc30c88d9105e11bc903482f91b2242423a4653923e164e15489928adb032c27bc7f306a70ac42b6427586a61b2c3f880bd0eba0e948a685590aa602bc46084f7245209142e482750b7a190c3b989551f6d09d63659229015217148e8861904ea4d2227bc6cb0fe20e94057859307ae13dc4674593874a09041a986cb0fe202f43ae914d015202bc6d085c523a24cfc24886b710f90d4e1d280a90d96032c2e285930d5602f406180c90ab202b4324835324520914329823f00b60b3c1444353874a090405486cb0fe2032c2e2933f017a40ec3ae914d015e1adc1a988cf25fa13da1a9c3530fe629ac42b46b7905e02c41268efd0d0f3c041d18ef8874b02f434380d5110216fc35b83a50a36420c1248247225e15940089135059a1e1a1d2c6b70f7e0e9235bc0bd0d0e03549a885bf07e64e744408bc90ab21adc05e8687273a22043d38559118602f42ac868701aa0fcc2a9939d11021e9c01190fa8d6f459489a823511564f5435b800f0bb6420c43c48c3a10609241238011059922ae11b91648ffb235c49d46878d0e1ff43df41f580fa07d40fd8bea907f0ac415389588ffb1b2c3f880bd24f21fd643982468d0f02f493c83a5874a091a1dfc83f00f90d4e3f981e706a61ff21d2c3a5165e376a0f3c7f51e9d02f605e8d3d077e079c9c280af0eda09142e48687241e231a454c99705c628ca1dfc2e503cf24b43df80bd0b860f5c69e88c3015e1db44aa81e7048223949ee890e83cf24b405e80af11861db42e1895507ae22a49218d3d015a02a42d3916512da41ec0f388ab0a0a20c469883bf065615bc38787b30b0a4294499496d8eda0f5c454890f115625b48a884eb11064bb2487c4f7121d25b64188d31077e0cac387872d04d2093477c8c6b1a7d230e9c280bda6a202f40b888c28377014c29281ba91871db43c0c8e710d902f649687bf1a7a1e0492a88c32236459411b80bd09c6496c6ed47819a7a44d43c04087a40a448c043847900b63bd490881568f03091c2e492050dba1e046ed495592da25524b8cf5906be3d3a496c971270a02bc36592430c9a17043029207125925c69a885c090df21bc4a3401d803a0704886828a92db0b8c16e8a2292af0c7473c820b03e637b41a98f0a92ab26544d24951896e12ec5934933897624ca487c3311836356452e8a39140a267c71a9194829b053430d489d960212ec4e7481990322274399890e919f253c23788cf1459253e52e8a410972267a499c9ad04c6267a31ccb01139e18e44994949a5e22522409c81309da139493848138dba004400c8813210525264b48a9b0e662bfa499c9cf23522b0a497c02910ed215e5388857145924b60de8d5910c11bae03e828525262d5c28b81c70dd61c3c5b08b5f0e5a2e0248ed34900324cea329c6ab0ca5246e16e8ac6922f02142ca85a90eee11aa48ac0cb055d2446179860102921b6c78d490d813208fa42bc2630161214e91482db10a6215c8da87fe85d71ddc17544f7895e12c44d984f7134905c697482f102e1242698a920e920f076489a49059a6e14b4922834885c309ac1704903a21240ec8c349018ed64914a0b48ff84e6186247ec0cf018e0682265c4cb0d5923ee0e6807d00be47443ec48c188b23a6469681fd1d0d13de131815a88b3116427b8209040e34fa41fcc3d03e62fc23facead03e63be21c2c09b07091fce3fa87f3118119a697586688157029c055802a8cdf20fc3378ae291f33d3c1a98f5091ef0b8c85248f5822e4af2084c103021200aa312c69f0c4923ce23c862b25d91dd60229123022107a60e681e900fa1dd2478c2b1056625b2477ca3314e628b2475c153091923a624b84b11339239e257923291cb3ed46b18eab16723eea470c849034123760a993fe91b709f414348d992820aa450a48d78552284246ac7710221234e02d881e919f28545028a4b14720f6434648cb896212a44cc48c794a612944cf476d8eda488a18cc1190631230e2cc8e5e8ca71a4c01587770ca523067508ef303ea3d5224ac49513d922de5df88b68c1b138c277860c917f40e4812835520b51bfe01886fe91773c5c7888f0682631dcc098462d8b5216e431648b7a40a1afa45ac57b0d5922ce29f85c09163056c51645c18d96001492185c10c9a164c38048af8a3a420a456d2e314b9205e034881703411f8e41193050f29079e0f487e303cd22ae74c8f5b1a9e3d447ac92230a221eba454ca33095e28b2316c52b0c591ebe01987ae914f34ac74e83571d352296646896d05562552451c5e10511046e907811a855f1b1c157489f843a4e1244cc0c91131226e44b821e9133030c3b885948ceb146433a879e912f14bc3c7489582564ec2449c259043d1c8e39180570eed210e315866a8ccb19843328720904f) (ReplayFast.packedGroup 6 0x3f92014c8f91ea9007614582c9051d00169238005003a22cc0144005805200743118005017a02b4054823a817b007419080290d9604740c6819304f216f43c580bd05f24d4456a92050c4e091c12482cd07ea44d2190c029003a00143ed4279805200743118005017a154c9e8932884eb12c425789d484770a8c98e85b881c709d411d4029803a2114002c01d05f20704071862304f2001405780ad0152031406685b9034203cc30d88b30d9616f401486ac800b09e4071801d0c460be445986cb038200142de85590d5a1774280857b048d09e607186cb038200742e185c50ab223fa09bc42d10d240aa071c0e3017a345400e8d3d07e6201c09b9231224e08d403581c104f2038c05e8d151a7a0fcc3e980d5057e0a769d28dd322be373a13cc0ad0c6d04de29682a5248a04841a740e38382007417c8279015e02b405485b9053a09c413780e3019a21ec48292ea81c7070413c801d01c60a7405780bd026e0c82184c3091ea90c868a693d921be1e0415c83530162084c6c642bd9ad6082475942b989ee0e841d38fc881c702a40e080ad0b720be406580e3101d0a7600e82790152070405685b9015e0be42e1924310ee0a940798d3704de0af213cc0bd003a0be413c82b90b7a24142df93d9166209bc41d829d0d5a238c33442b9803a490c15c8ad5054a34dc12385c911e643ea163c247058e092215cc279017a007417c9123240a09bc15c829b1a6e23f482082bda5d6055a15cc01d017a490c1378273240a070489a86bf1696011c27684e5048e447c87d42af8b92091a13cc01d2606035440385c3054a49e43b5887322c9038e0e080c90186017c07181a084eb0ac44e4423b94b60ad44a0420188ba253a092c47925360af205ec01d017a02b405481250196227c4038161a63a1afa092c0bd003a4cbc05680a904f204942ad86190aaa14042dc82f90cd6087c34b869f053a201c0ef87f1019a031443b861b0ee2054c14390e9048215fa092c0ad01524cbc2dc82f90b86089c921887703be0a8c071c0f30c3502f69a880bd01c602140419351003a241c123824905ca4a1c6158124825b17340b0412588f211ec922862b024a061c190876b03c234dc33592ed0a3e0aba071d351017a2b5406a801d05f211e43158229273a156c2df8247116a1a2a05ec55f0b81007600e80bd01c609d405480ad265e195c114813705e615542ad80cd018a087c12285010c8208ec0f7882b003604b446d4131a29a08a2071c0bd122a09d205ec275015e02f4071811b92ba12c449040e3817a0074100847904ea02a405682b9265e16a48a680af0ab6155410f923f01c60fcc2df85bd018a21dc69b87a1025a140432081ef0036046c120823b0f4a0a1a08dc5550ab64cbc2de821f1a6e453491f84790b5216fc3d0850107ae0914164813105b6087c69b81f1214a25248ad811b111904c631281310afd046e23d842721d211f4908832b075a1c2c7e28f9b1c7a1df40708b8c81c7007415c821f039a02f4100847904ea02a4056932f0b5211ec8a680af0ab6155429e88071b420dac69b846b242210fc20690e90d6a18642808b3f0236483c07186af0afe209c3f082410cde2aea1b5c2b923a2007410f80bd040209d4054932f08f6156c05d8c2b1a2a306c32090d717ed0ae600e820104ea02f423d8479015e4a748a6821d01960e9491482b905b6206422187f10d3a0daa221c1bf09210dae06180c900de453429e8d150fe20cc4233845f0d5e0684096836b24520b6c22188cc874b0074100821d226a09d406180c9019601bc05e847b08f202bc94e914d015a02a42ad853d0b52165494d87fb0662165c81d85c518561abc34e8887186a4a1c1d2895d09360dae1f2836a874b13dc1d2868689ef3f941d68fc2874b0c241d38f2d049a21f2184cf5b07463d3a13ac0bd003a080423c827501aa16fc1f98ad511024e74997855b0aaa087c1238d370b921e8428088ab03de003c84190fa84eb007410080bd048e09d493c8872855f08f4280427588f211ec123824926a2087489a855b0aaa30ac68a83f3223e4a1c04e846708ca117c6d08cff058e16542f2844d109d080600e8201270a08a2100c01d0452170c9218833003a0ce405e80cf018e09d48b2823527ba080213ac01d1a7a0884123881310e5080648b8478828f0aac4b140bd803a157c19c85c080db2a6c1548968803b01b43df801d0612244400e406d89ee02f41d293d90a66007415781470eba02b405480af0a7a4a7410083d7018a01b4348863b11824a5412282db214a09d20a3c0af0d8e0bec8b28147226644d412080cd27aa14bc931912f00361464781887a874b02f400e85530ab20e9417d863d0b3222ac2e743a5817a1d7400e84f71182192436387f1074a1b6c85d44f7803a245415743a590a62182157c8e300390806157801c829308f412340bd829200761d28201226a02f49ea801b0a5e45941209133003a2cc42b2827d0a320a22100c01d0f7e0802207cfbd1f720e8c7d9406d8a5614b423d84790b5211ac207806c84030e9410080af0f01124627c81d721be1ada13aca151532296a100c0bd0eba0e9446080cb24f21fcc0f383a31e023ae40f98f5a83f703cc0d0401d874a02bc05e86cb0aa6156400e82fb0b3244d445585c527aa498c4978870803b0e9405e80af04ea12442de81fb003a)) (q (ReplayFast.packedGroup 6 0x7c064930900b6058c3ba844b0052073c00f80c92612016c0b1877500ba010c03080cb000a2efc043862f0c0a1b84058847307be1fcc0f388d90962194a0f3c42707be3acc7e18fe7063e110493085cd1fc102c600f8043177e4c2402e86e10196283415c4087800a00a4043801e8053073c00f80c92612016c0b18775084e01740218061019600145df9123240a0f3c317846f0c0a1b840f385630ece0cfc01480b107121224184847308190c263f98308881b0f941f3930c867f28347a78e991de23d447aa8f5d081a01043a98f090daa173419f8f571ea6121421241e79ef228340f343cf839e007c064930900b6058c3ba8427008601840658005177e159c7bc855503cf0f3c7a741cf803e073c0f3930900ba010c5df91230dc2454492484e7154d0fd61f28e1686133e347c793c90cda21ba0f3c01f0192079c0658855039d079e0e7801f261201740218bbf2246079c32486e1000a1d9c55341e783ce007c05781cf0c5e4c2402e8061019600140218bbf22460c2418e89570dc226fc32b83e71cc600f41fa8475084e18146438aa70b9649821fac6e111b211bc46543df96220f948fe872e8613007c984805d00c2032c0028043177e1b8463a8a0d0d5d079e0e7801f2612017403080cb000a010c5df912303ce1d9c32486e1154d079e0028f790dc20bbc5068ec71161073e0028567003e03240658043177e448c902806f015e0c240e7919f18ea079c987846d09ae1a6431286fd07e9079e00f8043177e00142b3930900ba01840659123240a01bc47992ed0f7e1a9494094030dfa0f7c24341cf8612007c00280878ace4c2403080cb00862efc043858d0f7e26fc4fe81cf017a079c357458d803e032c06480430c761a5c26b4087803e02bc00285672612018406480cb00862efc23c92450f7e26fc4fe86250b1a1a940434309803e00142b3930900ba018406480cb00862efc891830922a2492427382ef0b32135c34b863b154d166697688f30d4a1efc3ef8f548613007c0028567261201840658f790aaa0c222c6c2332289124e0a984928aeb48a40b78c5282db1b842c9416782da059c0d0455385f203bc8f9452b814a03ba0fdc02b01df03bc0fd44879cf217921e7c2ef079b2eac74c41378f8e10e409b43838d4e1a7432642eb84162eaa160c23b07050afe24382ea853b08ec1c4427584ea19546e54275875a0ebc6e942738d8a193211dc57510b1008e99f802283cb4d24166418f879e0f348fe818f0336060200fc01f24b6139c2728047224648148e7844b24ca1b742e28aa6830f0ecc1cd8dcc803f48142a9852b030e007c8918bbf0b1a01148b491852082238c12482db03ca446c09e84ef0c3e2a9c3028875057e45a435f822b05f6448c00283f70d06191c2b4823b0b260b04100423b87ae0afc0378ddf04ea212c105859883cb410400f858d230a45a415f86bf177e011417d81872246481470f800503ca19a413988fd02ae21d417d83f704761a0a0c3c01f240a0014123904111c6092417281870dba27f4299928709da376c2e3917d0f7e156c10392450539061e0c3852b839e43ea0c3c01f057e091c11b824905ca08ac4719041000a159c9028e1f177e01140c387bf1bbe376c1c389d304ea212c1058780830f091c124856704e6061c43a847884e7147c14582730a5509d613a86388aa71b74123857d21f5126e1f383d914750fd629983f5053a250c24d8a5e87eb14cc2a9829d84ca281c4988a030c22282211dc4890f4d007e902829d0d6a007c6ee86eb019e448c00282472082238c124907d0b920ddc2be928905b60b941f886dd0c52097437e910d04761e9c09e848907ea318a11dc3d71ec618d434386d104764c3231ace1f07ea18d2375c29d0d6a3774123801f0f7e17241bb8be707e24baa36dd211212d1b4691285830d970ac415389628d7f47f441645c18b82497235ec25d0c2d1ad635a91bf1ba51ade8ce92868047008c35646b5872e1ad2299c53304ce264235ac39f1b9515b61998a13055224f2160c207042a15b416046afa50226fc51742cf859e2db413e4687a5c6236231ac6e1261614ac31a8b4a8a5708dc295466f8c460daa334c29b03ca0a2a32bc05d00be1b84177925c8bcb179452f455b8cae156c4a146578566244a0f2c23703ca1c022b1c4ed09ca158a320c5c922d118ee9028bbf02c118de8fe85c8859b1ab461682cc8c4f4e8c9c74625a40a448c37e89fc8c330f5430bc37728324a1a2f2ca1714b2480c4a145cf8d42179432c45c5a246481431e86fd0d4a22da0bdc6d102f5170613285bd93f60aa44984411882220222d3c9390552283a2ccd0a5142a297447a89408b2f09945044593907e1ff22bfca4705c626622b6ce1908623b222a5cf4f1c5a10c47ab42df938a0b7c4f244c7898e27d42a589a08acb13bc212455f8cb20f4a2adc2b514bd156614d828a8aab23c449b45538a660b8c547826314c114ce4c88263135d126e35e849b149914ae0f2850089f303143d444f788661bfa24dc2b525fd0e960d483a48923493c393445d8c7a19021dfc63d0c2d07d60fa83be88871b249d0440d8082489a1f9c6b90f310e962c58b4c85a30014168436ba63a18da1a9ce2d1e9e3a649d48f5c8643254425a89f284f3481c4a889de8477482c25884af0562269205ec0bd07462aca05ecfdd071a) (ReplayFast.packedGroup 6 0x46e08d92790571046e0f2801f043a021411c80bb264a17f49b483d30d4a046c0b082a5012a4c0a2fec239264a007c10e91eb03ca14f403783311202154e002929d114a25742fe8800847349e4002897f11da079400f821d0106154c41680c30192186c1208b9b0471154e00f8083048e030c064861b015e154c08d44bd8c1613c20f2c1e507e249e406588731172079625e81e5048d12f6054801f000a12f42ca81c112fe11cc3248575051512f60d9801f043a030c2a9802701420794041808503e2001493c872309ae1a5434c86cd101a23b486c82ff207600142e38ec3114a20041f384bd107f40941cd901a897b1c243858717075a40e47a388bb097a08c20f2c1e50d3a4e820f2c01f03ca030c0d981bf111a090411cc771107d079600f81bf111a00840d9821d13a633fc87a80d7109a155c3668643049208e40f2484d800a23b40d990f5109a3c3a446c0850c9e16540498f0e91170e8c1cb9032910f14b45bb41e78c92079a35fcc1b0d7e07ba43ec2c713a921ee6da8d050422374216cc2e5048e4a1c87d42cd9f2a0e6c7c142c78976128c4e64239848e0014163823904660b642d282cc90f306cc05d83f101b121d6002896b07d225a2438c57909064362298c53121c121be5558b290e6625da3f2cea11aaa3e2c59c8f748e6b1cd423687e4904f1a84120916885db16b413441ff83fe27ac413417ba50e0ddc176817a90db001494391e286a300141a8486b88c6217a434c23b1951213605a86dc8abf13942af458d9dfe3d7a1ead3831d89095e2c6825680bb1a8c0cb848f00b9026e1ea809b109a0662265c197032a132a3e9ca27272a1f4a430ce431f8610c47f04859913608a242bca9713964d5457544cb8eee132a42ac1bd00d600aa15dc3a70575214e98391490cb1153e2a78c88909f276c969484d89120e22265c85f265a2212235c4cb08d5212e1bb8246908b0904143484193a20fa44e7483f81de0a1a41dcf7b0cda1f1241cce951d1a0934750453790720a7c1518537229520e60e0888a906f20b4123438b81ea026c242838a810f021c299483393a212ec58243f587ea3b1a418c61b15a920be1208ad4905706840778098904f129459b481d8c36034240cca590b062972393c3a11edd16363938d8088b307648f54435886a10a47c942cf897e130c2628b0a857b11642c682bc847f0b3c90789f3094627a204bc23f121a025c470432184f2481c19047a5a3ee27e42588b448a771ab429d83ec8bf717ec7ac41ff93d627ba0fed20b125106ee0fe81ba83ab07fc0ea435196220d42167c4b10f49026604c82ce82ef052c0bb40eb838203aa409c0051215203e0028918900f001442047ff800a237a3fec00511411fee002881c8fe7001446447e380c220e2391c0270e4519de066887a8ceb021441b41bb8b5a06ea2e9c3830fc5163e33b8674893f06f441541e78a32174a085c58f03ce127a082c10b020a00aa265c69709951e9625d87a48ee7067c35590908ca311cc193416b83b61dca0b2c1db0ca1016e0b5816500b506060c083d4857f118c23082be8fe302a444c47df8b9a1022375c2e313521baa3e9cae90a8e2baa3e3c1d704ca23223e2cf7d278235723d4c03300f1030660d8065a24e019205fd3bf017e03041a546d18da211ea032c0651a6e138c95147a5894a2cea0c7d287031d1e6606292088eeb3c14943477384b219423b5cb0504ca29da393c217041634ba329c1b31d1d0b0e1618f6a86e3449c1bb868284af3a6c7b682111aa107ee0e6807d037e095c0ed823503f50d461b883e915c101761a8865300b90efe9b78b4280cb449c69b83bf00ca096a37fc1cd00f91bf66c98ea11f1608446aa438f871e0b8c48d46eb960a0b8c4e846d188f211041a3846a8d97239c45646bf80c60f4a35ec8e9118d1ad62c5858913fd1abe1428ce5085e3362343c5250bed19ee57883148cd31a544b34657a432298232ac4b7096a26922dac5b526a501761a8805c8ca7127425b89e8893f27cc24f89e88c9b003c9fe45b5a2b216d201dc03b1b79132e34f86a50d4e132a323c57921bd18fe1d183911fe518ee00c86dc8b7716ec33d4635812e1f12314c6310a0e13da0e9c831076621aa0d6c349069613b40e9414388e20d2a03ac075028606b2312c2a9155915a623085688c3f25bc1548aa08be31ee42e345eb9fea3ff41cb90048b33228c2cc45e5813a1af203acfc700ea35922e2c5c5075e0eb46f045c78bca0eb42e345e59f920e547ee4413882633222dec5a7232a16f22e3c39b1f8117167e483b31bad16661448ce9051d163610382131a6914d6007834e817b02f47e493a71f85055e00d81568a4f1b2c43744fb872a3e1224acd3709290f7e0df83df0e0112ae9ea8300857f0afc0d044599d4235541068f5486030c0446084591a5112569228349197614d415243cd879a3d3a0abc01902ae1f62243d3290eb90f7e2bb857b0c7d0f3e077827c870b1dc4989433f8be2136c2f5431583524d4a184c0550a4d043e087888e85bf1f648bd41e7804a12ac24a41cfa1aa13ec55a40b185be0b8c16e8acc80bb0c544ef402982a60e1200fc01f2612018406580290d56500c17c82fb000a01744fe81f50936170463e408789621cba02ec01f2612018406580290d56500c17c8005189207d461e8a0d24ba0f842d34029839e))) (q (q (ReplayFast.packedGroup 6 0x30479a405f825a38a479484ad0e221edc03d8f3100be109c2248f4516a6173421e8f3e80bf017c7a2807b182a3cc202fc12d1c523ca402d8eef00be04bc6a4405f8c62142c59c84f700be3cd2097c07b239e3cc2096cf2900f63cc40978d4900423d048e78427089e11147a2812d1e7d04be03d8f3100b63bbc03790891e8208a459c82cb1e6901ee03d822e81fb083444a407b80b63bbc0de8c3100f6352407e80c5019a04bc1ab8f3500d60ba406090ab01de186a097c07b1a9203f47908209019a031428b805b1dde06f461890c51756014402a84271e6a04bc714877101560e12097c43100bd03f679e83a31e8501fe10884ad025601fa03dc05b1dde06f40028c310042030c0658f411e42007c79e835f0b620bac4b591050152274444c80fd1c51016e03d802100b63d0479885251e42056438686d7025e3cf4065807b00b63cc4117cdc707623d0a097c35f17c101ee0e68d49006607dc1178f4509423cc40978053000a01ec1ab83631e6a3d042968519251d04be371870d02b23c8202dc05b24ca3d1202dcf2100b647d46e380cb1e7a0e9c7a1405b9e8619b4749851500b61cc471487910e221c3c3db87b30bde137c097858480b7011c6188427087210ac7148f3f065a03b4176801f09d6016c0b787250ce904be2d692791e8103fe2e680e10dde1edc76680ff0bda1ac4095812e846300142b3422f9e5207e438986e70a2a3bbc5c987e91c5208bc7a083630e623cc2117cf2903f21c4c3738eef0a2a1fa45c98e29000a1c2c06d806f21123cc41ab8f35043e1d9c68f82451e7e09fc34d8f2283f31454019820d038d01fe860807e83e700c4044c2110ce5017e0998f3e800f3aa402f8ef70bfa3ebc0fc8fb10656001c7d585fd1f5e017c7d88f4d1dee1c2c38f871703aa0e4479285e51f4d002e3d88be0800f3d3402f8ef71d5207cc7d88511000e1c2c0ac8d871f461cc471d40078c3a3e9c2dd8ea91f62144402f8ef703e61c7c38b877d04623e941278be707863e8c79280410ade02241178dd5000e002c87485f708fa06b426e84530812117c7d645bb9f6216ec1d98dd48bcb179417287748b77017c77b824d1e4a18747d382410bc90c9628b83630fd10bb602290b480bf3ec41768d61003e017c1d980cb1ba9017e2fe8faf1e9a3ec42d682ed1ac23aa410581bd18e23eac02f8fa506b20c942dd8dd50fe238ea02fc2ed1ac217f47d78f4d1f6216b402f8ea90416142c29c834f21564ad460d461d87363ec2176c06f05da17f411442ed9d5217f47d78f4d16723e94186870f0e5a082c918824b05da3ec22fec5fd1baa0ecc7d845fd9f6245341d68fa28b9f142c10887ae8b77142c3a38d868aa70d6c862453585d242ac0604171a45205c2295d2290d8a155c2ae85ba84fb00ac0ef827c89fb3ac41cb8eb8886b0c9c19484e30a690c1e3058306883b21ac0d042c3886a0b0a20dc2f5015e09221fbc221003d0f4e073887686e7208c33c43078c0211da152c1f1003e1db2150c3110e0509ee00283f68473099c158830683cb04649cb417f856a19ea0bdc083003d051600f80d4827f007c06c412785f21efa081c2b1125226244b291b71a31008600f808502361574841802081f3099496e84fe80bb099427f915922cd008602e88b90041017601080cb00ba0a1494480d78fda2dc45cf405d803e0214041821d0236155c2ae8021000a07941fb8141110e41f40df91d707be02742be911f0eea0ddc015861d0cc209ec20e40278a2a145c7e54021804220dc08d8649004e008400f811b03ca087402e80a901ad01761a8801f010a42d406180c9003e021405080f9070a109c31781f1020611bc06180c9070a109c00f80830ee201740e0861a820725847c78ea11ed204fc7c4405d8192030c3b8801f010618cc31781f10542049c047889903ae20e402e8f1881f318bc1429293014a33946328041216a1abc2a040d78192030c05080570cc60a2a02ec515038a1c443db85ed24b217347d4402781864412010c11b0c92035c050811b003e020c01080270d561dcc02b940302fe15d42379416804f007c04281e50236035c010821d0aae009c15080c9256e020c01584fd017614f4882817b2772505c1e9858700ba0ae40eb826504710176002922905b601743d6883d124e204a02ed2e307ca0fa44194027819202840e080a5256e1652010c0d70192028405d852b003e02ec04180d7019200840508723023602142ae8027054a500ca0b85a908de301417f805d028a040c07c405d8236192c00f80830176032401080a10e46079402e801f010603240138085034208ec46e42a58d4a1a4c2e740d7803e046c2ae81e5010602141528021004e192406b8659083609dc1b9441b804e19643528475083609dc2e740d7803e046c06b82a5004e008417f855309ea1e9c32f83888af30a4c2ec455381ae0bfc39085790f4d0a969a8801f0b2a091c04e839284731fec15487fc82f719242378111154d046e11c801f043a00140f2811b07ee47ac06780c7019625fc5be8083010a40a41238553054a0f1404e8377251200ac61a862d02f50a968eb81150549154e08d80cb047249e440a8dda854b3d6c6e4839f1ea508e600f821d000a079408d83f723d6032c93c88ed0a7a01bc1238239054a0cc448090410aa50a968f591d7022a136211cc09d0db9) (ReplayFast.packedGroup 6 0x1f45f581f50a2a1fe4385871101b61edc0ac8c4b24fa037c61d41758142313432480a1189a015c06bc07d039a049c93c821e814301f40e682f70322065c29e8203014230ec06b82270502088461f817512aa180409342278a7a028461d80d7178249f46258c550a0e18c40ac87cd0e2a12b45f540d780fa07341418221090d028602b80a1211601f414982030a7a073417c8c55070618c41108a18814301f4149826b0142035c14540a1978201f4101853d0141035e93280568143073417c82270bd22d8202bc0d70142015a06bc28505ee0bec8d880d6890f0e0c0934057800e015a23bc5d71a3d11ae2978486861f117c5e6408d861e02348ee40ff81fe101222bc6571465113e05d81b3027d10ee02c8e15006234d2217c4772156229220bc45709c64a120fec3b31b7e07f41d38dfe83fb105c1e7824f1be210bc8e78d0f00aa12840068329064e382c702801100261394273838722260ed4229843b03fa1fe221dc70b0e221b543db834309ba1f9a217c4491c161e44217843d1c0910be38887b71709105e3988dac882303a49894409841a49b21e9d26d00122d8a1e7c39b079e0ecc6fb43cf879e4a92074c0e907a50f3e1e787311cd50f3e76b919f2492414421e904b0cda0ec42528b7287631ed430343a5800e2262097c601025d0cb629f832c847306a411c43a1833e21a20aac4ef02a90e7e00384f8864b001c31942f58d9213c2079c25912390266079809882ef0bd40bb43198ad2221214fc1af0df105562738410814b055433390fc812f17fc9e4402391220a7c00289fd064a1dac052802314ea0ad458181a9012e4d3c87984b90e924d343ea8319045214f4236903514dd0c6600280a509724d34037831908da29ba14fc005064a0a7c3b54325a76e0014192860b26990c96002841b096e4d3a0b7c00502dd008e0118601000a008c4fe812f85e604ba011c0050ed6008c14fc4af0cfd025e00286eb0ed5008e04b8649000a025c010887913fa15742ab81b30f8e087c0e6807d053e02b4054832523a211c419681ef0036190c0c980a9015a02bc36681b3000a11cc011930109960b944048676865b188c3354325839a01f43c787d90cdd0a7e0e6807d004221e436681b301a22f2405a878f0c46008c23990d121f502964a5826512d5025e23886cd000a27f411480830442222400289fd010a020c36681b30f8e052427681e1014a073403e8249048e0b9404b41498e0207bc33780a9029108c620b8474840b0bcc16941fd9a1e21ec1048dbe83ef07dc7e9835b1add07de1ac83651acd067601083f682df4ef41144059806600f4691400b80160674730400b82de01640058021229a00145f28e3901aa09ec5e48ad525b247ac10f808682df01640b7800b0a36420c00a800f229a0c9c0108d27000a2f94297856108de190c9348e6706b639dc13d8bc915aa4b640fb880b047d07de86b871c82df002c0108d271c3a07dc28d83272106003c002816f00aa399c296834f08de15820fbc00b0042349c28d800503e207dc22a8e2482df002c0108d272186387202cc00b0a36420c008800f1c3a45346d883270042349c00280591d0605bc0f88d890e161b54236847324d21584476839f1cce1484737805517b905be005851b064e0014239856680b33a0c005851b2106003c19380591cce14b489040599c3a002c28d908300260044007914d1b620c9c0108d27000a2f941ad8e7708da134c26a84730f3e159c2b088ed03e214bc6c4839f1c4a1c2c7378717071212241c38059078e0a4440f400b8016349c0fe8db1019639dc1d38e82805f07c400f400b9c723a040178db11d0616b410b806f000a05bc1ae800b1ccd05be0988a2e80173a0c1b2800b1cee2fec1cd8e6e805f3a04741802f1cce0eac1cf816f1ced07f61d98e82833b0eb4741416f849e39ba005ce1d1c4a002c0b783251cc2093c737839b1d0505be59c8e66801700cc73b83651c4a0814292800b1c7105b62d4846a8243048414f411b875a13ea088d151245d001e39880072525029606584d6800f001c0508731014a05b4144400782de06740508731014a0a140b6807d039a0be402481f50e121c2c06d8007022211cc3b187bf0442046c10f4111809205bc398819d216a01f40e6819705f22314176821f10f2164c2f8400780fa109c3aa81110a9e03740fe80070d3633c20fec04100fa10bc2bc8c68833b1cc4142819d075a31420cec19d02de001417d8309010d067634e816d0d4619f400282fb033a0efc05784bb268506763988285075a0e8417d80050d3a05b4351867d05f212bc25884a9077604340fe89c113660e944fb416d865a05b41188c8317e201f45b38325166905b617c8309046201f40e6819d0d4e049c36f86050a4e12d40b6432d8612007a118c3090c9208c2184c07d039a0c24195c021043d0bb601082ec86134bec03e42b780420adc47e42ed8192030c1c282b78dfe0fda13ec44b239d08be05c813e817f02fc8fe41c3975634b475783091d75023e07783cf04fa0a6c04741598b9a3022097c52b105104b603b81a90d82152480f823881830fc423d407b851a182422e407981fe1f3a02dc05b1d25017e21d87c880b73ca40968e2900be3d040108d490256083402d8eef0a5e01ec798851b007a00142b0862f03861c4c38886e70e7a01e415b80550522)) (q (ReplayFast.packedGroup 6 0x1e8c342861a826b0f3c82d412d8d060602089c627049605ba03dc16f14da05bc03d80050c4e05344a68a8302262a142a383e702fd044e0b7807b000a189c0a6894d05622a0c18a87490dee06a45368077025a04d41d581cd02261b84532416f80f6075c052816f030b150c91c82f30172007c97481b30ca60b4c1c281570c3603bc143416f85e62e9c23d40b184ce04b2052c14d017201ec00f92e903ae09e4052801f01724ba416d82f70161029600f90ed07ae02e4974800502de097c052858713962784492826704a105be329919f10f2172412083fe814b02e400f90ed014a194c12f806504b61a842d0859d1cca05bc00f80b925d2194c8cf80ad000a216c0f181850c5e11c438092cd0b961d9c12b8ec323360c7c93087ba830b164c3e9856700ea215a0b7c0b904be168412d801f00ca194c05680a903664ba40ab81ed0c3619bc26f9376814b08cc0529174829b01ec50080b9003e4ba44cc816f148205340bbc4bb148d053600f80b925d2194c8cf814d10f20bcc8c985c907fd05be05c801f25d212c44cc414d933215fc16e9239143905262c483e123050306077828a80f7030403d82db029a02e444880b1049202b498086090bf21172046c0b9185a0b5412d407b818202e400285ab05ae22440a491930a860bcc22d822b039a092409780ad011a06cc364838503f615e403d408da53a0234437818502de4b144ba416f82de26e42588aa882df045c3998acb0556278a0a4c0c103ae05244488278829322442d58005029221bc046816f12f612ec492416f835206143a487d502de05dc19a89b909762aba0bbc9cb09762bb20b7c9e309762cb20a4c0b903660a0411b828505aa03bc25481dd1859030600281d7129a2a0c360816f018205dc1018a810d9a11c4114822114fa01bc0418085023222248ab82a914ca07840a4420382ee0014060816f129a2a0c44889ab14da0fac85282a914ca0a5c2598a8682ef00140bb80c102de0b6c44889ab049208a417682e3044e0eea0bbc5ef02ee0304171820282ef0da454084b1095e125c4d58a8702ee29fa1b4c94d03520014541916b0e961ef453683e706d24cd42c48a7907e23e321b4c0c1000a2a0c2c18203825e2a1a060c0c1150a00145418a6d0a8a25342f8817f022a05bc101847b20b6160c22183ba840700145418a6d0a8a25340bf816f04f6134c1018583079e0eec2d7860f238a0b6c1b445af8936196c1604203929a00145418a6d0a8a1b0415a8a790b1205fc0d485b304061f0c2f3874f06060b6c3408671150d03065428005150629b42a2894d0be205fc0b780c123320ca482d83ad0b5d17c6536800507ce2a0a0b7c0210be2106c179812f049202b4980860902dd17c65438891097626aa2f7c891135516ae05c81d925aa30b412d8021112503a67a88f5b1eaa353c7ac8e990b56173a003c00701d117b600392d88bd3001c46a408f800e023a2f2c0070c69079e00381e6870b001c1c245dd800e21aa2edc00710b116ee003882a8a77001c29d42bf800e0afa18cc00706310b7e00382de82af001c0ab43df800e0f7a14ec007053903be00380ee853f001c14f4597800e217a0b3c00702cd08ee003823a8583001c160458f800e245a2c2c00711a515e600388208ae7001c2c7456f800e19da2b4c007112d153e00388768a93001c3ec453f800e1f8a034c00700d105ce00381728253001c094452b800e4fda292c0070f41143e003879a8a0f001c3ca44fb800e1e3a27cc00718c513de0038c3489df001c2ee44df800e1dda265c0070fb912a600387708937001c35641a1800e0682244c00710c507de0fb885c883b001c20e4487800e1b1c32d878684b3004436e410b800e09643674025821635f40128b2309662c7a232c007265a176a208d2370e721e3437d918b06ba45e21d5c1a916790e8e13385968707001c3d34309874a007a17dc00708210be6285868685ef08cc12242d785ca053216ac0050b463bac449802104410aae09d82998e921d1439b873f25660a620a6c0b90c7a0532142c2350c7a16547478893015a0592140c0070172096c0ed91690b3a168431e8701048e4ac4056861b0d26211a0eec1dd10a1089e179934082cb0594248420387ae40dc011417585ca05d20ccc0071cca0f0c0d6827b0c8e205c23284d3033106b61e181ac83034a1c0c041f3875a0e5482341919c5e06447268e5703e6347481483a31ca507ce12281911c9a383c72b850f0746082472981f303eb0d5c9b241f39c9e0e5c5f38e508323064472a819f8a36454412441919cae067c72b81911b4a0eac729824f1c9e383c8148b391a3906460f9824f0196393c0c88d1c83e7395c1d38e52833f0e6c7284197804203520c8cb391c1d05d6914862305aa3a2454f81e10c0617d4432414d8466097c12d81db0d4239640a682d6824f1734219871a81bf126c9b640a19ab63e547cc8f910c5238da046c08d056a0aac4ac408d8c4a25e203ec4ad0e221edc31884390cda0cfa02bc5730119001e184801f05f6028403e842700ae067c0c8800525d222045a48533000e453428e843d09621cbc23981271902320c5f88b67178a322425d81f280fb015c03e801f233e220203ec0df00ae01f40e691cf0445037e868805681af129c85440a1987a015c0508c4d01ae0284626817518aa015c8448bc10c5e) (ReplayFast.packedGroup 6 0x1cf45ef8c6d0266048c09583371849058e5d58437072a0d2a094c0f100de06642618227194e2fe463b82110252328c21f845f061e04cc2108225183a47cc62f8293142504a61138ca701e22fe4108850b18ee04a40cc82271796113465380f117f20c34385877d01ca0bda094c12b01c210b493641238332175c21f845f061e0a9c20f801b01ea4574306834e81e3083c0788b6901960fea078c123067a083c094812300060664141839907c6058c24c84ad0e161df415583b9087e117c187874101e203d42954163841e007c0cc844d0aea0bb405383a48253083c20380cb16f5048e10781990246499406584148247083c0cc924916dd024e21893e90fad00d607680490eaa15d40b181690156193c09181a080070a5c01a800306ae0a0c19e40038006089c64d839b1955000e0018035052e0b54049812906aa0d5c5bd4129844e0a12049c20f033210fc32481e7000a15cc4768c1705a6436201ac0350007000c1138ca3075a33ba01ac227006a32ac1bd820f10e2089c01a82d516de0e143b0876f041e310c049812904ba008a094c199052e083c7328129044e00d416a8b6f070a1b543d58cab00e2329c28c82510a5e16fc2b0425183320a5c1078e65044e00d416a8b6f070a1d94374843f063203b45e58c770426304201ac297041e032c12b833d006a094402a8be884af066421f82cf04ae09e493b8331098a130425f81f1062a1a442b3848715ea0fbc56e431584ae2dec6058209189d09e60cc8649190a09e45bd87650e2a0c541098c4e862b1c24605425784ae0b5614b82838196083a12bc2570eca1c541418b5917da2da2141c2570daa1d4c3b287150fae0c34141843717750a0e12b87650e2a0c342848199087e130c1418bf3090218bc21742cf859e066428c8334859f095c3b28715059e2e8c60742cf84ae1d9438a8397059e2e8c60042cf8332139421f85d7052e083c73290d921be120c24283c70252107426a847a852f089c20a83ad0781000e1078003009622bc0cc400380060b3c14b8bca859f0b3c0018415041e131407093e30efe1d7c16a8c1d062a329c0658b7516dd0c560cc8ced16de32ac63b812b17f2144420442cf8006109c14b842d059d0a5e0018415041e0c54072877f0ebe0a5c0cc84c5098601541a08343194e148419dc5190647192418fc0050ac10c560cc828318bd0bde0cc82cf0506422c62f42cf841e06646068bca800710a4001400983320a0c1fe400380061d4c3ad86d50e2a0b3a001c199098a130426182f727c6039420184010006002426d84dd06460d0c1ab87650e2a0c545aa828316c90c561b48199003e0a0c0f8870917dd0bde3c2877f0e2a1d7c167c257059e008410780cb080d0b3e16a825116ba0b3c5bd835504f10b3e0cc85190c9244bc5bf8b5903e201049b542ab88624f8a107c2ab075e083a155c1990942083c1d98caa84f30cec1c28b7a81cb17440728378841f06645d883ad041d089e2508198841f12845cb4199898a130411382ab0332083c1c58b8704f243448e78b8b175a2d44186870b0daa1df45ba8b9d06520c9c00784e3069e181c22f8ba884f30aac107819904f20aac107838b170e089c2608314841f066417b820f03324534261919f087a0c7c1d883b719d633bc603839b061a332c167870a876f089c9fc87850e2a0edc607830d19e90ede11385cd0332083c26084c327e60e6c6058c01171e093c5fe43b1863e0664107919f087a0e2c8a682270982130c5f18bdf17b617341cd8b8f17a6093c5e7431f841e0e2c18f80cb16a90c7e0cc820f233e032c0cc822709820c7c579438b8e6206621c2c4c509861dea1bdc39b19350da61d68be286970a9c5e94335875a33d20ccc3350696083c155806f03322e5c6558bcb018a01241bd838506d2328a1c2c2270cda14349fc877d09c10dee1a58199041e0aac5cb8bcb018a0334037842725d20e120ccc3ad17c6083c1558bb100920314066806f033233bc1b4d2e92169066611382ab176200d4863835703310d2e1078227066a0d2c19a83690256089c655850d0872310c10983d317f10da619a8c77041e089c1a5c34b019a03141b483ad0333083c6608395033233421b4c35704a242dc02f4335841e0cd41a580cb06790d2e15583ad17610cf61d68b7e866b083c1558b97052f032c5b74093812a024c14b431f87622d6218ac3b117150bde213919e841f0f0410783ad0829083e11382ab07b6012c17b8499065213041f183b1041d0bde225800d05ee0ee2155c2ab07660f0217bc44527750b5626284c314d10b3e36a824f068232e2155c3b3044e0ebc65582ab08721cc45f142ab875e32ac1558cc1049e0e7466842ab859e33d41d78cab044e13143988be3181e00dc0ae82ab19de10f48e78b4f16fd0b3e1d78cab21122f8c01b815d21122f8c113865d19de0aae37693f8854f117c1e1834b059e0e2c26a8068852f30bc1bd8c9a850b329c1ae8b6e84f310f45d4420f887a0ee2106c20d16b20864605420d841e08345bd425786aa0cea113c22719f9094626284c300aa0d5c19e41c78412071a113c22707662eda113c3ad1962089c1cd8cd6844f0edc8a68cf9049e33146098c570b5a173c0658b8284071a0c0f7806300ce46bc36841dd803e05c6178817083af001415882a712bd060603381df0b7505be02a8552829b)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c6998ed71d3e0904114805b059606ec74541d5887a090c02c807d22a2140c225839b1a66384c40d8ebc80fb0e9c76e824f07363b5202cc2430432112c21e8427074e128402c824f00fa090411482cb03aa0e6c1e78d8f1e7e3e040dd8f0c83ab01f4121821922a212841d38427087a112c02c824104520b2c177824f0a0609ac0058d870e161c7c38b839b20a23e1c7a281d51e2509ae03e8243043212841d38427087a112c02c825d048208a416582ef049e19b4099839b09923482099c03d01c217341f8879124c21c2c317877d026501f6250844b051d016602c8e7120b2415403e8fe080b30164005905d1b2e03845de8fe680b30164336826b1a460224739426b8dfa035a12ec73504f5090e21e83a70486095e1cd83b31bea093c6fe4243894208642258427074e07f41cd83b304ae09741218dbb049e36f2121c24301ad0976701824f1bf5095e6d5824f1b51090e12182111a6e34341e18d0a84a306bc0e54227a4b6138c9414225a2a2138c90b84eb09ca012c25080612506378c23680c3043714ac14f815311ba0bfc61b823e8433146c296908d063e003c2379268841f109c21e844b04060d94830906701ae39fa106c4a120be0834213843d0896415c06b8e74841b0c9c194800d09c6003c60c90568407366469280d71b3d047608e8830831f47f40c741f39d7e035c80441eb8ce206420f1c66507050656174821e82fb1254342414d81ae3ae2038c0711b460ecc724407180e238f41d68e4880e30534721914d1c8e467c924800b087a01c20a6c3d702990556134824b004501c62f38e4900e2032c68d40719c8a002c0388e3f049e0552038c35d0a46015403886d505421e7471383b50b9205561cd8e4080e30d743d580711c59053672483a71c85026e0ca809a82470124254885482430acc15a89468207077c09040fd97aa20d2079cf6f07363d9a048cf551aaa38cc7b480fd1f11000e00180050042007410f80a5015e09ec2d18087014a000c13d83c90042086400e821f015e02b422d80f301220b6c180828f260222a4220842703c50246052800304f60f2405780210432007410f845b01e60f5c18088ef107622b2001c01d08b602941eb8021000a2f2456a817d0bda087c2b386e10492091c17282db04564a7410f85870602024436184d10f261cfc8528527020612cc00192f9052a264a081c9350552282a048d29d133e236452e8375143d0076052873b01e605f41e290fb037a033400e854f0a9215a408e861a803b03340be859b078a05340818219235606f405285290d4a064c04880ad0cd607bc00d801d0c9a048c14482e50ade06f410181550e41007629486a5037a040c0488219029a05f4056866b03de006c0c983c5051e0a2c00e82e50bc6139c404856e833f00144de82a9125505f6052827a829b00840b84103804205c4052873b0d4a00142b3852908d609ac0f5801900ce2a5456b85d5014a46ac22d821901e60f5c010824505b609fc043814d25c6001444e8f7b020620620a6d35d06a503ce010914d0a361a94002902f15aa03cc12385770d1503ce0108005205e45340cf82e5043e03cc12340a5800a07cc1f88529000a029469b8349065605f2052c219186e083405680c5015e06cc002814d0ace1d9c052847308e2044c2f48597026d053610c80050042086c10680a9015a03141f881b30a52087c0a681db041e1a4c003828a829b0834056800507e202bc10c80a90042087c7758245043603140d98529265a4d1c24f814d08e60b242f4828a814b083405680c5015e08641f880050ace213c239824b036617a471880a4841b06cc1f88529004200141064219800a13a2107c0050c360836747934b0b4907ce99e851b0ca1079e11d83810d9a09ea0f1c12726b906860f1866e8333126c1f6829c830313f475640ff8b9a038407f4079808201e206bc03d01ad05ae6e08daf1c1a41ac06b8e0682d33b6473680d78ff21c4c378870b0efa19cc06b860682c71fe438887b70e261bc4385877d0a2a03842e68673080a42a4308815882674a7c202412983e620fa093c8a71ef61f141d6866d1ed61aa46a84123820e012413f8c5d048a043c0b5806380c60602078d0890b89039604a85c68007000c929409380061c1203fc07f0e4e3e3203fc3ad074e3da201ac3e90fe500b622881268013146428785008007002400181990a3214b4191400380060024660820f229a0eb464b40098006083c0cc8009005a492464b402d8006002463d8cbd01e20d8c5fe802d179e10dc5e8402d833200b421f820f006a111a016c003001232f40788bfd034232e2004c123080e03c4113841506c60f8c1fd806f005a1bf40cc8009077211dc03f84988013024c24c80090e12308c0724123824604a4078806f033213140998163190a33ac10680fd08522f7c2268395199a0f0c5fd82251469058e0998123025203c403784c506c608440b48163034310a43e8416987862fec1128a2482c70e546654133824604a4078820f0332131426084c31816301c1b1809308522eec024844d15b222f45728ae7068e0f0c4754123825203c403784c30246302c5f9845f02660d8c10c8162824703c4037812302660c5a091c12901e201bc2618123190a117c099836302c7089451441238332048c21f830e824704a407880ed01ee1c240b1871106c6) (ReplayFast.packedGroup 6 0x12407840a180ce039c050908922f606f4015823501ca091a050c1bd031a066c03380e7043a2072045ce991e9e152c5d5408996fa2a9a043c52f067500fe01f803d225501f627684e5063d014e0d586bb09a21e5c3c492410dee184c8bc835d17690146002851b064e0144239851b229a09ec05d80530ac6115413082592105018636284f080a701442ab800304f6146c84180150022003c029834f23ae016632586430331014e9f380518a36496c9e14037806e112c0258178806f012c0cb843d0096003401b923d00a6016402882ae80b31234334848a80a710f491e804b001a0d44028c18f048d00de01b804b001a0d444259368806f11242368473276e170c025803713a601ca025c00d009622bc028827d239e454421e84e509d6014c02c801f01964da404181f111d601841a88443006e014406591cf001a012c21e915109ca13ac029805926d222bc13e801f03e201841a8844308da00c4002807387ba0f9c1ec8b0d162e25cc3088b1880c3109c0308ed307363b82030c0610736410c73480d72091018673a905f01ae415a02dcf891f1e3a8406b8e3280b3436400f80cb00ae020c0a94053809622bc398858080a3453402d81310eda02bc35e800d229a016c098876d00a6012c4578731233e109c21e8051015e00141fa923d00b220644aa90a480b3447484b827303264bb2029c05b026245348a884eb09ce467c21e8731009622bc00680af01520184062827b00a648f4002876d07ea01cc41193c9091e20344aa8193029e4d9c55381a100b101ce97587be80a7454427584e521b20dc48eb8c370e52014c14740618eda474402b86bc80b745340258229036600c4006806100b64c9c09f80730a6e1efa039c1f7004603a202dc06100b645343b6804b115e08a40188879000a1cc48a8919f018a13942758427087a0a3c86f805300a202bc03989a109762982029c76d0452001402587bf0ab6014c03980a1074612ec29940738b06115c1e74061809622bc0d988790e6245448cf84e5087a437c030848b051e02e402580af015209048b4914523b60a2c0ab869280a301447f54061904e0a3a02dc04b115e4eda02cc0870d95015e247848d0d420254a0187b880a7029c2dc8166806311cc8cf4001836a00c4857870b0e261b4c378807300010146724814d1fe100de01b84a510f900de1638afa801b014c006915109c6485c27584e5094200dc113807d1bc500de01b806100b2014402b922b04163c7202bc05900c2014c01b80510b86083411483f480a3170c7748d39104a3a948d28217045228ba01bc051001a4544281919f084e0184398805b00b2128412780cb0112090411482cb0116173401b8ee91c3634e476c8e971d22038401881b900ad00de250805900c20034398805b019645448cf84270a060144044825d048208a4165808b1a86080c09980331cfe38dc71580371c45022e6a18d9f1dda419c7cc8f4b1e3e00cc01b40898112002c806815f02d102260448ebf201635ec108808a811305ac73f8e1b1a4a07ac019808882d705ac40d8d3882d700f45ff41699b3e3bb4833800b04224bba045c1f30321014e39a800d233e11b4113887880a300348a8850309c6467c030805b00b21284773805308da0ba4113834f1a863664028808b20ae083c862408b80a60fc439a405380b6128402c800d20ca3b9c0309061233e109c0028053049e032c6cc8229061a084438880af0f6e239c35e833f171218bc22b405380b2016c00687311cf63b9c030906122a2140c8cf8427044a366410883d302563faa01bc053049a0be2006c05b00b2003401b40618432434201bce070752415c127839d2099003602d805909420034213844b043200dc17482271a8641ac0b580611c3634e47768e910b9a06dc029808b1db2093c1d48ee081170384188808b0db21c1a030c00d0896109c02c84a1006e089c02d821905d2350c0b5906b0406003410c844b084e016425083a9073a08341278168806f003410c844b084e016c02c84a108a600dc0c380611c123444108816a80c3128402c800d084e112c10c8453006e061c835806103760e740b4d04f20a608440b441bb8942016400684270896114c01b8219030e018412783a920b6084410640619a4a01846cf41879b82386c776806181c2173420287850de61f2a01bc00d08a60864225842700b2128492d804700c2007c27581f10376061c6e08e1b006e0ea41ce8ee1049e05a20ddce0d07520e7482f824f20a5061e0f880d70b9a39fc6d78039030e1c2c3be84050802037423f802b02d2027412341878ea238da02dc45f087a10d202cc4a100b2496c8e7827d008e018493c8417044e138c27284eb069a119c236800500fa094402d824f11d6061c0fe85ad03fd061e02c91cf00b6093c250822724b6139427584e300c20d34233846d00fa061a02dc05904fa473c030925b09d612841d3822709ca138c1a6846708da01f402d801f03e2109c1d98dbd1c06035c6d5407d8176018402380cb0435016e02c91cf082e0e9c12b80cb044901661d38059233e003419384e30652003c1a7845f04ad01661d384a100b2016c771824f07363b6a02dc43d0486016403e915109ca140c10c844b074e19b402d824f21b2437c21d8d351dbe38545ff86291d42474443c82291b26425c8528a5c80b7090c0ea80590432)) (q (ReplayFast.packedGroup 6 0x291205ec04d14b6030420d89a3017a0b748e18a208183077402240bd817a291417984b514c502f616d80bd014f013452d8a310886001452f804d14b6106c4d191710e9a1d0c05383f108da28f45278589066605241cd83bc817b0b6c053800514be013452d8a63128a06a405e8583273216241f88a3c817b0b6c0268a5b008a06c453184d708da1a5452789450232001452f86c103520c143a48789014e160c251939914ae1a3c1fc8cc8814f001452f804d14b60f5c51883e1089e28f2026c04d0962268a038ca5f04ca281c00f928c809b106c2578a62808b268c25d8a62807b17d4301845c80770a3c0079300803b007c01083390076007405483a48077008419c80c90106030c077861a803b02a4422801f00420ce402180830056088429a801d0b720a8c34b80c901861e8c06584d702490076065801f003a00a401082210a6a4da401e80430672020c00281f103de138c2768521210605b4143850505e6071438686d700e2029c317803b0aa2013201dc03b0089029e03988a480e307c40168135004622fc2d691d90a9900f600f80210672088406480cb018600a41e88d37108a097c35286990b1e0a045bc40298086025401080c30106032c064808b0672088401583a500520ddc2e4807109ee047c05f40298a6a00a40c1825e805300f427684f5093e157c014403d80560e1c46e94030fde0c4a00ec01f007a0072045c0c90382004a038c2410c2d00f606480cb0106030c010809503e2010c19c82210056004c1d281cd01ba137c045804b014e3f8c7e188611fc23e74038895b1b0e1c2c3be926705d61c4c37880db007a4ec4080826d034a1042053c07112b6361c387872d014e26fc1f382e90a7234dc1e582692156092c35f40a780e2256c6c3870f0e5a05542d88fc7068a2eaa045c1f1005a012c4b8808a809b04d4022c3cf209e0e34816403b86be0d648078391202d0076065804b017900564fa82b5125500461618126801f0124007804d04e9003e0078015002204240878045009a0124002824915aa09fc00e81f119e600ec3ed8566803b09241798ad5000a007405386550225029e10f82290a5e07bc3ed807d0db9007612482f301aa2b543298201043e08a400e9169046e028c114847b0e4211d43258524807707c401d40a3839e221c87d40418afa0e4a01dc4ab19e500e601d8041007237a201dc03b1d89028606380cf033a03bc71082b705361612048c52f007e042c0114089a76e0e3a043d163030901e6002925d0b82283435a85a707ae1efc13d84710d9a01e429386b30b0616dc3e087430ada16f203cc30706e5017e311816080b712a4192859501a1011e2368a50806f0f5c01b403f8a320c7a016c07f008e00fc32e802c808f003403f403f807e1f92016c02d008e3e3c224807e808f00fc6aa804700b63a82023cea100fe145401f8d5500661c443db87130de21c2c3be8f890b9a00b4213844b16b638ca016cf89007e35540168f8f0b9a3a840198515008e38cc07084330dca3a840168f8f007e355402dc1f91ea9011e01f8d551d42011c7c5830d008e3e2c0168f8f1f1200fc6aa87130eb21cc45e38f68808f422403f402d808e38cc016908b1ed1011e01f8d551d4200cc15e8f5501f604ac04890d11f1612b438986e7196600347ba403f80fe011c9f28047255600bc01f926500b500fe01f844b00fd00fe01693bb1ed100b618d807e804f2a741f48a9a8037128417a40138b2a030c07740018026423409e80a100023acc00d915b010e3ab40388ebb00be1d5c3db87530efa144c0168eb480372fec0c040018a5e006c09e93d503e2022403c80a100e2009c0008fcb1fce2eac5718bfb1fbe0e5c7f8400180364f540f88d870e221edc385877d027a00fc29781ef049603740e6853d1022028c053800117563e6c07b80d71f89029e06e8c27034a35946af80f71ada173433986f502b21ac485040a38a82176493f84cc800303744088d870e1e1cb40e6853d04d21b040b180011f8a03dc7cd85410fc21762000c0dd184e006c012830b06ae000405180a701ea49ac953854f1bb1029e7f08fd117f63f6c1cb8fea80f301c400d80130a7a3a647ae8d4f0ff2145438587110efa1edc05383cd1e9e4d741ab807924d63d5a050c08900364f540f8813d00e2004c29780a11d323d746a787f90a2a1c443db80a7079a0d847a740a78a360c7c843862f087a05647ab40a18112006c9ea81f10a5e07bc09e8013211a092c038803f0142029c69680271b0e1c3c1f3872d04d1029e29e835b06c23f2c7568fbf24d6009c6c38fc50e161c443be80fe814301c405382e908a6028475d8ead00be1d4c3be87cf24d63ad2050c0a1066201c401f853d004e2eac6c38fcb0e161c443be926b01fe3f12050c0a11a59029e0e18d651d5a3efc013816e81432eac6b240898a5e0cec21380131bce01c47f6808781ee0a2a012c18d010e02840cd80c1014e0094002808701420222053c29b010e02841454025814e021c0508067033606340c9828b051e0a6c077880305e20b941798aa724f61784238848f0049029e04380a100ce14bc053855903d9029e04380a10336063400280a701ca076414580ef0111039604380e4814f021c050852f014e021c050806703b2201414540a7831a064c05340e5814206340c9852f014f156427d40a18142) (ReplayFast.packedGroup 6 0x2940798d37007611cc5be807d21be023c00390b5021e03040be85c71002229407e82650021023e147828b05ca023a01dc2fb00760a2c17284ef011d015e398803280ab0824016402f805e0af2020c00f01d500e6177801a806700cc02a80c9007200b476280ab03e2008481181c90e1e1cb412390250726010404e8b6a80ab035405480ab1afe4664762802d0452087c050870b0efa0154073885501e60374229806b204e49ac81085cd0856101202ac0c71d8a02ac06a802d1afe3f0c05087130dce00cc0d7818b233207c4808836d00aa1ea404990b500ad031e76280ab01aa00b46bf8fc301421c4c373821f015200cc0d7818b233207c469b901100aa1ea404990b50f7204a2019c0ab2332031c06a932723a2036487180a909f23f0c2ed8229265e00ca063c0ab1d8a020c010802d19fe4c0c87a84f90046038c69b83f68067193c14880dd005a02ac6bf8ec501421c4c37380d9016e00cc8cc81f11206404402a80f30f52409c04985d901d63e82041c0af0042020c19c801c815700b4762801f01b635fa050c0ab0a224092040c3a9074e3782038c8b9010201c4050873107e217240a04071819e031c00f808501020fc407f85c909a606fc07c80830042001426f85950bca118c9738071084a4b3c2324071837e216c34f86a10af6177c038843d0a3e14040f0853a8143020406581bf003e020c042825107e21724475810108da028407d4101865243ea07dc0f9051502060df801f01060214040809d06ee15f446e80c7037e007c04280830056033c27b811f09be123c34a80fa810309ec0df801f0196031c067808103261a24096800d21f50206002810323c609ec0df801f0042214c00f8083000a040c8f181bf010a02043508493020211ec11f81bf003e020c04280cb019e04340e54103856e008490b853907ed02060df80f9003e020c04280c7019e008400284df0b2a179423184790e52208c8f1885b0101040606588e281030204234856481ff17cc29f40fb81f2008434f8bb881f303fc07c9265019603ec23d40ffa4ca007c06580c7007a0b6412440f9a4ca032c07c80fb87e21fd207cc021003e0ce43029265019643ec13d801f0106021407c837f02a6220c15b40f98196212a07bc1830a61034e31b80d281eb263407c895281e70cec324852f000a008410f856681670eb46ca40939afe04ac72d40418082091a03dc07b1656224425d89e080f7106c4f0807b09622c9203dcae9083627844bb81a900f603d422183f1161202cc07b8b1d023247343468779155603cc04940f780f602cc2c886c908b625dc0d484a51642196c24d84610c56425c5c48aab02720dba07ac3d7088503ce09c813b25a22b22078c00507e903a607290df04e900260048645007d039ea0b819481cb046c07940e398de007c19c808303120c740e7801d8186032430d84df003903868fe81152805036e104801a80170084071804b01b63834071801f03e21cc400591cf02ba0382071c0e31c1a0ebc81840e3a062007c0f8802120ce032c82f8f9922c20d7c0aa872b0e110386213843d25de419206dc51126c1025e04b90d100a5025e002847300c3159c029c2a50035011e7ad83ad1e9d01162f5863f1ffe0e347fc401b9122006c3c08053000a011c25184bb133a036c4d0891f132e11cc0d483e7098e01140bf8613056a14cc5ca856b12a9011e00d878100a600144d28a61128e1b040d2804708e60114309812108ae2e540af8cdc80a7006c32a81771331006e0298097096e006c35e8a4100c2038c022800514b21b044a081a5145a0fd42a2817f0e5e007c070827b224e08ac1198a1f200604ec1818423172903868e886da8037025c25284b70036081451f401b8d924e8400f83f1003612f4515401b88e60114236801b0d721514070893f146e292415a822c803700142b386c914aa156c32d801b0a0e01d2070c60b05e9025e029899f034e266424e82051339014e25888e91196196c48f81ab012e011435d857113420fa496387970ed21f5415a8997098e038402992bf075a266c4c9836708164502070c9a1008a131c15a83f281b711b44cd404985ca09bc87f81d1020601240a8898106d5035e78e8217041634e2069c7f706ed030601581db092102f621580d681630ac4058408b8116007a030c5ff00c102ae01981c6814f1b0411c408f8382023a043c0050f3101c615f848880d3078c2cc8382806b133c0028087000a00d405384cf06a202ec03883d7029606bc06d837f00d2500c3508413015605ec06c4035899e35e401a406980e2133c1a883d70176036c1bf814b0bda06bc0538069017a196c6898413010213cc05540bd899e0d441eb80710176036c05381af029601a41bf8005017a35e406040bd87ae133c1a880710176036c05380bd01a5036e856909081a706bc0a5806906a20dfc060c105015e167a05ec4af11a1029e0028071099e0d441eb80a70296106c05e940305fe0dfc0608d7911a212d445e40c1835e01a40698474815702ac06040d38bda02ec08f829f018102f62678071014e052c3508cc9046202f2060c1af02e6034a05ec1af06a202ec2ee85ec814f0014267808789620f94420407187ca0fa424b800515ed011600280a700e20114179800514be029c1328a07009a296c038804510ce021a053c0bd0182106c4d180a7096e))) (q (q (ReplayFast.packedGroup 6 0x9ec8f581db03f60e7c14340038002003c12480a9048a03340629229000e09ec00a832b000614bc008805b0246018c30c4015801e01c4114400f80a6006400b800f095e2692000c039004a0b6c00c800f07ae000401d89468003009416d8015001e01c41eb82290a7a017401f8a91131e16ac5608000807f01c4114853d004a014c003929d05b6003c1eb8005222a03d42d58147000100ee88a804c804b009401cc4af001d009616d80150032003c029807107ae005c4d28229043e14f4012805d1365009603882290006076c8b4882f0071005e258800e802b0064007805307ae001400d803b05b600540208017096626341628abe802f067c852401587ae001400b8015096600144c69115168d005e1eb8025002d00ee00c801b00e248a412480c5019a02b405482450452087c297803b05ae012424f809901e60a2201dc019000a006c12480a900e2087c12285d500a63d841149229001e001c1eb920b064244543d280410c0a01a2012d115007d006601d800f00a60014012803b00320014029800710fe15ac7b090b1001d00ee133800f07ae00ec0ad403f800e1e9200cc01900770ac4029920b001d0066029801903e2003c1eb800502b601441d14025856248b44954019804a03340c6800f000a00643618053000e4a740f883d7007e00ec26887970dee011c37081d7002e0ab455f88f71379011e2b1863b22f500fe0028b0513a225ac15888f6804b00ec00c81f1000e00142b18003004a1d7491882df0c4609ec325809a804b01c41804019800a07c4007805307ae156c00b801911ee27d429987ea80332d1c54782630fd5005e002892b11ee2632007c00f008e001c0128a5d0032005c003898923d62c040e680b0802f001c007802514ba2624158804704ce014c94e83d7002e2c5200cc007001e009452e80471312029c3a587bd07ae2a3400c84fe804b003c02980072466011c0298007253a009401f82b1097624a201fc26700e20f5c06b85b4804b160c02340178b12005c00cc53d0075003e0238053000e4a7403883d7000a00fc4c4800f151a0efc2c58019168a08a415a82e6801f001c01f898900e216ac0078025157500fe0238053000e01c425d8929007e16ac00789bb004b08a410f82a903b6009401c403f80a6001c494929d00e20f5c00289ad2686162c01f89f10452010429e89bb0552005a01fc00712520f5c15a8614807b210c23c400f800e16ac4ae800180e2087c0ed82290a5e16ac31e80072562000c01f847b001e043c000401980e208a4997821f008200640c9818d0336019c2b4881d095203bc01e828a803301c41148003043e4cbc2ab855d000e00e400c806b009e0164043404f84920b94038821f007201ac0ed8229048e000c003886c8073010403882290006087c99785570aba00e400381ef017211748b4803d001e09dc144828b0482041c07680a30e31003e01c807102ca186c007804e808301c410f932f0452157401c862303be0102023c039000e01c400288131686261403a8229043e017c15a930d1682188c0ef855d008304743ed868b04e2186c5e48041047a079c023405f80e2001c002805313de087c0e6822923821d243a287370e7e00940308b4100be2adc91b8b33097211bc03d405f82ea017c3ed4061800a47043a2873f05c62614317837d08f23d240304075800e014c94e800500a6001c4f78b43130a006c15891c10e8a1cfc3a486f7094e2cdc57e807703ca2ccc1d58ab704aa0186855805f85c22b4a029c07102e101462598532808f02d404f40418cde0104027403b80e208a4029403980a20a940288071006308a400d4007800e0fc4038803105a24cbc05a8039014a00ec2ae855700a2016487d403b80e2001c01c83f105a201f4654803a807301c41148031800e06cc1f880050062159c02886cd008e190c238803921f5011e00280310ace01c40d980070d9a188c02383a101a1011e01880070077014487d4031812e00ec018800707e201c402387bf092a074a023c031000e01c40e98471000e06b487d403b800e025c2e240318076017c03883f1000e00c4011804700fa0b4465484d880bf011c01d800700e208a42aa85c4808f025c0388051045100ee31780310046001c1f8807105a202dc0a1803b1bba3a646a78f5100a217ea01dc00707e201c416880b715aa1b340188023055e136402884a1111208a43708a0c80730b0411d83871092132a018c007036601c47474007800e017c0238031042a006a018c039008e018402f853d006201c403a80230076171a01cc00700be14f41f88d370071011e030803100e20fc4003806100be14f402386cd00f2023c5068623009603a411d80e4811f012c917407988e21b342e98349249213b4074405f80c201e402f82cd00be018403c805101c9017e0308079000e01c404780510b8e014400280070ece02b405480af00c203140d984710126017c22a860308e6165c08982fb026d024e003806100e2024c00d81d70426081c2c18d3881274ee4293408f879e366c7f78213003501e6366800707e201c40028e65012a191c1c3803b04761e2c272856308e618840f4832f035a0bbc047802300f201d2047c111141a3d62030c005000e018201dc3f11cca1902008c28f048a0f7c01f400780e204c499780ad015202bc06281b307e200142698229043e) (ReplayFast.packedGroup 5 0x21412386b721f600dc194400b800a000c007801110f23fdc00483e5015e4d0c000800b003602b4054800d0026306c070812f09760efa009c32d00790046001800907ce003c0578011100e004a008c00f000600241f3801105e6004c25d880e8027002c00d801104820324054808b004202ec000859509be0884014853526d10046054808b24520062007c0050016000c00483e700360f6405680a9015e000458883dd0ffe06cc007802101860c240098011051a4924122853f01c5004617984bb1631003e00091d10012000c0028b1103660f9c1ec87ff015e002c00d80ad015200340988d3701c603cc2b493b7065a210c039400b800a00240f8801f00060f941ec83e70e5e21e49cf40098046000400481f1003e000c00290ed04ce00d457e4009801e09240118003000a00248f5808d01bd00260078023015a005411a823724520024001800122fe0014008800b10ea03c41e880bf0b56076c46e85a9004e14ac15481310452103c0488088802300540078023046a48a405c8001036643b411788fb064a004c143400f8046003c0e680050f8e0024001800122fe0bcc00a82410022065c0a289d112464b544da9076802b008c0009169224e1a649d0800a8023008c05c82db000208ac1208197028a43d478792d50346004430f84b300d90046011800122fe001431c92810d8625ac5628a9d060604ec08b8298801f02e400091eb04b6002c1208f0e80170d440014009800602e48c291d5046645141a8800103663c3c83a88fb0c35001e8e7822880070004003806f01aa0004003806f00061bf4018400380060004770914d075a00ca001c0070002015405480ad000e01bc00080030482006c09880330a2e07d4004800b001a06f400a8c1a801b0cac111400b800e01bc000801b026200cc28b81f5075a40e2004c00100ca45a48939039243e222a001c01b000648a405480ad000e01bc0008005026200b401985170e1207d4385870f1ff61df4396800b065614b40738245008a2154229857d071203dc06e800908fa106480387df2001002e6ba858d02a9000e0038003003601bc098800105fa0ae2003c001002200cc0078007239e10f4000803324b614740178057001a005c00e800b1cea02f482b401d8002094c0698246802f36f41d98ee0800f001c007c001001e004618d8011002e010c064801f018605ec054801d033a06f401584df0051007600f8021044202bc0bd8001037a00741ea401986120a1a00bc0010f05005642182e880230004059400f809600ca003c00101a9000e01680018002000c0038c16800700041798681000300040078249015a091406680070006)) (q (ReplayFast.packedGroup 2 0x9d4002c00b0006000400680b91e1e0d440a28459000a00242068080801b002c001800122fe18f40028009015202b41f383e5001a47ac89383d123fa02fc8ea806b046e09042d488dd0a5643b44f78ad305ba012c15d400d8016000c05c800100120d4487680210be6012c071400b8002002c0a2800301aa) (q (ReplayFast.packedGroup 1 0xdc0034009800a09d400f80a901160024010833906120a2a004c009003e49240bd80c30192000c002802101060ce474d861b09be00a49ba4009a4ca) (ReplayFast.packedGroup 0 0xc00080d500960014000807e8007002400f80030042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28870 : (runProg 6 (evenMask 217) (s28870,get4 s28870 0) p28870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h72 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4056 u76 76),Z7712,(R u1 Z3 1)⟩,⟨Z978,Z5215,Z978,Z978⟩,⟨Z2104,(R Z6203 u82 82),Z2104,Z2104⟩,⟨(R u90 Z3004 90),(R Z7020 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z167 u8 8),Z4356,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u90 Z1321 90),Z5490,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2312,(R Z6470 u92 92),Z2312,Z2312⟩,⟨(R (R Z3228 u110 110) u118 118),Z7171,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R Z484 u26 26),Z4692,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 Z1624 32),(R Z5785 u100 100),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2540 113),(R Z6714 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,(R (R Z7341 u92 92) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z731 15),(R Z5048 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,Z6026,Z1913,Z1913⟩,⟨(R u38 Z2756 38),Z6845,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3703,(R Z7540 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4114 u76 76),Z7748,(R u65 Z28 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5256,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2133,Z6270,Z2133,Z2133⟩,⟨(R u127 Z3050 127),Z7062,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,Z4458,Z247,Z247⟩,⟨(R Z1389 u92 92),(R Z5616 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2355 46),Z6546,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u127 Z3254 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4908 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1726,Z5844,Z1726,Z1726⟩,⟨Z2594,Z6740,Z2594,Z2594⟩,⟨Z3519,(R Z7403 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z757 79),Z5070,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u46 (R u38 Z1935 38) 46),Z6072,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u127 Z2850 127),(R Z6884 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,Z7590,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4178,Z7795,(R u1 Z45 1)⟩,⟨(R u86 Z1110 86),Z5294,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2166 108),(R Z6362 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3100 108),(R Z7110 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4568 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1469 u31 31),Z5652,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7248 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4933 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1789,Z5869,Z1789,Z1789⟩,⟨Z2659,Z6776,Z2659,Z2659⟩,⟨Z3591,Z7465,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5126,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,(R Z6114 u88 88),Z2002,Z2002⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6915 u82 82) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3831,(R Z7644 u92 92),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4238,(R Z7840 u118 118),(R u65 Z118 65)⟩,⟨(R Z1180 u88 88),Z5311,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2218 108),Z6414,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),Z7136,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4640,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1510,(R Z5765 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R Z6647 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R Z7276 u82 82) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z692,(R Z4989 u76 76),Z692,Z692⟩,⟨Z1831,(R Z5974 u88 88),Z1831,Z1831⟩,⟨(R Z2694 u100 100),Z6817,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3645,(R Z7519 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z952,Z5175,Z952,Z952⟩,⟨Z2036,(R Z6162 u118 118),Z2036,Z2036⟩,⟨(R u113 Z2956 113),(R (R Z6980 u92 92) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3874,(R Z7667 u92 92),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4072 u76 76),(R Z7721 u118 118),(R u1 Z9 1)⟩,⟨Z982,Z5221,Z982,Z982⟩,⟨Z2109,(R Z6222 u82 82),Z2109,Z2109⟩,⟨(R u90 Z3009 90),(R Z7034 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z200 1),Z4364,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5503,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2341,(R Z6490 u92 92),Z2341,Z2341⟩,⟨(R u63 Z3235 63),(R Z7178 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4708,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1659,Z5820,Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z6722,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z7361,Z3467,Z3467⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5053 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1922 u102 102),(R Z6034 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6853,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,(R Z7546 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,Z7756,(R u65 Z32 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5271 u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u46 Z2141 46),Z6290,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3061 127),Z7074,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z4468,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨(R u32 Z1400 32),Z5634,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u46 (R u38 Z2359 38) 46),(R Z6562 u118 118),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u127 Z3260 127),(R Z7226 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z573,(R Z4917 u76 76),Z573,Z573⟩,⟨(R (R Z1760 u100 100) u102 102),Z5850,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),(R Z6748 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,(R Z7426 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5092 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6079,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z2866,Z6893,Z2866,Z2866⟩,⟨Z3774,Z7612,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4188,Z7802,(R u65 Z66 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5298,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2176 108),(R Z6374 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3111 108),(R (R Z7116 u92 92) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4578 u100 100),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1479,Z5690,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6606,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7254 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4953 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),Z5879,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2666,Z6785,Z2666,Z2666⟩,⟨Z3616,Z7473,Z3616,Z3616⟩⟩,⟨⟨(R Z888 u26 26),(R Z5149 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2009,Z6130,Z2009,Z2009⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6947 u88 88) u92 92),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3847,(R (R Z7650 u92 92) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4248,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1205 u8 8) u22 22),Z5452,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2230,Z6426,Z2230,Z2230⟩,⟨Z3175,Z7145,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),Z4652,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1533 90),(R Z5771 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2528 113),Z6662,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R (R Z7290 u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z708,(R (R Z5017 u76 76) u100 100),Z708,Z708⟩,⟨(R Z1840 u44 44),(R Z5983 u92 92),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2699 u100 100),(R Z6821 u92 92),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3654,(R Z7524 u88 88),Z3654,Z3654⟩⟩,⟨⟨Z965,Z5183,Z965,Z965⟩,⟨(R u38 Z2044 38),(R Z6174 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2986,Z6994,Z2986,Z2986⟩,⟨Z3882,(R Z7675 u92 92),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4096 u76 76),Z7734,(R u65 Z20 65)⟩,⟨Z986,Z5240,Z986,Z986⟩,⟨Z2115,(R Z6230 u82 82),Z2115,Z2115⟩,⟨(R u63 Z3023 63),(R Z7043 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4438,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,Z5508,Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R Z6526 u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3242 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4716,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5832,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6729 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,(R Z7375 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z745 79),Z5058,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1927 38),(R Z6054 u92 92),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2826 63),Z6860,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R (R Z7555 u88 88) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4144,(R Z7768 u118 118),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R Z5275 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2145,Z6318,Z2145,Z2145⟩,⟨Z3086,(R Z7085 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z300,Z4496,Z300,Z300⟩,⟨(R u32 Z1411 32),Z5639,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6567,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u63 Z3265 63),(R (R Z7230 u82 82) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4922 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z6755 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,Z7445,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z788 79),Z5100,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1943 38),(R Z6095 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2878,Z6900,Z2878,Z2878⟩,⟨Z3800,(R Z7632 u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z88,Z4208,Z7816,Z88⟩,⟨(R Z1153 u31 31),Z5302,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2187 u110 110),(R (R Z6394 u88 88) u118 118),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3127 63),Z7120,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4586 u100 100),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1494,Z5700,Z1494,Z1494⟩,⟨(R Z2479 u44 44),(R Z6623 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3316 u96 96),(R Z7262 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4964 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z5955,Z1817,Z1817⟩,⟨Z2671,(R Z6796 u88 88),Z2671,Z2671⟩,⟨Z3620,(R (R Z7503 u88 88) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z938,(R Z5154 u100 100),Z938,Z938⟩,⟨Z2027,Z6138,Z2027,Z2027⟩,⟨(R u49 Z2932 49),(R Z6956 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3858,(R Z7654 u92 92),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z149,Z4324,Z149,Z149⟩,⟨(R u90 Z1264 90),(R Z5469 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2274 108),Z6446,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u46 Z3196 46),Z7152,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u65 Z447 65),Z4664,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5775 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2532 113),Z6670,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R (R Z7308 u88 88) u92 92),Z3418,Z3418⟩⟩,⟨⟨Z718,(R Z5032 u76 76),Z718,Z718⟩,⟨(R u38 Z1873 38),Z5994,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2712 49),(R (R Z6827 u92 92) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3680,(R Z7530 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z970,Z5188,Z970,Z970⟩,⟨(R u72 Z2065 72),(R (R Z6186 u82 82) u92 92),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R Z2991 u26 26),Z7006,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3914,(R (R Z7687 u92 92) u118 118),Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4106 u76 76),Z7740,(R u65 Z24 65)⟩,⟨Z990,Z5245,Z990,Z990⟩,⟨Z2122,(R Z6246 u92 92),Z2122,Z2122⟩,⟨(R u63 Z3035 63),(R Z7050 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4450,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1366 u31 31),(R Z5611 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u46 Z2351 46),Z6538,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3250 127),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4726,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5836,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6735,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,Z7382,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z750 79),Z5066,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1931 38),Z6064,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2841 127),(R Z6872 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3761,(R (R Z7566 u88 88) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4168,(R Z7780 u118 118),(R u1 Z41 1)⟩,⟨(R u86 Z1057 86),Z5288,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u46 Z2155 46),Z6346,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R Z3095 u44 44),(R Z7094 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4558 u100 100),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1447,Z5648,Z1447,Z1447⟩,⟨(R u46 Z2367 46),Z6579,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u63 Z3269 63),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z618,(R Z4929 u76 76),Z618,Z618⟩,⟨Z1785,Z5864,Z1785,Z1785⟩,⟨(R u113 Z2636 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z7458,Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5120,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R Z6102 u82 82),Z1989,Z1989⟩,⟨Z2884,(R Z6907 u82 82),Z2884,Z2884⟩,⟨Z3826,(R Z7636 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4224,Z7822,(R u1 Z104 1)⟩,⟨Z1168,Z5307,Z1168,Z1168⟩,⟨(R Z2211 u44 44),(R Z6402 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3152 127),Z7128,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4632,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1499,(R Z5761 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6630,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R (R Z7270 u82 82) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z671,(R Z4984 u76 76),Z671,Z671⟩,⟨Z1824,(R Z5963 u82 82),Z1824,Z1824⟩,⟨Z2684,(R Z6803 u88 88),Z2684,Z2684⟩,⟨Z3639,(R (R Z7509 u88 88) u92 92),Z3639,Z3639⟩⟩,⟨⟨Z948,Z5169,Z948,Z948⟩,⟨(R u38 Z2031 38),Z6146,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2947 113),(R Z6973 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3863,(R Z7660 u92 92),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4344,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1277,Z5481,Z1277,Z1277⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6458 u92 92),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R (R Z3224 u110 110) u118 118),Z7160,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z455,Z4678,Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5781 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6707,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3436,(R Z7333 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R Z722 u110 110),(R Z5040 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1891,Z6018,Z1891,Z1891⟩,⟨(R u113 Z2743 113),Z6836,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3688,(R Z7536 u88 88),Z3688,Z3688⟩⟩,⟨⟨Z974,Z5192,Z974,Z974⟩,⟨Z2083,(R Z6195 u82 82),Z2083,Z2083⟩,⟨(R u90 Z2998 90),(R Z7014 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3962,(R Z7695 u118 118),Z3962,Z3962⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4062 u76 76),Z7715,(R u1 Z5 1)⟩,⟨Z979,Z5216,Z979,Z979⟩,⟨Z2105,(R Z6207 u82 82),Z2105,Z2105⟩,⟨(R u90 Z3006 90),Z7021,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u72 Z173 72),Z4358,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u90 Z1324 90),Z5491,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,(R Z6482 u92 92),Z2338,Z2338⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7172 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u90 Z491 90),Z4696,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5786 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2541,Z6715,Z2541,Z2541⟩,⟨Z3460,Z7356,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R Z5050 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),Z6027,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2767 38),(R Z6846 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3704,(R Z7543 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4116 u76 76),Z7751,(R u65 Z29 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5257,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2134,Z6282,Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R Z7066 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4460,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1390 u92 92),Z5626,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6547,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u127 Z3256 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4911 u76 76) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1736,Z5846,Z1736,Z1736⟩,⟨(R u49 Z2597 49),Z6741,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z7415,Z3525,Z3525⟩⟩,⟨⟨Z758,Z5071,Z758,Z758⟩,⟨(R u38 Z1936 38),Z6074,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2852 127),(R Z6889 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3769,Z7596,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4180,Z7797,(R u65 Z62 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5295,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2170,(R Z6363 u88 88),Z2170,Z2170⟩,⟨(R u108 Z3105 108),(R Z7111 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4572 u100 100),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1470 u31 31),(R Z5668 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6598,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7249 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4934 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,Z5870,Z1791,Z1791⟩,⟨Z2661,(R Z6777 u118 118),Z2661,Z2661⟩,⟨Z3613,(R Z7466 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5128 u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2004,Z6118,Z2004,Z2004⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6916 u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3832,(R Z7645 u92 92),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4240,Z7841,(R u65 Z126 65)⟩,⟨(R u32 Z1187 32),Z5312,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2219 108),Z6418,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3164 127),Z7138,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4642,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1516 32),(R Z5766 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2525 113),(R Z6648 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7277 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z702,(R Z4990 u76 76),Z702,Z702⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R Z2696 u100 100),(R Z6818 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3647,(R (R Z7520 u88 88) u118 118),Z3647,Z3647⟩⟩,⟨⟨Z960,Z5176,Z960,Z960⟩,⟨Z2038,(R Z6163 u118 118),Z2038,Z2038⟩,⟨(R u113 Z2958 113),(R Z6981 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3875,(R Z7670 u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4076 u76 76),(R Z7730 u118 118),(R u1 Z12 1)⟩,⟨Z983,Z5235,Z983,Z983⟩,⟨Z2110,(R Z6223 u82 82),Z2110,Z2110⟩,⟨(R u90 Z3010 90),Z7035,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z201 1),Z4366,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5504,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R Z2342 u110 110),Z6494,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3237 63),(R Z7180 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z503,Z4710,Z503,Z503⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5824,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z6723,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z7367,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z742 79),(R Z5054 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R Z6035 u82 82),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6854 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3721,(R Z7549 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4132,Z7758,(R u65 Z34 65)⟩,⟨Z1023,(R Z5272 u100 100),Z1023,Z1023⟩,⟨(R u46 Z2142 46),Z6306,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u127 Z3063 127),(R Z7080 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4476 u100 100),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u32 Z1401 32),Z5635,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u46 Z2360 46),(R Z6563 u118 118),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3261 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z579,(R Z4918 u76 76),Z579,Z579⟩,⟨(R (R Z1761 u100 100) u102 102),Z5851,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3546,(R Z7427 u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z765 15),Z5095,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1940 38),Z6090,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2871,Z6894,Z2871,Z2871⟩,⟨Z3793,Z7617,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,Z7805,(R u65 Z68 65)⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨(R u108 Z2177 108),(R Z6378 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3114 108),(R Z7117 u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4580 u100 100),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1481,Z5691,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6607,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4956 u76 76) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),Z5915,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2667,Z6790,Z2667,Z2667⟩,⟨Z3617,(R Z7488 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5150 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2015,Z6131,Z2015,Z2015⟩,⟨Z2912,(R Z6949 u88 88),Z2912,Z2912⟩,⟨Z3848,(R Z7651 u92 92),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5465 u100 100),Z1235,Z1235⟩,⟨Z2241,Z6438,Z2241,Z2241⟩,⟨Z3177,Z7149,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),Z4656,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u86 Z1534 86),(R Z5772 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2529 113),Z6663,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7291 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z709,(R (R Z5018 u76 76) u100 100),Z709,Z709⟩,⟨(R Z1843 u44 44),Z5986,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2700,(R Z6822 u92 92),Z2700,Z2700⟩,⟨Z3656,(R Z7525 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z966,Z5184,Z966,Z966⟩,⟨Z2047,(R (R Z6178 u82 82) u88 88),Z2047,Z2047⟩,⟨(R Z2988 u26 26),Z6998,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3883,(R (R Z7676 u92 92) u118 118),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u76 76),Z7735,(R u65 Z21 65)⟩,⟨Z987,Z5241,Z987,Z987⟩,⟨Z2116,(R Z6231 u82 82),Z2116,Z2116⟩,⟨(R u63 Z3024 63),(R Z7045 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4440,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,Z5591,Z1343,Z1343⟩,⟨Z2347,Z6530,Z2347,Z2347⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7194 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z512,Z4718,Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5833,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6730,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z7376,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z747 79),Z5060,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1928 38),Z6058,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2834 127),Z6866,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7556 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4152 u100 100),Z7769,(R u1 Z38 1)⟩,⟨(R u86 Z1051 86),(R Z5276 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2146,Z6322,Z2146,Z2146⟩,⟨(R Z3092 u44 44),(R Z7088 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4500,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1412 32),Z5641,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 Z2364 46),Z6570,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3266 63),(R (R Z7231 u82 82) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4924 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R Z6756 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,Z7450,Z3561,Z3561⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z5101,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z6096 u118 118),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2880,(R Z6901 u82 82),Z2880,Z2880⟩,⟨Z3813,(R Z7633 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4214 u100 100),(R Z7817 u118 118),(R u1 Z91 1)⟩,⟨(R Z1154 u31 31),Z5303,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2189,(R (R Z6395 u88 88) u118 118),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7121,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u72 Z401 72),(R Z4588 u100 100),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1495,Z5702,Z1495,Z1495⟩,⟨(R u108 Z2497 108),(R Z6624 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3317,(R Z7265 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z4965 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨Z2678,(R Z6797 u88 88),Z2678,Z2678⟩,⟨Z3632,(R (R Z7504 u88 88) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z939,(R Z5155 u100 100),Z939,Z939⟩,⟨Z2028,Z6139,Z2028,Z2028⟩,⟨(R u113 Z2940 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3859,(R Z7657 u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z150,(R Z4332 u100 100),Z150,Z150⟩,⟨(R u90 Z1265 90),(R Z5470 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2280 108),(R Z6450 u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3199,Z7155,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z449 65),Z4668,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5776 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2533 113),(R Z6702 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z7313 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R Z719 u110 110),(R Z5033 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u38 Z1874 38),Z5998,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2719 49),(R Z6828 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3683,(R Z7531 u88 88),Z3683,Z3683⟩⟩,⟨⟨Z971,Z5189,Z971,Z971⟩,⟨(R u72 Z2066 72),(R (R Z6187 u82 82) u92 92),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2992,Z7009,Z2992,Z2992⟩,⟨Z3922,Z7689,Z3922,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u76 76),Z7741,(R u65 Z25 65)⟩,⟨Z995,Z5246,Z995,Z995⟩,⟨Z2125,Z6254,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4452,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,(R Z5613 u100 100),Z1381,Z1381⟩,⟨(R u46 Z2352 46),Z6539,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3251 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4728,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z6736 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3501,Z7387,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z751 79),Z5067,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u46 (R u38 Z1932 38) 46),Z6066,(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u127 Z2846 127),(R Z6881 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,(R Z7568 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4172,Z7781,(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),Z5289,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2156,(R Z6350 u88 88),Z2156,Z2156⟩,⟨(R Z3096 u44 44),Z7106,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4560 u100 100),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1455,Z5649,Z1455,Z1455⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6590,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u63 Z3270 63),(R (R Z7237 u82 82) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4930 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,Z5865,Z1786,Z1786⟩,⟨Z2645,(R Z6763 u82 82),Z2645,Z2645⟩,⟨Z3579,Z7460,Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5123,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,(R Z6103 u82 82),Z1990,Z1990⟩,⟨Z2885,(R Z6909 u82 82),Z2885,Z2885⟩,⟨Z3828,(R Z7640 u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4228,(R Z7830 u118 118),(R u65 Z115 65)⟩,⟨(R Z1176 u88 88),Z5308,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),Z6406,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z7130,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4634,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1500,(R Z5762 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z6631,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7271 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z677,(R Z4986 u76 76),Z677,Z677⟩,⟨Z1825,Z5966,Z1825,Z1825⟩,⟨Z2686,(R (R Z6804 u88 88) u118 118),Z2686,Z2686⟩,⟨Z3641,(R (R (R Z7510 u88 88) u92 92) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z949,Z5170,Z949,Z949⟩,⟨(R u38 Z2032 38),Z6147,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2952 113),(R Z6974 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3864,(R Z7661 u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4348,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1280,Z5485,Z1280,Z1280⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6459 u92 92),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3225 u118 118),(R Z7161 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5782 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6710 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R Z7334 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z723 u110 110),(R Z5041 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1897,Z6019,Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R Z6837 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3691,(R (R Z7537 u88 88) u118 118),Z3691,Z3691⟩⟩,⟨⟨Z975,Z5209,Z975,Z975⟩,⟨Z2084,(R Z6198 u82 82),Z2084,Z2084⟩,⟨(R u90 Z3001 90),Z7015,(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨(R Z4050 u76 76),Z7698,(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4064 u76 76),(R Z7716 u118 118),(R u1 Z6 1)⟩,⟨Z980,Z5218,Z980,Z980⟩,⟨Z2107,(R Z6210 u82 82),Z2107,Z2107⟩,⟨(R u90 Z3007 90),Z7024,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u72 Z179 72),Z4360,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u90 Z1333 90),Z5492,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2339,(R Z6483 u92 92),Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z492,Z4700,Z492,Z492⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5787 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2542 49),(R Z6717 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,Z7359,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z735 15),(R Z5051 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z6030,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2775 u22 22),Z6848,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3706,(R (R Z7544 u88 88) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4120 u76 76),(R Z7752 u118 118),(R u65 Z30 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5269 u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2135,Z6283,Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z7067,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4462,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1392 u92 92),Z5628,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6558,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u127 Z3257 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4914 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1758,Z5847,Z1758,Z1758⟩,⟨(R u49 Z2598 49),(R Z6746 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7422,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),Z5072,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1937 38),Z6075,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2855,Z6890,Z2855,Z2855⟩,⟨Z3771,Z7604,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4182,Z7800,(R u65 Z63 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5296,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2171,(R Z6366 u88 88),Z2171,Z2171⟩,⟨Z3108,(R Z7112 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u72 Z383 72),(R Z4574 u100 100),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1471 u31 31),(R Z5669 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6599,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7250 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4935 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z5871,Z1808,Z1808⟩,⟨Z2664,Z6783,Z2664,Z2664⟩,⟨Z3614,Z7467,Z3614,Z3614⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5131,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2006,(R Z6122 u92 92),Z2006,Z2006⟩,⟨(R (R Z2909 u88 88) u118 118),Z6929,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3842,(R Z7646 u92 92),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4244,(R Z7842 u118 118),(R u65 Z127 65)⟩,⟨(R u32 Z1191 32),Z5436,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2223 108),Z6422,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),(R Z7143 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4644,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5768 u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2526 113),Z6650,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,(R Z7280 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z703,(R Z4998 u76 76),Z703,Z703⟩,⟨Z1837,Z5979,Z1837,Z1837⟩,⟨(R Z2697 u100 100),(R Z6819 u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3651,(R Z7522 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z961,Z5177,Z961,Z961⟩,⟨(R u38 Z2041 38),Z6166,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2961,Z6992,Z2961,Z2961⟩,⟨Z3880,(R (R Z7671 u92 92) u118 118),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4084 u76 76) u100 100),(R Z7732 u118 118),(R u1 Z18 1)⟩,⟨Z984,(R Z5237 u100 100),Z984,Z984⟩,⟨Z2112,(R (R Z6226 u82 82) u118 118),Z2112,Z2112⟩,⟨Z3012,(R Z7036 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z213 1),Z4368,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5505,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2343 u110 110),Z6498,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3239 63),(R Z7181 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4712,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5825,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6724,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,Z7371,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z743 79),(R Z5055 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1925 38),Z6042,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2820 63),Z6856,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3722,(R (R Z7550 u88 88) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,Z4138,(R Z7766 u118 118),Z35⟩,⟨Z1037,(R Z5273 u100 100),Z1037,Z1037⟩,⟨(R u46 Z2143 46),Z6310,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3068,(R (R Z7083 u88 88) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z4488,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1402,Z5636,Z1402,Z1402⟩,⟨(R u46 Z2361 46),(R Z6564 u118 118),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3263 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z586,(R Z4919 u76 76),Z586,Z586⟩,⟨(R Z1762 u100 100),Z5852,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2623 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3547,(R (R Z7432 u92 92) u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5098,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z6091,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨Z2872,Z6898,Z2872,Z2872⟩,⟨Z3794,Z7622,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R Z7806 u118 118),(R u65 Z70 65)⟩,⟨Z1130,Z5300,Z1130,Z1130⟩,⟨(R u108 Z2178 108),(R Z6390 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3119 u92 92),Z7118,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4582 u100 100),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1482,Z5692,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6619,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7256 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4959 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),Z5943,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,(R Z6791 u118 118),Z2669,Z2669⟩,⟨Z3618,(R Z7500 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z917,(R Z5152 u100 100),Z917,Z917⟩,⟨Z2024,Z6134,Z2024,Z2024⟩,⟨(R u49 Z2920 49),(R Z6951 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3849,(R Z7652 u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z139,Z4320,Z139,Z139⟩,⟨(R Z1259 u26 26),(R Z5466 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2269 108),Z6439,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u46 Z3194 46),(R Z7150 u118 118),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u65 Z441 65),Z4658,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1535 86),(R Z5773 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2530 113),(R Z6666 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R (R Z7292 u82 82) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z711,(R (R Z5019 u76 76) u100 100),Z711,Z711⟩,⟨(R Z1844 u44 44),Z5990,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2706 49),(R Z6823 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3660,(R Z7528 u88 88),Z3660,Z3660⟩⟩,⟨⟨Z967,Z5186,Z967,Z967⟩,⟨(R Z2055 u8 8),(R Z6182 u82 82),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2989 u26 26),(R Z6999 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3884,(R Z7677 u92 92),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u76 76),Z7738,(R u65 Z22 65)⟩,⟨Z988,Z5243,Z988,Z988⟩,⟨Z2119,(R Z6238 u88 88),Z2119,Z2119⟩,⟨(R u63 Z3025 63),(R Z7046 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,Z5594,Z1345,Z1345⟩,⟨(R u46 Z2349 46),Z6534,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u127 Z3248 127),(R Z7195 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4720,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5834,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6731 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z7380,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z748 79),Z5061,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6062,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u127 Z2837 127),(R Z6867 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,(R (R Z7564 u88 88) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,Z7773,(R u1 Z39 1)⟩,⟨(R u86 Z1052 86),Z5285,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u46 Z2153 46),Z6326,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3093,(R Z7089 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4504,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u32 Z1413 32),Z5643,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u46 (R u38 Z2365 38) 46),Z6575,(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u63 Z3267 63),(R (R Z7232 u82 82) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4925 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1773,Z5859,Z1773,Z1773⟩,⟨(R u113 Z2634 113),(R Z6757 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,Z7453,Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5117 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z6098,Z1977,Z1977⟩,⟨Z2882,(R (R Z6903 u82 82) u88 88),Z2882,Z2882⟩,⟨Z3816,(R Z7634 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4216 u100 100),Z7820,(R u1 Z92 1)⟩,⟨(R Z1155 u31 31),Z5304,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2203,(R Z6398 u88 88),Z2203,Z2203⟩,⟨(R u63 Z3138 63),Z7125,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4624,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1496,Z5705,Z1496,Z1496⟩,⟨(R u108 Z2498 108),Z6626,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3318,(R Z7266 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4981 u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,Z5959,Z1821,Z1821⟩,⟨Z2680,(R Z6799 u88 88),Z2680,Z2680⟩,⟨Z3633,(R (R Z7505 u88 88) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z940,(R Z5156 u100 100),Z940,Z940⟩,⟨Z2029,Z6142,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6970,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3860,(R (R Z7658 u92 92) u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z156,Z4340,Z156,Z156⟩,⟨(R u90 Z1268 90),(R Z5471 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6454 u92 92),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3210,(R Z7156 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z450 65),Z4672,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1546 86),(R Z5779 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2534 113),(R Z6703 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z7317 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z720 u110 110),(R Z5038 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u38 Z1879 38),Z6006,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2738 113),Z6829,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3684,(R Z7532 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z972,Z5190,Z972,Z972⟩,⟨(R u72 Z2076 72),(R Z6190 u82 82),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u90 Z2995 90),Z7010,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨(R Z3934 u100 100),Z7690,(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4110 u76 76),Z7745,(R u65 Z26 65)⟩,⟨Z1006,Z5251,Z1006,Z1006⟩,⟨Z2128,Z6255,Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R Z7052 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4454,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R Z5614 u100 100),Z1382,Z1382⟩,⟨(R u46 (R u38 Z2353 38) 46),Z6540,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u127 Z3252 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4732,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u38 Z1723 38),Z5840,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2575 113),Z6737,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,(R Z7395 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z752 79),Z5068,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6067,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u127 Z2847 127),Z6882,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,(R Z7571 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4174,Z7786,(R u1 Z43 1)⟩,⟨(R u86 Z1059 86),Z5290,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 Z2164 108),(R (R Z6354 u88 88) u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3097 u44 44),(R Z7108 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4562 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1464,Z5650,Z1464,Z1464⟩,⟨Z2401,Z6591,Z2401,Z2401⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7240 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4931 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1787,Z5866,Z1787,Z1787⟩,⟨Z2647,(R Z6765 u88 88),Z2647,Z2647⟩,⟨Z3585,Z7461,Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5124,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1998,Z6106,Z1998,Z1998⟩,⟨Z2891,(R Z6910 u82 82),Z2891,Z2891⟩,⟨Z3829,(R (R Z7641 u92 92) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4232,Z7831,(R u65 Z116 65)⟩,⟨(R Z1177 u88 88),Z5309,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),Z6410,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨(R u32 Z1503 32),(R Z5763 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2515 49),Z6642,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z7272 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u46 Z689 46),(R Z4987 u76 76),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1828,Z5967,Z1828,Z1828⟩,⟨Z2688,(R Z6805 u88 88),Z2688,Z2688⟩,⟨Z3642,(R (R Z7511 u88 88) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z950,Z5173,Z950,Z950⟩,⟨(R u38 Z2033 38),Z6158,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2953 113),(R Z6975 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3866,(R (R Z7665 u92 92) u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z165,Z4352,Z165,Z165⟩,⟨Z1287,Z5488,Z1287,Z1287⟩,⟨Z2295,(R Z6466 u92 92),Z2295,Z2295⟩,⟨(R Z3226 u110 110),Z7162,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z472,Z4684,Z472,Z472⟩,⟨(R u32 Z1617 32),(R Z5783 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2538 113),(R Z6711 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,(R Z7336 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z727 15),(R Z5042 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,(R Z6022 u118 118),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6839,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,(R Z7538 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z976,(R Z5212 u100 100),Z976,Z976⟩,⟨Z2086,(R Z6199 u82 82),Z2086,Z2086⟩,⟨Z3002,Z7016,Z3002,Z3002⟩,⟨(R Z4052 u76 76),Z7705,(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4070 u76 76),Z7717,(R u1 Z8 1)⟩,⟨Z981,Z5220,Z981,Z981⟩,⟨Z2108,(R Z6211 u82 82),Z2108,Z2108⟩,⟨Z3008,(R Z7025 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4362,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5493,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2340,(R (R Z6486 u92 92) u118 118),Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R (R Z7176 u82 82) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4704,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5819,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2543 49),Z6721,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z7360 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z737 15),(R Z5052 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1920 u102 102),Z6031,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6849,Z2806,Z2806⟩,⟨Z3716,(R Z7545 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4124,Z7753,(R u65 Z31 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5270 u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2136,(R Z6286 u118 118),Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R Z7070 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u72 Z275 72),Z4464,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u32 Z1399 32),Z5630,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u46 Z2358 46),Z6559,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3259 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4916 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5849,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),Z6747,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R Z7424 u92 92),Z3539,Z3539⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5089,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u46 (R u38 Z1938 38) 46),Z6078,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨Z2859,Z6892,Z2859,Z2859⟩,⟨Z3773,Z7611,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4184,(R Z7801 u118 118),(R u65 Z65 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5297,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2172,(R Z6370 u88 88),Z2172,Z2172⟩,⟨(R u108 Z3109 108),(R Z7115 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4576 u100 100),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1478,(R Z5671 u100 100),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6604,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7251 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4936 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z5872,Z1809,Z1809⟩,⟨Z2665,Z6784,Z2665,Z2665⟩,⟨Z3615,(R Z7472 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R Z887 u22 22),Z5135,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2007,Z6126,Z2007,Z2007⟩,⟨(R Z2910 u88 88),Z6938,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3843,(R Z7649 u92 92),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4246,(R Z7852 u118 118),(R u65 Z128 65)⟩,⟨(R u32 Z1200 32),Z5441,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2224 108),Z6423,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3166 127),Z7144,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1532 90),(R Z5769 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2527 113),Z6651,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R (R Z7281 u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z705,(R (R Z5013 u76 76) u100 100),Z705,Z705⟩,⟨(R Z1839 u44 44),(R Z5982 u92 92),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2698 u100 100),(R Z6820 u92 92),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3652,(R Z7523 u88 88),Z3652,Z3652⟩⟩,⟨⟨Z964,Z5179,Z964,Z964⟩,⟨(R u38 Z2042 38),(R Z6170 u82 82),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2965,Z6993,Z2965,Z2965⟩,⟨Z3881,(R Z7672 u92 92),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4092 u76 76),Z7733,(R u65 Z19 65)⟩,⟨Z985,Z5239,Z985,Z985⟩,⟨Z2113,(R (R Z6227 u82 82) u118 118),Z2113,Z2113⟩,⟨Z3018,(R Z7042 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),(R Z4432 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5507,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R Z2344 u110 110),Z6510,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3241 63),(R Z7185 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4714,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5828,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6728,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,Z7374,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z744 79),(R Z5056 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6050,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u63 Z2824 63),Z6857,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3724,(R Z7551 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4140,Z7767,(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),(R Z5274 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2144,Z6311,Z2144,Z2144⟩,⟨Z3071,(R Z7084 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z4492,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1404,Z5637,Z1404,Z1404⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6566,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨Z3264,(R (R Z7229 u82 82) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R Z587 u44 44),(R Z4920 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1763 u102 102),Z5853,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6754 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,Z7444,Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5099,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z6094 u118 118),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z2875,(R Z6899 u118 118),Z2875,Z2875⟩,⟨Z3799,Z7631,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4204,(R Z7815 u118 118),(R Z87 u82 82)⟩,⟨Z1141,Z5301,Z1141,Z1141⟩,⟨Z2182,(R Z6391 u88 88),Z2182,Z2182⟩,⟨Z3124,Z7119,Z3124,Z3124⟩⟩,⟨⟨(R u72 Z397 72),(R Z4584 u100 100),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1490,Z5698,Z1490,Z1490⟩,⟨Z2454,(R Z6622 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z7258 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4962 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),Z5954,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2670,(R (R Z6794 u88 88) u92 92),Z2670,Z2670⟩,⟨Z3619,(R (R Z7502 u88 88) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z922,(R Z5153 u100 100),Z922,Z922⟩,⟨Z2025,Z6135,Z2025,Z2025⟩,⟨(R u49 Z2921 49),(R Z6952 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3854,(R Z7653 u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨(R u90 Z1262 90),(R Z5467 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2271 108),(R Z6442 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3195,Z7151,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),Z4660,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1536,(R Z5774 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R Z6667 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7299,Z3417,Z3417⟩⟩,⟨⟨Z714,(R (R Z5020 u76 76) u100 100),Z714,Z714⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R Z6826 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R (R Z7529 u88 88) u118 118),Z3665,Z3665⟩⟩,⟨⟨Z969,Z5187,Z969,Z969⟩,⟨Z2064,(R Z6183 u82 82),Z2064,Z2064⟩,⟨(R Z2990 u26 26),Z7001,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3885,(R (R Z7685 u92 92) u118 118),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u76 76),(R Z7739 u118 118),(R u65 Z23 65)⟩,⟨Z989,Z5244,Z989,Z989⟩,⟨Z2121,Z6242,Z2121,Z2121⟩,⟨(R u63 Z3030 63),(R Z7047 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4448,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1364 u31 31),(R Z5610 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6535,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u127 Z3249 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4724,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5835,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6733,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z7381 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z749 79),(R Z5063 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1930 38),Z6063,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2840 127),Z6868,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3760,(R Z7565 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4164,Z7779,(R u1 Z40 1)⟩,⟨(R u86 Z1053 86),Z5287,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u46 Z2154 46),(R Z6342 u118 118),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3094 u44 44),(R (R Z7093 u88 88) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4508,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1418 u26 26),Z5647,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u46 (R u38 Z2366 38) 46),Z6578,(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7235 u82 82) u92 92),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4927 u76 76) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1774,Z5863,Z1774,Z1774⟩,⟨(R u113 Z2635 113),(R Z6761 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7455,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5119,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,Z6099,Z1978,Z1978⟩,⟨Z2883,(R (R Z6905 u82 82) u92 92),Z2883,Z2883⟩,⟨Z3823,(R Z7635 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4222,(R Z7821 u118 118),(R u1 Z102 1)⟩,⟨Z1167,Z5305,Z1167,Z1167⟩,⟨Z2204,(R Z6399 u88 88),Z2204,Z2204⟩,⟨(R u127 Z3151 127),(R Z7126 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4628,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1497,Z5706,Z1497,Z1497⟩,⟨(R Z2504 u110 110),Z6627,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3320,(R Z7269 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4983 u76 76),Z669,Z669⟩,⟨Z1822,(R Z5962 u82 82),Z1822,Z1822⟩,⟨Z2682,(R Z6800 u88 88),Z2682,Z2682⟩,⟨Z3637,(R (R Z7506 u88 88) u92 92),Z3637,Z3637⟩⟩,⟨⟨Z941,Z5168,Z941,Z941⟩,⟨Z2030,Z6143,Z2030,Z2030⟩,⟨(R u113 Z2946 113),(R Z6972 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3861,(R Z7659 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z161,Z4342,Z161,Z161⟩,⟨(R u90 Z1271 90),(R Z5472 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6455 u92 92),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3216,Z7157,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z452 65),Z4676,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5780 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6706,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,Z7331,Z3434,Z3434⟩⟩,⟨⟨(R Z721 u110 110),(R Z5039 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u38 Z1880 38),Z6007,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2739 113),Z6832,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,(R Z7533 u88 88),Z3686,Z3686⟩⟩,⟨⟨Z973,Z5191,Z973,Z973⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6194 u82 82),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2997,Z7013,Z2997,Z2997⟩,⟨Z3958,Z7694,Z3958,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4112 u76 76),(R Z7746 u118 118),(R u65 Z27 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5254,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2130,Z6258,Z2130,Z2130⟩,⟨(R u127 Z3049 127),Z7058,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z244,Z4456,Z244,Z244⟩,⟨(R Z1388 u92 92),(R Z5615 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 Z2354 46),Z6543,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u127 Z3253 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4904 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u38 Z1725 38),Z5843,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6739,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3517,(R Z7397 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z754 79),Z5069,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1934 38),Z6070,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),(R Z6883 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3764,Z7588,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4176,(R Z7794 u118 118),(R u1 Z44 1)⟩,⟨Z1075,Z5293,Z1075,Z1075⟩,⟨(R u108 Z2165 108),(R Z6358 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3099,(R Z7109 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z343 79),(R Z4564 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1468 u31 31),Z5651,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6594 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7246 u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4932 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1788,Z5868,Z1788,Z1788⟩,⟨Z2653,(R Z6767 u92 92),Z2653,Z2653⟩,⟨Z3589,Z7462,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5125,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,Z6110,Z2001,Z2001⟩,⟨Z2902,(R Z6914 u82 82),Z2902,Z2902⟩,⟨Z3830,(R Z7643 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4236,(R Z7832 u118 118),(R u65 Z117 65)⟩,⟨(R Z1179 u88 88),Z5310,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),Z6411,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z7134,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4638,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1504 32),(R Z5764 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2518 49),Z6643,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7275 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u46 Z690 46),(R Z4988 u76 76),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1830,Z5970,Z1830,Z1830⟩,⟨Z2691,(R Z6806 u92 92),Z2691,Z2691⟩,⟨Z3644,(R Z7515 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z951,Z5174,Z951,Z951⟩,⟨Z2035,Z6159,Z2035,Z2035⟩,⟨(R u113 Z2955 113),(R Z6979 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3868,(R Z7666 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4354,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u90 Z1320 90),Z5489,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u46 Z2300 46),(R Z6467 u92 92),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7170 u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R Z483 u26 26),Z4688,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u32 Z1623 32),(R Z5784 u100 100),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2539 113),Z6713,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,(R Z7340 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z730 15),(R Z5047 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R Z6023 u118 118),Z1912,Z1912⟩,⟨(R Z2750 u118 118),Z6841,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3699,(R Z7539 u88 88),Z3699,Z3699⟩⟩,⟨⟨Z977,Z5214,Z977,Z977⟩,⟨Z2095,(R Z6202 u82 82),Z2095,Z2095⟩,⟨Z3003,Z7019,Z3003,Z3003⟩,⟨(R Z4054 u76 76),(R Z7710 u118 118),(R Z4054 u76 76),(R Z4054 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28870 ok28870)
