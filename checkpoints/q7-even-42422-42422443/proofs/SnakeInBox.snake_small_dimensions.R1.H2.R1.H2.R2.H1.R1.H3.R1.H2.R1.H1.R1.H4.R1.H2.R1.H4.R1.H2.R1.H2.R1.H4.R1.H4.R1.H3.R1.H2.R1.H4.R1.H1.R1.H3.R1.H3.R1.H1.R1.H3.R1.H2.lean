import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s34092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 9002839868166017318962) (lf 57349)) (node (lf 794657) (lf 1135030264486920288) (lf 794657) (lf 794657)) (node (lf 13490495625) (lf 8265123241897275113548) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 107761266884616) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 110510650499207) (lf 3195245) (lf 9002902928456405270596) (lf 110510650499207)) (node (lf 59927477723149) (lf 1080947480969183256) (lf 59927477723149) (lf 59927477723149)) (node (lf 2007251) (lf 122609103093772) (lf 2007251) (lf 2007251)) (node (lf 16980549875) (lf 1062950674377408524) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 900827138058944536) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968597014) (lf 7527172387765978988572) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12839492374438441861196) (lf 1004410480452206634) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329366109) (lf 8707745989688981749780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 900827140072210486) (lf 1269787) (lf 1269787)) (node (lf 16912982202) (lf 1080983764853276716) (lf 16912982202) (lf 16912982202)) (node (lf 16040927463) (lf 15839518828) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 13556596772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3293509) (lf 8707908135768241799218) (lf 1597575)) (node (lf 6778363941) (lf 9297843639466133225488) (lf 6778363941) (lf 6778363941)) (node (lf 8634058124478226456770) (lf 8855446079352376918102) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 81366276538380) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033385995) (lf 3375481) (lf 13556744266) (lf 5033385995)) (node (lf 131403384971407) (lf 7527109335172172431384) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430036119) (lf 1004406080929234964) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 15570108428) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893651) (lf 900827138327379996) (lf 1677893651) (lf 1677893651)) (node (lf 3825655833) (lf 8043744272225569259548) (lf 3825655833) (lf 3825655833)) (node (lf 1585337444088922144) (lf 1099000916571226162) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975676) (lf 828753594659684388) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286173) (lf 927851487487967304) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 7527172402059630149686) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 1062924286097981448) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375377) (lf 9002776811174164250662) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 8707755016679445807160) (lf 4630814725)) (node (lf 1908903) (lf 7896107262643771342864) (lf 1908903) (lf 1908903)) (node (lf 12249124504285601153036) (lf 105012487553032) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192107241) (lf 6174310412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81000834017453136398098442) (lf 10939293740) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1089971177395601554) (lf 9298077831044803428376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843353) (lf 122607894986788) (lf 1843353) (lf 1843353)) (node (lf 136905775554745) (lf 9932406804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 109962102112300) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 1116988373152940076) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 1062954528037240892) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 882803388063301668) (lf 2056439) (lf 2056439))) (node (node (lf 103364831715476) (lf 1008918473160097827) (lf 103364831715476) (lf 103364831715476)) (node (lf 8412634141899923931268) (lf 9150485882748046737466) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742795) (lf 882780298319003656) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 111061815083046) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 882808887232200764) (lf 13355835527)) (node (lf 129205167055019) (lf 702645107706527768) (lf 129205167055019) (lf 129205167055019)) (node (lf 999912930287337614) (lf 1062954524547579912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 11408850956) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 981891930814890000) (lf 11745222791) (lf 11745222791)) (node (lf 3825508373) (lf 927827290380140572) (lf 3825508373) (lf 3825508373)) (node (lf 120410684874907) (lf 134155384815652) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 9002812830075578630164) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143619751945) (lf 138551552344108) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124077) (lf 1008916274136809516) (lf 4094124077) (lf 4094124077)) (node (lf 7315693605) (lf 1099000917913403462) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 12616957988) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 1008923977362178134) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 9298122893429356281928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930637) (lf 8707664918298619166728) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195179) (lf 846770194608521258) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 8560136024794692288562) (lf 548871)) (node (lf 10805780625) (lf 5756068777307456864272) (lf 10805780625) (lf 10805780625)) (node (lf 50033081294923) (lf 8855446073854818779212) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135037413930598604) (lf 7748524298456525225992) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268778629) (lf 3285391) (lf 129755526299716) (lf 10268778629)) (node (lf 11068532865973856010252) (lf 7527055291976643887128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16443400341) (lf 122609640030220) (lf 16443400341) (lf 16443400341)) (node (lf 16980549861) (lf 12616957964) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570256915) (lf 963859940656201752) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669463) (lf 8855337961075482624028) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 14966669354) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 111060607123476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 6107389979) (lf 6107389979)) (node (lf 16912982172) (lf 1135030259721961516) (lf 16912982172) (lf 16912982172)) (node (lf 16040911047) (lf 1062972121699680338) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 15570108452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3293511) (lf 846777891189915704) (lf 1597587)) (node (lf 10846928735012479320070) (lf 9150287701274697891856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 9150593986731289870426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 882786895388639244) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3506553) (lf 127557442535506) (lf 13624369291)) (node (lf 16174669969) (lf 7896107267041817853976) (lf 16174669969) (lf 16174669969)) (node (lf 1843415) (lf 12819005460) (lf 1843415) (lf 1843415)) (node (lf 16577781943) (lf 129749620588556) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 981891931620196380) (lf 86321931657363) (lf 86321931657363)) (node (lf 991289) (lf 8855419025868775440412) (lf 991289) (lf 991289)) (node (lf 876647) (lf 12819300408) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 945847186716147748) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 1008916274136809539) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 9298059833138968330294) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 6936642379230459625480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293461) (lf 8707664934791293583398) (lf 3293461) (lf 3293461)))) (node (node (node (lf 107762072748165) (lf 3277139) (lf 115461069619256) (lf 107762072748165)) (node (lf 1908921) (lf 7896125277042280857616) (lf 1908921) (lf 1908921)) (node (lf 129756131049668) (lf 860285394489851912) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175177961) (lf 765703198936973324) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973579) (lf 734172510832263184) (lf 1140973579) (lf 1140973579)) (node (lf 3825623077) (lf 8265123213309972791320) (lf 3825623077) (lf 3825623077)) (node (lf 16711950537) (lf 122608700391460) (lf 16711950537) (lf 16711950537)) (node (lf 17249018101) (lf 7231871355800711905300) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893319) (lf 113260637044780) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393259) (lf 1008906378532012076) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 13154115652) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 1062947375842476068) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 1080976073842098252) (lf 221199) (lf 221199)) (node (lf 98530627489893313900199942) (lf 7600977402648716738632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 1062924286098178056) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 9003074048749571244070) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 108864268189756) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 8043483061248158040088) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 122605478772748) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 828760191729549324) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1080971122617221136) (lf 1187857) (lf 1187857)) (node (lf 7852236837) (lf 1116978477548273692) (lf 7852236837) (lf 7852236837)) (node (lf 1126021967331803290) (lf 1004410480183771174) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980599027) (lf 101165002326036) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 918841538044854318) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 927853678659469356) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 1062972121162809418) (lf 15906709733) (lf 15906709733)) (node (lf 1056881) (lf 1098981670956531748) (lf 1056881) (lf 1056881))) (node (node (lf 1826959) (lf 1008926174237950042) (lf 1826959) (lf 1826959)) (node (lf 1646665) (lf 9298140907827865796680) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630988) (lf 7305739390291907379208) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457325) (lf 107763548586026) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 882803389674061874) (lf 1106053)) (node (lf 1335331) (lf 7379382255796850196496) (lf 1335331) (lf 1335331)) (node (lf 99740291233316286277107722) (lf 9298239989218691383372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 111059801817096) (lf 7584211047) (lf 7584211047))) (node (node (lf 13490135177) (lf 3482023) (lf 9003056050843736145988) (lf 13490135177)) (node (lf 1360147563759878158) (lf 9297942723055982067736) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16443285653) (lf 129757338238988) (lf 16443285653) (lf 16443285653)) (node (lf 8121147495) (lf 1098981670956531724) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 7896125283639350624284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 1004406082942500914) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 129752305074196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 927843788759089210) (lf 12550643867) (lf 12550643867)) (node (lf 175925887434784) (lf 9150404811357684154414) (lf 175925887434784) (lf 175925887434784)) (node (lf 15503777959) (lf 74769206706184) (lf 15503777959) (lf 15503777959)) (node (lf 3178761) (lf 134148203970596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 7453367412465659838520) (lf 1409359877)) (node (lf 12282355879) (lf 1008885487811002384) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 9150666047623862812768) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 1062930883167813644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740152582149) (lf 3391869) (lf 16375513180) (lf 24740152582149)) (node (lf 3959873587) (lf 9150485864056349065240) (lf 3959873587) (lf 3959873587)) (node (lf 15101255881) (lf 105013293318164) (lf 15101255881) (lf 15101255881)) (node (lf 70926621122665) (lf 1099008059235991564) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537345173) (lf 1116999920441557020) (lf 10537345173) (lf 10537345173)) (node (lf 16711622839) (lf 9150593952646429409308) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 1044940129259290680) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 846770192460890148) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 1080973874818842696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953832472922519257092) (lf 9150512902146787754038) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803301) (lf 666607517815701512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424537) (lf 101166210285606) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 134152767569976) (lf 2617319431)) (node (lf 32438747504683) (lf 8265069165716397735952) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 882810539452432392) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 11140382732) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 783715955024183312) (lf 5301723143) (lf 5301723143)) (node (lf 4094058517) (lf 9150593950447406153752) (lf 4094058517) (lf 4094058517)) (node (lf 1117015867253129368) (lf 778276) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114361) (lf 93468420816916) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642899) (lf 119857706909740) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 918836583665713196) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 1062972120760156228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 891813885987192868) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 1008919572671742019) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 8855355999663247949896) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 8707610875103090622472) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 6936804527508742930474) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133315338245) (lf 3309923) (lf 12617220156) (lf 40133315338245)) (node (lf 24741897609229) (lf 9297861658262689251352) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512453668770955282) (lf 122607492284428) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9224480056519836713138) (lf 1044932977064558604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 1135014318145765392) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716799950965997588) (lf 7527091322972686172188) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 53332555816989) (lf 11140849702) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 9002839851673342902292) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416393367) (lf 1008913530592428078) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 1080976068271767596) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 1564764) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 107758314094628) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830097) (lf 1135026963804553306) (lf 2214830097) (lf 2214830097)) (node (lf 57729259970569) (lf 9150666034429723279432) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623227781164) (lf 8707691939896383438856) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506479) (lf 129753781469226) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 11946131506) (lf 1597573)) (node (lf 417827) (lf 8043465042451602014224) (lf 417827) (lf 417827)) (node (lf 129207314784459) (lf 9298140911126400680014) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 134149546344456) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 3195253) (lf 129755660517446) (lf 2885787659)) (node (lf 16040452267) (lf 8264961083723387158552) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 1004393986301149204) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 1062957271447273484) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1135014318682636312) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 9150503880653881835548) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 11946156082) (lf 1827023) (lf 1827023)) (node (lf 141304224653501) (lf 8707908119275567382548) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 12550627467) (lf 12550627467)) (node (lf 175930450837536) (lf 9298059828740921819182) (lf 175930450837536) (lf 175930450837536)) (node (lf 66528037642341) (lf 846751500762972168) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 6789167522324991524902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 8707746009480191049784) (lf 2483134469)) (node (lf 15503646887) (lf 9150404794865009737744) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468997) (lf 105012487356424) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657386792662171752) (lf 103358119837708) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 24740957888517) (lf 3383707) (lf 9003074085033454960744) (lf 24740957888517)) (node (lf 133603213631667) (lf 8043699234030272217112) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430052505) (lf 122606686879780) (lf 14430052505) (lf 14430052505)) (node (lf 13872528070710259417144) (lf 828743699055018004) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237015) (lf 107214061027372) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 900815587817930796) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 1004413780195098684) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 1044928579017981988) (lf 2105591) (lf 2105591))) (node (node (lf 87971467575444) (lf 1135017070347386952) (lf 87971467575444) (lf 87971467575444)) (node (lf 13758963909) (lf 9150666024534118629430) (lf 13758963909) (lf 13758963909)) (node (lf 16175145161) (lf 765686706262540296) (lf 16175145161) (lf 16175145161)) (node (lf 3391773) (lf 103365233573926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 9003074058645175894072) (lf 10134560903)) (node (lf 90067113590792198824411146) (lf 8855446040869469945872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405532717255) (lf 12818907144) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 828755793682972684) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 927831143100301328) (lf 11745239183) (lf 11745239183)) (node (lf 7852154901) (lf 9298275989428408090648) (lf 7852154901) (lf 7852154901)) (node (lf 51133398212635) (lf 14966030372) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360888) (lf 7231925398996240449556) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7896026202252887867526) (lf 131954482479148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 1135009369000722476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 13288333382) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 1044936275599491108) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 1135020368882270286) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 9150512912042392404040) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 8707628889501600137224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211559) (lf 8707691958588081111082) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205143286557491204) (lf 3228009) (lf 1044938474623041596) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 918817891967926296) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569875) (lf 122608163454988) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 909828284765110284) (lf 8389599349) (lf 8389599349))) (node (node (lf 1224996691971768328) (lf 783715955561054232) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 30239992635415) (lf 8264979100320919928860) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057741) (lf 1099000915765919782) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846119099) (lf 7305793440084505690132) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780617) (lf 1116999921649516590) (lf 10805780617) (lf 10805780617)) (node (lf 8389107757) (lf 1117005965339246636) (lf 8389107757) (lf 8389107757)) (node (lf 7986815079) (lf 15570108511) (lf 7986815079) (lf 7986815079)) (node (lf 1157563659344281824) (lf 13288128548) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 270361) (lf 1117015863829921888) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 8265069198701746569292) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091621) (lf 103363220307976) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 6936804531906789441586) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 7231970451485188653106) (lf 90117)) (node (lf 10805813401) (lf 1117024662070427760) (lf 10805813401) (lf 10805813401)) (node (lf 15638012041) (lf 8855419052257054507084) (lf 15638012041) (lf 15638012041)) (node (lf 1135039063399416036) (lf 9002893888271801679880) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268778631) (lf 3244397) (lf 111063828348996) (lf 10268778631)) (node (lf 11068316684945203691532) (lf 1116976278525018136) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728661) (lf 1564684) (lf 1728661) (lf 1728661)) (node (lf 139104933028069) (lf 1098979471933243404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1812111379) (lf 918823944382414872) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 7600959364060951412764) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839366271999406604316) (lf 1004411579963850794) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366077) (lf 9002893894868871446548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 1008906383028650038) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198940) (lf 1135026961187029036) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577798375) (lf 16376127604) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 111056849027108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3342661) (lf 9003056040948131495986) (lf 1204363)) (node (lf 10773348923200854310916) (lf 7379400270195359711248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8043708269824413548682) (lf 9150593984532266614870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 747678904554258444) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3408249) (lf 127556905664586) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 8855274908481676066840) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650839) (lf 1004410478975811604) (lf 16577650839) (lf 16577650839)) (node (lf 16577880279) (lf 15838576652) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946361877) (lf 918823944650850332) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 8265105201110486532124) (lf 8120639543) (lf 8120639543)) (node (lf 140752589668512) (lf 1004406083345154104) (lf 140752589668512) (lf 140752589668512)) (node (lf 1153060609606910140) (lf 846767993437601828) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51129505521685) (lf 963880284506996808) (lf 51129505521685) (lf 51129505521685)) (node (lf 680003) (lf 7896107283534492270646) (lf 680003) (lf 680003)) (node (lf 13282196222757368004680) (lf 666607514057605128) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457297) (lf 6936777503711955402790) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 111063023042616) (lf 10000343173)) (node (lf 12416508041) (lf 8265042144118633463824) (lf 12416508041) (lf 12416508041)) (node (lf 130305886871749) (lf 122604673597448) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194349) (lf 127550328438796) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000834017453136196747268) (lf 123156241842243) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089973376418857106) (lf 8265069170114444247064) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2040009) (lf 105015977410596) (lf 2040009) (lf 2040009)) (node (lf 16712130793) (lf 1044916484390027284) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838659603) (lf 109964249595948) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648923) (lf 900819985864507436) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 1062972120223285308) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 11945787428) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 1008918477656555596) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 891787497707962376) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 127554489745446) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 8560172059089269456956) (lf 11208417415)) (node (lf 129204361715851) (lf 6420169582758764707864) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998050958) (lf 1062972116733624328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 93464662720524) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 1008885487810928656) (lf 13892706439) (lf 13892706439)) (node (lf 7852204069) (lf 963856087935975452) (lf 7852204069) (lf 7852204069)) (node (lf 1126021967331868874) (lf 1004396186532397094) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615675) (lf 6936804515414115024916) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 900815593925050414) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 1080973869248479276) (lf 4094124061) (lf 4094124061)) (node (lf 7852564549) (lf 13556768842) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 103360267517988) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564823) (lf 1080981571400237142) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 8265123239698251857992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 9002812823478508863496) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244331) (lf 8560136020396645777450) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8707709977384637136946) (lf 155659)) (node (lf 15100813465) (lf 684626311150501904) (lf 15100813465) (lf 15100813465)) (node (lf 58829979639883) (lf 9150593979034708475980) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399366860) (lf 891787499184635912) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13490004101) (lf 3375473) (lf 134153572876356) (lf 13490004101)) (node (lf 1433647) (lf 8264925054926368129048) (lf 1433647) (lf 1433647)) (node (lf 2007237) (lf 14966030348) (lf 2007237) (lf 2007237)) (node (lf 1135043461982863588) (lf 103360267517964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 963877532842246168) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 9150485866255372320796) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1004418177033715754) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 115458653700116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85232590957988797898440714) (lf 1135014320695902262) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564859) (lf 1117024657037197356) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 15838576676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 8707709980683172020280) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 819734300642869264) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1679437) (lf 9298167939321234718810) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 9932275724) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3539321) (lf 134154512400466) (lf 13624500363)) (node (lf 1974417) (lf 8043681219631762702360) (lf 1974417) (lf 1974417)) (node (lf 1761481) (lf 9932890132) (lf 1761481) (lf 1761481)) (node (lf 16577650871) (lf 134148203970572) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 1008895937198424092) (lf 10268876947) (lf 10268876947)) (node (lf 8120639513) (lf 9150566931048665137180) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 12348809272) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 1062940778772611108) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 1008916280780783688) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 8265060179407863906358) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 7231790284410349322248) (lf 16175145191) (lf 16175145191)) (node (lf 3326229) (lf 6936804525309719674918) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3359063) (lf 12348784696) (lf 1105927)) (node (lf 1908873) (lf 8043699229632225706000) (lf 1908873) (lf 1908873)) (node (lf 15839371466) (lf 1004400582565707784) (lf 15839371466) (lf 15839371466)) (node (lf 17248952557) (lf 801731996492808204) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 878287698908119056) (lf 3154255887) (lf 3154255887)) (node (lf 3825623061) (lf 8855419023669752184856) (lf 3825623061) (lf 3825623061)) (node (lf 15101141145) (lf 122608834625572) (lf 15101141145) (lf 15101141145)) (node (lf 141303956283577) (lf 91269397528596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282175639) (lf 113262784528428) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393243) (lf 1116992771199516716) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925283) (lf 14966882372) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 1098976173398310948) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 7896125307828606435400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 1098953083654012936) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 6789203553321033809962) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8560181066288524214332) (lf 1122313)) (node (lf 1053944578863022218) (lf 8264843990133075312664) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668972421186) (lf 14965571596) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 846774590507466764) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 1116982327450206224) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236821) (lf 1134992876326191132) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956382669815962) (lf 1004411579695415334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 828743701471100948) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 927848737299611694) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 963882476215304236) (lf 499757) (lf 499757)) (node (lf 16443580645) (lf 1099000918181838922) (lf 16443580645) (lf 16443580645)) (node (lf 1056865) (lf 891820483057057828) (lf 1056865) (lf 1056865))) (node (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 8855446071655795523656) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 7453313342881852227592) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359023) (lf 108863060230186) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 8560172053591711318066) (lf 1138821)) (node (lf 303139) (lf 7526956208386795044880) (lf 303139) (lf 303139)) (node (lf 120410416455883) (lf 9298276018015710412876) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 9127559176) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379382255801213173892) (lf 3506545) (lf 111063962566726) (lf 7379382255801213173892)) (node (lf 1360147563759845390) (lf 7379517368183718068248) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 134154513055892) (lf 134155384815628) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147479) (lf 13153894412) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1080971123154092056) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 8043699236229295472668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1004410480989077554) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 134150351650836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 963872585778118714) (lf 14698127515) (lf 14698127515)) (node (lf 175930450870328) (lf 7527172397661583638574) (lf 175930450870328) (lf 175930450870328)) (node (lf 9076870068535266164902) (lf 765686706262343688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211529) (lf 1062977062656868388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 107764488110136) (lf 2483101701)) (node (lf 11745419399) (lf 1080943082922672144) (lf 11745419399) (lf 11745419399)) (node (lf 59929625469003) (lf 9298240000213807661152) (lf 59929625469003) (lf 59929625469003)) (node (lf 70926084186217) (lf 91262015537164) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 24740957921293) (lf 3416479) (lf 129757942218856) (lf 24740957921293)) (node (lf 7717969971) (lf 9298059816646293913624) (lf 7717969971) (lf 7717969971)) (node (lf 16711950551) (lf 122605479362580) (lf 16711950551) (lf 16711950551)) (node (lf 66528306077753) (lf 747678904554389524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876933) (lf 1134996726765027356) (lf 10268876933) (lf 10268876933)) (node (lf 16711622809) (lf 9298167905236374257692) (lf 16711622809) (lf 16711622809)) (node (lf 106994141370981130044981282) (lf 1062972119954849848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974959) (lf 882798990016725028) (lf 974959) (lf 974959))) (node (node (lf 103914386186389) (lf 1117002671837872200) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681079912863791333380) (lf 8855401025763917086774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145189) (lf 8559955857719852957704) (lf 16175145189) (lf 16175145189)) (node (lf 3490073) (lf 8707691956389057855526) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 1062950674377703480) (lf 4764803079)) (node (lf 25841543503883) (lf 9150512881256066826256) (lf 25841543503883) (lf 25841543503883)) (node (lf 12322920488879339946054) (lf 1004410478170505224) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679251) (lf 1062940778772611084) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 5301985295) (lf 5301985295)) (node (lf 7852236851) (lf 9298167903037351002136) (lf 7852236851) (lf 7852236851)) (node (lf 51133398278219) (lf 1826852) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 8707628896098669903892) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282159239) (lf 123156241842220) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 927843783054671916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 1099000917779185732) (lf 1876069) (lf 1876069)) (node (lf 1827007) (lf 909828284765110308) (lf 1827007) (lf 1827007))) (node (node (lf 1319055) (lf 1008919579315667022) (lf 1319055) (lf 1319055)) (node (lf 127007486189767) (lf 9150503904843137646664) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 6789167505832317108232) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 7231952432688632627242) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 127555966140476) (lf 40133852274697)) (node (lf 59926403964965) (lf 783709901133545496) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698602707) (lf 122607894986764) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 846777889042399244) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 878287699444989976) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 7379535384781250838556) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 14966636582) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315707) (lf 7231970434992514236436) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780629) (lf 1080959579020197934) (lf 10805780629) (lf 10805780629)) (node (lf 8389107757) (lf 1117004865827602476) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 778332) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 1044942872669356068) (lf 17249018097) (lf 17249018097))) (node (node (lf 270365) (lf 1135026965952036954) (lf 270365) (lf 270365)) (node (lf 1477237857281687620) (lf 9298239987019668127816) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 139104396091627) (lf 9002839845076273135624) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162419) (lf 134151828045866) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 127555295051826) (lf 1138823)) (node (lf 1368227) (lf 8264825971336519286800) (lf 1368227) (lf 1368227)) (node (lf 120410282221707) (lf 8855446074954330406990) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 8707908112678497615880) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3277173) (lf 134153707094086) (lf 5033271307)) (node (lf 16040452263) (lf 8855256894083166552088) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248573974) (lf 1004396185324437524) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 13288128524) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 89620667007004) (lf 14161436819) (lf 14161436819)) (node (lf 466999) (lf 9298077833243826683932) (lf 466999) (lf 466999)) (node (lf 1843297) (lf 1004418177570586674) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 9003056024455457079316) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 8265060175009817395246) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 882780298318807048) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244301) (lf 6936741474914936373286) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 9002893914660080746552) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 9150422809263519252496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 122604673400840) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723052) (lf 107756703219724) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 133602945163411) (lf 8265060162915189489688) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711868569) (lf 122606955348004) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710125199416) (lf 846758097832935444) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910035) (lf 100066497314860) (lf 1677910035) (lf 1677910035)) (node (lf 67623924883483) (lf 918829986595848236) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 12819333180) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 1098971775351734308) (lf 2105583) (lf 2105583))) (node (node (lf 846764701413228692) (lf 927853684363739212) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 112713432342661) (lf 9298276005921082507318) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712016073) (lf 801715503818375176) (lf 16712016073) (lf 16712016073)) (node (lf 3490077) (lf 8707709970787567370278) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 7305793462074738245692) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 9150593946049359642640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 9127583752) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 846770192460890124) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 13892722831) (lf 13892722831)) (node (lf 4094107685) (lf 837755296490553372) (lf 4094107685) (lf 4094107685)) (node (lf 67626072694859) (lf 127556167467044) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 97866467393556) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 136350381572140) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 918844280247222316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 14966898758) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 1062950674377408548) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 9298086864632337252424) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 6936777487219280986120) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 9002839863767970807850) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143287027277830) (lf 3309929) (lf 1098981670956793916) (lf 9740205143287027277830)) (node (lf 33538124849165) (lf 927825091356885016) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605092909203) (lf 107764957872140) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 12348489740) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956873) (lf 819744752580083736) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258023) (lf 8855274910680699322396) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555702301) (lf 1004403883382341674) (lf 53332555702301) (lf 53332555702301)) (node (lf 9298289549712696230074) (lf 107762072190996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416458905) (lf 1135002774548742190) (lf 12416458905) (lf 12416458905)) (node (lf 68723570745373) (lf 1008923970718318636) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 15571083368) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 1044943972181000228) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 1117015860944044099) (lf 6509830169) (lf 6509830169)) (node (lf 15638012103) (lf 8043744298613848326220) (lf 15638012103) (lf 15638012103)) (node (lf 132507057823949) (lf 846751502910849032) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359031) (lf 101167015591986) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 103366038880306) (lf 90119)) (node (lf 10805813393) (lf 1135039060579942512) (lf 10805813393) (lf 10805813393)) (node (lf 1044945627757707400) (lf 9150566957436944203852) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218402152652) (lf 7453376393276635529224) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13490004103) (lf 3260781) (lf 13154091076) (lf 13490004103)) (node (lf 11068532865973856059428) (lf 1134990677302935576) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16443400389) (lf 778252) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 882808885621522444) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422724115) (lf 918841536568459288) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 8043681221830785957916) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492372788972978204) (lf 12819185706) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329235005) (lf 108861583835156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 1008913531129298998) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 1080987063388209196) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257863) (lf 16375513183) (lf 15638257863) (lf 15638257863)) (node (lf 3260675) (lf 14093533220) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3162439) (lf 7231970454783723536440) (lf 1335435)) (node (lf 1368103) (lf 7526974222785304559632) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 9298167937122211463254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 765693303332175884) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3424633) (lf 129755928952906) (lf 13624270987)) (node (lf 1433745) (lf 9150422813661565763608) (lf 1433745) (lf 1433745)) (node (lf 135804116066455) (lf 1004411578487455764) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 16375513100) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893637) (lf 927831143905607708) (lf 1677893637) (lf 1677893637)) (node (lf 66524279136281) (lf 9298122869240100470812) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 1004410481391730744) (lf 843877) (lf 843877)) (node (lf 1139548161054703804) (lf 891803990382395428) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537050976269) (lf 981894683016511560) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 8265042165009354391606) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044872) (lf 6567707497755597504520) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490065) (lf 7231925408891845099558) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 909828285973217336) (lf 13221568645)) (node (lf 15637733513) (lf 9150485859658302554128) (lf 15637733513) (lf 15637733513)) (node (lf 129756131049668) (lf 1004393985495842824) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194345) (lf 129749620129804) (lf 16175194345) (lf 16175194345))) (node (node (lf 81000834017453136398098436) (lf 734170311808974864) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8929061901273685835922) (lf 8855364980474223640600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1646745) (lf 122608163455012) (lf 1646745) (lf 1646745)) (node (lf 16712130745) (lf 1062930883167944724) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 112161125400620) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 918834384642424876) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 1004411581708681284) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 97862709297188) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 1008918473160097859) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 9298077849736501100602) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 9127100424) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 129753513033766) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 8707746011679214305340) (lf 13355901063)) (node (lf 837765199679471754) (lf 7379400274593406222360) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998018190) (lf 1098983321566609416) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 1044928579017981964) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 1008895936393117712) (lf 13892968591) (lf 13892968591)) (node (lf 7852204053) (lf 981870486713892892) (lf 7852204053) (lf 7852204053)) (node (lf 999919527894007962) (lf 1004400584578973734) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8255332443) (lf 7231952420594004721684) (lf 8255332443) (lf 8255332443))) (node (node (lf 84626873552489231146975240) (lf 900827139535339566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 1117002666804314156) (lf 8389107771) (lf 8389107771)) (node (lf 7852564517) (lf 14966931530) (lf 7852564517) (lf 7852564517)) (node (lf 1056889) (lf 1044938474622779428) (lf 1056889) (lf 1056889))) (node (node (lf 1826967) (lf 1117010368419266646) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 8855419050058031251528) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722466349) (lf 6936804508817045258248) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375405) (lf 8707709972986590625834) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 9002857882564526833714) (lf 286739)) (node (lf 15100813457) (lf 6715299469142098378768) (lf 15100813457) (lf 15100813457)) (node (lf 99739700883462732043010058) (lf 9298167931624653324364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 8707754990291166740488) (lf 1957999) (lf 1957999))) (node (node (lf 10268844169) (lf 3441009) (lf 1098986069003305028) (lf 10268844169)) (node (lf 25841409253391) (lf 8855220865286147522584) (lf 25841409253391) (lf 25841409253391)) (node (lf 1613973) (lf 127558314950668) (lf 1613973) (lf 1613973)) (node (lf 2023543) (lf 1044938474622779404) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 981891931351760920) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 9298059818845317169180) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1062972119015325738) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 9932865556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 900827140340645946) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 1135039055815114796) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1099005865245966440) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 16375513124) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3490121) (lf 9002857885863061717048) (lf 1089541)) (node (lf 10847144907794593103878) (lf 900799095143497744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688581) (lf 9298239996915272777818) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 81370034634764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 909820593553129611) (lf 3187075) (lf 15570108508) (lf 909820593553129611)) (node (lf 16107552912) (lf 8265042148516679974936) (lf 16107552912) (lf 16107552912)) (node (lf 2040023) (lf 14966489108) (lf 2040023) (lf 2040023)) (node (lf 9150697582724241866934) (lf 1062977062656868364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 1008913529384468508) (lf 10537312403) (lf 10537312403)) (node (lf 8120639513) (lf 9298140883638609985564) (lf 8120639513) (lf 8120639513)) (node (lf 843843) (lf 14966784056) (lf 843843) (lf 843843)) (node (lf 1056879) (lf 1098969576328445988) (lf 1056879) (lf 1056879))) (node (node (lf 85835946946058649289785356) (lf 1080973869248479267) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 9150503894947532996662) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 7305577260705321746440) (lf 16712016103) (lf 16712016103)) (node (lf 3375385) (lf 7231952430489609371686) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 127555697705016) (lf 1006706695)) (node (lf 127555698213000) (lf 8265060158517142978576) (lf 127555698213000) (lf 127555698213000)) (node (lf 129756131049668) (lf 1004403881100640264) (lf 129756131049668) (lf 129756131049668)) (node (lf 17248952553) (lf 828753594659684364) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301739535) (lf 89619861700624) (lf 5301739535) (lf 5301739535)) (node (lf 7852204083) (lf 9298140881439586730008) (lf 7852204083) (lf 7852204083)) (node (lf 16711950489) (lf 122609103093796) (lf 16711950489) (lf 16711950489)) (node (lf 16712114409) (lf 8707610881700160389140) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429659287) (lf 117658683621420) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 1135007169977434156) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 1004418178778546244) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 846777889042399268) (lf 2023615) (lf 2023615))) (node (node (lf 10551960966120767406094) (lf 1008919572671741987) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 98531217821732469624815622) (lf 8043699260418551283784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 6936723444023752441864) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 6936777505910978658346) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271623) (lf 3195235) (lf 111063291478076) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 8855139800492854706200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470404365078690807826) (lf 122606686879756) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315699) (lf 11945787404) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 1116999919636250640) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852040213) (lf 7379481341585722294300) (lf 7852040213) (lf 7852040213)) (node (lf 53332555817037) (lf 1004413778718703654) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599003) (lf 8560117993903508357140) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 981880387217866798) (lf 10268893333) (lf 10268893333)) (node (lf 499741) (lf 981896874993221676) (lf 499741) (lf 499741)) (node (lf 15638241477) (lf 14093639762) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 909834881834975268) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 1080983768276009050) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824881924623630434348) (lf 101164197019656) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3408175) (lf 11409260586) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 9002893911361545863218) (lf 1204357)) (node (lf 319523) (lf 7600743184681767469072) (lf 319523) (lf 319523)) (node (lf 129206509478091) (lf 8265105228598277226574) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 127552476479496) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3539313) (lf 13288308806) (lf 1138699)) (node (lf 11745452199) (lf 7527091320773662916632) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 122605478903828) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 107758314094604) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1116982327987077144) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 8265060165114212745244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 1004411580500721714) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 1044916484390486036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 981886984287633466) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253529727008) (lf 8265042160611307880494) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1908841) (lf 801715503818178568) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 1099005860212703268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 882806688208945208) (lf 4630585349)) (node (lf 15503581351) (lf 1116971880478507024) (lf 15503581351) (lf 15503581351)) (node (lf 51132458688525) (lf 9298276029010826690656) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 93461307228172) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42333143965709) (lf 3539325) (lf 134155988795496) (lf 42333143965709)) (node (lf 92487031319406406267060242) (lf 7600977376260437671960) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15101255833) (lf 1062972117538930708) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 765693303332306964) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 10537312389) (lf 10537312389)) (node (lf 136351858475160) (lf 9298239962830412316700) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892581) (lf 1099000916973879352) (lf 1892581) (lf 1892581)) (node (lf 14093889000144529899614) (lf 11408850980) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 103914654638229) (lf 1135017065582231587) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940559313576148996) (lf 8855446061760190873654) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 8707529810309797806088) (lf 16712016101) (lf 16712016101)) (node (lf 3522841) (lf 9002839861568947552294) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 1098979471933538360) (lf 4765048839)) (node (lf 58827831877675) (lf 8265105194513416765456) (lf 58827831877675) (lf 58827831877675)) (node (lf 12322920488879339945998) (lf 1004411577682149384) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 1098969576328445964) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 837759150552727568) (lf 9731956875) (lf 9731956875)) (node (lf 3422855189) (lf 9150666008041444212760) (lf 3422855189) (lf 3422855189)) (node (lf 67626206978131) (lf 122609640030244) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249018041) (lf 6789203541226405904404) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642887) (lf 123158389325868) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 1008908577555300396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 1004413780866187334) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 12348489764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 1080977173353726030) (lf 1564833) (lf 1564833)) (node (lf 113812943986823) (lf 9298077857433082495048) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 6936741458422261956616) (lf 16846250155) (lf 16846250155)) (node (lf 3326245) (lf 101166478721066) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 129754989428796) (lf 9739988966106397196292)) (node (lf 33538124898317) (lf 819738698689380376) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309215443) (lf 105015977410572) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867123) (lf 882806686598234124) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784716) (lf 89620398571544) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 7527109337371195686940) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 1004418176765280294) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250203) (lf 103364025614356) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876937) (lf 1080971124630487086) (lf 10268876937) (lf 10268876937)) (node (lf 8389107741) (lf 1135019264605519916) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 1826908) (lf 1892455) (lf 1892455)) (node (lf 17249018081) (lf 1062957271447273508) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830173) (lf 1080987066810892384) (lf 6509830173) (lf 6509830173)) (node (lf 1477220814650114056) (lf 9298276015816687157320) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507057873101) (lf 7231970428395444469768) (lf 132507057873101) (lf 132507057873101)) (node (lf 3277107) (lf 1098971775352143914) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 134152364916786) (lf 1204359)) (node (lf 1400995) (lf 8855121781696298680336) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 9150593980134220103758) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 9003056017858387312648) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3309941) (lf 9003056051943247773766) (lf 2885804043)) (node (lf 16040452239) (lf 9150404799263056248856) (lf 16040452239) (lf 16040452239)) (node (lf 14430134471) (lf 1004400583371014164) (lf 14430134471) (lf 14430134471)) (node (lf 16712130791) (lf 13556596748) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 8265069172313467502620) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 105015306584114) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975724) (lf 765703198936973348) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 1116994973108994106) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 8855446057362144362542) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 9126903816) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 93469628776486) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 108863999754296) (lf 2483200005)) (node (lf 1515687) (lf 7527172381168909221904) (lf 1515687) (lf 1515687)) (node (lf 59928551661581) (lf 860268901815189512) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723048) (lf 111055640756236) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837769598262853778) (lf 8855355973274968883224) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843401) (lf 122607492284452) (lf 1843401) (lf 1843401)) (node (lf 136905775554793) (lf 882786895388770324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 107214597963820) (lf 1677910023) (lf 1677910023)) (node (lf 11585104750433446281242) (lf 963865983540641836) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876131) (lf 12617244732) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 828760191729549348) (lf 2105567) (lf 2105567))) (node (node (lf 103364831715482) (lf 927853686511222860) (lf 103364831715482) (lf 103364831715482)) (node (lf 15369609413) (lf 7527172404258653405242) (lf 15369609413) (lf 15369609413)) (node (lf 9150666052579048063176) (lf 828737101985251336) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 107763280150566) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 7453367414664683094076) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 9150666003643397701648) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 14966390792) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 882798990016725004) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 11745222795) (lf 11745222795)) (node (lf 4094107669) (lf 900805692213264412) (lf 4094107669) (lf 4094107669)) (node (lf 67626072694811) (lf 129755190755364) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615731) (lf 8560090972305744085012) (lf 8389615731) (lf 8389615731))) (node (node (lf 13745439023113) (lf 136352529055788) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 927851479636181036) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1004418178912763974) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 1098979471933243428) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 1008923975214694486) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 8265105225299742343240) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129722712109) (lf 7231925392399170682888) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326247) (lf 7231970447087142141994) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143287027277828) (lf 3342697) (lf 9003074060844199149628) (lf 9740205143287027277828)) (node (lf 59927477723173) (lf 981868287690637336) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 122608700391436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 101161244229644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715081) (lf 878301993096364056) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 9150422815860589019164) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 860290894329774122) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 882786896999645204) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 1135014320159031342) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021021) (lf 1080981565829988396) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 15839256684) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 1062958370958917668) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 1117015865977405536) (lf 270353) (lf 270353)) (node (lf 13490512009) (lf 8265105227498765598796) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091597) (lf 8560136001704948105224) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424567) (lf 8560118010396182773810) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 846774592655032370) (lf 155655)) (node (lf 15100813469) (lf 1135043458626453624) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 9298140910026889052236) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416012) (lf 108860778528776) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9731907717) (lf 3342701) (lf 127556503011396) (lf 9731907717)) (node (lf 11068532865973856059404) (lf 6715398552731947221016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14161584277) (lf 1826828) (lf 14161584277) (lf 14161584277)) (node (lf 16712114405) (lf 909830483788398604) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 927848735823216664) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 8265042150715703230492) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441746460) (lf 11409285162) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68726792364093) (lf 8560181044298291658772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 1116992774085738550) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198940) (lf 1117015860944044076) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257831) (lf 16376389748) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 753700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3211591) (lf 103366441533496) (lf 1597579)) (node (lf 30239724199943) (lf 8264843985735028801552) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058123378647646346) (lf 8855446081551400173658) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 828743699054886924) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3449251) (lf 134153975529546) (lf 11476885643)) (node (lf 1974447) (lf 7527172385566955733016) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 1004413777510744084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 127550328897548) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 981874339434151964) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 466969) (lf 8265123215508996046876) (lf 466969) (lf 466969)) (node (lf 876645) (lf 1004411580903374904) (lf 876645) (lf 876645)) (node (lf 1153060609204256956) (lf 11140382756) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129237020685) (lf 1008916278633300040) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 9150485880549023481910) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028488) (lf 6789068426640514777096) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522833) (lf 97867675353126) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 8560199078488010473528) (lf 13221666949)) (node (lf 1515657) (lf 9298059812248247402512) (lf 1515657) (lf 1515657)) (node (lf 13758972100) (lf 1004396184519131144) (lf 13758972100) (lf 13758972100)) (node (lf 141303419347177) (lf 134148203511820) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 878285499884830736) (lf 1171471) (lf 1171471)) (node (lf 4094107699) (lf 9150512885654113337368) (lf 4094107699) (lf 4094107699)) (node (lf 2039961) (lf 107764957872164) (lf 2039961) (lf 2039961)) (node (lf 141303956283625) (lf 1098959680723779604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893331) (lf 112163272884268) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 927841584031383596) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 13154902084) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 1044932977064558628) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 1008918479804039244) (lf 221207) (lf 221207)) (node (lf 98531217821735768226848834) (lf 8265069188806141919290) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 1044909887320260616) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 134151559610406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 9002893916859104002108) (lf 13356032135)) (node (lf 1053944579064422562) (lf 7526974227183351070744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 1099000913752653832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1098971775351734284) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 1008913528579162128) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4093943829) (lf 1008892084880769052) (lf 4093943829) (lf 4093943829)) (node (lf 1126021967331868826) (lf 1004403883113906214) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255135803) (lf 7305739396888977145876) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 918829992434565166) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094124077) (lf 1135017065582231596) (lf 4094124077) (lf 4094124077)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 1062952873400696868) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 1135024766928781398) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 9150566955237920948296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792233005) (lf 7231952413996934955016) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391789) (lf 9002857878166480322602) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 107764085456946) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 6862873421732043227152) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99740291179273090748661770) (lf 9150666036628746534988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 9002902895471056437256) (lf 7584211051) (lf 7584211051))) (node (node (lf 13490069641) (lf 3457393) (lf 8707908145663846449220) (lf 13490069641)) (node (lf 61026049810471) (lf 9150368770466037219352) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007189) (lf 129755190755340) (lf 2007189) (lf 2007189)) (node (lf 8121147507) (lf 1062952873400696844) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403094675) (lf 1008895936929988632) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 7600977378459460927516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 1004403883919212594) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 127553281785876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 918836589504331834) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 1135043453861691436) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 666607512983797768) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 129749620588580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3539273) (lf 7305793459875714990136) (lf 872488965)) (node (lf 10847144912192639614982) (lf 918813493921415184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710789) (lf 9298276025712291807322) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 1044916484389896204) (lf 1974385) (lf 1974385))) (node (node (lf 24740152582155) (lf 3219847) (lf 15838576732) (lf 24740152582155)) (node (lf 1466419) (lf 8855337958876459368472) (lf 1466419) (lf 1466419)) (node (lf 1761433) (lf 1004418175557320724) (lf 1761433) (lf 1761433)) (node (lf 2039929) (lf 1099005860212703244) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 1080953531236483100) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 8855446047466539712540) (lf 12416639129) (lf 12416639129)) (node (lf 843811) (lf 1004418177973239864) (lf 843811) (lf 843811)) (node (lf 1007735) (lf 828755793682972708) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 1080973869248479299) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940561512800755778) (lf 8265069186607118663734) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257865) (lf 81372987424776) (lf 15638257865) (lf 15638257865)) (node (lf 3408153) (lf 7305739406784581795878) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3473751) (lf 129754720993336) (lf 1543577607)) (node (lf 1400875) (lf 9150503874056812068880) (lf 1400875) (lf 1400875)) (node (lf 15839371460) (lf 1004406080123928584) (lf 15839371460) (lf 15839371460)) (node (lf 1153054011731837160) (lf 846767993437601804) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301723147) (lf 107212047745040) (lf 5301723147) (lf 5301723147)) (node (lf 4094058533) (lf 8855446045267516456984) (lf 4094058533) (lf 4094058533)) (node (lf 16711753881) (lf 1564708) (lf 16711753881) (lf 16711753881)) (node (lf 136905641238713) (lf 6789167512429386874900) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 117660831105068) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 900822184887795756) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1044942878508122180) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 882806686598234148) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 8265060189303468556360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 91268592222216) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 801734198334734378) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3260771) (lf 909830484996472892) (lf 13745036271621)) (node (lf 33538124898341) (lf 9150287705672744402968) (lf 33538124898341) (lf 33538124898341)) (node (lf 12470512451469747699730) (lf 122606955347980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 97862709297164) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716799950966112276) (lf 8264925057125391384604) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057755) (lf 12819152934) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 8707691946493453205524) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 1008901984982138926) (lf 10268893321) (lf 10268893321)) (node (lf 1024061) (lf 1008918473160097836) (lf 1024061) (lf 1024061)) (node (lf 16443613413) (lf 14966997074) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 13153894436) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830105) (lf 1117012567442522202) (lf 2214830105) (lf 2214830105)) (node (lf 57729259986953) (lf 9298167929425630068808) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824868412175078228012) (lf 8560117987306438590472) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3457327) (lf 127554758180906) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 108863597101106) (lf 1335429)) (node (lf 352291) (lf 7895891089861657165840) (lf 352291) (lf 352291)) (node (lf 113813212455051) (lf 8265123242996786741326) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960527) (lf 129751499767816) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812045835) (lf 3178869) (lf 127556637229126) (lf 1812045835)) (node (lf 11745452175) (lf 7600878297068635340824) (lf 11745452175) (lf 11745452175)) (node (lf 65426781003847) (lf 747678908379611156) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896951) (lf 1044942872669356044) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 1116999920173121560) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8855355975473992138780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1004413779524010034) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 1062930883168403476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 1008908582051905594) (lf 14698111123) (lf 14698111123)) (node (lf 175930450870304) (lf 9150485876150976970798) (lf 175930450870304) (lf 175930450870304)) (node (lf 66528037642343) (lf 828737101985054728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326217) (lf 1099008059235991588) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 8560172056890246201400) (lf 1409392645)) (node (lf 12282290311) (lf 8264925050528321617936) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710733) (lf 9298276037806919712880) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 101158828146700) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42334217707533) (lf 3359103) (lf 134156257230956) (lf 42334217707533)) (node (lf 102816619585683) (lf 7896125281440327368728) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868617) (lf 1099000914557960212) (lf 16711868617) (lf 16711868617)) (node (lf 13872496543863466164280) (lf 801722100888141844) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 702645114753925252) (lf 95668450738220) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1004410481660166204) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 93464662720548) (lf 2105595) (lf 2105595))) (node (node (lf 846764701413228692) (lf 1135017065582231619) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11953940561512599404548) (lf 9150593966940080570422) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712081641) (lf 9002677715489687502856) (lf 16712081641) (lf 16712081641)) (node (lf 3244315) (lf 7231970444888118886438) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9597689991) (lf 3244381) (lf 9003056044246666379320) (lf 9597689991)) (node (lf 58827831894059) (lf 9150548910053085855760) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 1004413776705437704) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 801734195516096524) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956871) (lf 918823943845543952) (lf 9731956871) (lf 9731956871)) (node (lf 7852154917) (lf 9298239960631389061144) (lf 7852154917) (lf 7852154917)) (node (lf 51133398278171) (lf 12818546724) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712016057) (lf 6936777493816350752788) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429905047) (lf 131952334995500) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 1116994970222805036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 13289119814) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 101161244229668) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 1117005970372755534) (lf 1826977) (lf 1826977)) (node (lf 127007083520135) (lf 8265069196502723313736) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772246187) (lf 93467615510536) (lf 15772246187) (lf 15772246187)) (node (lf 3162407) (lf 828755796099006506) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 134153036005436) (lf 9740205138888510980100)) (node (lf 59927477723179) (lf 900803493190008856) (lf 59927477723179) (lf 59927477723179)) (node (lf 16309248211) (lf 103360468844556) (lf 16309248211) (lf 16309248211)) (node (lf 8121131123) (lf 891813885987192844) (lf 8121131123) (lf 8121131123))) (node (node (lf 1224996691971784712) (lf 107212584615960) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772698647) (lf 7600896313666168111132) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605853) (lf 122606687322150) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 9002857866071852417044) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393365) (lf 1116988376039227438) (lf 12416393365) (lf 12416393365)) (node (lf 4094009373) (lf 1008919572671741996) (lf 4094009373) (lf 4094009373)) (node (lf 7449944167) (lf 15570821224) (lf 7449944167) (lf 7449944167)) (node (lf 17248952545) (lf 1098986069003108388) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214797329) (lf 1080987068958376032) (lf 2214797329) (lf 2214797329)) (node (lf 13490512069) (lf 8043708269816829296716) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639757) (lf 7305757404690416893960) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391797) (lf 8707908131370195288106) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1062947375842820146) (lf 1335431)) (node (lf 1466531) (lf 9150269686876188377104) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 9298140915524447191126) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 9003074032256896827400) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3252619) (lf 9003074066341757288518) (lf 2885902347)) (node (lf 131403384971431) (lf 9297978751853001097240) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 1004403881905946644) (lf 16577650887) (lf 16577650887)) (node (lf 16712130775) (lf 753676) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 837759151358033948) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 9298086840443081441308) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 1044940128856637490) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131196) (lf 801731996492808228) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 1135009371618508858) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 74772964802568) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326221) (lf 8707628905994274553894) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 8560181064089500958776) (lf 4630683653)) (node (lf 1368201) (lf 7600959357463881646096) (lf 1368201) (lf 1368201)) (node (lf 59929625468941) (lf 666607518017028104) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200706664) (lf 294924) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089973376620322978) (lf 9150503878454858579992) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2040033) (lf 105015708942372) (lf 2040033) (lf 2040033)) (node (lf 16712130805) (lf 891794094777729044) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691192343) (lf 102265520603180) (lf 3691192343) (lf 3691192343)) (node (lf 11585104750433446215706) (lf 1008901980485435436) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925351) (lf 1004418178241675324) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 846774590507466788) (lf 2105535) (lf 2105535))) (node (node (lf 103364630364308) (lf 963882483530252364) (lf 103364630364308) (lf 103364630364308)) (node (lf 13758931077) (lf 8265042167208377647162) (lf 13758931077) (lf 13758931077)) (node (lf 1925227) (lf 846751500763168776) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 108862791794726) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 107764756545596) (lf 11208351879)) (node (lf 102816082649227) (lf 9298275985030361579536) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 105012488011784) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 909820588183601164) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 981874338628845584) (lf 13892706443) (lf 13892706443)) (node (lf 7852236857) (lf 918820090991181852) (lf 7852236857) (lf 7852236857)) (node (lf 138003407855819) (lf 129757338239012) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 8707664924895688933396) (lf 8389615723) (lf 8389615723))) (node (node (lf 31337759301641) (lf 138549404860460) (lf 31337759301641) (lf 31337759301641)) (node (lf 499771) (lf 963880277192015916) (lf 499771) (lf 499771)) (node (lf 7315693637) (lf 122608834805830) (lf 7315693637) (lf 7315693637)) (node (lf 1056893) (lf 882808885621522468) (lf 1056893) (lf 1056893))) (node (node (lf 1826971) (lf 1008923970718318659) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 8855401035659521736776) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792478765) (lf 97865662087176) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162411) (lf 103365502009386) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731907719) (lf 3178861) (lf 108864805060676) (lf 9731907719)) (node (lf 59926403915789) (lf 1008889885857513496) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728709) (lf 122608834625548) (lf 1728709) (lf 1728709)) (node (lf 16712114419) (lf 1044936275599491084) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170760) (lf 837759151089598488) (lf 87970662170760) (lf 87970662170760)) (node (lf 11437512781245968695318) (lf 9297996768450533867548) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718491165) (lf 846770194809847850) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558109) (lf 8560172037099036901396) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6789122479188201341064) (lf 837769597188259894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685099164) (lf 1008926169741606956) (lf 12685099164) (lf 12685099164)) (node (lf 6912794663) (lf 15838576735) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 1098987168514752548) (lf 3195139) (lf 3195139))) (node (node (lf 6509830161) (lf 1135030262339436640) (lf 6509830161) (lf 6509830161)) (node (lf 15638012101) (lf 9150548943038434689100) (lf 15638012101) (lf 15638012101)) (node (lf 139104127590605) (lf 7305793433487435923464) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506487) (lf 8707691962986127622194) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p34092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dee3bd800ea35f113c21344998a1e126224dc50f0935114e288845288af144422b440d87421032208c3a1082111c61d184708a3b142c28e51a1843a46828d6c2012335464e1c59192a1d714548755181871646028d5c1ff0a3d44763b5911ca28319bc8a050f1843e43c2889c39f222544561d2911488ef145423b42a3871e0a8a233c51908cd099610e826484d308741344267843a099a1e0c3a50781138e28a84e288530ea421444238752108a210c3a90841434e10f90d288c31464230445f8a32117a232c51908c90c461c68310862b0e3418a4317871a0c5a1adc38b06b50d561c5835486a70e2c1a9423b843608ea135c21d04d50af610f82bc8583087c160447d875611f21f2c3a707c9129e28b84a6861f0e341874313871a0c4a162c21f05890afe10f82be8587087c161426d843a09b21f3c3a707cd0f8e1d383e287bf0e9c1ef43e1874e0f82212c3a90849109e1d48426a1ab187c86a44eb8a2a13aa273c51509cd139628a84e489d3145427450cd87524332291c5130a4546761d3919ca2eb08748ba41c1843e070287bc38d21ed46a62b5868aa34f21843d8c8a70f611f063e081cca34b00fc1da51a38a821a2a428c86710a11ff645387fc913b208444e51a1852e028c134458f8b1e161c36c519f8be617e42a8519d80ce16441f340e181c2037401543b5873a0ed28cdc50b0ed614728ccc6ed0e411ef60fa8869035e205c3de5197840246328cac20902fd464e37783548a43142c29051918c3a186c2a84db1871a052c1874da990c2229645388a49b3f36a46cf81a90356363a6cfcdb1034a367a6d4cda91b32069c6fd518f852a099a5abc7390e821c7257ecb5715fa0d845744aa5954a0d84541518d8a161dac28e918ba23e0e5a5abc37106c62d5a1abc38b06ad46260e781d902fd461e8c1820303b206ea8c2c58f0b161d528c1c20302fd46063778356a2ff15ec02985a322fb01e4445c87b0f2b216c3ca47eb91161faa8bdc0cb05250d661c58358a2f30e2c3778358a2ef06440de51758bae02ac13551738eb219e438551718ab2168a12cc217013209628b7c6290c4a15428b6c217013209728b5ca3d160202cc5ad516987e215641da4c11980630442778c08a2cf0e2c330866506b50ede01d83b6a2cb0e2c330866506a90ede2af83b69043216c41047a990b61ea28b1c56f0e361a2a8b0c8230f5720243d5515f8a7e150437d515d8a6e14e437d515b8ad2161c89944638a26036c23151598c2a032c14851578eba08048aac373072d454e30a85e30c7545463af83948a3f142c3b3851ea29f44cc3b68754a29b0e9c28c851707cd1fce45687f2a297452c2f185e51819452e5b785e117114526104914781b603fa8a2d1432112158c85b51438aba157c8455141823611f23c9c793103544fe01a83b2a27b0e9c03080e507cd0aee01590db05760c4a89dc80b227322e43f5513783aa079c07f47b991661ee289ac88b107144ce37586e90aa144c656f912f89e22db2896c5cf0c5944a685290892252420a852d0a5086210bc75150a5a14a10f474e512b8dda1c8a894c437085e3a4a867c51901ca433a23bc6f108ee139a893ce011c2e10f46ce5125a24a422421d8ea2a24b10e421f8e92a2473a7c857843d210944862b485cb0c09447e409886590ce219288ec2010731446e3738189067944661c586f70c361d5288bc51507161be43aa5115808e0f020e0c66f02360b020dfc1bf039e0702889c57f00aa0f32888d0c5221f01dc457c7cd0f2722bc3c9510d8dde1d52885c76f0e39442644187cea20f1c0421f85eea20b1df440c43af873a0eba881c5c10bd544061ce83b6a1ff170c13c85eaa1fb0d1c0f550fb903a220e44f88828f1720843c590f98fa6431287bc6ab02ae0c4a418c831115a206287ac1a7018543ce41888ad0f95088e01d821704e2159c11146478c8e19043aa50f18cda1be416150ef8d7a1b1c3aa50ed8f66219c45450eb8dda139a874c6c30da61d522f8c3a921d117b62f885270bd910ce2e084330bdd43a62eb80ab0849043e087810d03d543962d187d7a1ca1f5a867c62b08c51c9e28c862b08cd1c9639287370e4d21fe10f90ce8fbb1464231478f8f1e1f72414c85b10511f7e43f87dea1cf1cd431e88b7111722e44454825915a20c23bec77d104943964568874a1c722b43ef4849829a07aa3c3c787109121de2bd83ca8f031e0443b47f58f0e1fd2413c781104d21fe456887e8fb322bc3ec48358f1620d23f0c7d9115e1f82870c8ad0fad1f8e44f87e2a1bf15f42d150dd90c61e8e44887a28c1708140dc46078c1614dc30350db82a6053c01541478292051c01550d98dda064c27350d7819603da86ac5150826118a869c1110581434603f808700552a76194831b064e2a72867c1110cca0b02822c1d103b206f281ad0cf206a10c482250cf886a10ec81850cd831e064c21350cb83a6076c0de50c9a0aa0ba47ab50c58426088a861c21b0a820ae411d50c1a186431486050c79cd638e416b8e90a18b43147b482c92019430e86182df058e0b6c7a550c5859a0b8c79f50c1a182430e86182d305d23cf2861cf5d059e4002860cf4d1ff20b5c81650bf864e0ca448b406380be018c0f543b1873a0ec285ed0bd217e00bc0198e20a17f42f46d180391b1d42f60188037007a364285dc2010729) (ReplayFast.packedGroup 6 0xe2c0c881eaa5a306441ac50d1803a007c010801b040a434406b80fe8833064c20c84e8a4cb01cc93252cfa43e063401552cd84620a8a93ac2690c4649d2965c62b01ca119244ec89d0cf5474e06f91d2a527051494952c986c209448f752c7882e111a962c5bd04994b0e0da810ea5834a9486051c3840209441b086e70312470c19f8805101949fe93f83b2a57f1734134525b86fa496a3f4c20123851f961288361050e1f943f4913910220a443968396a57b06448c0515983fa45643b4913910160e6295dd0dd01e922ee3b381ff11754ae60a28699039a1ffc17f52b7825604cc015525da4ba03d2909c1ff242603da955d2ab032e0af295ac56f0d154ace028822ea56301cc0b452ab83824aac15f52af8baa09aa0d7c12303de06ba956c6e10e194aae33684e69173010c049489f819622e444f52a9907a218a0c6c18d025a06e2953c2b122354a8e0a292a2a54b044415e52a38a1e1a6415882ff10021cd2950c47d09254a7e0fb88baa2471d74891529d8e82139a94dc3ab0752139294cc25122b14a5e0c881baa52b07648ea52938d320bfa948c41b251f066c274528d803a04da911c41325191ebe3d781ac9077488c41d528d8e6e1cec945c4e92513076c3ee52878f621eda942c8030f1a0cf409c82af06254a0e3c0886aa5031e7c411527f8b4649f63c0881a810306fc86581bd01fe010c0409266a41348241cc524d8716493293dc043117e00aa93cc7b124ef203c1cc52758bae1f72939c3b9088d49161009244a4e31244392526f8ee2148a8f9c26904ca175c8f9526d8556181a0d8c397036249ae3dd8812a4d3033407a5215a42a0ed245dc613019a22ea933c18d031e00aa932c13f02d1498e0c981bca4c31ccc24d525f83d60c2c151525d8f461f0a92dc19122f149663b381ff0a42491e30a80cb10ba218c89c87a3111e456492380f4a4af1ce43a08722a4ab1e7c443525390721152922c76b248949463518754a49f186422a524d8de60d5c925c6690ea9492630c8290a48f09e431d5245a38e455a921c5a324831e043e6523f8076030a91ec6f706b1478e1ba91e2a477032c07a52398e920a8a91bc1830dc60cfa91ac7770a4548ce2e682669093145c42452318eee46c2917c3970e1a48b6444880ca45707f405b91faa45304bc094802aa44f094419f5225a1aa104c07180df09ca11e40155223909a126a910c7712361469e29091a702d1487e09a81b8a3ef18548fb521d8f02220290dc40708a947de3b491f6a4331dc43dc521783b643aa90ac7d51045484e86e8520a4234564907d1390f4148360f0817ea4170e54904d18f02d1481e86d8314a40b11e4875520381a6115a900c6f909d546fe30991bea3ff033422b83ef0c7947f606591fb872e47e614280f4a3ef473c8fad1b50c7547ce0ce84e8a3e309fc73051ef83121b9c19f51ed877211228f5c14b062947a63bb87b8a3cf0a141cb51e5828205a28f1c75f072d47860c984e8a3bf184c22a51dd8b220f928edc191070147660ed80fea3af44242f751d5840604c40dc51d3882e02b28d9d1b30c754746209863f833a1be427446398c7e1cb431c51cf83e647363b48396a31b0ee422742858f4a204a141c2010ed60e5c40687e705060a1421f918ca39708048e4c76b072e471e40988650a41471628b847321b10a261cb82890fd220428e1c76b072d47062ff86890e3946fe0668454a37b122c22751bb911e18f28dcc6ed09d146de30983c508ad46d640a88948f73083429147af8f721eba8d9d17f0a4146c61038522a31f1ecc409517f90ca224a45cc8b901ed45a641c87a0a2b712a41f251538c320a4a89fc8b90c7944963c3881ea2471474386888910bd44461f38404a20f028c05587dc917f015c02c81ea8f131e243e248bd839a21c245dc0f50c7622e63d38894916f187c32748b3819a03da458c11b0cde0b0a15dc38d057522b61f7917e914f00cc888489f8eb6454a44dc55d220d22468929122876f10f41db4877806a45a2433c21b231d216e10d915a907f0e7489f4817873e21da12ec21704b9096e10b825a881f07f486b43c7873e0f1a1e6c39f079908be10a822e84570854115422d842a08b2114c21504510ad61d0840e8433086415a43b3873a0eca237c3a308dd0f261cf83c887970e7c1e543cf873e0f3a235c3a308d511b61d1846c88ab144422a47bf902e1efa40ac8171029200640b88008f6b205c3da47a7902e1e9a0e6c86703991eee43387ba905b219c41f47a590ce1e92404c86710591ece43387b2801f202400747d590121f523cfc8090f3d1e5e40487968f13216c3c4479d90b61e72447c891111d20f6448883c8fdf22443f747e991221fa23fcc8a70ff12136453884c911322cc4584837916620da402c8b310091fde45987f68fcf22cc3f3486d917221b23c6c8b90f19212e45c884a907322e441c48039172200a3fdc8b90ff521ce444889a90b3222442c418b913e062a42bc89f10ad1e6e44f879a8f9322b43e4477b915a1dea421c8ad10851cd645f873490e322f439a486f91761cd2436c8b70e6914ce437853290d721b429947c990d614ca3e3c8730a651f164388532839b1f1c0e647c38f8a07323dfc7c903991ede3e181cc8f1b1efc0e6418b8f6e062a007c78d001d1e263c4800e8f0b1e1400747838f06003a3bfc77f001d)) (q (ReplayFast.packedGroup 6 0x101426854079b521ae23dbc84d0f6d501602e914c9a9f14d46a754038862440244dc2791135500628b85150a32108c21080230a8e11f29ffc5150a324ff605585d70851034633282c2819f033c068877aa7f348b438453f786820e029f9c5170a2a1ac29f6c34106fd4fa62788ab88f1701043c553e7862e0cd2972c43b22012b2697293e7159213f456653e789e213dc569524981a6492294fc6b1092546ee1fe93eaa2c345840934789820e194c3c4516799160e628a0d17f0c7932363b48392991746ec4084c7f915e01f2089c11308f931b616a8c708cc732343318c7918da31a41738c6a98db32343318c79091e324c1748c6a8d630eac8a04663a7ce4fcc9f685590766206440d88430f024fa435786b118d2198c64982ed18d5198e0eb81df0a2a146438d91630a8e198c3328c8b03723224638939709a6320421480ab22ce0e1a358d3ed27e615641d9881b0f024fa428b86af10461e5c9fb848f19261ac440c90e10a32176c63582e318e64fe41238c3b253e31fc8ce8c6d27564fee1798334a53f206c3c088230f2e20643be857b275e014c2d0929f00ed4fe69f685590766208c3cb93f9048e30ea9fcc5170a324dac98393f5a7ea31fa9fbc5170a32056c0ba8c3b26d601e463f805127eb467463653f3808231aa9f3c42b27e24f9c64553f18a2a14649f7c5cb08414fb628b851907d20fc41f58c3b18fe4fae02e83e0a7d3156428b8519264a31fc8ce8c6d0afa168c1f483f107c2017461d53e7885a10ec64053e58d2605043b2832d0732203c3d8884d114a05a424d83ef0d714f8e37c819d06b148be3af86e1245d4f862e093838abe4e0a8eec06723b94b9653492e514d544363b7910ca7bf0cbc18a53dda4fa16828ecc1cf23b14f6e02a822ca7b30a9c134535b813610d49ad4dd984e237626d2cda505ae0b646d14da59b4a0bb46dd53d7a75a4f5687187cb21894f4e2988470a1f31e7487c53d18b0a0f8a9e7c2c3279b151c13553cb868245d29e4c7490c9d4f1e1a0826aa78b1bb427153c38b9a18229e0c5cd0c094efe14a92bea77b156c86253bb8b9610929dcc5d7084d490692090c4a76f026c21b80be812f0e8c08480970ef54ed60bd817103d54ece2be805104594ec61a082c2a75f15ec1f7805307954eb62e1827922d94eae2be92b28eff1f643bf53a9816a049a9d3c43d07654e9635592e6a747006c2124d9b807200cc6cd53a1a24a44029cfd3930d694e763428334a7371e3440541b183e606c29cbc10b272d4e662b3804121891e2e3c59100a72f1974238426d812a09b29cac5cb0c114e4e40a88aaa72321cc442538f8eca1ad4455881507314e363b28398a717134c23853898f1e208a9c3d0e104594e162e185eaa707440487d85eaa7030e2c1c69338a6ff0e2c1c692a4950f0c8c1968a86a6fb14e42a38608a6ef09fc862489b8b86226a9adc4d30821355e88485ea99df17ac9b0888699b7336c9bb8ccf26b6156c677823f047a43143e987cd0f2a1e046ab857b18b234a41f7805300f20cb42d14d5799de4d446ab4433818613dc219537b871e0ab266dcccf19de336c64182711a094de603b888b0b414dde677823f199e00cc62c535ba6b635da63dc56100664312628cc51006a00bc63d4c5198a200ec61c53758af616829b9c6cd0b794dc63c983b4a6df00d41da879300ed4d3601a882310361e5c3c08079064a45c26a7c53f0c11336e1c5838d071e099c9a68264998f336c2ad8559198d336e6a7856719b54db629a853f0c094dae0298078a6d3151c345532d82b64cb2997c71b265d4d9e029816300f14d9604c80bea6c71e042d053618faa431290ad21521894d7e1c5838f1b1b175c055826c9a3f336c6c682d71a3d4a0e94185a2a6bb170c3e4535b848233ba9acc2ed18c94d5e55f8321175922be45790c4a6ab144406981cca6a7209c3bf4a0d864628329a8c38d071e4d3e2c8806704754d3629f801b04754d2e04d87d30f3a030a1e3c57b078d4d2624e934780ba0f929a2c09b01854d0e0d08384a683172c300533f808a0f0299ec32116954cee1c5838f24654ce633282bea66f495406153358132030a999c6d106694cc60dc837ea65f0e2c1c0532d8d5e0cd2995c3ef0af64ca602983cca64f122c36c532587d615ec8b8532380824bba990c49d07f64c7e2c283e4a63b1c6c1c0531b8c2a18ea98cc36f22a14c5e371886ca62b1da48fdc1fd23f54c4e020878b075d11ee2a083e308f6129a925c66d24954c46371870ca61f3ba482882ed1ea94c36340868922dd493e069924ea6171a4c0a0849aa61308140de530780a200d403c87930761212e34981410ec607ec0b387ad0f66212c454849b0d720f0c2ca8404a60b067437c84e6a607035406b802aa603082c93752ff850a0e6297ec6a9062d4bee3b592f4a5f307fc93452f78772124a97ac1ff0a4148de1bd8251246d4bce0a0869309314bbe2b383b4a2974bbc8a58b84a5e30c9409f869506014bbe8a58c330bce3022976c69325c222a443288510a42070c24c52eba5d22e0c2788aeaa5d313bc27e8ae4a5cf055c25352e589de29c2971c1fb02d14b8634986b4971f17942f08b8ea5bf13e427d84ed16594b7654285e115014b6e2f28ad6a5b306f48bb818f04d5469e3b181fb234d4b5e0fc836f0ebe0c9c1ca52d58ebe1b84279922ea5a7) (ReplayFast.packedGroup 6 0x329e191832115a132663b192e098df0bb416c8cbc97f70fac8d24b238a2e145427d84f117f52c8628985170a2a2c4459084ed164531162778ac09887041c9c548ab8cca1a2a0b0c1610916352a26bd3ff04e631ba0b0d21302c2311429583eb0ab2013c01f8107076a208c40d87ab0f020b842d184d70656049a26bcc6b034e33620b0c52b07d61564027859502c2010426b8c7302020ed417388231036348c3ea878126ee088c2d08d3319f618bc24bc56f0b9a11ba0b0cc6b198214ac1f5804f0ab216540808037076a206c3c085a30b421d8441187971032210c3be8c45020e19cc67985090486310c02993af26d60f349b7861302ba058424b92e1019a228445587bf10da137432c8470988b12046798c89188a165408082e119a9311611e8d2e906315bc8b1871b0a8e180a3dbccd9035233122e2c5c5197a0b9c68845c585aa0b44662457989a64f4c9ad400d8b820032298c03126cd14be9ff87450e7a077c28a85190e460d642e582c3004610a2296c37d0e4114ae28b851919e646746ad44d7847a33ca237c71b0c05013e2ba857d0af6013c622940508de32b426b8ce7282a326226bd4051ab911be2be857b009e3114675883105c2090c673409d803a0b02027c57b0afa1654027810126b9013e2bd857d013a32bca098ce907e200d42bc85250a56142416c83b51032208c42187ab0f2e14bc9f98cf509ae041c237812708e2061402744d78afa15ec04e8caf05b214bc9f98cf5282633a41f880350a4a0ed440c88430a56048423881610af615f4a098ce9013a32bc090852d02ba14242bc852b07e200d429283b51032210c16c852f27e633d4237849b10a61efc26b8ca68a5f145c28c8ce48a5b0fc401a8525076a2064296852f009a1dec064936e813b15ec2be941319d20fc401a85790a4a14ac296852f0a2e142428c848f0a6212041da8ca719ea2064083884308de11c426984d70b8a4ffc3db816102ba126c42987bf009a1dec04e8ce28f6f15f42bd848119ea329c295848f0a62041ca098ce907e200d429283b51032210c23884d708de208c3cb87ab0af21424093804f80fa01e40f8804f009a1edc24d541585c620c2a09d3f50af615f4a09848b195d504e1768830a7eb123465653618d0a0e226aec24319d534563a7873d0c9d339668a919d19c933d628b851919ea46746ae4c458a2e146462a919d1889339e28b85191a4e4674673535d8a2e14649fa534da1c21e42331ccad0202198c2468c7ca5d301442d187d7045920c628b8519106149f628b851927d5484e2478caca3771e5c41551b38cc631f28d3cd03075d320663793ff1901466e10b855526b945fe160835aa2e30c9c6c4c167231e0e526b4cd6909a63622616cc2d166904060808cd29a0749f48b84ce39a0646746714d558e0219ea64cc48f195d040664c81011b0134260118136989f01444534101995a04046bd8c4f087e35d2627c0390ab635543e98821189e34246a54c2d985a13c46194d098072156c6ba917f113612446c341019a1204028bfc8870faa4dda684d3ff1a11359e156823d0545355601c855b26ed343613f82711a19326608093ff193209c46844c9982024fc4221842b007235ec2ad8d55104632626aac0391af6156c9b04cf9822204da67bd27d076933b61f8883e99970fc49a64cb98b9a09aa64ccd4b189f0ecc41ac3f107d6356c0a18c5c906315f42bd8cb9233a332a3cfc2010ed60e6488f91ac8dff4a041d94101820232b2298c5170a3215f42bd8c99233a32921c3cb0b09e22fb2080c48d1aea0e1c6bd84831a960e742ac803b087604042988d671ad6194c88088190b8a1f241098ccc8b8b145c28c857d0af633b48ce8d548a6335ec2ac8531087600ec9ad88312201040624181011add14c62418d6e820304046b241438a2e14648dd4101870e361c29883871aea352c21d803b1af6156488088191086134c238846b028604040038825013610349cb85c510361e0440f885910e6208c3cf85bf0a52334c41a8cf70cf61c141718cf91abe312c6278c470dfe0d04009826a9abf15641f885a299f335ec39e874b0a2a05dc26286d9189a0fc45f34cf78ab2440441187970d6633dc0ad8177189a0fc403c4cf78d661abc289851709a2111c28985151802212c55c48358136144c28a806b008605d437f86b3088e30048d38ab88dff19ec37f8137034202f428187c5819a484a006c4d307424d6c41988350f0e1f14006847099d3145c28c857d0af633a48ce8d4499670f0c2024caf8a2e146467c919d1ac1044e28b85150225329e28b85190afa15ec67b919d1abd10ce219919a994717343014ae58ece46ca219d17f0c750e1e6bd81d703be123c6598ca7037210d404d8433196a504c57284851946156401d92e51032208c3cf80c303560e1c6504ae59966075c0ef81b9195e134c289851515ca2dfc0d592e919421c6c5c15413891e329c65981d703be06e42198cb528261c6c1c45413994209ec64a539789a64e5a1c3c71b108620941c38481195e134c9ad93970b8a32741a08c9a8867026c21a8d7b0aaa1704a098caf090a328c01d91011032208c40e88250f3e220c208843304fe3252a09c5c107424d6c4128819076e122c65154118cca503e08882c28867026c219540d860621fa437c8a510dd502e02a857f07951e163c38784a813))) (q (q (ReplayFast.packedGroup 6 0x526e34983c52936126aa79c469093153c62e88268a9df101425c83e6a9db029c0f554eba30a08ea3acc75929d313e428e54e782720c5aa72c19d08ed538e2e88266a9c32144409546b827e1a54a3554df905a204aa6ec3c50a424aa490154db83e60db41ca548f8652523aa6cc5410a8e18b256dc36d06be2b6aa6bc68b21814f861aa93e106ad53560cc8268a9a71d0c3a482b929a60c5a9cfc32d25ae19e49cf54d383b20d6aa68c5c70c05533e1dc94c6a99b086c10f8310a9971d0c39d8720a99316042de54c78b8e181267ac62719e953160b18ec0969b0c845a654c3864e3622a60c35d0e4536260fc8d88a93b0c6ca4e493d87560e9c4a793a512793626091836d1b1152fe1908b42a67b0cb499e466f843e0eac33785509ef723d447b855092bb256c4ae855092ab254c4aa85508d7720b48db46998d3205143a18749109a1ff435d472b9ef60fb47b946bb89324a4c23482af0ce11ade35d872b0d6d52f61be871ea977028c134445781a6051422b520b8282482a3e0c8050f8152e61b99452996701ac65954ad914a2224a565457865a515aa56c6792959115e1e2869908ad11ce23984d0a96f413481e83eb206552d623f84a688e711cc9d254b38682099aa58c7630a4152be05a8adca9433fbc1f88fe89dbb055c18b47bd8f7a147241dcedd294220ec7ca51bb9e363e3476082d91e85383e029932b237601da6d2cda51c1d52b6384872f0d694e2e6ce8ea107e23a4a5dcc05d08c120ee16c82ed1e8d115e41d845690a70cb41908bb8909f4e2c7c4483d823e124a3dac13f078a1a6424d884f10a620f43da91b7038a05a2a55cfeb07d63fa29b3d36721154e2e9c58f6ea953076418b54a7827e5082a52c36b28a51ebe09187ae9147222445154a38ece1482a50cedd1d851ebe0f787af02cd527e8ce8404a93b0db4a29549b8396115a7b5c3f107de3daaa4ccdc51ede0fc47c4549780824402a4ac053289a4dd2a42d4851c2d524e08781588c6b1d9c31a852098ff00cc63f5287a50e059a876d0ed02d14156383870320a9524623984d0a91f0db485d43cf8afe0f3a887c03328660fbc029910ea91b055c18a5387a70e1f2aa45c01d012520264048892a91306841c454879c2e42cc1f79098a90b42241f6909881e3437407853db8afe4f6aa41d0331bda0fb481e54819fd23fac1f68dd6a8db045ca3650f3807243e49b24003807243e40014db79b6a0b546f04165824605926d2cda51b6e0b546f14411a1e61042a3fc03d218951f6553832d17a551ee1a08384a8f31d94905c1f9241551de02c84a6a8eb1d8ca0354738bc617945ea5471833a0d6a3c9c79300f95186028944aa62f15f49d98e1d8fae1682707cda51b95132e26484cb0669228645083949c073714a308f6e91434e4c35c47839c1e38741f58e02814319e43ac80cd0a2207dc35a88a911421ecc41681cd262e21b40b3816908aa040c05086e102460494036818b83161e0aa37c06509420f92a36c343058551ae3d887fd114a50840b382d90d6951a63ac86790d69519e7c682cd1e855196194831b1695517e7a7945f1b791f863f0822ca2271f6c4149112a8c710dc22a54438026510a7bfcdcb07da3dfaa30c3ed1ef1517e1f68f50a8bb0c8c53a545b88fe4e92a2cc34704d5515e0fc944ea8ab059c0e381aca8a70804a275451821e04da85dd1ad223e42eaa27c76b238e42eaa26c88b00ed501ea038520818b08c418a40c18f3a4eda001c0c500060302a25c03500ee51263c9883e9b5336a4290463590c6223c31a5447904233b214fc29f0c592d661b7835f16b151165ba836516a1510e00d8092a88300d41f8943f80a24ecca1ed34d00ed50ee02e83e2a8734f741d95413807610ba005c00b01854f860538268a6bb00cc9ae52b98a1e4ae28d7c5cf235d0aee2a682baa0ff07f483f4d558aba3552217c42f27c149960fb9264a3fb07f48fe50978b02504a70ad0971c294dde01c937688df15bc23754038076500a5fdc55917f544361c5910ca5cb00ec972543783fa48eaa17c567285d509613c9424a277054c89d490b8d56242aa1ac371239d50ce01993bca7bf052c9ef4d9b8082366a8f1c1f323c550c61039262876f0e741db4877873a21da85dc76b2175436628a90d8a85f01041d9542d843e0874a15c38128530e24a13c19106b533b62ac8ceca84b02642e1825a8103081404054238b02160c3aa54218d2a0bfaa0fc473283b064c273541b85c20b946e554198a8614ec2de541780ca0f8223dc1d903a206e20a8c01d02a211eaa0ac5cf0851504e2e385690aa150162c483e2a7a701840f5513b846e0c5283fc391227645ea06bc20501ae07aa6ffcdff20fe425c1f79086a0ff38547004dffa0fe38546ff507fa12e41fa9c5c3eb1ef14d9e84d83eb2169408e2be822c9e373c6c16a82ed20393c6e78982d71db53b7678d902305da3b7278dc2d705aa3c6a84bc3f107da425a70ace1507d6381a9aec8af00e94d6e92582c2a5cf146406d81eaa44707e40b3490b89024b9a484c909121615428ffc1f303fa07e450451a5885a134c9cb8505108f215c4234d5d8c26033440988110f4a20b444791ff01ed356e7868f8705da42c267ac6230aa133ae20992230a46073c0e984e90e861f72674c5e30eb618ea672c0cd0c26115a671c73b0e861c7266cc205228d) (ReplayFast.packedGroup 6 0x332c87092b2a20f187c88392beab4f034cad355f7871a1a843aa53b981564ee26e3c0671b8d57ce34f86d8a95f1ddc30f852303a61192031c06304753b66af982ed05ae3b627b5c0b7295d370e72082d71cdd1cae6e18f6b0e55371e2c883e29b87371c6e083eb1b8557d65b3867916c94abe1a492aeabe73af416c8f408cd7492c15f46678cd6199c3aa55f18ae20f02af7c43b19d957b6330865f0ea954d60fe87652a6a0e62af5c6ef06b557a60fe9154abcf04b409a80e0a2a7034c8a945b18ed616c2af2c5690b79578e3b485b0abc31a7434d8550abbf0e640e5880f0f624ac2aeec7310e11576e3b9919f0d3619f436c55d98c2618ea97fc1fd25fd575e34986b8a5ff4bfc07b55d5855a574e072862b2b92433a958c1f72561463e8c7954ca5eb1d9c97a55d18eda1c7203ec7330c7901ee196911c800301f4000807a90af215c28255cf8b9610a2ae6c3df2a1248a62c68754825f508c2de4129825e04a41c780e103d6063c91455cb84360a8aae4d175054556be11e95aea47348e418b406180c20f82ae3c1fd072d57160fe87691aba0e5aadfc6150c761fac149554f8ec2553aad3c619249e569c149488d8c261d842ce863d111a224c42695beab874bfc07a55c1829605faaced59d1e1d4b1610d85450a7a4b12adfc82d293556f62ce86b8a7274e4c1c955bb86d60dbc5b351e78c2655c24a1d1e701f125064a08943005556e629a853f0c0556de2e98420ab6b172430155b38d0a1b62ad8c7430e6e193aaa8c7612aa156be11f817eab5b08f418b55ab8eca16c610091c68b5316c42d49132ab53492492795a7905a1fc2ad2c6ed11be23843a18737055a193cad1c5ab0b6644caad0c1611af547d63b491f50725567e2c09372ab3b3bec1f58f0498670e9cace4c27984e30cc27b8b2e853f174414f55618ace5582a53c325294d480e30c920282a31a8c0a853778ac24dda8f0c6ed23c15236355948c88331bd420c52bd86fa4af292fc38f24bd489694d9224a8ef0174a3b4c8b9916528a5f2cbeb17ca13c4584559d8b121542acdd04f1cf610f4819559984fe3cbaacbce7b1faa09c47aa5595887639ea7f2cff71fc9564e06980bb0fc955e68f895791d4609c47c54ff7ab1e3fdaac8c5cf08412d465a88ade9bb33e4c6ec8eacab1f0a0413b827d1c693fde7fb8e3904e6396a7fbc27f1fed067e053834d022e067aa02c05d280956362c0862cab173d9474682711fc556268ba8446ab0f12b49a3558582d2560e8c78390ab03162422c943aaaff140442bc857103955f62168e9caaf709c47ef4f339c6609d478e4e5d9e6609bc13d8e5caaeb55d47ec5579a3e23fc2abbc20d228d10ce3b38432aadb55b4aa6429f8b160a7aabacf2f04f238da8f8d57504e647c2abace3f04f23cd27eccf5b1d0209c47ec4ff784f20a047984db99b723fdaab9c27904fe3cd26dcc27904fe36e2ab8d56d239953fea7f94c6a13b0fc41f6909ca7cb07e49f2556f895a0f7aab6d1b52a893cce79982751c7555ae13d826f1c91364e1378d92a87b0144a1e556984ea36e2ab3c571298d55962b18f949e4b01440298f24aac7156c85c55618abe15647c9555f8ab615842b3908eaabb40cc6f683f120995286a508dd6aab737e483983f120bd3fde6c982731b212a5e1918a969bb309c47fb4da19b4237646e4512d88b244b23c9c83f006a1e4aaacc27f23ad3efe02980511f7d45061968aba99171d9c8a04b4f8ed2322c8e74af395e60dc41b18b4e95e72b741b08af2a8bb07cc51c533da67a517454154b5a96a1342aabc1f9065a55327f2ce8f1fca09c47b355559d4641d413a8ff096a30d8c1b88b5091431a4c450555386460cb454d5551a94616748a0554f8b3a18f2a9fc20103f2243a653cca72a7e0cb454c49ed8ab643ca497c92f09e227b2aa6c76907314c4e2b39312aa930c8c1968a94a38f471c88e4af9aa922be41b08ae68c6f1da431b954ba36a4732aa4c37106c62d52879c27121e553568c994d52301551e0e881e101fd55163b4863aaa871cec3dc5541840207e40f98a6aaa7f329c5db4bbb95b20c845dd553d8ade22aa6d4c7631b523262a9dd39328d10286195869302820282a9cc055045d43b60a090ed25c154de05a84f51d1554d69c992e0aa670b9c789430182720c02a98cee31ff20b547a6552f84021482078c0f10a3954b61938329143d380e70182e32116426c1f68e1894731a5419188a0879f01541e74a0d94720cb45064a39943e0c8451c552b83fe51d2a94c1cf0a45549e1ed8068a8ab07bc0919454aa4b071ca7c48af915e01e2a91c3d500d154861f593749dcb0fac772551fa6aa204a121c31304860c5aa8ec2b11755546e3b28394aa3340741678f8ca00b3d8480282d720ed545e2c483e6aa2b43849d551238bc2448aa89c6650581544606d846091431d94450550f8d264e7aa86c3231535542e5f8832d155d2ece3498695176554262c483dea9ff14d4a7f5507803e006c008823721b601a23fbc7f710192e8e0a0813f17450aee89d82ba95ff0d7c1b6836f15fd36260a08d88aa0b158463f550386522e9aa80c7650ed22fc2a7fc5370c5953f627f84f7180153ee2af944aa9f307cc1b694db24d606b257dc36d06be2beaa75c7510e861d3c39d94eaa1fb1d443a794e3297643f2a7bc11706860af2a7ac06107c5)) (q (ReplayFast.packedGroup 6 0x200c2ef91430926047c91182f105de071c09d821304e614cc19f87f50431228e3af854d0a7615242a188f712ba24f49cf475983f61d621c1c36f0a9a14ec34584c100520ea41d588a324024a6c161838321820e941d581770925228e2a6853b0d160e941d588a3125204c424948a3a32e27f44f588e1065219e438588a328d127661b9919709de13f44d2929b124125f64ec846712f9537630c94dc9c1719cc24948e1874e0eac349869511c138261d383ab1c16134c704526b819a032c93556a3874e0eac0a0813f2d4524f6349869512795abe3b5875f14015ab63af92fead571da431e56a98c261854935c9d308ce25c24b4c0cd019625a20d7c375035e49ac96b551baa360dc44aa56a79eba3f6c1388e828e171b843af870aa4bb02d492e41b1816606c29d0c1df0ea94e5e0208567085a4e849cb56a58d420c42a01c8251032500ab50c19106a51e2e2b3878aad3f0b04179822eaa7343c427145278072149a677c0330ac233ba665cccb19d926f630a861312d325a423389bca903157c13c85eb21f620faa24d44900f150de2bf953892d707fc3b5852110d2205443187a310ba44e4b4f806b2d4227cc3b580270a920e941d382a704d2571cb52896b12962684a1b827529015a96013854904d20e941d383a925f25a946ff94810c9209d42249129128d5a960148021004e00644a0896504ea4922b51c98b274a279ab50c1ff074e0e942dc840500d65a7e20789f3054e22cc4b5569da32e232e27e84ef11955a6e013854904d2496a95dc3a707525442770c5fd1dc113ae1d483ab09d5147695d851c93e70e9c1d4968c925324a44f989349dc30e941d4844c9daf3b5c77056998c0a44a2b4bc3a7075604fc0a088e1930a4e944f048cb91964a6c4704f459e8a27f43b38a029e8b1d843b189f690970cac42549f3940213c44f94d939b32364c6c84eab9f223d141668f569b87370c75553c587520eac9e256958c262b92494c92909ee13f44f54929925a13bc4945693874a0ea422351df819a10c421e91df226a5762233c62b074e0ea40728466ad2307640e881baad1f0e9c1d4861f08cd5a3630f845ea537064c94d472781ca1c9ab45c0d11162045c87556898bc210cab43d0511f1a0b6c83b56858ade18127a5cf4b05d23b827a5cf4b1d8e0b4c75b4f4b85a20bac7a556838e26353a3dec1f509e21ef2b40d66522514c461b29310ab671db4ad9567f8b1a1a7c9a344df89be124ab1dc61f28093b6676c963aacfb11e4b1e567b8b8e17243aa52158ace4852b3cd0712cef417c21d8e88a6d314dc9b45673863659caaafd55f2ac23dd42aa8f72aceb19f43418550a42b010490a53638f9a14a49b15673864e2a6ab38c26904ca17541ab53dd875e15f49ee566f8b1a1a7c1f3566d800a096ab35d6431d4159a61f3853f0851599e04d80beaccb036c06a8424acc7158c2ac9056acc300eca8bc5590afa50e297ac61f2a2d4aa606d9612a36f03348db92a925e952c60ff94b09dbb1aac76e565f87e2340c676563bac763ddab2ec591047a43dc11d4f6b9ed628b2b2dc0ab0bae09a2b2cc5410a7216f2806c43f20313b5e16b82e905da3b5a770cee105aa0b9c8064ee19dee0b3c770494383fa0dc40598942850b0a1407955bd8d2656f2b2bc3212ad95956342871ca437204c4168613019a486c408888f2bb2176c225565385623fe2928c51724a1594692582c489cb055c3558231062d065e0cb847909c9129625283e6ac9f214c56a564d80ee4d3495940f98ace4b92079c0f3038a03e203ec761101e2044452888f00fa1ae298ac0cd2629592e028855907e24dbaa76c265014653b2482c627268d240e4828903005559261239647847e5232b22c329064e2afa93cc1f924f1590e843843d216559062e58426ac7f16b42da8550a927524c0f552818a9614f430440bda50202f2b1ec4472b9e113aa22c2811c6d2f16a22837306c22f12b1dced9202a0b5478155658ab25592b1cc43d1f1558de5c78b8b0bce30dab1acb73065a29e2b19c53f0a6e16f2ae5c21d2b9558c635083128eff499c0db422d8efe08b26abc5611aae4dda060c0c10fa558be5a2832316e558b62be85a0ac574384114562983f207f450d44578c32115ab13c5c30bdd589692a9334842f085c04c877aabbb15a43248602a95b1c6c74553878ebe178caee91f48fc31d7c1949151101e52b4406452781324e1c29385250fc2096a9c3d0c5223e1f2c29490e304b5447e9c390c48d0f4bd488f954c8cff1a1c33f8550ac470e3c3148754ac4317f432756178b0a0f7a0cdc19b2c2d587e11f8404ac3b1c6c30448b5916a1c22b0dc6f12c1213a2300c56f0c0110763788551083a13a2b0cc19d0df20d5a45ac8b5102a0e5ab04c3a90ade5822b0bc197005558561e9862708c913ae37684eaa403067490055298ee254a48dc46f18de21bd42a856138c3e1f72b08c56325c9583e06d8464ac1b53242de960b8b0a1192351c5830d461542b04c5cb0aa1581e3218754a6930ff49a456058c3e580e3b9864eac030ff4affc04302ea024a206c5110a1a1032235c6530a1a143c23548478a1a143c32995fd108e11aaafec50d0a161c0428043c78a22143c1e3440d81361032892d1252bf71434287810708d909763bb88b6830f438c04f825d030e1deaafcc02f00ed332e2be80511032) (q (ReplayFast.packedGroup 6 0x4a9a465c7f90fea26ac0138029004200644ec894090031fe440048c79cfe0fac73b4801854e26c235dc33f03de0e941d38dff0dae37b22a1c33f0b610e560f783310729119e19f83a720790e56470854905560e540f786a11152119c25f88e688cf0cfc0f7879f11961a144784395867e07f4233854303de16dc1d3833f074a0e54a5b880088cf07bc010801908cd1526470891303f20cfc3fa89f70a871dac8e3453b9bd20fac6f744db87da0fc481f44678986024a19fc8f3064e14ec2a483a5074e136c19f85430c06240423386bb06e6472c48889f7011a178ca4246bb864e07bc263891888cf24042a184db067e5abc47981ef08ce12ec35d8a0111e2279c50291b724b225f235dc3730d76472c47346bbabd2204c4088865111e4bec4fb96a919d1150e19382ab11fa0cfc26d8543140225ac4784543867e0dcc2a1969d11cd150e0f785430976136c19f96af11e657a44098865105a4bec4f089f313a60f1490182a712e1150e19f84db064e23dc488924512310cfe47983e903de00841d28019074e150c35d85b7122e0cfa35dc54309b607bc2668467864e231c47b8919122607f41b985e323ce119c483454383de12cc26d88f3064e153429d85490a864aec48b88f7120e242448c83730556244c30985e319d255c444981c50d75136e3fa84db119e07bc47983271206231c47488e7097627cc100876b11ba236ca6e82a711a5240e467832712060aac4894903855607bc25d92bb119e23cc4fb89d5054a278c100876b29ba25d226dc7f503fa233c481895909b627da481cee101d223cc1f481ef0042006448187f5119e24344e4896b138d243647981ef074a0e9c48685b71bfd243629d8549074a0ea4b4c4903898e024a467c8cf0fea240cb49890c88cf119c156490da5f6218c3d181fd239218bc29d8549074a0ea43029129128e26f44b48ae5050203d2467c7f50ed223cc19381ef0a9a14ec2a48543121a233c7bd895509760a94100894f1272537495d894a922f13340f7490d864a240e19388e11221240619388fd83de131c47b48f3864e1fe4476c90111c3131c0f748a98ee616dc36c48a386c2472241ecdb91b41200625f89aa8ff7437420747f9898607ba3fac4bf03dd1ece35083148dbf00d4a2446dd8dbe1b7443546b58d2a0c8c35a47ada06a39f235cc7410e411a46742842d1d0d0e6e0fc954c85e355ac79941ef83de153429d85490a860bc41b5895c85e307bc1cd89170d2223b40fb82f113ae119c4bc86b913fa27cc25e8a031366473403988130f4a103a178c1ef05e21ae44fe42f183de1a44476839b122e0bc49e289ef004200641d383a9095212f44f289b3012601cc1e28e091c091ae61cd90bf28a51a460f786b90d2227f235cd21905e11a460f7854d0a7615242a1895d03de0e6c48b85df83f6136e3b5952f06d6462a1cdc1ef0a9a14ec2a4854312ba07bc26089fd064b1daca978869102a08041b5839683df0c9439781ee872b0e941d385b908090c961cd82f1278a1534010853b0a92150c00c83a9098212a44ed84bd1346242419291e913e623740499693139601cc4df84091c210c961cd82f1098212a425e89a3283249bc01083a500320e9c106833e83df0e6c17883a7075623844f093a5095e2614488832509b60e547a289f72d52177c49681ef0f6622a435c859d0d2107be257891103de0e9c1d593a5130a04fc1d2816900d612ac3fa89aa8bbf26149e289eb0a1a23842a6802905824af44cc86e705621cd440094a6872b07e41d492a913a60c9409f93c513d614341ca82a912e2034c3c68185031224b4b4d8998872b238440585df13320d7c1ca45df8a9a14ec2a485430bbe546c49645df86fa177a26dc4af12220e9c1d593a5130a0c9409f93c513d6239c0fb84db0f5a4994348c4ab1355136e473926b0a1a1fec3c686912842062415792bd13310e6e17893c5074e0ea41cd84c10e5e27ac26d8ee113e6271c4e9840921260f1426289aa89b70bc41cd84c10e5e27dcb548f45278a27ac349850f07520eac26289ab2832167485190a909b6439a397c7632a5e21a440a820106520e62348c92d11ce0614935878c873742fc1cd86911222153429d85490a8652947bd46918d224884178469187360bc49e2890d0052008401383a500320ea41d5813711e6124c34889110e5e23dc1bb9693120613d4a5691288feb50646ff472f8a9a14ec2a485431ef602cc90c88c68d234f1448684f1291d0e6e0a0832b0d261d940fc8395073649da2efc76f0dde1c84299c48f037d0e6e19587b1114a059c17586b4872b07e43b2832b074a0eac1ca9171101e047c4528e0b0d690cfe0498dfe85e30bc44b082f1140e0cfc48c96a30a9a14ec34583a507561d940fc836b107a45c21c1cfcf05ae3fd219fc2f1140e0ca43b284af13ce1a4c1d283a70982131450089b90402514ca978da9280e0db443082eb05a624d43fe92930262262c1978ee51dcd0bc61c188a3217e0dbc29d854d0d160bc448b92d7101e204c3d88865073624c419f929b13fa27bc27791ac873700a41d280190756068409b8492867f0e941d584930952047c4f2814124450bc63af82f1067e4e4ca34433f8a9a14ec2a48543074e0eac349869512124e9447e42f18cf21d7c1cd83a507564b5c0fc939f101e202c3f0872f0d1e1a4434a87b10ff2) (ReplayFast.packedGroup 6 0x235449b875f23f9251e48f84fd132d23463858187043a2342460c01f043a061c38588c10e1625644ab8187003e0e5417c893d0e1614f42a589610c0648c44cb9157128e204c40581930f4a44e498488d5219643544c8924925f209c47b04961830e1c2c10e8fe492b3061c10e8ff692af4a0483a493d8e1641c2460c2511fbd1c3649e84fd11810e561b2818705f21d7c10f821d06a6073c1aa87370db606441d2870b035e3fdc40688890e1a148c1ca893d924e13bc49543958e1a0e54460c4f713d10d961b2870b85f20dcc0c342f9830e087c10e82f906c20dc44cf96a112650be617c88ef06cb061c29e854b043a0aac3018fe485f3007c0c3821d05f2267c1b0825106ca26244a78f31043e3f342a7853d0d160b5c7f34365803e061c10e82f9133e0d84128821f05623f3217cc1fd003e032c0c3821f043608741d28353127a06444f88181131224cc28683710166393c73582f505f20cf69cd839085fb202c89c8813019607f48bd82fd039906be3af95c723c623220c3c95f06ca0cf448d818723c62034444821f043643044ab86732d4a1c2c49d895112c20e9449f4187a3c62034444880b1006153c10f853d0a96151410e82470492061c49f83a506aa0d4c4a886db030213dc0d791731ef6131c4ae433d92be0d943af8959127e258c18c824704920e4c4058803030f1b8c3af88c1043e086c0c3893b1dba253c197894d12b6543c47a4187803e087c108821b043a0ac47e68f3f1f46402419e8ddb04ae089ca198033030e1f2a4b1c959127e257c1b2821f0436255c4b096a51275258618d965292b3087c10e96a086cb087c10e836506ea0d4c0c8891a92af153c10f853d29ad253e10f821b06625a924a5c68d29cd251e4cf84ef13292506349886c927b087c10d821d06aa0d4c3a094a8927309444ad4937923e02cc46a4911905a480a468d2811fc922f63b38613227e4be20d8cec505963d2200fc8bd0362007c152821f11a223541d2891111be0d748cb84f109de232495e88ee91a32334451c2011145007e45e88bb06be007a45dc1ff2391007e45e81b11176007c1ae8911054e266a00fc1b1117a22ec8cb82a7003e087c29e854b043a266c1d28957122e55e495e8602917707fc8e488d106ba24444c8893f043a24dcac788ba926f087413a827b1e6922f600f81b111a2273c15389f5054a23944a988bd06ba0d844888996917b07f4309821d262a55ccab842fb86720be417d88bc91d34c4491788e8926b57ac1bf49318ebe57a2497c76f2c4124b6abc895292533d0c7aa82cb1d81248646a836311912476309956c9233087c10e9426922f24bc4fa436586ca24fa00fc1b1003e0364aa195ca805307f43b48028921b243448d8363127d24361b0890186e2247a310c1fd2a99007e0d88621121a1dd448084bd0982007c19a92c49227167403e490d836212f44864911843e08741a9835503b61d0cae5490d8c4214f42a2890d097e16f2486c21f0436087429181d103a6082c91c801f1213093425f83348c43086c10e86210eee241e151890383a6148a480c21f0436087439c873b062e078415148fd83fa479a47cc7710dda44a427184850e3923a646f83a511a9236e1b295c691a3039431595ca919f14340c281f124b906c649b88cf0362152c29e8605100106c649b88cf12ce0aac46880b711d2087c0d888db0e3623de71f8e6d05ae3a9246dc801126d233e0d888cf12de486447b82ac919f233c46d91c891ef06c449b821d11e717f4abc48dd8c265512400c21d2af106c60d8896d074a0e0447441b1836225ec49b853d0a96151410e880109de25bc91884bf097a25cc301897712c616f42f1859d1bb120064bd88db119e06c449b922f0bc625cc9188800836324744bd88e9070a0e944b6893711b61d7c0c284f703622344467922f0bc62372467c1f90402233c47c48f1a4620ab2476c0b71d1123a646d893711cf08747b088e1aaf63a2246ec2ab12e5236e1b589368e1713dc38548d389f6465a467c4c112dd0e960ce83a49197104c9454801a32e25ba312c62505451fee10381b8803f005c00f80928ff31fec97d47f5856e0d6a3dac49d23b91b5e309833e8d771afc36487548a9b2fbc58384f717c5150e2be855b0b45119e01f916107690eae324912887530dbc58d43a79d1241c40d38ef4874b087c10e86f906b50e5627e870c867f1da48b341ef83de37d41f7906283df0fb41f58dfc80533574aa6402783f2463c91140218ac60ed200cc1ef098e1fd400c8543122100663fa8019072a0cfc0f783a507561da4a52836b03f25aa4b4b91712ae2047c2f18a010d0a124a00cc8fd004e119c0f784ad097e27840ad83e9072a0cfc0108019074e0ea401486bb012654444e983c50f6a153481e4467804e0e5419f81ef0ece07ec29088610f6200a497184ad0282253a014c33f03de0e941d3806b1bfe1b5c23383ed2065009e0f780290042009c00c84c31281153619889848a930fbc817439583de15242db8395067e0e941d394b709d7091c6ff43958ff223b43fc89b1100225941ca80c701a65a3c4d043958ff21fd44d5850b004e00a4010801912820e544c0854d058204fc0fd88cb137213ac49092bd119e0d9c4c644eb867e048c9438181030a13ac4d248cf8ff20e544c0854d00520b041d592bd21b226344d281890f82))))) (q (q (q (ReplayFast.packedGroup 6 0x6e2396c9850371102606681fd016e48ac20480f50e5a494c3d049b3844a46142c395a093633da416c8f3e9357038c01549a5839605a24d1c371232d11c60838470934301a4015499f8e921cec36c499d88f200aa4cdc4f92d11169e88994368b4b169c29285a48ef71624914426da1c2408c3bd828b04d9266612082a293270ca4a9d931880330064b3a498d803258fa33fc0190cfd262e00c961a883b006420e46f180321bc2351c0190d45066e00c819a8eff00643bf49898032579a4c2c01924cd260600c95a28b5300642d4497f8032576a4bec0192bc104a600c812892f7006490349798032541a4bbc01919e9020600c808092eb006484b497380324c324b8c019260525be00c92b692db0064967496b803245ba4b4c01924f5259e00c919e92cb00648c8485b8032216a4b1c019229d258600c913292b7006486d41478032051a015c0190055154600c855092b31c042f6495780760ed421d80bc929b226c9c88d54929709cc13f8e48928f38cc13c8f1c92833e7c1388e52927b07e4ac24939843a55d249bc4e72c790ec601d83b0924f190c325892583ba4e8246dc75f11b5248630a96aa921b0d747a5490180ce597247fc7612b7923b6376871c8d0f080434348e78ad6567a31dc7650c750e5614c83948577153c15d48d1a85a061a3fac1950fe922ee3b5952e894b163425248958ace55923c6c2012c51038600c828b003e0382078c1ff01e11b3e18f946a8c770cb46c443958ba243f215dc6a505750d963af939e867b0fbc70742fb865a51e217ac76325d90a36071952284af1d0418b42278a960874aee9578835f1b3c3454187803e095c0c38251043a089c7ef4187851a089c0d78187055648844a988bb11990a3612b8227035e230417a82fb12760a344a987e91016200c9848193254e254217dc22711cd0bd60d788c1040a498c17a88c1035e087c012854b043610a466c9045048e0c3a17ac21f043606bc0c382f5208a06fc18b87390e820e5217ac8c1035e081411381870a7a152c10e86051fca0bd44a24257803e0a2c12b82ad030e0bec10e821f232624fc1138fe486731dac8fe42fb843e08740c39193127e095c46a82270bfa23b44c74257843e08740c39193127e087c10e8187232648644cb825713361d9c00f8615044e3fdc31d82f7912a20543f4425784ae089c10f821d030e464c2fe8fe5127d095e10f821d030e464c0d78257003e087c10e818723260aac4cd8615131e089c10095710bca24fa17ac42b037e06f4866927122510a3e06d87dc844f0d7c113428d830e48840d74227843e08740c39193044d095e9108996844f0dac49f41af844e061c90c8257003e0a2c15681af1192087c10e81872326247c00f891b04a20d920d7c28d043e08740c39193003e0a2c14788cd124223547f28251055a396c2fe81ae851f089c90c8186851b095c10f821d030e464c146828f05ea24fc7f285fd2a6e263a17ac28f04ae089c19c81850a1a007c0f880cb043e08740c3919305f21e340e682f710161fc4403893b2b8e0e4488d872d05ea45ea17cc21f04360cf449d8edd11fd0a3e1468257044e0be4147833905f624ec19ec13f11a10a3e0c387710a26087c10e9193043625fc4ca893f0dda0a3c05987211cd6393c63a864305ea1d542918e730d82082c19a42fb8672060c17c828d003e095c0f880cb044e061c10f821b1276254414785fd128a02d47358e4f18ee0bd419e42f984ae07c4113821f043a061c8c9801f04363b7417c82fb05ee143c67f899304a2253217dc2fb067223fe4a6814111a3130447a433983e2007c065821d01663fdc3f242fb830e087c10e91931326050426088fe85f3061c3b8821f043a464c0c08183132a1bb487584810e410bde00f80cb043e086c3c681cd10161fc4ae383910e5a1d9418c82912d4a24e44ce428f8ee244aa146c01f01d21c2a113c22704af087c10e818723262432113c8d112a6246c0fa821f043a061c8c9893f03060be4113821f043a061c8c9893f1e7e0ce400f821b1e460a3414782571276142c10f821b0ed61fa4409880b039a252c4364257803e0a34147850b124d089e4688953123607d410f821d030e464c49f818305f2095c113821b1f71089e074850b043e08740c39193127e007c2a7853d0a961514147828d120224ec113876b0fd20bec40981cd027e0bdc7bd8ff9011a09246ed90090ab64d72480c01f051a087c10d8edd129a142c2a7853d0a9615143f48813039a04e40a0830f065e3dea12bc8d112a6246c0fa821f043a061c8c9893f03060be400f8257119a23043178901124a39ac05a89450bfa355c8054925803e0a3c46680cb0a160ce4492893b124f1dac17d49258a16087c10d8edd129a1dac3f4894f101625044ad49018c5e233448d81870436393c05a89450bfa355c7dd48d185f2234448082711d1124067b088d1843e08740c39193003e094448048c1803e1c2e14582ac8dc7023c12643958e4212442234365830e08747f28e5b0bfa02dc49142f9843e08740c39193121a3f7a0d7c0bb11ad061e00f821f043a061c17c870b072a24f446083651fee23444a3875f035e0944371880d1f9a3cc444482d70e1123460c383651182234438582f9126e007c12881af101644e44019249259248dc4938ceb124924de0c3870b11820d941ca82f9003e) (ReplayFast.packedGroup 6 0x1cf40fd852110c6223c46e91cb0bb6530217ac4d903ae077c0dc88cf119a2c5c3a288c90e7a1fb4309876705ea1c841ae871d0bb60804ab8431f898e2c6217ac51509b22c4c20788c90a1219cc3428b190d262354533831f05ea4b8426a886e863f07940eb874b06320c7c57895af062923560fd832b1b5123364668cac919f32b40ef81d7037213642898b15119b069c64348c989b2144c28a88c5181a300427b8b14918b230c58d84ef1625230e27884fd180d230626c85130a2a0dfc16a8d1b0682342c139913116dd22de5b684ef16e921064028cb7192a0b5c64e480598de348416a8ce09003151c29c86048fdb136428985150a322fdc5fc84f1161d1efe26c85130a2a300458a84d3035234fa26cc4d91aca10b46a5848b0f4f4fd46c382ed19a513669f884d88e17155c2ad8ce089b3360421f8c86881f2c8c59043a58716144c3b886ef0ef50d2e27c879e85e30bc47cd8e4f04e23c8a19cc64b2c0d0bf62fa85fb0aa10a0e2fb85ff12f9084606f80e312dd028610f821b01420c64193821105060ca448a8db1130d0a0e179831f0f7d0846193894f098e1fb2077c3e51bfd028646088c30506061c1ae801f0142233406581fd23f20e42050c84105fa061c1be801f1182230c14180a10c3e0d74918834b0c9e176c10880cb067227fc26c81fd072219e440989f90f4a131c26180ef121e01cc4d343399082061c1be88c111860844141818706ba0ce400f434b9182192440042fd803e230446182831082061c1ae838124420bf412888d50672265a17ec8c111860a0c207821f043a395c73382d71c690a0e14188411182103c050818705fa48c41a581ff074a2d5c1be88b71182103c0c3835d0a9e087c29e854b043615142ca85b704920c44402870b12ba28e449d43a58c3e193c124821d2af2413c82590510e02257a1a5c21d12590bf614188411182061c1ae85db05fa23441c0923106960e944ff84d903fa0e4433c880f13f21ec48ea894f0986243c4c19265134d0e960ff818706ba513a17ed2210bfa1e9c4a980b713850a0e42088c1081e061c1ae801f043e087446688c305fa08441be92210bfa235447288d704a2470c14188df0706436421d8fe9090e46ea108c8c11186061c47788d1070248c436d83a511ca237c100821091871cdc3b788d085fb0bf40fc8201118a130447242fd919a0284460861f081e061c1ae83911016200c46188ef11a20e0436d83a505fa237a108c0a11182187c27782109187007c145818706fa235496495a50e392106460840f0142061c10f80250a9608741bf8389074a1bbc3b795eb03b61c7430f85fd0811201610f821d20025a9c49d82b1127d1c2e38589388fe30bb476a47ed863623ea3dfc31b130d1d5e13c8f968e5350cc01987cb0fa61f34870879503071e049d582f303051c360a091708e17103c385821f04e20b5c734470b843e08747e58f2f05ae3f6a2d3c7752361103e0c385a706ba472c29e854f0d16061c8b1821f043a103c49645a7918216dc3b980a10c3e19cc0c3864f0e3616dc050861f0ee6193c2ed8187071248c417c84d9830e0d742a7853d0a961514472895513fe23443af89310db64fe2207d22124de073c49a4409884e1f7217ec21109de48c447242118ebe061c1ae8397101a222447491730bb623ac2db864e83e3185457240a1803e0284317870a8307168c996807882bf04fc0a085a68143007c10880cb030602843df815f030e0d7410e840903e2246c48f876b232e48ac1d2870d124623cc49941f183fe061c1ae801f03e20bf4059923b0f4620443f44409803e032c0c3835d139e254c4cb892b074a26e44f487570ebe1d9420489ff13f2270c37785fd2ca90bf649f83a512a108460c180a102be232447288d5074a237c0f8c4f1030e0d748cb418383e202840af818706ba007c46488d911ca23340fa818304a249243f887ed10ca201491387290a4107c6050815f003e1e9c4e78953125609440f880b32492483c91d40a182be061c1ae80a123962392050c187003e02843d389ff139e0df44cb895304a256a492484070fda478440292c913d1028617e87a7030e0d7400f89cf0ebe47f4ae3881310161e944169139081e480c8a9802f0436087c4c18edd13ba0f1400f861911860844a1b894f0fb627e43ca80a126d50bf60c3835d003e1e9c4e7875f0a2218648fe95c71026202c406882d2272222492792491082265c48c83a512a61b6c4f4827910da4ab426c82fc9083007c12889528f7f057c4fa87a7830e0be61ae91ca82bf230447889c9030e0d7400f821f043a0be4abc88cd1236252406581f10a22233c93793010896073c47a84072bd6493c49f8841030620543d387bf0722057c20748cf843a009417c95790a96109446742f9804a1ddc0c3801f043e152c10e85db0e2617f421285232a5207b40e7835b05f223e44dd88d71246263c06980b30fc923e600f88f911922364ac988d491f3061c1ae801f043a02dc7308251132210244ca42f9803e233448d894512a2032c17c48cf803e233448d8945019623e44a882f985f2233a4e4c8f10712061a478c01f051623c24e3c1dd03aa06e24dfc1930c1526f62b486028837106c223490580ca4f4a231d57708c60ff4a88446381b655dc231890508c11c263ad867906521c249168c8c937302cc8fd47a192d2)) (q (ReplayFast.packedGroup 6 0x3e41dc83e90ce63454aaf85090bbe1b961738d368bbf03e41f4842b075e208c17387d51a864ddc63c45098e8a1cf439180f90856144c28b85090a2a14646648cc50f6e337c1ce83af0e0e177c40c8b33164a2c7c5968b37166a1f243b38c990d26184c372886e8e9f123c28347298ab60144394470d99920b5468941e98a0e03e41dc81e50e9607a422291630cca0c5c385c4c5066907a612480f9077207a4331c247080907a628380f9077207a400d914d089e15048b141e9849233cc6bd850724260ff4262874f03d24ffc151804f01f20ee41f4842b0a2e145428c95cf2cd234540258335055a0bcc074822f0cc61f6c410840e8dcf16bc2a84663999235446298d010ac209cc45346378a2e14641fd96168bbf17042e18ccd27fe32ea283c249035d13669f9884089af1f549cc41af8f4e135c0d78d5318fa0bb408041af89ae35ec38580f90856145c28a94970082208c3ea90c5035e324c080811f253e20120d7c7450e7a0ba41768101236606bc63c871d0711135e6708c6b0202047c16c849327e632f2244c02308f9103e2ac803f22010d966258ced1a250c766bd8ccb2b410ac63588d2e835f03e42ef844d09ae32420c4c1f90e19049610086931325044e1908baa81f3145428b81130d6203e428982b0822703e4289851509b2044c6008b6f035e0494a008188824b075c0ef8125063a12240dc431d81f2144c28a82b189b2044c6008b6f035f06bc15893ff1a1a337c13c8cba856335a413f81f4835f32446358c8904e6134c64041258a26044c26c88c90d0a302c3a280f90e7a1c8c0ef81af024a4ffc1ad837e835f044c26c8513162a122415881af18d50ac60d38cac835f31b463441258a26145426c8113180207d4289851509b2044c60080f91ad22dbc13f8b15030a1d1439e88c90e460ca43b294f905aa23042698d1681f3136408980f9024a15bc18e8365081e06bc2a386810c1106be28989c3035e0ac45d5440f8e8a077c95e93c306b506be2b787530e8a079439e874b06260c5c11289b32b42259c0d742b18a262dbc5e1836705624c746884365863a049428984d90226270c5b780f90ea61d140f2873d03be1d2c4648b150d021c6c4b383771a220d5c4d98bc3062e547218ec125091e145428b86b1063a049428a851927de144c26c811316de232458a871b06ee32843df8d38863b049433285150a2e1ac428c93ef0a2613640898c0117f22ff40eb81df03761c6c8b18d4f03ea1b442618cad179e0f7c17083c51a4d07d666684d319a904960ef8125119247540fa41898a26145426c8113031230020fac0f9024a23240eb81df03ea06e2154c69306c907d608f85130a2e07d426885b90cc507d608f85b70cc506260c48841090607d42698d6b05ae345a0facd8b05ae346a0c4cccd09a633549f984831081049626c811301f2049418c85130e960ca44548c0a824b144c26c81130a2a30043a2873d0e4206240928abb06ba145c5fe85090e9607d40e581c3028a2eac154837d17860e44373880b065e4a12154c4d90a26044c28b8bfd03ea05145d587450e7a1c840928abb01f217e42f989c303ca1d2c153832f27be44ec11c837f0626430c2a841f58a261364089851518021d1439e872103120d7407c81f503fa0aac5264189830a062458a837d178507d6289851917f214241c8881326aa07341548b9a824b1d1439e872106ba1bf4289851509b2044c60089c5138214645fc8b6f0a2e2ff407c8509028207d458a837d178607e419386e703121f045cd831d024a048440282af0a0e446c42a8807019e073218ec5130a2a30040c481f90a2e2ff40a0851917f2142494382a9819a0aa452641f58a2e1364289811317fa050428a8c0101f2048c0c281f5063a1eba0fac6490201044e28a84d90c6e103c08981f510711f0606987c1244d07d60a0876b064e530c0fa4839a7d2299a31bc11309b2145431b8839064e148241cc63702261364b228637063203e43a2873d0e961a1441c871c8c6f136428a8637294a22da31bc7450e7a075c0ef86370e42123c0dd48398c921b623f6c37d22ed14ae028852a8bbf075c0ef81b92366047c08041138226177c0eb81df026206ec31bc35d28a5177e09884d5995a0bd61708cd28227044c26c84c716320ca408984d903eb529456f411389b214542788113098e3012089c51516da0ca4a5240f989b2145417a80f903421fb408984d5081e13c4601861303ea14542638c052946218442e884d1072526c2628bcc89ab047c2898b6f18120ddc30985130a2a30040c28c0916de50d40f988130f7606b40808595169d044e17a811f09b2144c0898b6f119a302218ec1e50e7a144c3a5831906560c746058bab0d0a0c5412086d8822703e426c851509e207d46018b6d294621a440a943481f30bd426c85130a2a135407c8c110262044c45b85df0a41044e303811f0a2614645b78bf92296303455d861306e607e431b85950202324207cc2f5091e136417a84d5091a04b437e87450e7a145428c871d0e424fbc400837d02260b0c07c8cd5197a33248d28ccc81f303e416b8d8b1aa64e5c6b540f998e2346c68b8d1301f2134c42b48cd8a262aec0fc851717fa05043b4836b22e114866228ab889ab13643f68b21162e135453384c716322c5c44684c51601135626c8513162a1d9c46487ed0e8a) (q (ReplayFast.packedGroup 6 0x13bc582486f8332065401548618152109a42ec97101fd216e0e9920c909350a41aa4129871e05341018129109205fc044898490af3b5c4d88eba90ab0d0445848418ace525a41cc0e1054520d614a965a900f155c86f480581fa07aa3e0d2fd029e11f23dfc0430ea91ef69a7833121ed1ede05381ea82cb07cc19381648f5f1eac5b18b5b0bc22d9a3d5d47317a2179c5f94423884a108c2e984e68f4f15a442d95b4809f013c482477b809e1dea3d0c04f0f410ce602783388d77013c35d466b809e19aa3aac04f28a11d4e027967a8e9f013ca49474b809e43a23a2c04f27691cf602794ec8e1b013cb2846e5809e588a333c04f26b504be027812e8253013c0944647809e199a31bc04f2bd9177e02795cc80c7013c03145c5809e57da06bc04f01ad15fe02794228af3013c8864531809e492a297c04f258514ae02792d28a33013c4b44517809e497a28ac04f2499144e02788be8a13013c8c24507809e258a26cc04f21dd1356027864689a7013c88c410f809e043a207c04f0ea907ae02781ea86cb433c93a431d809e24141f142f5a5be2312158c32d0b61094e33293b083cb15fc3e441df8f9a1e049ba41d7830a1ef20d7d2ef063a208a0d1c27f087a4c4a0b0c03b0769050e011826a8203207c1d840f980224a32027cd75009e123c0d181ae809f04040ad804f09b2077a027c48b0286068c6bd8cad0202013c07c842b05c20cac664840f106a340a0a1c1610202056c0a181df1a6a4fcc68782d71981050e080815b0a26145c07c842b034632b46bd816109a63494207881b0f02050c26883e9009e15642d0881d110607943a595a1044a0c5466093130a0e0b546878665057e458c1a08d3319f6178c29741438d5e130c0b084d31a4a068c6bd804f1abe3134992836482030ac4245816105ea334c0d18d7b0562568408082d51a1e047c2ad85150a2e1ac469781070a0e1d2c0f28225062a199415f834119f60e8c01e81d7189a084c07c842b1a4a525c0a188191046349c87087d500aa4f6c8628253001d040617a81610346040463942f585620bd490942b199a60ac417082b119a6068c08082e319250ac60b08c7301f210ac0d18d7b19a6156c0b084d31a4a525c41187ab05620402269c1611a5a123426a42b182c2145c28a81a7006e049c26981070562343a269c16105960b6469a4365a4fa349a0ebc1a303ae32b46bd816101f210ac24683651a4a0fc443b8035260e208c18e8ce686cb068c0eb8cad091a35ec02780f908560d9435982e32cbe33221b2c1a303ae32b4246848f1af603e42158d5307e221dc01a9307104632bc18ec79726d5075e0d181610e7a1d2c08f84d303ae0d9418e84810db10d9608f84d303ae4fcc0b083651a1e0b54660436581f20ee41f4811f09a6075c9f9806b034635ec21585090f2e208c16583648a1300c403c85310a550c7608f850883af075c0f2806b02c205fc0d180f90856077c697831d09163532269c11f03ae0794035816102fe11a426981de8a13075c0f2806b02c205fc289851709a1134e0b081a32b420e1e112824c83bf068c0b080f90e7a144c28b874b0db24bdc26841a382c203e40f281d703be14541c3848d049605fc2ef8509088606e42bc85190e1a359464384d3034514661258c5c8a13092c1c3848d02c218dc28486e518c514262ef8161070e122c246824b0c6e14242e285190e8a1c3465647458bbe194c28980f9070e0ee428b81d703ca12340b0824b02fe13443578c5727fe311c4a68c3a8e1b05840b18d2c8a1334d42848cb68dcb32d40b18d328c6f0e1c245873d0e8a1c7431b45c58b8a1c046c04637870e077c24681d70a2607940b0824b02fe14540dc8ac88bbf0e1c23f8d6e8a330e1c245873d0e8a176c38e848d01f20ee431b81610a2e145428c84d318322fa460f83c51a4e35841728ca48b8b0e1c2458d868af34fd41c34501904a210c2bc438799a614041c3848f05c6361a1c3c161070e124c9f985c5193e32dc1668c9c8b8b058469693f305ca0b2c690450982c6319a1c3cd4b0a12334c366856b02c203e42158567292e207444185c505c20b5468788ab0dfa1c6c699852f070e33ea2e2c6cd0ad6058407c842b193e0b2464e88ab0dfa1c6c65a852f070e326a297c2732c4d14260b085078a0e142464f82db1941142617082e71a45141e6608c9505ba3312280c1611a5911b65558aad09de2aca222c043026d058611e8cd302c209246bd41618a0e122c0b041a3834e29a20b0c4450a0e05840d180f90856144c28b86d109a2056c0be8d4b260e3172222c4450a0e068c28985170e96146436884d102fa0b54236870d18a619941f78d4507c200749ef82c088db156c0b0804f01f210ac28b851907d6525c1f8881918aa312c87083e10cca012c00e969e888b484c2834387a7fe11120fac38717cd068e28386d1034507a62ac91a6834709243a78cad03d233cc10a8d7b01f20ee41f48507063210ac28b85150a1215bc0d18cc90f6e15641d7881f10b21714358866511561bf429781f50a09068e2838319049233cc10a81e90e9e14242b78cad1af60fa42ef855b009e19cc07c842b0a2e14541d78819103e206c2e282e7108621643c086b10cca22ac69f85a30dfa14bc0838d3909a61414280846d034636a22efc0f907721b92284c1d703be06ec6568d7b009e) (ReplayFast.packedGroup 6 0x14226afd45316c1357623d81351a7d2dde5a48b7b08ae2dda478c8f10701354e221939497d3155c49148b787de37122a6c54d116e2c342788be89aa3083407f4d4d84e237526a5ce4104ea3cda6a2c27b04de398a6a1ce851ebe09c47ee4d3f83b202b44ad40bd807602f41d84cfda67633f257ac36106e22bd269cd55b293209bca504d379ce63d341388fd09a6b17e42f9864b0c9225f44cb870f067134ce1ac8195119e0d52697cfe11d1609c47b14d2d871a256c01581eb022e0c5a67eccc318ea09c467e4d2783362182692d547232930b610291372a8e476407f80d71859348e8ec860a927b04fc49e4d218ade4cbc6904baba3b244dc8a38baa9a4332244f54d1b9d2609c47f44d179a0a09c46674d159fda09c47c34d1389ea13c45e74d11a20e4afc00d83e69a1f10ec6b8492d925a26ec0208e36807f00fc71046a78d4e164a686d5952095342e7e98e7504e23d3a681c571267d340675282711fe533fe34295d099f71cfc3a8864e99ef15f470e93aa928325047954cf58e724f22679c0412a2d33a6139827f1cc933862ad8ce099cf122c2024ce18066525266fc3ef1fdd33567518f8b04f641d2669c86f0709333671f827d1d11332e84c908907d642ca664c44b267d33162b3946099830bb478842b3856650da65ec5d504cd32ee32a8f8c996f365c6de827f1be132d613d8e80995f09f413f8e72995b09fc81c4ca59eaa39ec13f904e9393272413f945e9267013c49981ea994325bcaf985de993f40ac739843d204932767ec8c9d04f2566264ece3704e63962626c26704ca14dc6264c9ba32e2f3a64cc5830d59325611c8c9099271dbc38f4ba7974e2ac41918a92992317cc2fc8961163d322638985c90c11321e5f68ba528ba2c1a5d3c321065a2e9a640c22519b608ecb41890e97ab2f2c5ea8bd3024a2f3a63ec5b1179d31e6aa4935698ef0ffc223496992d223a647482e31e2531ce16682e51db531c60f087dc98df1a9418946fb8b921bea636c0a728b131ae352831698d312bc35686478c6e191a633c1d503c605fa631c569183d31762b48604940b0d6c3798a048d1715ac31b868a98af0d040e084230bb131560918eea98a715a4af295b90e321c4c0974c4d80260f02625c1631e2130b606a896c965330b427e84ef1651311e37986f713192b261c5840f09a7134c5644c118e8230424ecc9d90e79311648d9442987752d42234c1f8ea6180a2c7c58f0db21a8411d4c19acb644a25cdc5d5173530462ec86a4980f2b3c0918b2e980b04544674c038df251c25fec7530df52fe6a5b8d2913f12fde2b793690c052f9e2ff85f70d492ee631b92b49763152c29e860293c3006c4f04bab809e0f9a5cdc34904cd2e460bd817703712db620b87dc969f0ee42024b2d809e0f9204ec09d07c52c963a08345062d018e28480629647108c894470b89861c2a590c5f30ede17e43898b1f8d4a103a58dc741068a0c4a589cf5d1e7a0b6475c4b0f809e0f824f7cf5b13de3bba582c76d0b892bc62e48ac98de61542547d2510d4e154241dc83b1db233dc2d24a69a69a01e251cc5712785191e3238492940f00644cf4a058dee1542501c38f0ef644f2500ce2f1b1e0fc471449ff8bce4b6a4fed2cb27f927e63bd83e293ef27dc77f8db307da3c1a4fbc9f707e20fac6d649f79b560fbc77c49f59bda41341f7903c8d4b1aa43528550828f0a2c00f838f04be0d1c0a381ea89d3066c27449f3893e46724f8c4ab0d59174e2e9840e93df0b547ff49eb8d821b2c20749e99e9e3d641f58f5093cf3a6c74983eb1d41279676c8da507e220ea4f1c5cd0aa12786011815892bb103c1ad85310d5914be29781b5036625724eec34706fd276e1a380a7197127661a381ea93af0a2c00f838f0e3217dc2ff86470aa127563898719081d274e3a28335139f1b1436a840e92a33a344a88e849397260439149c99b2e39d41f68e76938b028c07349c3a91a13424e0cb9106422a3a4ddc03b125926ce82f907307d641a24d8d4ab1fdd269e30486e90aa1264e6fc899320e5265e4be86d8932b02ec05b8a2292b305b40b981ea83df07bc4ac905a93270fbc83449918e421d042c98960931f128420249878be244a248ac9151d19260e49f860292ff089466d8531061a1d4c2a849499292417a0ddc1db03a606ea4b7c7410e6e1b624b4c8e91d81258e1f7949491cf1d0c473872092bf083c0f5495d82b207aa4acd06b07e237da4aad02d05da3b8a4a8c3f11b3125362bd892c91ab235483b4949a0e210b48364945a0d237e41f6905e927f25f428349398e2a18da499c4a107c124b62ac943892573d941f88dbe924701442be9378923f53644ba491b82de05e40f5491985ca3da248ac6b31d21243e284823a89ab1dcc37785f912fa103c26a861d12fd24164c281ea91f7044401548f980ae2ee2479c8f31c8a155472148f38ab6158475648f1840a06440dc48ef8336139a475c7192b7123a617082e51f19214e429950d2c9d23961908bb091bf1ecc18a85830b791c1e3838705216d2376884895891af00e487c88d691b31734a5948d78072599a060c03904fe03049bb44118b82104246ac2ed1de9233e29882c0919b3e2c7c387071ec12326458863f0d61231646282e105923b6a462cee905aa3fea460cf87034e38fa45fce371eae069c75c48b789fa)))) (q (q (ReplayFast.packedGroup 6 0x186c30e8a069c3b38741264b4d969a2a128cfca7922cf0c845a250558b622e22829d05520b21c1482948b58ebe22d2818d03114fd4406b2d844694e30dcc538503186422d2226bd4bf14ed05560aa84d69ea71274a844e1d8b6e459a6f5c4ad0c8e4a82677c3291c3910be2178dea89af038ca93442f885e3d3c6779030885f157c01a9101085e208c26b8f529bd7379c6cb94131bd546562d88a308a9340dc2a48de6a317170c9c15167a2ce270c54e918b049946468268fb119e63d528c5c6492b360a9c8c58c9d089e46128c5d59b2cb6112465291858b622dba8bfc27d262543ee87d83b29a7f078469f517d946a0cb4505517383a626240dc5171814a07aa8b1c32722c545be377837ea2834b449f195b69817450460551678b7209328b1c32915a1458627b8c28a2bf2ad49018a889be7076c0344de3a2fa16826e5c6810d1215426ddc3f12429369e6f982ed1b4d0b366e582e3059a36ea6e5cde30592372a46ec56111ba4312677c5c119dd455e21f8e7aa263371c8985151822a0b0286dd2152049370e86d8ffa8707370c75582710705453e2e18d56a29b161459651439782228c5f6426384c60a8a89fc40f0afe18b2393c62b0e4e0394ae44a03a33a280c31251358afe1542899c6a5062944c6a4683df282e163418a512ba782531c1515119a76651043ed80b7288d444e3159108a21b1a7c1f2510981ca0a8a87ed23d0aa143e6207877b0d593cee35283108eaf391c3ab8f3aa1332af42f18ac0996b178c56c4caf995e426465a8f5aa1df2abc2f18ab2995f426465794448883101c22050e9abb244d467250e79022223c85f50df85d2409a86ec29929e1436e82882d71ea9430e4bb828ea17f178c31c50a9822e0d624aac9551e99428608a82c2a13339cc7a6827f2055425e464965b27c534366869032a11f25dc22f508daa9a0e643b28c3092bf0c244af5017a02e403c1f5901a9d2f3a5c7b9827f211d3bbe2a38eeea0db1e7c5e7506b86de0db4586505ba0b60f92800c2d51f513f2e174953291ab23547b04e459c8a40047e55011a0223dc266acf891d4209fc8594ccd99aa333413f82811ec141a67c084371f1532ee65d8f429fef3fdcaaa434986920e0280ad08b05ae403a808d08d05ae40427a0d2f50c9d3abe182834303d5243685c827f1d5d0b4e16982e9059e4052169cf7705a63d0242bc90d10ad0ea61b683a89d2b41a474a81a91c5141a60d581a51df9416e8af877aa07f1c543878b1ea06b4ee4867500b885e3e02804d5791e61400621d957c9feb0f4c20a855098231d246084fe58a6a468a704c02b022b04547044fe19db6181a7a5c2fd0c3a164a73cc74d0e7e1b623d6d0350f5a3d2c2168e789fb715bc3a9870f0c053f662ad924321893f4e2e784209fa318fc4584fcf9ede58e471f4f078eda1b622e9cf07285d173e2e785d29f9b50dc84d4601a6d218027e5ce93086a420a7d7d08b26263e327d2c2d305d23d0a7d1c5430ab649027cfd3eb268e189c1474f838a0e27540c34f7b8e920a3cb374f6d8d06141a7abc38d0d421d4a33fc6cb0cfd3cce799965a9e9740d473a403d808200f27a4c4fb1619265e3b689969e8b1db43904b1f871a2c7a79bd0711d3e06947864f33a59617c201fc03b007d00f601c803d1c513cc65b98f2f94f20ac45b74f1d8e921d0c33889769e0f4414a054ef9acb61122778c55b00053bbe29c86029dcf58242234ee592ee1192770c7410e86164a76dc56f0e2a1d4c3024ed58eca3b5276cc6a512f538f671e8ed91ee210d471d4ed9885a10c47204e3d9c7a3db421d8f828cff1b043a9867e9daf04141164b298a362ca24dcc37113713b56196920a9d0310f47404e7783f239da293c2710a4d1dfe0c3877e9d1b3a349124adb86d62b6a756c36b15d533861f78ce09ae3172c6b84c0583c6301248fc641123d230e27d88c28d6b1d9435a49998c5626626d6c66d1b590bf674682fc894b01942524e8d85560282745c08b010a023c050802a9d0f17e42f982ab01421542284c2250a1108b610a822c9d03170ca404e778c2a595a735c373270d39a60fc91709aaf09fc6ab4081830e0202731c57d1f5d396e17382e91de1261e21589869cb33b2416a8fa49caf25a49874c6f98de086c1874e45a1423a7c21890849c6b3d5490a903292f753344bd4e1d864e2ac2707c31b2a052eb67078329175a527458c4e0f8652302a54fc32d06462a7a54cc32706362a62705c31b064e2a4a089c1131575382608b81ea8333008c0cc917e9c0b1dcc36c4df78cca0d5a34cca930d322aa20a8c2bd02a20afa6f8c75f27f245426f7c68912c937a69a784a69bb7384c84283f1215937661948b649b732d941918b429abf0ca41938a8292cf17e43b7896712c2494215dc2bb0aa132566cc8d5e951f1dbc1128cdb043632524fbca8f081d1f861b787e083df1cac4fb82e703dd36ce2d88b609b5b0d1415f4da98ad218226d2c4d109064e926d0c3450ccd2ff60c98bfc9b330db456e4d8b8b622e1a497c76f125e17f43a187229b132a1427c8a789b0f05049044d818af22bca6bdca8506ea29825fec1dd124a06445fe4d75840a03fa6b8c571088618241e086ed00265902575c36f06da2baa6b7c765072535ae8e58b6e926b24d41c44d69985a0e226b2c6a50b25334e4c28cd29ac3472c5b0450999b6) (ReplayFast.packedGroup 6 0x535491951118b6229fa884c5b1169141ee0a1840ea06b40d48894ec78ee21c823aac40523d60ab2086c8d5021a05dc86f410d8c0e235483d86b921be09243aa8043021a11123aad07b11aa437c19a838d0c0e532c25580f9091a4db488884bd041e120c156823d221203943aa801319724c1481a411785820afc08b91789d7708c415648e19d763b1c47042a1854252ea907c29d055945c643091712c81483619795c0a0f706fc098907a9a8b3514697507b897a0ab414581bf0c0e2004050907b066a092411e824721964114a6586b922560a8c18b8571281e044412f920d051a04d4015520d8be23914798836b1d1241cc7dc905f223237e283dc2ad037e200430390450d7203147aed0d321813bde118948c9d8f09ec1378e609d7738fc79a82751ec13ae611f8241293d396e3598806959b13b456649559ec60b8c83d491992aa3bdc72d89191d75396e16f82dd1d8d25564aa8e5b1eba0bac75c49c98e72272286fd0df2d0e0b7c1718f60a1bf5a1c86f8f54851b021411b81530519482e352855112ee16bc11c83d30b253d3686d8f4ca1934324814520995e20d6277bc2e105b60b8c77b520784825232900c405269e09328fec11505793036a7e8c0ca3f31cc48fa490388be118439d8902a3d744f48ce82a2a3d3079c3a887dca3cf0fbc84a51c987a6189c22f51c7871a0c1c3a951c38fba118431383e4a36f008c08e8479084d3dce4bb87dc9bc751b40dc43a7a3460e9a108c21108c9144e0da81b30a25225600a948a8487378c44a8f770aae3dca086c10d025a090a8dac307068a103a833c9ab08c93bce77982ed20cd405680a8f6e86a30cd43bc838d06a20c5a8d9c38b057946b682f878b1ec12db601589ab16d9404e77f82d52025090e19a8cf9048537363bd9346961f4b9c5874d9f809e3732495c92b1ebd28065008d9ea34f3bec78783f11b5d469677d82ed211530ae25492a0981b303427a8c2a9ecb2bc47b282b906b5468e0d481ab1c55460e3878715025d458635282b929524602837d16118694186830843120dd1f062a086b10f8145de118870aa2d712748ce511fa7124eaa848d36918d60cd27b2c1d906860c5a71cc0a527750d461a8892503d5058671c90911eca3c8c7af8dbf27564e240b050919b36378c84848718c2a21c287ec459080943ee2d8956d18113c5678a840e9357037c4d550f19c8a31f202fc05f08c9427685a908b07e23862848d0c5242a1f2c8318fb72a2a37d2840c8d5281e2b2283cc46501be590282ec36d160138e671c92151d0940162d88af8a0072f4458091f717251ae639c86b88d4f0f643534fa5834a32a244ed13d05450086010856311392b2656490049e070b9c1748f029e2b14243164ef98afa447a753c9610e413a567af900305ae419a336d2a521a619b4968435183d60d448504dfd92b60c5a6cfcd9f19263a541f88f15034a3a9a6fdc07d0735378e44a85650ab642426e6c4c909660f82500c1a903562802649cdfb20c20fc483c4c67a9c24c2a60ccf63242a4182602d0f128392f5621a843b20b92bae575954c97431bbc3354b45837e45dca074aeba36a18e20b0c89502c12b7e01d8e3e95933e94a8c49c98e821d243a689f690c3172c43049818ef615424a2cf631d76069c71c48d591aa3f2c7c682eb1d811e0e9dd8e448e1b04c48c144d5a1f617aa217c5f309a90d3e3c1909d21020fbc84841438baa0d3c0a1870c829b0534263842e8f6f0ca45f6471f80a215f46f1468b9bfa3734b308df48b5729340598b14829b0534126446792c21c7a1d5c04f03d6028c01543a986360ca45db432397420c8c5e9414d885e13041d585b90c9a1914217814d0752068423343a9885e19242dc83ab029a26042d583a923d6123c4488b5723460e2457543a9a8ca566c5b78adf293a2d120a6c3ab085e30644c083ab0b7219343248645085e0534345838d1b6252348f581110cce1d042c1848f221622441c48bd507523fdc4a2834d16591a2e3248981112227220a6c17f2312570442d8c67029a45342329579194a261c5d645b381461eda233c13102b605fc8c495c118ce05346029465229a3ba48198f551bda40f47fd81050ace0fb423345ab82fe4624ae08c67029a51948a69033207a37b41f68c948757193432486450b2a10bc15580a1040616cc2d5868b06fe2b2434683ab130222445b98b6f145e468ca9549818c92113a1d5c42f04061a2c1538649130255e4324965b27da0eac6d889c9975a32924c0c2a70c923be4abc468b885e080c15586450b72192466680a10c9a073c2d985ab22d627240ea84af0d1626045758b591bb251944a28db107ca007433349819302324a4e4c51521f91a2e32686490c8a272434551a386522dca8b5c2a72cb6192422483ab199a2dcc3978b6e9ed755e46b54aeb95d6409a70ed4bb13b13066098929502fd29c6088866693973a244cac5b722d515261b88a708a77127c87c44db8a92136c29d45b7932a3daa217c24d0c9216dc21749c9855602844e548a1865a2dca217c44f0b72387491887770c5e191415384a9085e357cb228c192af110be29181ed03a61654acd88a1209e10bcb2d8c9d16d629e49f28b72885f1f742179617139122865808b5b17a62f2c1b888a0a21b472c54c4d3583aa4cc234ecd350d0a39e230ec69d2219186e2bc82ab0142)) (q (ReplayFast.packedGroup 6 0x2cc45cf8c1d191a06145014b338eca16745f18b07172a2f5c0c294db140707cca8f49d79f1e3c5c16a901e93131ec442691e519664c2a4c3c1e1023a26aa3fbc7f70721257e7fb8160919309cc73347c191223cc22dcd65b2af1154e35890971161106e6668160828f0a5c0a34357860e0d5a1a8c9872af10a367518f11034a41d20b3c24702cd08a62fc85f31aca32420b3c4c3098a02840b3822917ee1c3c38a8335071a1a049098a03055908a625e84c502ce0cd49bd8249080a08a430887190e261dec156823d014212ac89e835107ce004400d801d051a03e47a181b513110a36146849286a30ab49bd85b92ba90a360b3937b0492101438c87130ef608f41f3801b02a60a343a485c7062e19bc46485ff08490a36124840502ce4dec38c87130ef60f9c00e801b055a08f41a8864713ae276c23e93bb237108a60b386072b72028425584c504ae1de438583810712106c2a98569080a08f4156828b0452444c14692c7068242a48dd422983220e34179842b07d20f9c025804f036a1ab411487db10420ebc8d28f6e8d5b3f1c79382ed1d950b4e1698e948d174db43568eda8b7318ac889837d13aa276c4af441b82ce2fdc65186032b6a106a26fd36d1002531c35689d48837059c12b83350757471ca1542fd83da06e4aa042a99a1e320a0b3c1670bf217cc32180a10e160e3481f8c9116421a942a085792101059e26184bd055216e4202864b0c8608f42ed831901421314255870b071a2ee43c683d707560bf408f816717122b4c61a8c2506d61d940c441678ebe0e6440787b11b12059c0a087e118450f5e18c85b085fb17d42fd86a5071a192c321864705fa2ff41eb85f50bf61a9426f8493062e1f040e881e10836487c69643ab847a0a9c2dc82a90e16192c321838d17721314255824305e618bc1f483891d5a0eac68492bf0d1605821d5c3ab09250aa626182a88d171a2c69742a9a6fa4ad46a785b9080a0f0c3258643054e08f42ed83190142131425584bd0e1634441c69007023e1e341548b3306ba0e041c481b503660e4409a812d009e203c1f387b1109a26ac295813902ce2e0ca5291b31b131f845684b839b1229fa599c8e116651a2e17896772b1615f42d0887521c24acc3458d9296670bcc1f4816122aa0dbc5998b75171213b45c142a986320aa4697835d07022ccc91350079a9e34443258643200d489e18c8391101e21343cf91b30fc248bc61444df89260e3418388c90d62137c19c51b3986a30949858ad285531e7c5c38a7f16f60aa45c45007a6fa4ad480383811666124c358847d1092053c59250c99c7e3a941768e2aa00f4df495a88d48913122421348cfa366233a4c0c75313013d0e0d9813694073d0c2b7896b2c1215444f1840f219e1aac501453b8b9214ec3a94f438d521b926f9c04908f606e46f9872c9667300c1839116964f231476082cb1e85230e284823a89e70fdc23042f591860bd458a8b3309e62c9a7c8c40f0b261bc27b1c97d1c0925567b19007059240a216fd0c912aa0b7c16d8f90a44b30346a290c1071614c2905c0a51dc945de8759640a2c32464a0790c099230e3464848e5865a2392606d2c11231230e4618c0ca28317c48a04da18e6e36828aac36b16b11a9e31386a698af1d7c8aa426381ba098a4ccc0e513310a862e882a091f7087c47d49e3843a278a1a1c34318ad31a639c8c6884db0854136495d871625725fcc3e917f135760f08d5c964710ac59150cb8b0a55ba650ce79194132463b78c9091cf1cec473497f843e25fa384c36f0e11262e2b7898a9b431d0c6d0493d864224f2217c38b085d184626282568c1f183c30887c8a0f730bc7484fe797122dfc27b8ae69ebb437483d46e78ad21b9a6a5cd5f1c6930be7f382711ed12cae6178b31166e13bc5954d459eba2462697cd451a9634ba837d4cb29a106ae5a881ab0352389a4c2d5691b7d22762d88b848eab16c459f4257897a095a270c98503790d4612382ad113a101212bc10d077213841a88d090906095c08685ff0bee028486f83350eaa0ab465c9177260a4584905963c8eab437c19a835109c234242418257299604341569177259a444c0ed90eb2c79198e0f092cc86a30284270810d0cc6120c09a812d06a1198e05084e104ae043486594cb09560ab41518233046a08fc12090a9258e1d521a8d06f088d095e27082571a12437c2418eef021a198c65c92bf260a342410791772c7a03943158ac9066a0c1c18283508cc7138412b90df095603e4adc810d088e172c4de91d307ce198a8e9c23d22260ab2684c0131a11262619a895b131207aa745c18f0379301686e840e84af301486f84e1021a028422380ab04ad301686f84e1021a02848e98257890604b48549045088e3a2c2e589bd169e019c1ea95cf180a507412b8334a3a7437cadc810d0036063c25591d3088e0f9c2e589bd048e2d3a854c135025a00aa837d1750156596c98295cf00560f549654c2fa0de13f42788c2e9e6f172c4de44e1821a0ee42704ee3858242a415f43a7874e3cda739c5cd2341138608692f7095624641d5c335071a0284124824710ae0c1446486b1023622c427093e3169e06fc024820f07552d467719029034e39ca57acaf516a1484e12484049cbf433c1564e5d93561f7227ac4f515cd10b613d8e5d04de10b472f51eb8b9a) (q (ReplayFast.packedGroup 6 0xd5c4008607011a0cd417e82a5047a4764aa38d09257e106c8bc940f212d106e152808d1a124afc155860724324db419a91d90e3224d44698cf90c1a011c20d8e45225a59042028472883702341558607243255042ed8319055643ea1abc2fd23b2551c1ab820501ae03fc06a841b030e42a220dc357040a03fc06a91d92a8e035c046833505fa08f420d8b57062e087c854441baa8e08f40468335040a03fc06a8381164a2344854435785fa08f4152808d066a2e8420d8d0905e6476415587250ef23ab45da955b02c23fdc13494f104ca17541ab840e976b011c67c8ac88837023417995470f721c9439c8ead062e33e4023955b08352e86046838924320dfc377823d2a8e426c67c93ed008e22448044b558b3a362a598c5d504d10d8657d83612d2a2be2597c48d08092bbe6ef901b07e2403a576c05117690bf612482fc91a70dfc8da89348e671ccca3a46ad8ada0f021f9c76d29962e847a242fd91aa348c1528fe307e60dfc37782fd23b2234a1f9c2fd08560a947f1921906320fcc2ed835d01d246ec50190c91ab64fb435681a71c3e529404695410556301c5778a658c2a55c2356ced113da3b021f9c2a5047a0c6415591bb1966280c35693ed07e20fbcabc83f306622d52469d18d0e3217dc2ff83b925ee1014223877b2cb619bc49a42fd847a0bf41f486ac8eab549473446ada17a023407486ad1966280c86480510afa57e47cd879705e621f419a86af100e150c7c642fda3b23f8c469860b0e261c642ed823d054a48641ae90bd011a0aac07486ad140615f486482fd20063e6c68e80bb14ca2c2473b8aec85fb432450191bb06fe023417e85db06ba0c641558c950eaa02ec59894a5165d2cc61ae8319055616745988331139e0704a63857109252cc6a298b308eab387c44e91f70ea9325618c808d055643ec30689cf236a0cd2469cfe32432348c1bf86ef06ba0c648dd93ed2af2325404695d11ab6234c7988d991c3e16746f08f0ea1372d5cae893e68aa7154c2495099acb6112a7f1c8d51a460e227cdc6ad19660144b264b59aab634e45ac44579f36115c7f14ef39de63d7a84bc6b9062d407e1c488d49db73b6c5b9500784f64e2a7f3c20523b206da7eec7190e2617dc4fb45b98b72112a7c1d5b90ae22ec46518a04872b2e6c1ca840e9e5f16248964f179c3242d41f7909a9e1b55e457b4ee39f1a42dc13f8ea49db70234797415980ca056274ad0af1d3e09fc7c34e6787de3a6a1f9cc950eaa22746c5861507e52d563b6835d011a0aac3aa9111113a442430a813f1012048c2568e1f06fa1c7436d85b10ed22d549518b7a9c3f472c5734af78eaa35ac44e861520aa17848fa48098ed239a21f9c59d2a9e20241f94305860a2bda609cedd02ae2bde1a681ea93ff58dc60985e3181d0d8e04682ab13fe0234155909886c30d8c1b8836115ed2e8e27d84f495272e8c5548145152508be2be822e9bc313ec0918a7e9bab1c643034db98b9e59926ccc08d05562a045c2945717153626a2685a29acb09fc7e24d258ac255649bb4d1d95ba2d8c8fb8b389a271dec1f24c9b9dba4bf41f34c8780a2379235bc59d0d6d30be10d806700552ede0c392088c5b18b47c14915976e2452612c93506a5247e2b482ab054a16b448f89829843472c5f54b53a3962fba570c0a908490d8e570836316a52f3638c871313aa0a6c78a4bb79a6e562c3598c2e96ef061c4b08f44894f36e46d9434d814e0d349e690a0823b2724253408d811a2edc08e492986d6366242ec24d23ba37fa21cc4390f151ebe70c8dc505ae377a395d2bf12691c8e01a937089b71ebc83a4209a8ca2dda099c8c51251047604684db04120474099812b1842217208ec11d1a49136e04691d8869f136c39582e3069d0476046817702391a2e64d8b011a262f32300cd932c963a1222bcdd52c963f720f3d1dd0546444ca844171854a596a08ec11d030e087c10e91d91269047664384810556131426081e702e2131c257845700920cbc15291d9023a180440091370d15047610483191a3a047439f87472702139c39182f5184934761bf838907161c6c08e497183ba076c68e411da5ce07ac5bb8971199a55e49f6811c990f0cbc22b8493038246ea0f3cc870902452422b8209055603fc0ed81e701aa24dc2278d2d8e821cdc7ed4d1d822a544a5bbcc950b622dda643d14908ae012410480ff01aa25c4b3e849288af023422b4c23895e4faa610c21d043e24d40c344578412115caa3848d02fd2f768ee824c88af023422b8bb78262348a5dac565114d2dfe5bf8f930aba3e525bfc55b0aae15547cb46f59bc2372416b8e1e88af05dc22b44f596fe13d45b744e3a60a45d413586f509c5115e262824908fe05f426384c1095e0c6419782a508ad2e76a7b91ba88af122c104914701fe235406391d906ba0e2487591bb055e0aac22b8a03a16a3e241768f0e88af16c45018b9d08ad280e5d28c8717ba2fac0a28a02973b280c2ce81c3038e2edc95c8c2296ef2ddc3aa445798362e745da84571841343e303936d1d4d137e2b884de99d315c49e048d395d22dcc4698b8699af3e2467490b2996738646e282ed1b5d32c61c4837f0dde574261acb6b16e62d6c5b8888d16d130a68a894bb1dc5309666b8d1d05aa32c25c1d2eb1fcd2cce8388f0d05ce3e1a501cb331852) (ReplayFast.packedGroup 6 0x23c89b454f89860fec04791370772111c8ec854f185a09047f185f7085615a41f485af054a1b9c60289612cb61c84576866912692bb604682ab01d2173c54e8451193233147a78fad1bce40ec6858aec998b0ec440c877d130a3c84a058f50930b1e2c13889851ba651847cc4c999b2e393471b8cc51ce9153e1208fe30772023c155821d043e153c00f818705161c4c8ec8447226e0d6c64c85cf19b20dfa7f1c08f1fc6551c10f8249061d3f8e2fb8569011e551c899808f071a058264cc4ab098632627cdc08f02c1394e1d381089c9f394c13f827d1c9d14560c3886f0a29394e7dd827b1ca53e0e01c827126c9222e2e5888a9c13087c9af80ab1c113dee01c8fa29edb14fc29a903f1fc9098e2a8896b04c527864f085b29ebb1ce418388ce9e8715bc4d386ba9e1b41e49f74f03934e1c8430449a78b92269a41cc0230026097c41c4ea7887a53ea480c90123b938c62b593729c4b06940844e21893a4c7a70fc56f2b6a53444f58bf687f301741fc8092911715c42218604842302840218211112a419a24cc05307da57e204bc851039a025c24c41df8ab650cc1f781de900b156c1f7805310111f8e3508f068f37222c9b5436981f62012061c0990fc61e6c44193ad01860da4b134dfb8aaa168490e90fe9bc702a46224285850a18826f0c76f0c9d119e0c3876d0b5a16d42334ddf9e063bca6dfc051101136e66f181be9b4b08d4151423384660ab24bcc9790669366638e8c9b0dd61ba44c64d93814235d64b582ac995b56b419a4c9b92de1c72421d1312749183e25f8c5288e300e49a588ae88ab2d7451688fd16c5102e99a92552c4d033e08380310af61df4421860f0f924ebc238840b019e1152601c36d06d60422430cc2518062182574c73f0e8e1c82393c7270559137612484dc95cf1dbc2b5870f0be6190449c913495c7070498292aa95bb1c9495795d094c308fc81a433b844a336c10d8f6c8213042453084c106762b9a397c9130c411376120814c86771cbc6568ae88213042464d418b83a649ba0b4c1f90d260cb49c74109897a2b7408484bf15d1042625493e515c5027e19687610d26185406581f70282143caab9159101e204c40587b1109a0734436816925e6027c26e8109067601b4037818a9a9b0cb46fd4d1d83ee01cc3b2832d2bbe4bfa656ccad097e2b9a656c51b1936131c53040f5aada204c3d2882d28c603d264dcae7192b0c9c2d84c078b965a12602d13702c12fae15e82bf00464f325dacbb51e9d1d3e0878f430e9d2f9613f8f54976b32b473a45cf8b9e44fa5d0d2af180910a62a5802508511bfe01d86ff247d2d662e5846e964b389471882731c4100fe01e803e9243552c4904af785ee2482511c20103f22aea4c2c5650ace40ea4b3d48d18f1257e98f8bdc92a315a449f95e49257117c23281e122e1234e20783070cd522be01c90c4901300cc457472b948a02cc5854699a9761f720acc4a102b1017e9a7805f04751806353896689b72c2451188fd1605115e039911088371dc42ff8ea687e7364c4c2827b1a990bf60e295be85a73eec88c906482c3092426d8187185a0bf409b833102c2106c26d82a505a60fcc56442d3811a342495f80f908560aac07495b91dde3ab411d90d323b23094246824316b2115c86382d321e636fca308f2289b70bf420d8161026e0cc426d87130c0233640d98d7501aa1234468460185fa04dc0b0841b0662136c15287190e2648641ae811f0632023407c954106fe130c2568d1323b20e5467c90d30222233c02394e51bfe1a6404682ab217618045f54699811a55041558be50c032a4c1c888090d32203a26dc2ab1dde0e241c090d319b206cc1528d751f06111c06a95cf2cb6300a239c111119d106e0b085d505f9058609b833105fa0aac0b0841b1002434c564441b86620c6404682ab2a8e4764152926d10021c6486987b9072a081466c80d701fe53fc71c89d51ef6092424684051bfe43c21cacd090e550c5e2b88b7682c3092418b872502c20a9418b841b026e0cc417e820501fe03548ec831905561b543628db9225211cc33683531fee0e545e284cb15ed11ce7ae9670872b19b41a98ff716b22d6a18bc41b02c208141ae9547054a224418b922106fa1cf47b5431782c20814152954706ba04dc18c82ab0daa1b143dc83951e19058609b841b098632c439282ab1d5a556c26d4137849204dc0c38c2d026e023417e82a5047a0c5c1ab8d09257e47640468d09066a0bcc215831901d2123446981611d5a45e480241618486115c239816105e21804ac548d3a3b255dc3dc873711a3120c49b46018c0209c46df94611ebd11ce22b895121e624aa09bc08d066a0bf411e831706ae0aac09b8cd92a8e30b4868821f1762326c90c8b4f1b4904de046833505fa0a9411e831706ae34241c4837f257e48642fb87130bfe1c643fa8137002e011c58f94d312ee30ccb1e8b2f08e50c5e11e835705fa02344688cd9066a551c8ec8c2d089e112c2a58025043e121c214929d062d234604682fd06ae08f4152833505e6551c46887251d5a1234224955b2cb6257a468c38906fe113c377804719f2426a2eac48d089d106e24682fc86af092417e808d0556551c8ec823d054a0cd41ab86071002106c1028cd901ae488407f80d5257e496ca078edd19361234a04441b8556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1504096832305510ddea4c909d05d2556a191c5410556028435292fd0af20b0a154c13121a60cd43428ac8842317e42f9876f0556028431787130e360df458f923306460aa44ea897d066a04c410182111be50aa666d8d4718a2271c154951726fe347a191d4991bfe52841088d4719060aa4138878a84231c4c4e789d50ef60cd40988c6882370aac0508600820317e42f9876f0af20dfc2c986f081a7025c2f985f906460ddc15380d30202441c08d82110e260f32108c5fd0c8615e419c89271a8e0aa463c91d515ea0dfc69d411b812e1dbc2f985f906460ddc32182a7055602843a0874d1392017c0a6811b08be23e4689405f8a12017a08dc2ab014217cc2fc89c90e9a1d0404b876f1b9a0aac05085f30bf227243a687410bfa190c04b8211295e119426881db03a6078405280e3011224ac01588ef023646da080c0970c921dbc2f985fd0bf20c8c0808377054e034c15580a1075e1d043a689c90bbe37fc2048e45084a38e46f14409814231e42608175011205e4041872d17590ebe2fe86430af248cc1d789d5079b2384a3243af9a8e0aa46418d172c5d0dde2fc82ab014217cc352838d0bfa1924321833919222a3c3768593029a44cc9ef9131288607842044101812e034c2f985f906461dbc2fe86490556028415386430202383c72286a5163e2a3c9ef86ed029a510cb204323855602844be8685115109462fc85f3055602841c68b210d4a360474441018bf217cc3b785fd0bb60aac0508b5b147a2e4c06581fd020226543f28bbd085e1bbc58f8322820317f408081bf02620c9c55341018bf217cc3b782ab01421c4c38d8b1f1ec6383a069cd0d0c92034c1538f55020205163c59032820339ecaae94b700ba1dbc13d8271204e3f54389910717f1034e68690330bfa2d6c1558a3d0c92176c1538b93019607f40809221179e44744059139100605140694101855628f45ad862f132a2c0473f8e3706ee24b4679857720fd034e0d0925b01a62ef442c81010fc905165c9824f220e49245e440d38dfa496c5de8251259214147eb40978bf217cc3b785fd0c920aac050862f07d22ca40b384c3054e190c25e8c0d029a02445d187130e362c7c1218a9d1a56343451183fd184e0ce434683af1cea3eb481d8f4f206e40bc10a857d00722cbc02a88750efa43841e6881727b650dc16b929301a6051404b87fe875f0ebc40d878118522cbc9ee8fb498533d6482b82ed05ae3bb42398ffc984f336c6a38d3119e632fa5d1c2ab02ce053425e85f3014217e43b784c30bfa1bc45d1870f1eda2a748138d0d0a820ff42478593037e1d3457a820f185253525d1c2ab02ce17e45d14c0d8c860a9c15581670c9208fc547920097471dbc15580a1029a0ff44c84b29891a2ca25a7cd011f192cbe2ab85a50b424dd43598e629653192415580a1098a130c1fb840116520934321822906692ca6245823d1cad2bb63428dea95d34ff422344f5821213d45d1912e924b076c0e981b88de30aac0508dcb0bfa3c0a23bc6f1124a11da573ce7b034e3ba2566d0f712fe52323dec35d234606fc08441e78ade019c2c883e5093e0f8c9a8821b0d921d4c2a886610cca494431587bc80c34774889806103cd0d4e1a990808ee72ca4613415382a60c3a2c7c7730b1d148629084f91599060e40c8823103643843cb8182930b438cb364915849613749bd47518d5e150a39fd053205a40a4380902a8dcf33ec9bd46b1a1ca4eaa337c56f15ce460a336c7510e761d243208c628aa7440c04d933686a70644336835289cf117c150846089bf0a5412643b1853256321abc3b1011e137c27391d923720d5a26fcae902c10d5e1ab808f09be0932273c08f09560ec4155888b011a02048ec8553090634248bb43b187721c942ff844706ae061c04782ab1116172c3028c2d23b212ac20283b10cde467497b8ff5082e044411e8651277e30bc016917909861bf404683e909ce2bf424c8d5f20f60b8c0108f5e89cf2b6c3928357011e093425586b10dda139c241847f0aa70a942a9466f811e0aac33786050b222d3a358c72506ae130c04683e909be0ee422382a52cb6126448a8d5e8a9f321c7d544df872a2ba4155930909560d5c35c808d09be45e48c093c10d6215c42498d09277d137e04781610a9e0a9404784df24011b8e359907a89bf023caa384df0625153e246891889bf0aac400940f12310e5604782a5226e153c1ab84c30e3212f4389808d055612ac126850909be1b8c2468b2f1d722eac66c81ed0dce44b44ea830d07291b9e2ed808d0556111c722828f0c1a591487d46e386ae1c642a784c3011e44dc15284df0e26093428495471a461b9c8dc86e289bf023c12682ab269e48045a784de8dc70aac39f8571077233a4371897f12691cfe75c8493051e1ac43a483128dcf1c4c38c808f049a142415282ab1116596c9008405225a275418689348dc715c4a67454f811e30121d8c3b106ae1b8a1d8cae91f350d5e2b4808f07621cfc38c818706ae0ee42fb844723b2551c0b08241054a44ccb2d91791819126669b8f4c86af0ec439c873f0eda1c6415585692782023c1ab91d92a8e09048bc831518190ec62b4808f055612f4120854f22424f042dd86e706ae0ffc1fd808d1c8a023c07483e92c8a1eb47988c991a160ec44c288231b7a3d443cb84988dcf) (ReplayFast.packedGroup 6 0x336a443c1f914c9215e42b8cce8bdf014401a85590afa0fc46c445bf8b7e17bc443885719b9221e140827f198517be6678c7504fa323a2dfcc831a7635f41c5838f0bde16fc2e182671a0917be6a3803b10c217bc44387d5277a333a2f7cd4710c2156421e838b0bde17ac37e862f178a4dec074838b071e333c22490f31b1a3412430c7f91aed215e13d8cfd1a811ffe13f83b78ace010486287d310420eda3fcc24b226e24523f6c76929b5002e00581268fcb10dc881476f87e2545a3a6cbd520c11d1e8ba965b2c3227f20f2c39f03c91bde028803507e2248c2f2944a8de31854149445d866236b44e74425814a26ac212436388560d8c04682ab25b9098e38d845c804b009413142298ac208a21d8c5d107611a8e2ac952082871cdc0a14699811e3e7a346cb3123e51a2e3a48f5c87f301141fc44dd8496137201fc3ad007d191e0e789708c5b1d1c6d040d9855603621a1c6f70685183e45590908c03131c63445798a723d922a4d11d211913562af84d48a0b0e2c69944e1830e13820a1c7430285128e2a48d7a88ef15bc81f445f86ce47ba210c4272416108211dc3350499058698084bf026e17fc06c85cd043a0584352823b055909467c488b71ef108ee19a84de82c303643b88137097a0584156933b0532103a0b0c5ff0b9a08743a087430dde258413391751972433c00d84a907c20a542c94137897a4cec30787712676173410e88e712a215fc2c186ef1fb65624246824912310366152847701b2117c04685cd04d2008c09b8161088a395a0b0c247026f48cc377965b0b9a4cec22f821d094604dc3b68f4502c208ec2b486010e961b0c2bf862d04a2139a11dd23308be1bbc7a285cd04d2006c99d8504826f128c22f85cd04d2006cb2d933b0af21804323936d047604dc1264647acb649ca300cc7718b915e690c85cd04d2006ca5d965b011a087426895470af215a462e960d0d464f4461d4579a676117c91981372a8e023490c84d109461734134801b0a0a1ae42bc91ea835706ac5a88e7d034a3baa2bcc1c11bd20932282c6ef0e32243c12644a3a432117c25185cd04d2029c04681610fc6141435c86ab072a1342282c45f0b9a09a406c808d1a12058428293ed12311416aa3831282c3117c99d81608947117c99d81612cb6173462e8c77243208742b486a524661bbc134801b29764cec04684a30a82596415c862d21ee470a251c569043a25d44f18b050b0e270a0abc9c912fa134206cc2050a0a03643f6923281b3128c06c808d0a0a4cec910820508be17342bc871318da07ac0ab839509a20a6458244a38a0a0364046933b040a17342bc8c6d06fa07ac65c89e109460a644ea4579840a173496c4505854a11de3038ca32cb615c422344718b9a4cec70e445f892e15bc2e6821d2782468499d8ca30e1e1c5422e89e30ef63b9415282692522122c574445da67624e4332829923d509d67218f3904ea562a0b2c1f906da560c0b24457808a1004049442f84061cb2208c5711aa510266ce8dd704e237121eecd151d3d0ebe22b919486cb1d943b58bec825704ac7c485591edd04ae2ad8567210d034e12390cf06ca0ebc313828f239214fc29a80d3025614d466484488257189c867828f055a14d429f85410a8a189c867845f23d2472414783dd0b1a0f643ee80df075e0d942c881e12266076c069864b067217f420480451d1a00ac049905b0256122c23f8987068a3512204c5350a7e189c86791c9051e0ebc1b2844701a701ac99f84090c0a034c3044409a25255e45178b3b0ff22dba0a2c1451ea90f363bb8f40875f189c3ee81d3246a189c1478e5e86cb189c29f965b0d310c8e2b7860285530fb49ed9389107d094622e90cf11b20d9478e801b1c4108a621b809b26ee10442e0843704fe11c427b8d24842320849914209859240720ccc05326a64caa0bdcd9d1cce3a8208dc11b09fe13e4583411b9e922fba080cead2ab5025e2fe80970bf2034c1e082a70c86004499f91150ede1924080824d044a2a3c66d890f19021c3c46a41018bfa025c2fc80d30782004c15392bf0c86005400885f30c920aac050823d0236040464882290646055c1f041018bfa17e41e08013257e046c3218015002244542f9876f05560284467817b07c204044be833509820844104819911c1084688a81bf03331c6c8dd4101833204044ea81be83331d340ee81d5037204020bdc4af095a0cd208dc6430bfa17e41e0801500261dbc10888cf04a205ec08d87470331094692d8c2510c24a220bdc5fd0bf20f0400a9115057a05ec34282510e26215a128c2ab014217e42f9897d1e8a0ce44938d3482f717f42fc83c1002a0af400891150be61dbc19a8251091605ec390837f0372076c86691c284a31c4c3878856842317f42fc83c1002a17cc3b782ab0142324458f83231ae231c20ccc5f90be61dbc2fe82ab014227244fb86a723d23a1c23b842681a7025c2fc85f30ede17f432482ab0142034c1538643047a091c108825106ba1c4c1bf8b1f071615e44fb897d066a1304154855121f237fc0cc42a982ee191a0ccc38b0a821dec0cc8e450c7e1a2a0cccf3310c20664571964084a317e42f9876f0bfa0aac37882a9132a3a24579905d07161bbc72282511a661dec79942a99bfe556c2c6857915b508462fc85f30ede084437881bf208a)) (q (ReplayFast.packedGroup 6 0xfac1e348bf8076157c9d343c98a22143c02983ed07911fd60528b2888bb11747de47f18c0e256478347a7811a0aacb398c8b15311c767bf8f768cdf333465c88e08cd356c48854629a5960ab22ecc62129be33922c5c1fd2b85161e04680a10112020c35e4509809e0f82279d0e71261136e02793d08997281c46c43bb8e36061c337429f8ac2475c862428981420ab44b58d6684af0a6c15642358a12230c2a8896b0bb1011e2458046838f08d43924185963e233a023c4c1008d04de592827904fe3ad2056cf191d8609fc7174047877a486405092210ee2241c2fb84430bfa148c0e781d103a6011c5f381370776132427983f70802095c0b0871306fe02b43fa829f134104de48392192442110ca9485fd0bb604dc49484bf19de12a472f84db23fe071c53b8ab114222aac554950101660614a9a828905da53e20e3c1232a02530c0c481c716be290405994f8808f241c2fe84430bb604dc9109219099612fc2468335008e0cd470583be808f24a47058047055a433c26d8455035622fc9f6862889971dc4483852303a6073c2fe9221243213241ff84b10802132c12b81610e260dfc156824d0b0e0a6c4ae43bf96260efc78982d520390efe16b87f0846b45bc38e4137826e0fa490c84bf120e17f425483bf046a0fe40b08061055908d63b8852303a2073c90c80a117ce17f422185f7077a488448182350e422c7c1bf829f18d60ae46ba429f963e27642c5829f12d60ae450242358e2608d21dfc771243202845f385fd0bee0efc1de812f29921bbc3d382490cd1241e3b8871d0dde1c94910837e8cd33b6418880230ccd04de09b8247091a395a314d6a705da3b3c1388e26826f1dc49108137046a0dfc377871d088648642fe82ad219e148c0e981cf0bee0ef405081612bd6161c2a88669151e24222c3c6291b4908d61de921901421dc4392841b125e532c1568523046a074c4c88da507f2058209bd21901421dc45d087250836532c32481370b0e241c1564ba187d248843b8837f0dde1c7432484bf121d2cc606993472d192cbe2008d0288bb394421e8fc4836f06dc22e4aed836e2bb24f0c1b713c12cb60db8c448cdf06dc3374513836e144a594c1b71bc516ce0db85b28e9f06dc3a74b21836e367a1b4c1b706d12c3e0db8f428b9f06dc2e74af1836e2e82574c1b71fb925460db895091a706dc4694acd836e344a182c1b706092a5e0db8eae952b06dc609491f836e247a547c1b717990d360db834c94e306dc8fe4a23836e46d24c0c1b7130114ee0db853a93fb06dc59049f9836e3e424fbc1b722e127ae0db8b0e93b306dc78a49d5836e29c24e9c1b71bd5050e0db8142939f06dc87c49c9836e42824e3c1b7229904560db8114930f06dc60f4983836e34b24b8c1b71fa525660db8fe0927f06dc4ea467f836e19fa49cc1b713ed24ce0db89d8925b06dc499492b836e2cb2300c1b70c01249e0db8bb88a5f06dc297491b836e256248ac1b71235243e0db8c52920b06dc4e948f9836e27e2031c1b700c523be0db89ea91cf06dc4e748e5836e24e246cc1b7127d22de0db89828f7f06dc3df431d836e0c72027c1b7009d1dee0db877a8f4306dc3d04339836e0ce235dc1b70d7519ae0db866a8ea706dc3a9474b836e1d2a3a2c1b70e891cf60db873c8ccf06dc333412f836e04ba31bc1b70c6d177e0db85de915306dc97340d7836e035a2bfc1b70afd14c60db85308a3306dc28c4507836e141a26cc1b709b1043e0db810e881f06dc20741eb836e07aa433c2710812337c7f54861950616745404117822e464a42bc08d055903d60fe8613019a03d431044d38e82134a399d5510b3a1cca3fcc1b71e8638123a6c55b1df11b9e85481be8d8f0c6c54a46bd836e080c48246b1836e387a348cff51ee500660db85690d8e1af42d687530032307a077c3e901dd139e965965b09cd17be04b86088b7f2b349a744778b9a061c9df859110ce029c2a88af11bed0c8e23b8322808f011c67c42dd85ba16fc7b4827f20f916fe13d82811f2d0b767238eb104fa3a42163c2db058e0b7475b417f810605fa216ce3d1a5e10b43a686908ab3023caa3447183ee463c95843af92ea267a1c7c57d0d610e36041808910dd0e2e1f890b2836f0e2c24581b68717360c66782ed036e1234654423ba4f2488a111c3af1b65078e4728a97158d077604b841083ab020c044802a836f21840ea82470446078c0ee81b71a8e310461e823b0ffe318211dd32f26b1088e0ea81dd036e4dfc1238c411892088c630932f05ae3192111c1dd03aa091c62081e31a8e4ddc3e9848f1042317cb088c6483c707540ee8247187107566948cdb0afa351c2ac81b703c607541c7823b011a320c1c5847126f618bc6678d0504461f343c083290b3d0e2e3fc823b011a1b9a1c3c55924fd08ee3fc838d153a39e40db838b0d0a0e020eecc830ff2336c6a3806b044a0e346bb81dd01d202342f786af047507766a387f9198e35dc9bd8cdb07e215f401a862f0ede248c2d080b710fa1f54a198cce836f1fe46bb85bf0bb6320c42b81b71a8e36ec66741b7836e34a41238c58836f0c642df85db070e0774641885702ea06da0eec3190ff216fc2ed88b71906215c46c81b783aa07740db88a891b3123c73c48b78b7e176c1c68c8310ae4cf2454cd3b1f4a04221c3c7f9070e) (q (ReplayFast.packedGroup 6 0xc7c25e8b1509720ac4533431f863e299c64a8b15097e2c62438c7312ae112ee25d83291631132e2ff85f7099521b6286834911dd18d654c86352ce5216639d87490ea63172423d1cb1709211623d83148b8b171447388c304991fde1938a768f331d942c5469f8e821a7c56644dd8d06137238bc74502ad1c1683b82ed1ec11a0e1248601891a122c72b44d3855602841c084d32855140628087992689163e4678a230ccd109e4b384d0860f163c333802304520452177c4f5166503460468685066a0c1c12482470cca087c06887150ade1c3c4c087b91216339c26840d18d0a0a94245823501a2596c22691292432333476d40d1846a3fdc12382ef01a2108e37791d906b10bbe342808d066a122c1238319046a0abc3398111056e3f9c90c844f2a82224457a82ee86873bf4780843f1c5108d633287170e361c441ae821f046a0d0c04687b908461a2421386ab0a1a122c227890b112230cc2e88f6a884f33fc26844238e2e0d0c3dc808d0cca51b438d842707fe123c3668249089e2244305848121d64fb4b228422884f0d0c332946d084e5044305837e884f0d0c38b87b90682023c38d835d19ce0fdc22788911ed50d0e38d80e706860dfa211cc9d021229e427a8c5486870d0438d848b089e22441ae842306861c6c2458891089e08d438b87110cca087cb2286830b8a25946c943438e36122c07386730682113c448835d0686108e2608f6a86870d041ae82af23fe55e4177c10914f2048c3fb82ee846b1c6c1a191bd04690d0e99c834106fa2b8c38b871b011a1ee49998343193a0424211848b089e224427a8b6f291e2dca211c71b10890d0e046871b0e2233fc54e42358cca087c344823512e61c1211ac4270c024ce41a0866505820074a3680230382108c3888717043e1a2411a850d06860a8c6e5857f19ea0ab2300c66528da0b0401181c109162c8c99c83410e2e0d740e985231ed5109e33282c1003a008c99c834115c621fc245946d0e2e1c4410f86890d0a25dc28688472596423c46184270a7e257430082ad0956225419a814c908f127c4e748458e2233fa419c32914dd209e573904a885f0b8442742659f16413c097c2e11e21039e299837d01ce45d433282c300460afca08968b0e2e1c446dc81d3025e1434469830d05460ab4419824b1bc104be332821f235e50542b9897681cf14cc332837d05860afc00e80230e2e1c44097830711a62bc407382650d120a22132c665043e37ba073c29d01ce483a114c29704c904be299866506fa0b0c00a82bf029e007401194110e2e1c44342821f085e08a42268573104e47b41868c11112a0994153812f049908a6299837d282219941618015003a087c2178685091644a4b228229209520ce245814c845339ec7aa904f0452410a413c665043e143418a896504ad039e30f80e6903f2f8c22f8bbe8f87469ca4c878785ce556a39ac71b0a651c164b282ac8cc30a2c00f896a8b1f0a64a7141bba30e5a440dd858683bb0774438452d83ba1f0a0e6c1dd039914860ee87348a230774436450d8e2e1c44207450b840606e423d81db0b0e4622281c6ef0a5912263b68d98830701442be818288d71bbca5e44318c9210c221ac059117110c6b198c5c883f2c7c4be833487d725bc7a24383846e37f2185c5b112a504e69b685692bca269c3a540498b960aac321804907fa3c341c4841102ce0fac09c81b51cad04e60c981b909064c141c04049855610440b385cb1b520fac202814d00ce0124153858e8093172c15584110272012405081671b5210140a6806726fa0c2c24e916b0912107c4ce430b8822172c09c83eb092504e615580a10822059c2e58da9080a05340338d4f08620fac1f485db090610d41c49231036a04e44c783d11c7207aa09cc78d036a047c033835d01420f9c22d852f03d60e04854813906164c14055838308d6472c5c491632b2d11ae3af87e11cd2148456843838706404490a8eaa886b172c21a44318822172c6d484051a9e53bc22d8431123610d6866838888630124217838887d715bcb0e43cf9462023453f411ba0d60aac08d854d079e2fbc5218b0716c22f3c059875f23f6031c06690d517ad0f3e83591ca8793198419c42458ad618dc2a841dd83ba10d41d683c9048a0fec0ee856b0b0a1b3426e85bc879311ac1e781dd1af20fac65583c90a150f3e2818d2b19a20fac1708caa8793449443b4245848a35621e3c273286509160ee850b0862352412295fb0a1909164228827078e240c1e781dd079235e4122848f192d0f261e483eb187d0f1e42288270792316c1e38845104e0f3c67882451af1143e2b787150bee1dec2a8450d87d632aa285c4811ad9121e05b810888d7077421ac48b1a9110c624581dc87d7123c0ee43c787d60f1c5fd41dd990a36140ee8d7f1ae6334421a8d6d0862216444282e911360b5c69e8d0710aa346221acd73087e211a1e7c5110a1e0f3a218c43f2bf9103613f943283bb10340ee8d85190a358c6a48563086110360ee8d85190a358c6b9850d0a1610d4235840c83bb361464284871a92077444544878f0e121c6b94503848e316a243c50d0a16584421d8487103e1c1442c8d3d2912140a3c3c6fd1ae6121e286850b2c2210ecabf446b90661e1c42c846b0a0635b40d38487195510c6218940308190f1e88283c69207) (ReplayFast.packedGroup 6 0xd748fd4a9994f20aac50980b324620c7a1e2c3c5126312f455343c592620f142548ab6926329e41558a13019a114425f8abf0eca26e418f9221158224c4409882d054e457a543d4a104e25262537d1cb1815299e1d381bf11c204221f7c3ef1e092906345942a932306fc4c84a31811e340a512c5650ac242da503c2e105b63bd2502c2e505c63b12133c5cd27c2099a4eac32706522b523c2c397239a1e124d5c3291615267644893411c891b1e19386c692ab0c9c53743138e822c6c4ea83128fbb08246e140418fba010401c8e928fbb2b7c7b743eb87d6366c6e0802f1c7510d63b68283081d05ae0b58434805726ac015899d0fb9116e17a895481a7038c22d80d307c927660e3838893833ab401ec3890e0900de01e8e3b006e3af24d0c57b070d163e2c791ba8a03172c2808608930f1afc3648986933b02a40f54991874e0c7a25bc3e3096e0f9a4bdc6a112f5263e1f880350abe1f6c870882110ea0ecc2f2962c8d3f1e4440c95f9016e0eca19dc76d23ba1a7c19d95f284f719cc6024275acb246a2137d58b04ea09bc13d8e6492ef3a247b0907313da3f7a382c48d1dea122c38249459dea25141708b5092e3308c1fc496b9dea54c417082cb1e7d065e0cb953892cf455c82747efa23e21da296c1832c210a4629687ef052125962a5853d0c091b0e38786c292a73c7472e494b929612340b3494b811e0aac243c6b1180902d605a8486925f008c41c82c28b7b15a42de491f87d252dca1d955c91e3181c35089590fc523b60d981b503d5237654e83351dd11fb6a3e8aa717a22f4c5e587ed02821a4c0b4880f0ce62134a79849291a714fc29b85bc90e71d2c2bf85bc904f1db447647d191e206fa3c2c7650ebe30da09bc137164a3b141388ed28d5b2b545f8807314b9199e0d3831e8cc7384c8f390ac8adb103c1a2866687df0fbc787455d891610367888f8b002f0bb485b400b87ee002c2b883c10022005c2068c890aba192c6ea455d959a127c19c88011301140604b8604881b122c205c48d11a9003623f8f848017002c0068f8a84db041c1d1809b0f0a310a006c91f0017002c24683f7125e011402e933f0a7a122c35684a9095a1cb4257800d063e091c11f8427104d00364a98d5a801715b4246847f07ee122c4a589651ab6432485e800b0aba194c380826d1f123b0446082e51eaa102c11e840d1e4e3e042be800c8817176cabc840b1e69103605584e3277109b6329827f05da36bc3318f0e80170e8c85e85db1f1a3c4c85a8e1911a63b8c08381a7081a3fcc2808ef105ce395c3e587d3214e41dc78d823d0016175c1a08fc700da09b2331c40d0fa2237443986631aa92596245847f091a3c2c7c282ed2155252e245848d1296254e21f90c89297122c2468d5a925f0fdc1fc84af0d591cb6102872c8d5b4cfc29a93468adb0fdc2b685850d5a16f400884ad263d247e24590b7091a33023d6c9830e2a18dc28741ab8f5a06aa216c42d1abe1eb2104c2e30411242e30395b91dde3b9a484c2ad048218922dec4dd0b79241e0198e16920741d4380907091df311c3a5400b8f3a1ea40d3843f0015234e2ed88ef066e234a477c11f0b861584138803911aa51fc14f87d30dfa1e749a1933491a742dc2e185611dc600e49ea916c9187076c8b940f7819603dc8b4924e9163252c4a04845ac4a4e123d3c5850c691d3e4c186030d871c54207469da782025c9e146638b3a2d6a31ac4dd1c6114ce1a083be8a0f20c438d84678c86192c4934429a6fa4ad21f5c03b006a01046c84311862223a46d343119b7a506c6d142f791c2036466641ab83560c7a10fcb79065a29ea0f8d15314f5063e85787032161063603184dd0632063c34280630556028434e823680c7087c18880630496063c18c8241031a551c3d9418d843e06341888063031e165434292212ce60c64244801f2a7e18543d3418d843e0c44031859506ba07c40c7876d2442176c62e8f57153259cc17b863880c707c40c786850eda0c643f195f312de267c67f8063049a08143b680fb010e01fc597874f031a26fc5764063854a0814031823f23b10c460f8818f06320c4210fc1f1031e0c6410f83118d0a1db418885b50d86119c3a9860486231a141f5421f86ba48840f88319031e44341be82ad01421db43508ebb018a0c4481a96a503a225c41838d5c83e348840c78319085217dc34285ff03e202844cb85bb050609042ed85fd0f1a16542d68b770a0e1834156862b0c6a44c41ae824b108a123410f8e031841087e1ae878d2ae107c621485ff0bee063c342831903e2265c1258cd9123d07c621485fd0bb6063c18c92210436087c00f953f2d4a2a640f896728853063c342876d0632326c476824b046e33642998429089514ce0c786850632122211bc0a10911063e18c8a9d2442063c1ae8884831f061c2999045037e44ec18a90a9031e4c2411b8eba862343648f088b122ea0c4418787490cc522168e591628a67495c39a86b8846f025c299872482a708dc0a944bb950e270225cc247180912d66a787f8863f12e418f85b116290c7e18f84c114cd0c7e18f84b516224f9425e8b0089730ca418f44b5863e12d419684bb14cd12d618f84b52b562c5225ac8850556289425c8b01063e12d468e8a66910b0c7c25a8a67065a1d940fc839909722c044898b168973)))) (q (q (ReplayFast.packedGroup 6 0x101426184bd05de0fa406c808d055603a42ed855923b209dc2a2858d2b720f4c2c88589185a24fc19e83152a8245e41f38361204a37942a7966326dd09de04782c323b2156404083b9080a12ac26182ef01b202345d58205084617fc2fb8277176e061c6e589610aa20d5c35c867118de120c56d834b11ba40b416c8ff88847023c1618081077210142558bab040a0e241618081011e0ee420284ab1756023c16182ab17623bbc10281d301020ee420284ab098612f417783e901b209348ce86910ade3ab4223841308462e0c498442384de34bc59586e309310f9e04682ab03c6329cb4a885285871364155857f0102023c202856f05de03644c1860726da20044b28959180e1814a6386bb0e2a1c6c86184a513e6127c29d830f07ce007421182c28aff122c26cc2ab0c0e0bbc3f48357218106ae0df81aa85df023c1778c0486ab0d647708bb685df122c177871b0556136460380d901a21c3c1aa8735010203a456d894912ed1366177871b030e1c3c38a8081011e17dc24584050ef6372a177c2ab0d610206124884709b2226c38a870f0afe19b490c8081011e47640c386811b96262c2fb82f705dd226e48c866d8fd2136626c82ab011e2ec46b444d98cda0aac4de90df0b92151c26c92b4908f211c15586071e6e31da423c3ff07f6023c8ec80d9011a1fa40409179091e3424a6584c30906583c875963d2b9e3914b228af5204d1fa604791d904ed160e2ef876d0e261dec2c182050fd24d1c8ec892a8fd31db4af9824b19b1177e3b687130ef6160c25685df23ba4d1c126874b08b2111c32045df8eda12b4389877b07ca004405085830ae20f042fe84350c560ab22c1c5830eda432c65045838bbe5014a1d858d127e160a355c8ed01f1177e2c28dc70499160e2c190de8b0b16142de45838e2a1c3c2ef849f067b1c5434486810e361c3c0c38980805b0234423833d005a127c3ac433d8b0616f2016c84701b21aac04687410e7200b490c91c10bee055cacb830a805b211c355802d1a064864a5b8d0d18f900b642386ab011a03a490c84d1092a413481e8ded067a1fa401695f0908f2d5c92b848f0d12216409947ed8fda0c7a3f4d04d206640f46f6803506791aae0468a9d0d561d6690c84d089df0cb45f844698bee495a1a5c08d153907ee44d807b034207ec5b88b8509f62aa203dc7e900f60c9c540407b80f62e2c234834b171911a6084922111390d2e1a584bf17090d2e0fd834a80f704245508b7d0fd22a0403d8b8527ca28ca03dc7e909de2e340c681fb16e22a045508b7d00f61e7c40784ed109a2e0423492f289df1fa454081fb16e21d64434881500f507ee44d8b8509de1d8c3f48a8103f62a845be93e5065a01ec5b1880f077222944c485952bad13be5c5889b170a1fa454084ef064e1e7a277c84706ba13bc5c08aa706de2e32553c76d0d0a4662277caa711362e143f484ef171a2aae0c685b0908f226c4234aa791362a9a554cc03232d226e44d8a33897a2d8a44dc7e915022a845be93e5097e2e2a3f4c4c10fd11a463488ee48fd32e1455487e9102621940468a332962226a554cb8507ae0d7455481bb18052aa60988aa79806211a550caa1095e2a02550c4a9170a12b41588b8a95330924903434b86962dc244dc4c717151f7e7c58e3f1e6a3e1c7c694250fbe226a1dfcdc30fba519a165c3bf18e60b2a544cad5196a2a0a24dd6370935160636686351fca160c2c0850c8cd325d43a5446988d243622d4c685221616a43344a798262142a16ec48b05b9240e481907689cb139419a447386621b5436888d508e62b22538d0631f6e37d4509c57d0e5107060e090d3092522ae46a876f836e46ea295c52b14e10a06701948282ff0a047124149829205fa0f2c0350edd00fe10a81e4806f00fc01b48278d0a209a114c0a30451216611a88aa81cf1cd407340638556018a320c64110b10ec632283b0869b076c1a640cf8746033a498cc93183123fe1fe8c2291b7061c6874579a6c232c21cac5410af106661cf819884ef1c6c1ca40c384ee030a29dc5470a7522a67458d0882cb0c9c0b2488d8bfe2ba220dc1870835214618c8b26869b073c1a645338a66246232fc8cf061a15b2165cf13203a0b2c1df43c98cbe0f223b2c2ab01421aec7b146378c6e5822370d34723ba0532363c0b5146a02ec514449b93fe2dca238c4f922450f163ae94e884bb01ccb5681cb08e107760ee8abb078a2b049228a7883bb24c40e1c3c51582097455e81c3142629e4279859d097e2afa0e1c3c51582097455e84bf157e16740e1831f23c6204444790bf14f1070e1f4825d157a12fc55f849b041a12a43dc8ab70e6e1cec4468ab501b611941e191dd03ba070a24dc3c511b62b020eec193283a22a4241847a83872afc349825d157a0f14560875b157240d43708a8903ba185442885110936202c0e18784878b29e412e8abd078a488418f9435101e22943638aa7097e12a455f8ab72c8a23fa363c4bd078b0f1418f8abb14f2186e1b891ca878b48840c685b115750d7e1af91ca84bb097455d85b106321d941558a1304ba2aec26e92fb239621a440a83c511b62b0430d86a10d8d236e1b98a788ecb097455d8abf2c8a56aa1e2caa115ea236c0c68ac084bb0aac50984dd078a2ad41538a890196097453c9107097e2afc3b28a9911c2) (ReplayFast.packedGroup 6 0x3ee41c1905e84ef238449495bb00f6111cac493fd29224c120aac1fb06ee24745ae4143804a028400e8247047a0ab48e98e732baa097c0a1832f069a0c14107827702aa1b9a1a6cedd04ed050e012814323a50a26aad90072931050e7398025055a0a64564834d02862412111c5b1172903be7608e2b1e1e27b476840258102023400e8319048e30148ec856f004a49b44b2880126da10a44ac873501a246044c586c12a82088c17b84f520e100961238c050ade551c11e808d004a1c6c2fb80d1030e31ac9ce401d803a4864012c247090d007600e80ef004a1dc498086d10bee260c0508dcb066a1aa437282ac81df1ac4012c01d01de011c2b894d119460f7c00e80ef008e15c4301802507d212fc4698eef2b72328cada83e9048e0a248e981db29ea0e241ac8aff1325009600e80ef008e15c477795b929a2328cada85db07720f7c835823d055a0a248e9802503b611541c483590cdd0f7e24689251acd0e1e2be83868707060c41f418b84de0fcc17887ef1a8503be00e81670142130425f818b2b7203bc1c1833507020e2422384a90906064410391b1025a04d4982892b0e6e1cec833893727fa029454b8848870700742608167097e062c07780f98712081c21640ef803a02842608167097e062c77788d5070603bc07c8d092c7903e600e84c102ce12fc0c58eef0952235405083832b7203e41f28628870712fc2608207236204d427088a9066a1ce45a2838281df50c40b3801d097e13040c595b90b7a33ac25483df085e23542ed906b08aa3424470848309c5007625f80ef0c0e15c40b3841b098208f42b7801c883703bc2b784b8872b486430340ef8c0e20049e087712432148c0e98288803b00740c5936d2442106c487835d0ee20c642ed926f0952073c1ca8d0901f20f9c19a837f126a03bc51191d30c1a12948fa8bd0872b12a49b6890f03a6091c156806112f203bc4ca90c8803b106c0c5869d0ae217349b69221121e1c4c1ae8771066a0dfc9f68edd048e0ab48d082991072007407c8acd01de265423284a517922f4498a8a3c803b062c20d890f0ee2124c00e84790b1d00769b688012442590400e8e4501de1fb20c5c5ff083648840508247047a0ab40b0818b0e92198419a839506fd062e12381610316359a20dc6b9299614ac20d8247049208f415681610b2615fe25480608a571dc446d857108623b1c910824702f6140eaad89ca888311048674469a15a198c9ba909487db06fc729431180ba2b3215fc3b902cd08de268800b28b5088e57d8af915e61ccc57e417b95b61bbc756401d803a03e4615415186320c44474871d05ca3afc1f68ebc80f7088c1238249066201ec23482370d0a0ab436281512996239c377908082a3488418c85db06ba0df449f82bf0c1a1984295857115de427416b949880f711a411b8685055a48843b680a10a82151c29c869b0dd22364306906f053218ac281807b2a123d4c0a8867080f7176c18c835d0a560684128817b23ea219c03d452ba3ea3082111c46924421a1405082ad0a5615042a38539132e23641258299098e06346f69597044514ae2348685014211ac7a282ad051608dc2c1876d0a061abc1d78b050cd614ac26386fd031a41348288ffb207a155c32a857b0cf6225c44c90e10f024f6c2d18fb1047e27d2295c2370d0a0284334846b8dd61ba44c6896e837704c40dd423788d60924342823688d71a142958b571e0e091c098818d0eda11ac9108331254a2b243d781b5044655e456e84ad13c114ae3428ce30e4a02843b7848888d31a143b680a10a0616a4321854f1e8a1ba4840409f8c76027a233cec11e0a3c3c4028dae84eb09d45c8846704ea080c197817703b2076c29591ba88cf09d4199873508cd10b60dc91db037d09d604b864b066609d4321892684eb05dc80f424593fa0e2200cc4dd048a00643668274803313741dd871b030e0062122c3ff091e092426e85bb010220c45fb8715014216bc2b5857f11ca1b0c31b824513c611a426281ab085a59122bfc4dd0b7602045fb82ad014225ca214c71b0c12171c38d8d21085104e62b494c70271156617390268a9f17e42f9897d127d14ee0fc8c67271913ae9bb94332165136629b85470b96423a265c0a102de05e404480830e7a21bc4e28914894b10ac3c1442f9bfe12940ba959d02fa10bca5b44a589d652dc42783571bfe0fa416d82e113660bbcace43e7abfe05d407c4361922a22521abc3e7089e0f9c4488dff048e0d8442784a506ae52dc07484cb05c60b6c9b389b30d7e1b2457844a587ce37fc12394b701d2008c42784a52252132c17182db05924d9c4d98253202d12966ff8247094a0f9c07485f11122132a1b0cdff048e12fc1b043e781d203641f3842b0997213c09589b121e6279a1f3cdff048e12941b082a5109e52dc155936d29fe259458783e6894b0aacb0787490e76189c31184a50f720d5c4cf856f12b211bc30181870995129622784a4864324ec19088f4894b52dc046889108470c9c0ee4361909e0d5ca5b82ab06c248645d8890b07cf0b8c9b3436186ae486422783610556126c6654361889e02346ff889103ba091c19694b686af52dc1a5808d07d21344b238dfe82cf02040b3433da16e1d5c13f88c885df225445c851308890b0e2b0956284ef0cbc19884d08103020404782c30772)) (q (ReplayFast.packedGroup 6 0x3dbc1708efa809f013c7c58dc51d82157c7df81630dbd013e4288859140d00fe819903d1eaa174c7d8402b8d9a00ac262964480571b3400c840307f60ffc1f4856b009e09246f69033207a00d42af8053076600ac40c90430b8201a481388591ff609048708fb1056600fa034d03322fe3d52027c249209d00ae1ff9033006a0e742f88fd507d21b342b5855f107e206440e8481209239ec10b80c30216409c42c8ffa803b14ec8f28053003900963ae84f90a3900763af95d7261605a4349855726ea15ec33a88750f021df43e486dd102e185c29040158e8611649d188f8801b003404b8025003a003400a816704ea08f4321864b0056134401ec3350702288c76e402b803a00349188388804b12b4006801d0c860aac050854f0712005426e86d1048e0fac0db86af0c5e009409689e5048620ea012c00d002a059c13a801d0c860aac050854f071248c43c6864b0702239c37986c517fa1be4368833106ba08f426e831913a6047c0da8135005610bc7a58f0d004a3914836402b82b21424027802a804b2a4c1c8880f0f62488c236401d802a003412384dd003a5264aad82e905ce427424791a6803b176c00684dd0c8600540b38071048e09d400e85f50bf60094155803d24621e3408095bb085608f431783eb00d201d2080d5bb0db60c645b38df108e657d2034c00d002a00741539100803b01c401e800d054e190c3258d4f26fa00740348101257e008c4678ac882030d4c46a406980e200349be8d4f003a091c00a84dd06ee0bcc00a800d09ba01c49be8d4f003a090c0b3823d048e18bcadd8df920e633dc7dc403d801a025c123800d002a1374080803d001a09d415380691a124afa034c00d002a059c0348247047a1374835862f07d63914223807516b501a6123800d002a059c13a82ab054e596c083906b07d6172c8ff823d09ba18bc18c85db00d259dc03a8b5b02122d9c2fd84fd004a2d8436d8df120d612fc19a95f505e6062a083c00d048e005426e8100807b091c006801502ce09d4153823d09ba18bc01e965b07d6041caad8d3914020422083d06b1dea01a4b3b80750212048c53b407584de0bc4a8b8d4280d334bc60c403d9d5a003400a82751dea3914223831f0246077200ac00d00d2025c00a803c80d3003404b8ead002b0034321848d002a1b44455401580d2003491880710822091c13a847f091613442b8848d124a584c0df835d05561e3423d82a701420c6400a85f5023a0f0c03a8cb30f1a0e44a298813105a041c9018a5100e62b0a083ca8b146e34745cf407584460e44a29881312222f5a00ac069001a01c42b8848d037e192c9e18609078232243a98015148101c604b800c80d3003404b800d129615c415386430c960aac05084dd037e0ee46a7937d147218244d383ab0ea60fdc23d8925047a091c03485c513e1009600686430c960aac050841f0671007600682ab014219fc95a400d801a059c0128571014208f403893c10c0a0ab431288c3004a00340b3857100e24f0411e860500ea0ab431281db003a559c38c837f126a288c385407580e200740068167004a01d49b68491062e043203ac00d02ce15c403893c114cd01c615f800c803b00340b380250ae2328ca6886b11296235411e82ad054624941c4400d803a122c006401d848e08f400e800d0032526424791a70da220c43c3401d87d6009400680190d621cd438d89291d1216dc095834c801b0094156828b047a091c0a18277020e00341ac8f8c801b00340128143003a0ab413b81070516092411e8319051201d47308f351fde3e74176944100a201c48ca407585120034012801d055a0a2c124823d024e3c9c7c48e3f288201442be93b3005e02647b787db11161e542468f8100ea3b041d081210459049e156828b06320bb48ca82711ca23a84a2081271c550a260068025003a050c1568277020e091c18c8409232900360128143055a09dc08391d3051608f4123800d06b20bb41448dcf1b5e375c0888d9d0c5a149c02580551c0e0f8c47588f886b33f1c70c8ff300a2149c75241078682041c65c80230d150a260068277004a0ab4124823d02860d742ed82ed05123f0c76581111ca21a2c08391d31f3a09c422a83f1091a3ef2144c00d04ee0094156814300a20a24145824914060444750868b0a4e041c7f74289804a0ab414593b30fb62084028800d00661d34176887704ee01c4136d0c9024f12347494071804a0ab414581430a4e01c4088848d0d16346c083c299127e4fda038c0250142007477d8ed10ae217344ed82991ce6328c38b893e801b0094156828b049208f41238f8d1e4e3e246e2821500a24ecc3ed90e10f52208443a800d100e19dc43b8f6f08fe222c2468f851f0e38fc7c090bd04da3b02006cdc5293201cc038848d1c7e3e1c76081a7024e041c0064277804a0ab41458249047a091c8dd848d11ee1ebc020812b202a09dc1ac82d715de0a221accfc7216a44646dd4289a0363e9c80c81832bdd09de09594991f1a3c9c7c3852d1f11050e205814282ab421c7de93b31c01050e01281430492090c11e824706320fac0aa827711c20a242f88e4506d60d3213bc1fb04ee0ddc5ae80f5145909de5178b5b00522da20aac15502ee23520aac42b003a00940a1824707d60924121823d0632176c3c68155051209dc1a6cdf920e6) (q (ReplayFast.packedGroup 6 0x1fe463c838903550bd60de84dd0c961a9c24e861f05560174b0080a10c6e124a168c1bd05560ff42578894848b0ff4207849f062106f600684dd049a06f48ee849f0b221ed426e861f012e0aac050800d054e192c1688339220e4d3c2fd85710ade1fe4249859128de187c1558313048a04c416f95bb2aba23846af42dfaab633bc24c42459d5a140a0dec64b001a0fdc0a682a7269e0c340de82ab01420f4c0e089a70ade1d0404b937d0c3e00341229161222e0b7c25e82f4837b0704186800d0c3e1d041fb814d054e4d3c04b937d17fa0d6cb0981d303c206f458d838086b7025c0e0830d055602841e989a70ade003402490de861b00341fb814d054e4d3c30f9107012e07049be840f061a10742b7845b2c26076c1ad942b22c1116e04b81c1001a0124860441d801a0fdc0a682a7269e187c207830d220e025c0e0937d07a60aac05086090b96584c0ed81d306b612f420e846b06b60e2457f845a88d70e040de4355801a14d42b886e084cf12a45f040f78f1a12ec0f180f7141907062fa85fb05560284324864b0c860ee4006846b029a099c29881c10d4a0ff47a541c18bf617f42fa83b90c92190c32582ab0142130c493826708d60704006814d0116021433588cf10de008c9ec83fd06a9070629882ab01420e041a28b1f0381099e00683b908d6053404580850bea17ec15580a10986192c32185fd124e0a9c79d82670aa211b488084d288db1454236426788e617d42fd82ab01421924261846b001a3cec32586430bfa249c15385930e8211e4133850508d911e632184730c9211ac2c9874107720a9c2fe9101285511ce235800d07720ff40a6446d87024892235c5fb0c92130c32586430bfa249c1dc82a7001a08fc202920105a21644688897f09a64302168c591001a190c32582a70b7d0b1e4b582c71dd20b9c1688f3c88c70af4285818c85871594161442dacb63fba214c3ad04e910861f88154883f1e2c0aa42fb834e42ba144ce3f1f1610fc7c341e9875a10bc7d793131f123d547bc86b31341057e86284eb11e5030e0aa959b01850156046912903ba044c0fc82ab17a2055402a8bc9219e2e4c53289210aaa057c23184b3083e51f41ac415fa3962f3a02ac08d03ba07e41558bd1239a2044447880b2272204c41687690c2655c431e82a51726480c8a9857b00aa2f3c15881e880ab015404681dd01d212fc5e994fb02be0bea089c28904960ddc144802b225245141ac808d22520a24210824b2a8e090421387b32396044a210c24b23b20834abb84db0496106ea41802b1c050a26144912902aa10bc20d83f31ad50e2e1c58e1687e70fcc083441b8d3203ec07e84a1054a35ac7b5893319990a2620d9129051212a4231435981d23d5473d904f208609fc46b4289841a10bc210842f2262023463c955d204e247c9f580fb0a7e12840f5828906b110862598b2127d6476220dc42f0836091c10691d92a8e12a44f5441f848e55da20dd12902aa091c9c58d6b04860fce1f88cd487bf0c9c54243cd84be2bc21e4c70906de47e21dac03507690f06a4687e309a10eeeaa5863887573e3c720843d1ee10e768e58ad2870727845784377805630121acc08d03ba0aac5b981fb12260e6a1a6c48b02b10c5e8a2802b2abd0c1604684d6859f2504458894685930fec25883cc857b04c40c6418f8e0e063a144cc6d2af109ee1218d9c845304449f68341036a08a418282bc84ef15547c54275891a0552138c4851f0909be322864d0ad9055615990891ede3a4c9bb87cb21c20a24843815520be0b6c17382e9059e40cc77d908b201e1994869940d05e609d47de415584e23fa47b781551df60b54176900f211608d49fb41559ede055481982e305920c5c137908a82ab0d341238155055a09ec13b4155851209c40aa8fe886a735bc40788a50d690d361388fe90c5e0a9cb2d82b32112420c2e08f6f1d2644a46ab415585160a540aa42b3801a40cc159831784e23fa47b782db0592417c1a0900e85673dbc006903304e23fa491982a705b60b8c82f849721150a267b7802b21160924144427184e2422400690331ede0c5c24782712112003415943219b8e433c480431785c6422a185c46b1e890c0e040861085e3123c533427184e23dbc13985611d2601049eb42bfa6663012159cf6f1df60b848194275a75609d2138ce9304e209dc77d80991ede09cc2ed93770fa61e747b78039210a224487a4277891e422a138c3371ede09cc1388efb04ee403c15992a505e60c0c7de82471c0231ec3e590e12756092484342b39ede0a26171903284ef0b5c7b74275848e3802138c2ed1edd09bea08900e84870034123822d9b8a09fc70b42238e06472a10bcdb32a9a244c6c541b183623d6a0c5c27f13de059e17082c91dbd05662468143801a395a096c2ed1dd1049e5f68b0b0c362d9208ed2b507922fda085c83306562552032c8ed00ca42a2083ce171b8a09fc6ce410186420c2a061d3131ea901d6247813280e336ac16a8ddc805700648de802b0b021374038848f0ad6122c4ce899080e300ac31a85450d9a234c2a087a7091615ac1dd848f090201c48478ee5242e1082038c8d300e22b84875842080e344a44c8402b87fe00ac00c889080d3312c70b404f898a0772015c48f00561144366801908060fec1ff83e90ad60924120803f009e) (ReplayFast.packedGroup 6 0x44a42248b3b03ba0234517921101e5060600f81bd075a060c0c095792cb644a4224885703b9060600f81bd075a15bc0c088e122024f020c0c1bd075a11bc38d854b1215013e01580f7035e013c0068983049a0604470850708de171c35d41818ade125c23b404f803e03dc0de83ad0302060cabc965b225211240274181805606bc00f80f700560604006856f049a164448081e70cca21644f188e08303007c07b81bd075a00ac9c58d9d1c7e159c0c18ea32af23334b2d912908921b7c3d58051046a0c8472840f7837a0eb4015938b242a38fa00fc1d50d5e0a2c0de8e3f0ace0eb40208183003e3a6c0c08ea1264a22b443a8d9d21c208fc9ed8e50803f075471f82a504da06ac73d81c103aa0a2c152826d035639ec6ce801f037a38fc2b38183075a3a849c5824d09be019c2c8829b1cc212dc86780f71d4655e42e183c7101226143e540f78b2238fc2e588b70ade03da0d5c6af0355075614581bd1c7e159c0c183ad03aa0a941368d9d056e0034124823d1d463a849c58e511b7e0b464c793b2856f075471f8e7b038239ec152826d037a0eb49c5824d0462383c2628a9c84db38fc123805d2c02084615b8e7a83ab0a2c0de83ad03aa060421781af048e39ec06fc0dd01bd06be0de83ad085e3a6c71f8041030606bc6ce4181830238fa0eace3f03aa0606015824903023a920eac3e91d3606f41d68e3f080a08fc72893db04221f6a0c1c1d503060cac73d4183848e06f41d6824927163674750800d1d4638fc2b3804103aa1abc0ad823d1ca2060c19a857d19da0bcc39485e519ed07560ea82471cf609b471f848f056f0b84715426d83aa04f6123813c83ab367471f81ab1cf6058c71582e304d9070601580f6835709240de8d9d006a0eb49c581d51c564324750800d1c7e07046668fa3035507060068ea31c7e06f474f82d50872070473641d583aa09b62478ea483ab38fc33981cd839a0ba474441cd801a38fc0de83ad11224c4c0a69578838308d49fb9578837b3a4c245826c835708f4728414d9c7e3a940a6818185c639ea0b2c03f0c0d053611488f68297120ca0e412781d606e40c081cc81c7034ca8540df99de13043db40dd803e146c06f80dd0652049a06ece0f0a3633bc6ec8231063236c40a580dd056e0ca48a140dd8e1a161c06e81d481a7034c15380df86522e5a069c0df01a60d946778319019637640fe89b901c601ac86b87a310c620441cb835d037622ec58340e381be034c1b28dd901960c646778e0f029626e438689aa81bf0aac1948a4481a71304677409789fe3aa202fc23122650126011963c807f192401f804901a6187cb46864b012e0704786805f0822587a04bc03f0092034c30f846501c6037c0e981db05560284b46862f012e10ac2fe8443295e104c2178155025601041d9881b0f0208fc234896d0a99025e325803f0092034cb46861f1e1a025c02fc0d325960aac05084d90c3e17e43768b1f00bd025e02480d30c3e192c01f82ab0142136400686090ade052201fc00d01a6012430f846503c20aac05084d92d1a114404b842b0bf6110c899842f007e070470784c71c15025e04b8049001a034c30f846501c6037c15580a109b25a340b28609082215bc0a6804311f60efa0b2c00d02ca15bc72b416581a6012415580a109b2182209ece7b023338fc07bc2e31d49012608c80f7055606ac918800d027a29e40b2834d02aa1374317823f037a3434722818d009259e48a09154837b108c8c8417bab2e46120b2c34d00d6510c2528bcf179228f43b587c4827b48c407b834d09ba034c15580a1001a17ec2fa81c10c96190c11f8a792886055c4fc963c8233003408c85f90ade046e1c490de823303dc11f8119069a010426e812b02aa06ac035800d02f639141d9831f1032438408d81dd02ca0c9c09f813d209a08bc7d8411b812213045ad861b179d046607b834d0082055426e81ab01a60aac050800d085617ec2fe85f50382111c3fa864b0c8608fc9ec963d13f21a944be811903d20f74acb811b09822e9a0d5c0d309ba0d3421740f781ee034c26e81951bfe00344fa848b05ca3c5a0cace1504ea0fbc6d740f7869a03da0bdc5cb0bdd03de324800d029a034c15585db080a192c32180f70bf617f42fa95bb029219cc4938765097e131c36d878d116a2d4a0a4ce57077e437c088865e823317f449340f781a6101432582a702aa00340a682ab0c5e0fac07b815b0232265409881bb040648340a48c8082333a6c6ce8ea10f361a8a07bc64305560284006811901ee39ec6778e0b0d4208e43fc40f78c86034c155862f001a265407b8f551bda40f40ef8ce1016e253207bc2ab0142003407b41198c860aac050800d1d4241344ca80f799de063470586a10969034e069800d0232034c0068dc701ee192412640f7812e034ca1d8d4f08564fac29f82ab00d600348988971095e12a42569443054e4f64223840701ee565c0a2411987fa0fdc0a68dc709564672069c1bd047e06f4155805d2c020ff430f8097001a192c1539107048a17241a681ab06aa0f9406986090a82435437d811909260654493874102f606fc2b6813282f74d840bd88e1128a04220cac895032a245208cc47d02320d820d5c2d1037a1374353800d291a187c32582450e820aac02e9601012e028417a961301be07547228447124a))))) (q (q (q (ReplayFast.packedGroup 6 0x38c1ab8a872c924d1a0d2c1ab055607ec15281bd2cb6007c66a81a5048e301411e82430ae604f40aa912903c9069615581fb011a06920dec2ab2af207ea0d5c2ab03f602342b48249034b27546524187830e0c2a0afc63f0d1a32f4947414583fa0eea097c16f0b0d040e7a38e7104fe4082076c341060d02ae055927481d7071c4e04079807200bc6e2400789ba001a01dc18f1205001e153803f000e42cc03c80eb0076001c7c4803f216618bc6ab804e81d700fc00390b3087e3a8203cc007215900ee2e085c3085a428a003c2a7009e01e4075843f0856001c097803f0b2a046401d9579115e1f343c0814502a903ae003804f025e00fc08c803b2af222bc3e7888302aa01e431790ff0bda3fb4380848b1fe5034e24581548077596c003812f0c5e00fc08c8079009e09fc45787cf11061f940aa803b1c22077c849803f0896002a003c03f0b2a00ec003815501a60944005844b0b2a00ec0698251000e05546e2800b085609d4760804f005e0a9c03c803f023218bcb2d88c12af2211479a40d3807e0a2400382751d82013c01d8dc5005e0a9c03c803f023218bc069815f10ea21f443c8825110643fc79a823d2cb63c9c7c0821500a2248c67b93170e3e0e8404d85c1056a003c07680eb027e1864081829081a70604003c00706ba165401d8dc5009e01e401f81190c5e0eb4b1c83f1107e0794740881910363c9c79a88250f0208f49ba85a10b4a20d47aa8f790a5215d435784491f02034c033809b056a0b2422894ef14dd001e027803b1b8a00bc03c803f0c5e3334003963907e2135429489ba800f16547b0804f03563b040d2803f199a00ec6e2802f054e01e408c862f02aa001c128800b085621142a9814d829a3cd2003c1551ec2013c0d58ec1034a00fc666803b1b8a00bc03c81190c5e06f47aa800702c621142a9871f1e6a3e0441a8f26837b00fc08c862f02be21e444188cd007e333403c862f051217b20d5c03f051209d401f8ccd0076371403c81190c5e0fc441f881d110623342f6415f847a58b47934079807e3e2c01f8079209e06ac0aa848b037901e601f81ab00f209d4788824702be385a03cc03f0356091c70b855b047a3f1403c82751e2106f617190b6835f0fc41238e16835700fc0978f8a83070c6408f826482bf0fc40aa80178916005a03cc03f006218bc170871f19ee0bb4827815b05e64ccc85b40078856013c01f862f000e058c7aa80f30016077c81e4007809e00bc0af887b0f521e5403c8001000e4ea20afc42b007e0464317937502be002c7bc415f85c2060a0a2c62f0076002c234412f809e1ffc26e812f007600fc8598f111c2e0fc4170904f028a08f45098fc4825f137409783ad007600fc027815f0346123c85b40d3807e371cb0280d282bf123c84e414580760a9c01f862f009e55e466a822d04fe596c11e8fc5214a0792097c04f007200ec01f862f09ba051411e812f034642cc70b8fc50afa07945f480b70e5104be1d6803f09ba159c01d812f009d05161d6803f09ba159c01d804f028a04be1f9812e828b00fc0d182e3209d04be45787d3104258446ed403b89ba091c01d41198ab609da07bc12f1f1500ee0c0803f009e0eb401d80f32b36051201dc2a701ee0eb4217803f07d258ec32787772c060aac01d95792cb608fc8948449084e132c2578b308077046401f804f00760a9c317815f1f16462c79a965b2015057e3c58119807e0eb444840f7807e18bc02780f70232057c1d695612c72590c9cc87cd0f0258b411f845c82bf03dc01f815f0307259c825415f82aa00fc67a840109163814069411981ee0a9c01f804f2af203ccb2d90a504ea057c83440f7807e0a9c317804f023203dc66a823f027a15f44dd81818c0205520afc03f04fe04ba09ecd651e4d03de01f862f01ee3e248598d570b82596c85140f7827a156c01c93bd0f9e1f3444187812c5a168429485eb01ed04f67c5855502be22043c0962d0279057e7c59103029b596c7c04119807e18bc0279579029a00e47c481191e6905360a68f351fe23fbc2ad93bd26c6355a0a6c1191f12453c859411982323e2c6fd857d027b08fc79341198ab622bc3e787cd11061e0487f962d01ef08fc7e240f397ca413a027ce3f01e236740278ea5048e123c10840f1809e3a9400f862f037a38fc2b383ad0082060c03580f301e200ac7288ea127161c7a079c04f1d4a01ac07b40f181e2013c752801f007e06f41d69579005620d4750912919d903c60278ea500d6007c01f862f037a38fc2b383ad0082060c40c8823103620943cb87d50f024314abc802b1d424e2c38f85a50b4201e472886af047a14a42ba8005009620d473d8e9d2252112406982b503ba1144a77404f803e00fc0de8e3f075a0104339804f1b3a0b8c17490c911ee39ec74481110d1603c441187d5029a09bcabc815e81e338fc00f803f037a0eb44488840809f19cc09e401f809e39ec12380f1009e39ec00f8ea51c7e06f41d6938b039a4322078c04f049239ea027c01f0231005600a8244803f06f41d6801f009e10ac6038e44803f007c215804f830206f43c58e3e803f06f41d68891030207ec027824b1d463a84319801f00d603cc73085c3037a0eb40208e3f03062cec0ee808d145e032c9898439053e03c42ce86fd16de133424d40f3830606f41d6824f2cb6) (ReplayFast.packedGroup 6 0x15cc244872d1381015602a82ab049600b4047967f0fe2002c0438095011a08fc00982f701c622446b580eb12f602a4016824b2b664c2475640eb83ba2dbc8b395e281c7015417b82ab049600b4047967f0fe2002c18b823f011a1a648948359291a467a02ac2ab049600b4047967f0fe20154005889080ab0d74047860100aa05c47b58095897e00b6035809501d6038c016803881c70aac1ca402d811e0254152802d01d6044c0af959b01c5044e17b957906ba596c089415f811a224445081c281d701ac01c808f012a00b4125835700ba456c04a802d24320aacadc844e81c70aac0fd802d0496025407482a5243206f47ac8e7f206e159c87988d71faa596c8234095811e023407184d1047e5234016809502bd038e11f834b011e02344e1405bac921342016c05b0356038c0468a9d011a0114047802d09a211fc1a6848b04960f0411b8843299a08e422583bd082a105c15d405b83560114047808d05561de40e6848b069a1344a46848d0436016c39680ea839b0d2c07141aba43212343e889c081c7038c0d5806b0072025490c81a5037b16742cd82a5011a0aac0748861168207e430a8f551cf655b42ed8b8f06b243ccb2d8fd48357092c82640958496004c0d28b55209900e604a83ad00720114047827501fa01fc0d587050efe24a20d5c039011e025411f8247075a09d4125808d06ba06ac35781bd1c16092c3d986a103b24c9c3b681c18c1627020dec2ab003e06947aa904d1ef63ec20d5c039011e08fc123808d19de069453b8b651daa2d7ca46893d168500e60d5800d1b8a0a9401c41ab9bda02542148daf02970b846e240398556007c70b80e9007209fc9bb87d30f3a4edc708965b1bae3e0c21f8e12812b06ac04a815f029605520d5c09502be0234152827b1bda382c1a585bb2401069615581ab003d057e155808f003e091c0af81a5035703cc06c9596834b0234705415f811e0a940d2835d048e004c046830502be176c06141a5811e091c009808d054a0bdc1828b4314ee2ce406185db1ced057e53b8887167102f670b827d1b8902560aa8095017a052e90a8dc4817b041c06c8408812b023c02082470496052c0aa808d055608fc04a8f271f123d5467786af070e10ac4788fce812b0aac00f81550346057c03f8087054a092c09582ab003e091c07e80fb02aa02340748e570fba1efc47d81a1012a255c90a80bd1c8a596c1ee415f810e023c11f8247011a0aac0af87f719de253cb5287b30d0a4fdc69f8b592af1057e155801f048e092c8268fb1209e036441895970d5e3dea0a5c013011a0aac0a5824b011e091c00f82f714ee08fc86f87f7291a19cc7aa904d1f6207e43b48b5f21da3dea0a5cdf90296371401582e91c31052e6e28df9029608f416d8dec8297008c0af824d001a385c0aa814b1b89057e011815505e603a401a815f1f86014403b879121c24acc2929461034a413416d8f88834b004c074800d216617946278f8882bf00d417980e901ee0934793800d1f8a052e13e92148047055417980e92ab637e4839803500463ee407bd43d2755008e11e955b204e05540468f610046020406c88e10fed008e83a81a3009d004e15581fb0026023401181a501ee0364acb818d00fe0bdc0438bb119a60da4adc80e30b4e0d74047824b069a51bc2178c2081ef052c15581fb054a16e2011c14b08560aac0fd801305ee007c11f824b034a0a9407186af004655e466a80f3027a0464b2d857d0892167c1d6887904ea220c07b827f1f0217042f486fd0711008e15581fb05ee0e2406c814b00460aac0fd801305ee03f412581a501c61c6c9378f0707ba245c141414b81c612fc0a58023055607ec00982f706ba023c0719361184206f43b686070ee63a520a5c2ab03f60694046814b01b2181c031959682970aac0fd801305ee007c047823f034a0a94071808d2af203cc0d58c4d06825a94b394023855607ec00982f700fe03ec12581a501c60234011814b137e12b413a852f075a23c40d5414b855607ec009802305ee092c0d282a501c626fc20c85b908de25bc0a5402382be008c15581fb00260bdc1ae808f00fe092c0d282a501c64d844b7899f0b7212b4465834d18420f84217415f80460aac0fd801305ee0d7404782a501c64d8461081bd0eda181cabc965b02bd06f6009824b01c606944b7808f00fe57cc5668601085d06ae15581fb00260bdc1ae808f054a55e4b2d8054804712fc0714013855607ec0099579034a008c00982ab03f60234040801f2b2e0d345438327155d008e07182ab03f609042dd85b50026069404695972a8e237cb394013855607ec152965b01b2069407180e9003e333408380f300f22e6c0d58ee300261d2c147824d19aa04644b1802300ce164425b402385c63de2009d65b043a267ca7190dd054216d41d883410026006c0118953264211820d5c2ab03f603641528ccd1736551c0d280e300561aec12685d1173609a4a59801b2c6253ac35d41a581c602341238331057d038e15581fb035608f41238c0504920694071808d01d2007c13d8ccd2af23354aa38079027a216410e811912460cd476e860f07d21d620d5c2ab011a27540d282ab194a07ea0d2c2ab03f6003406c81bd2b2d038e29a81ab034a003404080d90ae2038a0dec2ab011a2752071c2ab03f6023400f959710a6)) (q (ReplayFast.packedGroup 6 0x33b42428154803304fc34b85110cb60bfa005c003000200347c5802d06ee0a940058dc5047a3c9c0288f890afa08542aa808d0f8e1e3c9fd822e801717042e1814c800b195c32c851080070064000800d0556007c001827f000a008c13a815500163c4200bc6d11809002e0068016800b00b4155801f00020034001822d047a04f4028801919aa01e404680e901ee57e41798797066a21f43a840038556007c00c8001001a004c01680e900c6055413a800500723c4485994870b36002c21582fb000500e6002804d0556007c07485610072000c0d081f300ce0fa400083190026085c000802d26c23012033d219071100e6155801f00c600140aa8019085610fc005802d0cc500160318155005a0004155801f00f2006400680e9007213ac3e987950f3a01dc00280bf0856002c11e8fbe80c7485400082ab003e006400683b700450136155801f00320004006802d05ee01341d680631fce04241468067234e05fcaad40678556007c0268001001a018c17b802d1fce04240d1828c80c701341d682f7000200342278891091e1c9401d8b74809b0bdc000802d02aa301424883ec80330004016837680030064193800080670b848d34023805a0e2a000c03302aa03a4026812b0002008c37e802d009a093415280330256023415580e907d20d5ca4c80671b8e24042158cd9003e128c879955b28f65282011c02d009a0934019808d0046018c1f483571b8e55dc66c84a30739018e0468023009a00b41528a91049a0894019812b02aa00640098ab300c602041b18f8b05b6036a000c0390e460002033c35700fe4d3a031c0e90f2600e2011c019011a018c0268033005a019c17b8c030636008c53a40678032023403180e906ba019c90c806923960f3a034c2ab003e00b4026803302560554074848f077e4fb42048a8707ba10ec3c9406780d225a2026c0670056046c90c802b011a004c2ca82a500ce0efc86f93ed06ba550402691f10775019e01691d92a8e00ac00c808d040a063406b80ff01aa019c854896880cf023411388f4809b29cc57b8a7e806700cc00c8429005625a2019c4290032013401980ab0016019c01680e91b5e3c3c760910f1e0902ae00c8429005a0934026834d0856019c15580e9003e03bc41a80c080cf00b40334033869a00ca033c163029500ce019802d0556007c083827f298901361528429011a0aac07480ab003e019c539804d07ba038c5314067815600b4126822508520064009806701a6176c06c88e106ba036a071c0bb034e03ba06dc6150ed20bf4ab840d980261854016808d0ed25514adf8893018e07144328d5114ca29fc3de851e81a70aac00f95790182060c0168d230556007c009802d011a03a4084817f01b2473c1e7880b2aee44e40f840678556007c055802d049a089415284290026023407484071116569cabc8a7b19b2451cabb810903da29fc06980d91b5e3c3c76080ef08ce54141b1859100ce3cbc1f4833b10c103660bf81a7232d034e30a8f1123ee06a421940ab805a0934214801901b220d4155801f015603060748ec11e22030478440ab8556007c04682e120d2112c0ee4069846a04ca026c02d1a4500ce016806880333d5400c8033005a01344fa955d209a002c215824d07d2371c06d82a5055603a400f81a513da235c7ea80ab208501367aa804d075a0694686878a812b259409c404d9eaa00ac8288275025900662ad85610aca4134827801920a100ce0268fb1048206940268033209901367aa802d1bda03a40d28c4e80673ec404a86af005a37b415581fb01d23d5401993bd0ab6229c7ec87cb0fa631fc002804d0a5215dc871879d01a63f5412d82932272202c1cd40d381d2036441a904f20864edc0274095805a37b415581fb01d20a947aa910f0ab6229c63f804d0736202c89c86f116822ce4158853b167e12c459e4009855607ec2ce82a5005a02340068c05047a19cc0048f27012a02a625e8a76812b19cc01c80e903f24e3c34a80f7006a034a004c2ab03f6167401c85970b3203a4109803318fe4ef462788a703f21f2c3ea8fc500124e3c34787c7233617047ce965b1f81023e15581fb011a2a0c1cd8813105a0a945a0861503f255b42aa8d8b041a165401680e9097a2d948a3801f16f2480c92783c3086e235c128407f80fe023c04a8a9905560fa4016820d054a10c4469914701fe044cb408c34812b0fa403f808f011a2a64268408f805a0fa403f86a122762a6498f841a80ff01fc016955d091e021e8d382e1293101fe0168055aaba42741719498805b091c047824b00d60aac016803900fe01540ac83572cfe3c1cadc958680ab01fc1a6807f0ade01ac01c8055005a023c12582ab06ae59fc22385cb2b021d3a03fc055089e0a9402a80a90896596c016809501c601fc043849114ce1cb49b040a9854a015484c824b011e00b404a80e3091208fc0358039015203ac89887b3085e076424681c081d7092c02a842b0556007c0759579011a00b404a80e3091204048188b4d1f16088c7c640a9849600b44cf809501c603f407d805500fe021c0548b6c8203092c02a842b0556007c07580e9144a43cc1718ff281d703a48278f55209a3f542aa90f281c7023410e894f2af20402054c10f022a0b2a02ac055005a01fc043808f049601ac01c8357075a28c499f82750a7a) (q (ReplayFast.packedGroup 6 0x7c6a2405780ae004c01f856f130d015e009803f00ae2fdc0454057869a018c268817f00aa098c24182ab00ae0174a3b87410e92507c232963c81170d34031823f001a1344a4681df092611d4006810c80c7131c031811d002701542fb85ff047e092c1a6800d0026077c0ab808b045a0f042688095090611d4086c2c105950256249947704c5022e02a85ff0bee004c0ab817f03be1cd438d86c3088a4374533401380aa0d340418175011205e4031871b088e299c38d80550bee00fc00991a11c121d1a031c1750285015602a8063007e013c0b28085069a092c9b6808b03aa10bc9a3934900ba12bc1218492811700fc9b6805500c605941a6824b001a01ec0ae8a7909a206348e28a611a1a247c63e4085807e15bc9e0871b05e1018e1a68165007e018c38d8c071c8a123c4c84063807e200402a808b010a0ff41a6824b02ca0034261810d0e2602540bd81e70566395c1ae811f1c8a013c02081e900c60df40da89c9077d018e069831f039a02cc3b181d700c505ee01f805502f64fbc15f815c82f70154045817b0a6e02140d5800d02ca43ac2418e56812b05ec29b8055011605940ed81d303c202544fb920504d9025602a8e73001a130c048834d012905ee01f8055001a130c048834d2782140404a4087a256057202ac03f001a0154400936d010e15a41ff9121278208bc15b84c5012b3914b22817a810f0154261800d007e01540b28087012a4db4400825702b90b6e006814884af093411889f0812b00fc00687f112b224fc08640878c8200fc00682570499015601f804f00aa02541a6803f02ca003412682db010e31f40ea826900f6383a043c00d010e557216dc34d056610ec6ed82b308760b6c1748e0f00f60752174c00d049a00fc13442a18c1a2b9202ac04f069a0acc0b2805508760a8416d82bd0876376c0ea42db801a412a150c03f0129015601f8095007e003412682a100aa238414a815c80ab013c1a68165001a1c6c02a81d508c631f2150c2a106ba35aa150c00d069a2d6caad955d05b65262069c2a1063e2dcc05980d285cb2f4c5b280b70181029e0538264859300fc33e870f051a0a42108c21116c90afe1fe92ca832f3f440cb404d93ae01341d5900d087a0b541a1404d9cde38b416a8e40803b07f403f4013809a0072000c0010025017e026805e80cb0134032407b800201ea15dc00105dd0ade0268668856b013431b42ad809a0c8a155c00107cd0a9e00085de854b013421a42a180021b1a14fc04d11dd0a6e0008908852701343d64291800218a2147c0010d59039e00080e682d700040b542578002095a0c2c04d03090a36026850e85070134244427d809a1af213bc00123fd09c602683ae84df01341c6426d809a10920abc04d02ad09a60008eba84cb00045964263800257fa12dc00108ad090e00088b8848301346234239809a37f2119c00107f108be02689a6845b01344cb4227800208ca111c0010e4d087600084548437013444642138002359a108c0010e55083e0268950841b00048e9420580021e320f8c04d2151079e02684e883cb013479d410d800204320efc001112907560008994839b00042d541c5809a3fd20e1c00122f907060268dca837b00048ca41b1809a24e20d5c04d1a4d04a60268128835301343d0419b809a066a0d3c0012ba90696000952c83070004506417f8002510a0b8c04d12e9059e026851882c701344b0415f809a256a0aec00105590566000820e829b000450e414b8002238a049c001012504e60008a0a8257000451a4127800228aa08ac0011475044e0008a0e821f01342a841018002294a07fc001142903f60008a2081f7000452d40f78002291a077c001142103ae0008a2c81d3000451f40e38002290a06dc00114a903660008a5681af000452c40d580022932069c001149d03460008a488183000452240bf8002286a055c001142d02860008a1e811f000452f408d80022822040c001145101fe0008a2680f3000452e4069800228ba033c0011431018e0008a4a809b000405040399d5a37e2016cf4f05da40ea011c9ef02ce06c200fd48d0f66134200ec98304c6143a005c0070015005e82c82d71ffd004e95e837d01ce1c92005c00b06d607ea005cc21097e2fc40058b0909822abc254863b17bd002e9108bf309822abc5b181f918ae203c452884d0f6220544d689af09522f7c25f8bf109de0072004c11f02ba049a002c02b0499000e3bc89ce800300b400180170001000e00083d700020034001802d06ee3e2408c8005047a3c9c7c58dc500260234074800914fe2b442f286f70b3a07740aa83b9155900260018001005a0ddc7c48319011a002c0048a82801700040068003005a0ddc7c48f8b0026023415592191512167425e90ee800b000c000800d002600b40748377180a37147c58f89047a3c9c00f85550046179437b800502aa002c1d1827080470004016837700063e2418c800900020c64047401f805a0004602867306ee004c3b48003001a0c641558f8b1f120e6c318823d101e202c3fe801f00160064002842b0bca452c5c38b4901a205a476e8b7a803f0e6c409882d073e0e844fd8f790a76114c2ce89df13a20f444d44005800600040068f8b002600b41bb83190736203c3fe823d1e4e202c7c486311b8a30143b480051f0a00649d587db1042) (ReplayFast.packedGroup 6 0x3de14a815c818f3ecc81c82a92081027e04581ba813703f42f1814c803300242f1800a801f048c3b4875480130024559819909822fba004c00902b60b02004c0f703ee06645f7800b00121da46c382668013002c004861501ee1884405913922f6203c3fe91590ed207dc4db89b5067e55b42aa857d0b86003c357838f00324a0a007c00b01ee00240cc8bef136e26d45fa809f04cd00260cc8bef001212fc5fa400981ee002c3108813101e1da45cc806d00de07dc0cc8bef136e26d46a68597057e2c341038b67019256ec3678ba9046200242c580c7039620ac11d8121001d0026118819917de081c005876901ee07dc004809b031203941649112818f002c3b480f70b164c540638bdb0796444c0bd82c9952a2f82064c0af0192162a15fc1a101ee002c31088130f76203c3d8906b057e51520ccc5b103320b061938ab28333131c0cc42bf81662d9a0ccc0f717ea52c44348815223a03dc00580dd24b22d9a09dc1f90732203c3d889a525fd026e0fc832d0732026c48980f6813707e419683991022223c409882d0f4a203c4268d1d136e26d45ed80cd1166176436b91bf2bb2162c037806d0b32165c2e0800901360ae40cc813b004d0ae6196814102d24bcc3c48026800f001c54441fb800e07ea15bc0070f090ace00389fe851f001c14742ad800e2182134c00704d1089e00382268447001c111421d800e0872109c00704250a86003960c841b001c106429b800e5962149c0070a910a460038852851b001c46f41a7800e069a138c0072aa509b60038bb284c7001c3bc414d800e053212bc007154508be0038a8c845b001c60d421b800e2b12107c00715a908060038ace81af001c06b41f3800e2a6a0f8c00714d901e6003807883d3001c56541e7800e30c20f2c0071669076e0038c0e83af001c60441cd800e2b5a0e4c00727720834ac88212838f081c94b41c582be0c3a0dcc8e9140a3e5a0dac48b038d06ae1ae81aa835f392c16a8e2280730e2401c41ada7da0d0415e8380835703b475640e9865a07e4aa681ab122603a20d5c32d03f2553440987bb1a3a06ac5ed81af24422c0c1b880b3036a072409181ac836b34740d58bdb035e48845818769137106be1588bd68357178c19683c8821f043c15c81e482bb001c0ae40b5816a013a0c3c68505050616261876d00061a140bec07b038d03b60768685001a1c92076c685030d00fe01f80ec82f70cb429d4171807e243a0b1c131230d058600682708003046c0004149807e125a08ec4c90005046e9108002806b00d434f41178d8221b2088c4dd053503b60b08002814b59ac0aa83f1224d022e0988203037206fc045848b065e2e72045c24902fa1304001815507e6015203ac4c100af000c227405582aa376ca4c8439035e42ca00fd07307e237e2009d165022d000e02a80030956004c00f85f70bfe008401f800d013a12741ec83db02c6057431590cf1dee086c1528293041e110c20b84af09262a740f8808b09be24a416f401f804200fc03183d10521000e02a803f003e018c0108eef0522000c0e280748007007c2b78002803f015c010871b003e1c64006803f02ba0afc31592cb07f60b6c126401f804200fc00f8021007e0294315815c814b004c02b87130e32008402a85ff001a21cc5ee846480af0084052805500ae17fc2fb800d059208b45bb94cb2c150296010803f014a004c0ae92cb00c2161401f800d09be0572052c0550042015c2fb803f060658540e0401d83e6007204ec03f02ba4b2c010401d84020072001c03f000601d4010400380c6008401f8607052200340528303013a3bbc0e28413000645741a282ca8007018c010803f05220ff41fb83fb21fa003412683d11dde05741188002814b130c031409d80c6130c010803f00c6181c14883f707aa2fdc1818447082e07c41c44087a59612a48ee4063807e018c01f95b900420034043815d25960394a378e5711da437a043c00d023501d6867815c80c715bc4c3811c80931994387828c8043003403a8049010a018c38c8713013a00841f48e57010e1234052801302860a043bd913129ee0c72010c07500920214031800d1cae09d42468111013a1c4c38c86fd007e021c21585f7030a1d2454780a5028603b42238041009e1d2401f800d02923d547c68f871e4e158c9728819103643843c08e5b1f12173c0b8828b0ca24f6c0108f790d5e0fec2c2414982f64c4a0a1c173036a0562052c48d24de4c048d881cf1a122342043c03f001a0154a6385230292074c043409d80c617fc04e80552442013c25e81d4813b15c42b485390a6a01d400683e9085e44c404e4063828601d40248085001a395c29c940f068a0d04869946d0ae215a401f85db02ca0ba402181750906111c15d8cf9098612f449b83e9036a018c4ea8205014a05748b182a10a2d05eeacb82e3169d050e03a8049010a00fc30185cb02ca003472b848d088d021638d81428093003486f80750ade19940a180850916123c02486612202299a024c1430bee1c5401f89830ade0ab40c28ae30091050e01f89830ade534435d953c821b281c2ac8ee881170034217955d00ba098a03ac00d00ea022a04ac4bd00a9022e00683be80c7565c71a4057807e007e072815c8027018c02b80130576050a009c057002600fc777814300ae018c11f800d02d6)))) (q (q (ReplayFast.packedGroup 6 0x8412480a1048e386c6e88dc90afa150c43a90e102ba0a2c81193db04560de40258e0d05e637e42608381066a1dd430e83cd09660182050c0a10182005c00a80090032002c0a4802103fa0dcc15b8811111e42fc7e281190161028625f80178292008405080a900f6006400b8249048e02ac6e48f2b1f2602c43688b7e81570284054807b002e091c124815d051656ec05583810032052411080bb0ce60b5c05f883d27ee1bd205fc149004202fc9fb810301623ea205dc24702ba052401080bb017e0a6408b90b901623f2205fc1490042335c05882ce8177052485b883d0d961b041e64017814202a403d8019029202ec01580b500f604c400b814900323d6c2d685b5004256ec7058f672d4a0a341c093f703c204440874017805601ec0048019029256ec00b80bf0e7e0b8c83e40bf82924fdc64e82e30679005e1048016817702840548021049a01ec00c81492b7602ec01180bf27ee046c7c540bf9ece40ac1708ef481770524010816b02621ecc15d8e0b195d02a605080a90d0a002400c867320d6002c00e8871116902a60548247014206140a48019055602d60dc8f5b025a4162058c15d051615f497440a981420524054815d03560a2c2bc80ab8292008407690731bf200647b38fbb0a861f5c9d940a982921654015824905060064835801d0776002a050c00b00422fb406080b5015202840558b0b042207d427d86ed17a64a441eb824d0b2a234c45e8bd902e2474413540ab815602d2050c00b029202842f28bd3048e06041d6844e814301ac05a800b17da1d9c06080a112862c2a050c06b00161d9c0608149004200045e080a106ce091c06e8145050a3ecc0c080b701620e1a05ac00b01822fb40ff8009003202ec05a806b113e052412380dd209d02ee060800b0b2a13ca05ac021049a0c6400494b917d902ae000914281532fb406081ff00161d9c8d5924701ba1e7a010c0f72af202ac01080a8815712f4054c0f7000655e2010c02100c5009601281dc812f1d6c2f190e8811b039c95e4025811a00940e68097040207ec05484fb03e2000445182568153023401281cd012e0804054818d0f3d02a60468097040207ec4d181f0804b019c0468097040207fc0fd80b7078a13e42f3802510be032c0668837045e110410d409780ce02340fd80b7085600540b281cd0bce02a404b81f08153081c04684bf041e07ec00a81cd0bce019c05b815d03fa315c1b992d5101e204c40681e90ffa1e943f3819324d20a1c10d824f0c56039488992cd095207ac112826d04e20c040f9408d811a019c05b804e81434c6c3f5929881372b6400a8ad0811b023453f809b097e2a0a04dc42b011a29fc00a8165150a178404d8015150a0dbc83a409b8d5e023453f8015150a1784033835d03fa0eec15680a8811b019c02780b703fe0234542899b0e6211c41b78a84811b019c02780b7011a146c00181ff031a1e7c276843f14fa2bac04a8827055a29da046c0b500cf019c050808d013603f41ba80d1232e02fa04dc0150155019e04d80670142023427884f7017e005407e409b829a02ac05d8ceb01fe184c050808d0272005407e837b013609dcab840bb827202ac00a809b01fa028404681dd02ca02ec04b40ab817e0284046861b0271028605084c301dd0286050811301fa034405f80ef024a12ac055411381a202fc000835f022503be068820501de058407e40ef81de034405f814d031a01ec39980a082c3034405f836f2395034600a80fd029a0dbc25f80a1034a19e4646880f114a12f435b80ee80b7010402d409581324782043d2f1294e35342be8ed680d301046f6405f813247b2024d3b300a229a2023c17f000900fe0ee806916b634745b94015802a011c227802180920054937877124420084389803f054a18ac0ae403f86fe1c4c2ff85f7004200340e881cf02ba017c965862b0ef606c4122803f12b9012600a926f039e1dc425e84a9010e008404a86ef22f24604390804909cd02560d08020810f0054023844e802b00540438891002a1dc491081b4810f488418f926f03da082c0ee84bf097a12a4b228095101e021c5ff8bcb1a3a034204ad38d2a9a076a043c1410f62048c9114015812a021c3b88021047e057481a9113219e4b2c37685d70029021e3b8800d0a46074c01080870d0a03b4153846502c214e40e140878ee2003429181d3004206ec0ae80870499070e28090cf02b906ee2b482a08343057496591dd034d066654f8bba826f0b2c29993ce8237327417081368083100402080c38292113a020c091009e0ff4200840307d20524123823f02ba4b2c061811b01e6077419680408187055402783e90186130c0fd96350ed2070c8ef821e823755e42158f33225101060aa804f008233541c3813c8133062408d83e9033200ac04c918d01ce12440df89250e221214099941d0391026608d81a11122557c0aa804f2af24c4c04c86fe83330574145818907d206641d6811b19c6062413a89250426395a0ccc11b112205543ef957926250626000917482e326640ae4149800612f404ec1490139026604c8f3482930034001814902ba018c3b88021219e11640b882b521bd05c62c883a5034d052600184bd02920574001857f0139052600184bf02ba39cc0b88189001a05244ed826519720d041df4189801a137a090c9071f15) (ReplayFast.packedGroup 6 0x38c90d86208013001c357805b011a052402e851b001255e203fc0070d5e016c03f808d8b2a01f6003800b00fa16c46a6862100ce1304071407f8042023202ec5950516008402e824700fe0236889804b05f2002203fc00b000e165c3b086af029200840908e171f8a01249d9805102b61f6c26888290f2a1254994807721d203a202ec0070d5e016c0a4904e8013012c0088299052e008400b8009002a0e049fb83890692097c1a38207120a07ac184921f0471002600380e303fa017400c87e10011017600386af00b6002c3b0835d0726202c401824f00ba134427283412796065c40f405d86ba0174197837d031247845d28bbf254e2f8a02dc28b01bd00f60088016804705240108e4f1e4500460258011052e00f403f802322ea09ac2a3812f06ba091c00386af03be016c162808d0596144c121408d800e1abc0a4848b2252113463c91cb03ae2f3c39780d4804701fc01e8011255e091c14c8297000e1abc0a4819106820df448a826300b60aec12280230176006203fc03d0022130410381df00fe06440d4407f802a0e0201ec24705320a5c1c493ed13ba0aac1bf801505962454130850d0d12055a003c03d097e001a01ec03d098e001a035c149015900f601e815d0096001c010806b00fe09340bf804705324abc04686bb05950236025800727ee01ec9f6406b80d6012c003814900420aec41e824d0daa1b140a18331095a0e0a035c02100d600f4126807f808e001c025815d053201fc1a488e680ff001c025815d0532045c0a4876d02f900f600381490492061c0ae804b000e0e041208047053200f2032c02b1cad00f63a580068037472c03f401780420932008c0a3014d001e0a48ccd002e00f4003801102ba0524010801b10b600140328ce30545019600b8011000e006c01080050596093414d88d302ba0a64022c341125e09aa00dc15d004209344698047052e31b448d4017802e006c00380110492022c022804700bb057414b89dd0e8901160a480451bf100f600d80070022005c0a4803d0492022c01c8389008b41cc7b083f102ee3bd417682dd014100f6022803d000e057402e802b11a60e240a4891902e63fdc14b85b303d609ac0ce819f21810176010801104990116003816d007a004401080050712246201eca79000d006e00380170036022c601401b86ba001c00881631805001e00b8045007a001c00d807300b30dcc047401b86e62b62003c1490036005c022828f007a001c83a403d80b2005c022828f004201740d3803c80bb2a9403983670229016600b8015008a0a3c00d815d0292008402c824900ba00f4889826109a21a9c0e0872480bb006c0a4805c80b3006c0a4805900bb1c940468c0280b3016400d902680b30054442818d18050116008801b1bf2052405e401b8022006c021c149020d006e0ae801706ba006c14792cb007b00f4033810103f2473430988132ae2219400388bb002a03ea01ec0732b8a2b1a00dc01b008e0114021803d051e0c641ae801700ba01cc0fe8391101a222402c85b115a101660a4851b002a026c003805880bb052403381f90722204c4068865111222ec07d8015000e023c02cce6b0ce61032022c03d00360c641ae8017008a0164039945301f50166a298ad0808b005c1ae83c300360c6401e828f002a001c0a4804503fa2bac1f8815504ea1572022c06701b207e41c88141101e47d442692608087057411484e4807b006c18c83c3002e00f41d68043095208141fa882f102a0a4a021c4d1002a123407c403d82ba011c14b801b0492004400b803d09a20054021946f07120e047f293f713ca097c032404389a200540ae8047052e006c02192af008a1ce456686ab01f1011600a93f7195900f60ae8047052e0a6400d849d0942127c254803d0a1a124c65688ed27d900f60ae82990042098c01e4043802a097c05485b2800f178c0038073011d006e0ae801100420934469801b153a05246f680f301e1006e010948d00c2257c00d93c702a50046023804b008a05fc0ef8011048e016400a815900860d1c1a0816702650166025801107110116008804b02ba0524abc829700860d1c48a4043809e034c0a4917508950046008824714f10046125801700b20114217804b002e01640088043008a024c1be817f03be091c0ae8149012e50ec02e8fe5026e327204bc37d0292008488983410046113c159409382fe092c1238149004210bc0498c9d04d614fc0d383e2812700840c681a700bb0f0c89882910332060c04b81e280b3012c0bf824b048e005c010809300ba144c02c81c50177052454e8181075a231c0c589e880b3024c02582470292016405d8341153a327205dc05d009605fc0ef835d048e005c01082c50446151c13595970522060cae281e280b3024c02c804b02ba077c0708513048e008418a87490546094c72b40ab8106022448a81750336067c16340a182923d84742827f20c9005e00b804b8292333200bc017008f0524abc4017802e012c1ae80ab0142092c02386a1099a012c00b801500320524705904e808f1dd401086d915e2133402340ab8142057400b80150032002c0a48021018207f415b88fd101a2f643f39113049e0a1c17292cb098208cc22740a1802e0054004800b0142165425f84f3018102a6103838481430084126804b802e005400480190292)) (q (ReplayFast.packedGroup 6 0x8fc01e86850d5e001c01b809d2abe43143e590e121c6077c0ae8381007e4fdc099403f866e0a2c8898133009e544c12c82f322623e74a1b8fea807b1abc003809d11d2566c0174035842e07ea017c78b0301009e0fd80672b8a29ea012c1fb09ae009c53b40238586431200dc01b0032123403a401b804a00640ba817302ee04c4246804f03aa123c26384af00360efc1408023138e0a6ca364025898a0066017800d00320004020811f091a12ac26184bd0baa00944488b7316d6212c5b7402f8032000424684c3097a000c6af8d0d089e3cc200cc019006a00bc24784bf0d5e001c256848d007a0d7415d815d1ac2137c030834e807b123c86f8035805e1abc0038319097e00d401dc07b007307ec0de91111b66097482a4035805e123c36a84bf048e0c643578007006a03b40de91111b6601cc01c4035801a2762017c48d001e00c400a8063089e224401f401982ba12340178015097a018c1248019006a357c686844f007d00d625f802f80561234125800302ba0924017800f00621b4c86f835d0286358414189d9070206cc14f829d0c5624b4140403183f608146af8216805f0fa400085bb1a95006e0bb83e904ea006c007803108561e2c0179498806304c400d83e9001e00c418f836d235900c60a4801b014a00be01590de80470fa442e401b89160fa404e80230852011c04f801b1e1e0bac85a401b8e4a063c00d402387d210a40239073013a122c39281bf0076006e1d38b370b3a079200cc0190011000600c8001006200f200cc15d05160524020803100320fec1ff802b04924b2c8a28023003600bc0a4802102aa013c13f813d05523de2017c0410085006e0a4914502ba0a2c010801b016a00bc6fc8cb7107a06b4166402f818e055401782e31f9100be15482e3213d008e0a4835080373cac6e48f7d1f9e0aa47ba40198292006c7c5801909160eb400d814904ea103200cc01b00820084126803102ba0a2c1f48019005e008c02c402f80820574145803100360064010824d029220f401790b705da36d411486f4805f123c9fb8db680470524aaf815d051600bc9d980230fb6014c74c402f82920084167802f1d9a4fdc800402f8292008416782291f520b5c02e402382ba0a2c88c8154803305248398df900323a3a00dc1490092006caaf848b16fd006e00d815500360124011804b00820574145814907d20fdc2458cd50292041c2be8215029201449d993170fb61f642ee8795009e47c47bc82751dc657e4017839f1d8202bc4358789197621547c240238292008409e8e32803700c40ae828b00420114011801b20e60b44791401b804601140a4956100420104126803102ba0a2c1f4801b00a20b4402d829705320e241c083490322241472182f32c5600d202dc15d051601141f4803100420104126802300360b440a48cd6803705240108e33059e006c45f88190fe6057414c829700420e041a493f7066e064412f89051e3e0bcc02d8eb305b2041479682190cba1204794405b91da04d40af4023808a0084018815d051609fc139802300b20b4472493f71c9606bc16b848f1ca901660a48cd727ee040c16a82d700d6123c02d4023a0e60b44011405390420ed2022c045009309fc027404580823712018c35d0095003e004815c80030c940ae80010262002404c90cf002a011401284c3001d00060188149009e03cc0ae8009002a0524027804107d20a2c0108249217a33540838119027a4c5c02480b10d5e0002023c24900562462018c15d0012010400a818d057a133c101920d0751003e04c814902b600c464a818d0002079c11680cd0f3202dc22581d680030dac0078001007901160a4805e801f05740228031192a0c9c1cd8811111e202c4018769001204ec064806f00da003c04a8047262a03d4aec8279012a02640a4844b1786117c60040478736202c401880f0ffa21343b4815d051600844e889cd183a2f1c60b8d4d223647bc2cb8599055e095415c8c151dba2ebc09f80870475003e0188c95064e006c98a800f1639011601095d280630574004803101ae130c1588078806301140ae80310011011630d815b02ba002402384c315560112023c15d0012130c8e582b100b100c60ad820507d2052c3b484c3095603ec06d832d0282361c0bd81690736009c029880f102600c403b884d114a20b43c892f32bae194c2ab80ce807b013c00dc01b02ba002425e84c50079011615880808037006c05b80b3063e057400483b90185006e0ae8009097a05740048045008e010400d80b9004209340ae800907d20a2c0a48cd504f650fc09e405d891e3f22023c15d00120fa41458149004209241fd83ff005601a4acd8bb5228a031c0d18f251d4d01160ad815d001201040108319049a16ec0d2815d00120c64010824d0b7602cc085403d80ce02cc8e58a6a8033052401082d2802323fc2174009808e002401580070d5e234c14d824900220efc14c8021008900460a48329195d002600c803d001210840048007008e004401e827b00b9006601e8047002200240a4801880bb0ca4aae403d808e012c00480070d5e052401e805d27da4fdc1a093cb17d6022c00a844b046d0176245848d2375016e0a4890d1f2900f601e804680330fcc74b4009800e1abc02d807d00fe001c357805b00161d8400480190bca005463e85b117ae) (q (ReplayFast.packedGroup 5 0x12f400087c0804b001c25e800107720a248c240239d5a3d8200bc0071f0e013c76082890ccd002e00a802e8013137c0ae40078036001c00488c4800f092411e800b003600340048007004e005c01480250346008a014c009000e01c2013c0071b360034aaf8009004a009c00090c50fa620840148a131cb206bc98995ef009900a600490132cd64c4a013c009001e48548098a131cb100961f4800f001a001c02a40239b1e0b546ca40178012001c6db4013802a0e22005c48b00363c6c004c0090916004a004c0090816004a004c01b000e42f40ae828b002e08f4006831900261a0c00582f30662002400084bd07ee07ec01187cb21c2362c501802d0b2e0bb41158eca8013005c005832f066205740048031002a03e2005c0170e16004c3418a03002e05740198007217a003400986830012008c3e590e3007a0834a7b828b047a0d7418c8025004e002c10e83531ef650947d040279e2600240fd820d06ba0c642ce8029066a009c091810900f600e42bf8f16804b001c00b801302ba00241768037004900f61a08bea806f1a0c01b402583f60c6401280eb0d0e0ccc5b080152be900de00481fb29ee16740ca8029066a06dc14c84ad00c100a60fd831906661d1409580e500522de2019c00903f60c645a181270e5e00a45a58b470c5606da016cfcd1f8d005e00d8e568027005c009802b0492437a00fc03702b9004e0ae8037006600b400f8647267221fc01f823d02ba005c3a2829700261314257803c803f005c00d801e807f006c00b802d00664ccc00f403d800e00fc03081ee80670574016823d06620cbc019803780020022019c01700660fa490a803705ce006c01e40338632005c0178015006600fe90a95bb006d00ce00d8032805b005c003824d0042006c01640259686009409f8a76803f007c90a8dde807b001c7648eff142636aa01bc00714e100ce00b80070f85007e0038fcb003e3bca016c007140e37b477482e7204a41cc1f890da802f006c01680170da2021401b84c5000212f43e08033005900de0168085001e224420f4033810a113a00bc02d0056001c00b8155242a00b4015800700665572005c00b001e03ac98a8b5c805b00b41f48037234900b6016800f242a4692016c02d001e4694124800d007a0fc4501403d800e449c3c5402d82aa00b41f4803780024852016c8e9013a3ba405a82ed006e00b2017c2050069001e020801b048e180404e8007140e32bc77482e7193e00ba003c007007a05e40ae808914f20dfc1c4814704de08d4af54007800e003c6af8181013a566c3c5403d813a23a405a8ee903020bb401bc7ff1d05001e08684c70496) (ReplayFast.packedGroup 4 0xa13040018001000e006c0324007800a1314005800d000a006c007885b003e07ec126800704d2089c00a9465003a085a003c009000d003e0028091048e08fc1258089010605e40b7800b001a003c010801303d609f44ee80aa801f006c72b848b0021003600f8dd91b65002e2638005801a00140158024800b007c0028d5f00150016013800f097e009c00f80250d0a1afc01c83df000a0dbc8864005803209a489d8023000a07640e8814f02fe096c0d48016804b006472b400d801a0002003c025000e1a0c01581512905005e02b8016804f047404e402580c20572003c00704a1008e062815c8043444c0ae401582520572009c0e502b9003e020800102ba09340108231001e130ca32400f800e00047aa400b800e3d52000c0010016004c011800f0632005401d8024802b001c00a8f610036071c8aa4025801e00ba011c00b0002008c03d8013001e0c6425f80388047004c000800f063200bc005801500360e040c887fa80270ccc00584c101160004197800f094d002e0038013001606ac7b0400b804a000400783190016001c0118013804e004c0c28388804f0094000800f0632004c017402580020c6426384c1003a003c01a4001a31a13142618319004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34092 : (runProg 6 (evenMask 217) (s34092,get4 s34092 0) p34092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h40 h70 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z7577,(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4720,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u108 Z1859 108),Z5807,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2800,(R (R Z6841 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z174,Z3811,Z7740,Z174⟩,⟨Z1096,(R Z4949 u86 86),Z1096,Z1096⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6072 u70 70),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z2997 106),(R Z6980 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,⟨(R Z1366 u31 31),Z5148,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2369 u42 42),Z6312,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3194,Z7135,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4432,Z618,Z618⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5409 u86 86),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2621 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,Z7630,(R u65 Z27 65)⟩,⟨(R u26 Z882 26),Z4750,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1918,Z5857,Z1918,Z1918⟩,⟨(R u127 Z2841 127),(R (R Z6884 u70 70) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3858,(R (R (R Z7799 u40 40) u104 104) u110 110),(R u1 Z212 1)⟩,⟨Z1171,Z4993,Z1171,Z1171⟩,⟨(R u108 Z2224 108),Z6128,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4152,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u32 Z1400 32),Z5178,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6448,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3226 u110 110),(R Z7176 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z671,Z4560,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5608,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u20 20),(R Z6729 u70 70),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3392,Z7306,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,Z7658,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4862,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1948 u40 40),(R Z5962 u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2886,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2886,Z2886⟩⟩,⟨⟨Z271,(R Z3911 u86 86),Z271,Z271⟩,⟨(R Z1285 u90 90),Z5028,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6188 u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3101,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),(R Z4274 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,(R Z5325 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6526,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z7217 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4605,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1761,Z5670,Z1761,Z1761⟩,⟨(R u49 Z2706 49),(R Z6754 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,(R (R Z7370 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7693 u110 110),(R u65 Z127 65)⟩,⟨Z1064,(R Z4905 u86 86),Z1064,Z1064⟩,⟨(R Z2025 u104 104),Z6022,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z6939 u40 40) u70 70) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4032,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1302 26),(R Z5080 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2339,(R Z6232 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z7106,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z576,(R Z4312 u86 86),Z576,Z576⟩,⟨(R u32 Z1502 32),(R Z5378 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2548 49),Z6600,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4680,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,Z5778,Z1813,Z1813⟩,⟨Z2767,Z6816,Z2767,Z2767⟩,⟨Z3519,(R Z7440 u110 110),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7585,(R u1 Z11 1)⟩,⟨(R u79 Z789 79),Z4733,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1873,Z5811,Z1873,Z1873⟩,⟨(R Z2804 u86 86),Z6850,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u84 Z181 84),Z3823,(R (R Z7752 u40 40) u104 104),(R u84 Z181 84)⟩,⟨(R Z1102 u24 24),Z4957,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u106 Z2172 106),(R Z6080 u70 70),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3008 106),(R (R (R Z6985 u40 40) u70 70) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4098,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1377,Z5154,Z1377,Z1377⟩,⟨Z2401,(R (R Z6324 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3199,(R (R Z7145 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),Z4466,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5414 u86 86),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2632 113),Z6668,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R Z7639 u110 110),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z4766,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,Z5864,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6891 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R (R Z7820 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),Z5015,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6142 u40 40) u104 104),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z7032 u70 70) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z486,Z4172,Z486,Z486⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5184,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u49 Z2514 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),(R Z7182 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,Z4575,Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5616,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,Z6737,Z2678,Z2678⟩,⟨Z3418,Z7330,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3703,(R (R Z7667 u40 40) u104 104),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4870,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5978,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u88 Z2898 88),(R Z6917 u70 70),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3978,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1290 26),Z5047,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2285 108),(R Z6196 u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u108 Z3109 108),Z7058,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4282 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1482,(R Z5348 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),(R Z7225 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4612,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1787,Z5753,Z1787,Z1787⟩,⟨(R u113 Z2731 113),(R Z6762 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,Z7397,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R (R Z7698 u40 40) u104 104),Z139⟩,⟨(R Z1072 u86 86),Z4916,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,(R Z6032 u70 70),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6959 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z4040,Z353,Z353⟩,⟨(R u26 Z1306 26),(R Z5086 u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2345 u110 110),Z6256,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3151 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4336,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,(R Z5382 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2568 113),Z6624,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7247 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4694,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1818,Z5782,Z1818,Z1818⟩,⟨Z2774,Z6820,Z2774,Z2774⟩,⟨Z3531,(R (R Z7446 u40 40) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R Z7593 u110 110),(R u65 Z19 65)⟩,⟨Z811,Z4741,Z811,Z811⟩,⟨Z1896,Z5815,Z1896,Z1896⟩,⟨(R u63 Z2811 63),(R (R Z6856 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u84 Z187 84),Z3830,Z7767,(R u84 Z187 84)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4965,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u106 Z2182 106),(R Z6096 u70 70),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3023 63),(R Z6991 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5159,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6408,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R (R Z7156 u40 40) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),Z4482,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5441,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2636 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3351,(R (R Z7289 u82 82) u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z7644,(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R Z4795 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z5869,Z1931,Z1931⟩,⟨Z2860,(R Z6899 u70 70),Z2860,Z2860⟩⟩,⟨⟨Z259,Z3874,(R (R (R Z7829 u40 40) u104 104) u110 110),Z259⟩,⟨(R u26 Z1236 26),Z5019,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2273 108),(R Z6154 u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3082,(R Z7036 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u106 Z498 106),Z4184,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u84 Z1429 84),Z5188,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2518 49),Z6482,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),(R Z7191 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,Z4580,Z695,Z695⟩,⟨(R Z1734 u42 42),Z5630,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2684,(R Z6744 u110 110),Z2684,Z2684⟩,⟨Z3434,(R (R Z7336 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R (R Z7672 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1025,Z4879,Z1025,Z1025⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨Z2912,(R (R (R Z6925 u40 40) u70 70) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),Z3990,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1294 26),Z5052,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 Z2293 108),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u108 Z3113 108),(R (R Z7075 u40 40) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4294 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R Z5354 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2540 113),Z6564,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),(R Z7229 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4635,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,Z5758,Z1796,Z1796⟩,⟨(R u113 Z2739 113),Z6777,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3493,Z7423,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z154,Z3773,(R (R (R Z7714 u40 40) u104 104) u110 110),Z154⟩,⟨Z1082,Z4920,Z1082,Z1082⟩,⟨(R Z2108 u42 42),(R Z6052 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2961,(R Z6968 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R Z375 u40 40),Z4048,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1314 26),Z5118,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2352,(R (R Z6267 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z7117,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4356,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u32 Z1514 32),(R Z5387 u86 86),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2573 113),(R (R (R Z6638 u40 40) u104 104) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),(R (R Z7253 u82 82) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4706,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1834,Z5786,Z1834,Z1834⟩,⟨Z2779,Z6827,Z2779,Z2779⟩,⟨Z3542,(R (R Z7472 u40 40) u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R (R Z7614 u40 40) u104 104) u110 110),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4746,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1905,Z5831,Z1905,Z1905⟩,⟨(R u63 Z2826 63),(R (R Z6868 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R (R Z7780 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),Z4987,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2212 u44 44),Z6108,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6999 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6423 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3218,Z7170,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z658 79),Z4500,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5472,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨Z2658,(R Z6720 u70 70),Z2658,Z2658⟩,⟨Z3372,Z7295,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7650,(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z4836,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1941,(R Z5954 u70 70),Z1941,Z1941⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6906 u70 70) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z264,Z3881,Z7852,Z264⟩,⟨Z1274,Z5024,Z1274,Z1274⟩,⟨(R u108 Z2277 108),(R Z6172 u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3096 u44 44),(R Z7041 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z512,(R Z4256 u86 86),Z512,Z512⟩,⟨Z1465,(R Z5317 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6504,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),(R Z7199 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4588,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u106 Z1749 106),Z5650,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2692 84),(R Z6749 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3452,(R (R Z7346 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,Z7687,(R u65 Z116 65)⟩,⟨Z1044,Z4898,Z1044,Z1044⟩,⟨Z2015,(R (R Z6002 u40 40) u104 104),Z2015,Z2015⟩,⟨(R u49 Z2929 49),(R Z6934 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4018,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1298 26),Z5056,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2304,(R (R Z6220 u82 82) u110 110),Z2304,Z2304⟩,⟨Z3119,Z7097,Z3119,Z3119⟩⟩,⟨⟨Z562,(R Z4304 u86 86),Z562,Z562⟩,⟨Z1497,(R Z5362 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),(R Z7235 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4648,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5766,Z1808,Z1808⟩,⟨Z2750,Z6791,Z2750,Z2750⟩,⟨Z3500,Z7432,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3795,(R Z7727 u110 110),(R Z165 u20 20)⟩,⟨Z1086,(R Z4943 u86 86),Z1086,Z1086⟩,⟨(R u106 Z2116 106),(R Z6060 u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u26 Z2978 26),(R Z6974 u70 70),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4062,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1355,Z5134,Z1355,Z1355⟩,⟨Z2362,Z6292,Z2362,Z2362⟩,⟨(R u127 Z3166 127),Z7128,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4364,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u26 Z1518 26),(R Z5395 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2596 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R Z3316 u96 96),(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4714,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1848,Z5792,Z1848,Z1848⟩,⟨Z2790,(R (R Z6832 u40 40) u104 104),Z2790,Z2790⟩,⟨Z3566,Z7567,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7578,(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z4724,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1864 108),Z5808,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2801 u86 86),Z6847,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u84 Z175 84),Z3813,(R (R Z7741 u40 40) u104 104),(R u84 Z175 84)⟩,⟨(R Z1097 u24 24),(R Z4950 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3002,(R Z6981 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z411 1),Z4086,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1369,Z5149,Z1369,Z1369⟩,⟨(R Z2370 u42 42),Z6316,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3195,Z7136,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4454,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5411 u86 86),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2622 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,(R (R Z7268 u82 82) u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7631,(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z4758,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1919,Z5858,Z1919,Z1919⟩,⟨(R u127 Z2846 127),(R Z6885 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R (R Z7800 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1181,Z4999,Z1181,Z1181⟩,⟨(R u108 Z2225 108),Z6132,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z7020 u40 40) u70 70) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4154,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u32 Z1401 32),Z5179,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6452,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R Z3227 u110 110),(R Z7177 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z684,Z4568,Z684,Z684⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5611,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u20 20),(R Z6731 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3395,Z7321,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R (R Z7660 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z4864,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1956,(R Z5964 u82 82),Z1956,Z1956⟩,⟨(R u88 Z2889 88),(R (R Z6914 u70 70) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z272,Z3959,Z272,Z272⟩,⟨(R Z1286 u90 90),Z5032,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6190 u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3105 108),(R Z7050 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4276 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1479,(R Z5342 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z6528,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4606,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,Z5676,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z6755 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,(R (R Z7380 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7694,(R u65 Z128 65)⟩,⟨Z1065,Z4906,Z1065,Z1065⟩,⟨(R Z2027 u104 104),Z6024,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z6942 u70 70) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4033,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1303 26),(R Z5082 u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2342 u110 110),Z6236,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3128 63),Z7107,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,Z4330,Z579,Z579⟩,⟨(R u32 Z1503 32),(R Z5379 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2549 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R (R Z7244 u82 82) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4684,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,Z5779,Z1814,Z1814⟩,⟨Z2768,Z6817,Z2768,Z2768⟩,⟨Z3521,Z7441,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7586,(R u1 Z12 1)⟩,⟨(R u79 Z791 79),(R Z4735 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1885,Z5812,Z1885,Z1885⟩,⟨(R Z2805 u86 86),(R Z6852 u110 110),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u84 Z183 84),Z3826,(R (R Z7753 u40 40) u104 104),(R u84 Z183 84)⟩,⟨Z1129,Z4962,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z6088 u70 70) u110 110),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3013 u90 90),(R (R Z6988 u70 70) u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4100,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,Z5155,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6328,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,(R (R Z7152 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z643,Z4468,Z643,Z643⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5415 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7641,(R u65 Z34 65)⟩,⟨(R Z939 u20 20),(R Z4786 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1924,Z5865,Z1924,Z1924⟩,⟨(R u127 Z2852 127),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R (R Z7822 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5016,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6143 u40 40) u104 104),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3063 127),(R (R Z7033 u70 70) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4174,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u26 Z1410 26),Z5185,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2515 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),(R Z7186 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,Z4576,Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5621,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2680 84),Z6738,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3420,Z7332,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R (R (R Z7669 u40 40) u104 104) u110 110),Z88⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4871,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u110 110),Z5980,(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R (R Z1974 u70 70) u104 104) u110 110)⟩,⟨(R u88 Z2900 88),(R Z6919 u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3980,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1291 26),Z5048,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2286 108),(R Z6200 u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3110,(R (R Z7061 u40 40) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z544 79),(R Z4284 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1483,(R Z5350 u86 86),Z1483,Z1483⟩,⟨(R u113 Z2536 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),(R Z7226 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,Z5755,Z1788,Z1788⟩,⟨(R u113 Z2732 113),(R Z6763 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3488,Z7411,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7702,Z141⟩,⟨(R Z1074 u86 86),Z4917,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2104 u42 42),(R (R Z6036 u70 70) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),(R Z6960 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,Z4042,Z354,Z354⟩,⟨(R u26 Z1307 26),(R Z5087 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2347,Z6260,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z7114 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z593,Z4340,Z593,Z593⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5384 u86 86),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2569 113),Z6628,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7248 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4696,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,Z5783,Z1821,Z1821⟩,⟨Z2776,Z6821,Z2776,Z2776⟩,⟨Z3536,(R (R Z7454 u40 40) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7594,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4742,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,Z5816,Z1899,Z1899⟩,⟨(R u63 Z2814 63),(R (R (R Z6865 u40 40) u104 104) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z189,Z3831,(R (R Z7769 u40 40) u104 104),Z189⟩,⟨(R (R Z1154 u24 24) u31 31),Z4981,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6100 u70 70),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3024 63),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z5160,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6412,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3212,(R (R Z7157 u40 40) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),Z4490,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5464,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨Z2645,(R Z6716 u70 70),Z2645,Z2645⟩,⟨Z3352,(R Z7290 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R (R Z7645 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z949 84),(R Z4796 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1932,Z5870,Z1932,Z1932⟩,⟨Z2870,(R (R Z6901 u70 70) u82 82),Z2870,Z2870⟩⟩,⟨⟨Z261,Z3875,(R (R Z7830 u40 40) u104 104),Z261⟩,⟨(R u26 Z1239 26),Z5020,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 Z2274 108),(R Z6156 u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3086,(R Z7037 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z500 106),Z4186,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u84 Z1440 84),Z5189,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2524 49),Z6488,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3241 63),(R Z7192 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z703,Z4584,Z703,Z703⟩,⟨Z1735,Z5640,Z1735,Z1735⟩,⟨(R u84 Z2686 84),Z6745,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3437,Z7341,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R Z7683 u110 110),(R u1 Z92 1)⟩,⟨Z1026,Z4881,Z1026,Z1026⟩,⟨(R Z1998 u40 40),Z5992,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6930 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1295 26),Z5053,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2300,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2300,Z2300⟩,⟨(R u108 Z3114 108),Z7080,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4298 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5355 u86 86),Z1494,Z1494⟩,⟨Z2541,Z6568,Z2541,Z2541⟩,⟨(R u127 Z3262 127),(R Z7230 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4636,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1797,Z5759,Z1797,Z1797⟩,⟨(R u113 Z2743 113),Z6781,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,Z7424,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3774,(R (R Z7715 u40 40) u104 104),Z159⟩,⟨Z1083,(R Z4937 u86 86),Z1083,Z1083⟩,⟨(R u106 Z2110 106),(R Z6056 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2965,(R Z6971 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4052,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,Z5128,Z1341,Z1341⟩,⟨Z2356,(R (R Z6268 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u127 Z3163 127),Z7118,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4358,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u32 Z1515 32),(R Z5388 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2575 113),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),(R Z7254 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4708,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5787,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2781,Z6828,Z2781,Z2781⟩,⟨Z3553,(R (R Z7473 u40 40) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R (R Z7615 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4747,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1906,Z5832,Z1906,Z1906⟩,⟨(R u127 Z2834 127),Z6881,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R (R Z7781 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),Z4988,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2214 u44 44),Z6112,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4126 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5164,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3221,Z7171,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z659 79),Z4502,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z5477,Z1659,Z1659⟩,⟨Z2659,(R Z6721 u70 70),Z2659,Z2659⟩,⟨Z3375,Z7296,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z7651,(R u1 Z42 1)⟩,⟨Z969,Z4847,Z969,Z969⟩,⟨Z1942,(R Z5956 u70 70),Z1942,Z1942⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6907 u70 70) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨Z1277,Z5025,Z1277,Z1277⟩,⟨(R u108 Z2278 108),(R Z6176 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3097 u44 44),(R Z7042 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4262 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1467,(R Z5318 u86 86),Z1467,Z1467⟩,⟨(R u113 Z2528 113),(R (R Z6506 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),(R Z7201 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4590,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1751,Z5652,Z1751,Z1751⟩,⟨(R u84 Z2693 84),(R Z6751 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3456,Z7351,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7688,(R u65 Z117 65)⟩,⟨Z1046,Z4899,Z1046,Z1046⟩,⟨Z2016,(R (R Z6003 u40 40) u104 104),Z2016,Z2016⟩,⟨(R u49 Z2930 49),(R Z6935 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1299 26),(R Z5076 u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2312,(R Z6222 u82 82),Z2312,Z2312⟩,⟨Z3124,(R (R Z7100 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z565,(R Z4306 u86 86),Z565,Z565⟩,⟨Z1499,(R Z5373 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),(R Z7236 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z5767,Z1809,Z1809⟩,⟨Z2753,Z6807,Z2753,Z2753⟩,⟨Z3505,Z7433,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3799,(R Z7729 u110 110),(R Z166 u20 20)⟩,⟨Z1093,(R Z4944 u86 86),Z1093,Z1093⟩,⟨Z2125,(R Z6062 u70 70),Z2125,Z2125⟩,⟨(R Z2986 u42 42),(R (R (R Z6975 u40 40) u70 70) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),Z4070,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1356,Z5135,Z1356,Z1356⟩,⟨Z2363,Z6304,Z2363,Z2363⟩,⟨Z3175,(R (R Z7130 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u108 Z610 108),Z4366,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1520,(R Z5404 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2597 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z7262 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z765 15),Z4715,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z1852 108),Z5802,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2791,(R Z6835 u110 110),Z2791,Z2791⟩,⟨Z3572,(R (R Z7571 u40 40) u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R (R Z7581 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),Z4728,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1867 u104 104),Z5809,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2802 u86 86),Z6848,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u84 Z177 84),Z3814,(R (R (R Z7750 u40 40) u104 104) u110 110),(R u84 Z177 84)⟩,⟨(R Z1098 u24 24),(R Z4951 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 Z2170 106),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3003 106),(R Z6982 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4088,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,Z5152,Z1370,Z1370⟩,⟨(R Z2373 u42 42),(R (R Z6322 u40 40) u104 104),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3196,(R (R Z7138 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4456,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5412 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2623 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3323,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7633,(R u65 Z29 65)⟩,⟨Z917,Z4759,Z917,Z917⟩,⟨Z1920,Z5859,Z1920,Z1920⟩,⟨(R u127 Z2847 127),(R Z6886 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R (R Z7801 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5000,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2235,Z6136,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4158,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1404,Z5182,Z1404,Z1404⟩,⟨(R u49 Z2509 49),Z6456,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3228 u110 110),(R Z7179 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z688,Z4572,Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5613,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u20 20),Z6735,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3397,Z7322,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R Z7663 u110 110),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),Z4866,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5968,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u88 Z2892 88),(R (R Z6915 u70 70) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z273,Z3974,Z273,Z273⟩,⟨Z1287,Z5033,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6192 u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3107 108),(R Z7051 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4278 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R Z5343 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z6536,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4607,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,Z5679,Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,(R (R Z7381 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7695,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),Z4911,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2028 u104 104),Z6026,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6943 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4034,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1304 26),(R Z5083 u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2343 u110 110),Z6244,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3136 63),Z7108,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z586,Z4332,Z586,Z586⟩,⟨(R u32 Z1504 32),(R Z5380 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2550 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7245 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4688,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,Z5780,Z1815,Z1815⟩,⟨Z2769,Z6818,Z2769,Z2769⟩,⟨Z3527,Z7442,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7587,(R u1 Z15 1)⟩,⟨(R u79 Z793 79),Z4738,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1893,Z5813,Z1893,Z1893⟩,⟨Z2806,Z6854,Z2806,Z2806⟩⟩,⟨⟨(R u84 Z184 84),Z3828,(R Z7765 u110 110),(R u84 Z184 84)⟩,⟨Z1141,Z4963,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6092 u70 70),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3018,(R Z6989 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z5156,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6344,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),Z4476,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5416 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6706,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3658,Z7642,Z35⟩,⟨(R Z940 u20 20),(R Z4789 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1929,Z5867,Z1929,Z1929⟩,⟨Z2855,(R (R Z6897 u70 70) u110 110),Z2855,Z2855⟩⟩,⟨⟨(R Z244 u70 70),Z3866,(R (R (R Z7827 u40 40) u104 104) u110 110),(R Z244 u70 70)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5017,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6144 u40 40) u104 104),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3068,(R Z7034 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u106 Z492 106),Z4176,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u32 Z1413 32),Z5186,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2516 49),(R (R Z6468 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3234 63),(R Z7187 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z692,Z4577,Z692,Z692⟩,⟨Z1712,Z5623,Z1712,Z1712⟩,⟨(R u84 Z2682 84),Z6739,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3432,Z7333,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R (R Z7670 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4872,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R Z1975 u70 70) u110 110),Z5984,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R u88 Z2903 88),(R Z6920 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3986 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1292 26),Z5050,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2287 108),(R Z6204 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3111 108),Z7066,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4290 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1490,(R Z5351 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6548,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),(R Z7227 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4633,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1789,Z5756,Z1789,Z1789⟩,⟨(R u113 Z2733 113),Z6768,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3489,Z7412,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z146,Z3767,(R (R Z7705 u40 40) u104 104),Z146⟩,⟨Z1075,Z4918,Z1075,Z1075⟩,⟨(R Z2105 u42 42),(R Z6040 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2956 113),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z4044,Z364,Z364⟩,⟨(R u26 Z1308 26),Z5092,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2350,Z6264,Z2350,Z2350⟩,⟨(R u127 Z3153 127),Z7115,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4350,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5385 u86 86),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2570 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),(R Z7249 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z758,Z4698,Z758,Z758⟩,⟨Z1822,Z5784,Z1822,Z1822⟩,⟨Z2777,(R (R Z6822 u40 40) u104 104),Z2777,Z2777⟩,⟨Z3538,(R (R (R Z7470 u40 40) u104 104) u110 110),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7596,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4743,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1900,Z5824,Z1900,Z1900⟩,⟨(R u63 Z2815 63),(R (R Z6866 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3832,(R (R (R Z7778 u40 40) u104 104) u110 110),Z194⟩,⟨(R u88 Z1156 88),Z4982,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,(R Z6104 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R (R Z6997 u70 70) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5161,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6416,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,(R Z7167 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),Z4494,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5469,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2647,(R Z6718 u70 70),Z2647,Z2647⟩,⟨Z3357,(R Z7291 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R Z7648 u110 110),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R Z4797 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1933,Z5871,Z1933,Z1933⟩,⟨(R Z2880 u40 40),(R (R Z6902 u70 70) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z262,Z3879,(R (R Z7831 u40 40) u104 104),Z262⟩,⟨Z1261,Z5021,Z1261,Z1261⟩,⟨(R u108 Z2275 108),Z6164,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3094 u44 44),(R Z7038 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),Z4188,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5191,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6492,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z709,Z4585,Z709,Z709⟩,⟨(R Z1736 u42 42),Z5647,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2688 84),Z6746,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3439,Z7342,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R Z7684 u110 110),(R u1 Z104 1)⟩,⟨Z1032,Z4890,Z1032,Z1032⟩,⟨(R Z2001 u40 40),Z5996,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6931 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4002,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1296 26),Z5054,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2301,(R Z6212 u82 82),Z2301,Z2301⟩,⟨(R u108 Z3116 108),Z7095,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4300 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R Z5359 u86 86),Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z6572,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4640,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1798,Z5760,Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6782,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3496,(R (R Z7427 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3793,(R (R Z7716 u40 40) u104 104),(R Z162 u20 20)⟩,⟨Z1084,(R Z4939 u86 86),Z1084,Z1084⟩,⟨(R u106 Z2112 106),(R Z6058 u70 70),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2966,(R Z6972 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4058 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,Z5129,Z1343,Z1343⟩,⟨Z2357,Z6272,Z2357,Z2357⟩,⟨(R u127 Z3164 127),(R (R Z7121 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4360,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u32 Z1516 32),(R Z5389 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2594,(R (R (R Z6640 u40 40) u104 104) u110 110),Z2594,Z2594⟩,⟨(R u127 Z3296 127),(R Z7255 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4710,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5788,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2782,Z6829,Z2782,Z2782⟩,⟨Z3559,(R Z7485 u110 110),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R (R Z7617 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4748,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6882,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,Z7795,(R u1 Z206 1)⟩,⟨(R u88 Z1165 88),Z4989,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 Z2217 108),Z6120,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3049 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,⟨(R u26 Z1397 26),Z5168,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2477 u44 44),(R Z6434 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3224 u110 110),(R Z7173 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4506,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5503,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2664,Z2664⟩,⟨Z3378,(R (R Z7300 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R (R Z7653 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4859,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6909 u70 70) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3885,Z269,Z269⟩,⟨(R Z1282 u90 90),Z5026,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6184 u82 82),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3099,(R Z7043 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),(R Z4264 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1470 u31 31),(R Z5321 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2529 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),(R Z7215 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4592,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u106 Z1755 106),Z5663,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2694,(R Z6752 u82 82),Z2694,Z2694⟩,⟨Z3458,(R (R Z7355 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7689,(R u65 Z118 65)⟩,⟨Z1048,Z4901,Z1048,Z1048⟩,⟨Z2022,(R (R Z6004 u40 40) u104 104),Z2022,Z2022⟩,⟨(R u49 Z2932 49),(R Z6936 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4028,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1300 26),(R Z5078 u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2314,(R Z6226 u82 82),Z2314,Z2314⟩,⟨(R u63 Z3125 63),Z7104,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z567,(R Z4308 u86 86),Z567,Z567⟩,⟨Z1500,(R Z5374 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6580,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R Z7237 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4678,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,Z5775,Z1810,Z1810⟩,⟨Z2757,Z6808,Z2757,Z2757⟩,⟨Z3506,Z7434,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3800,Z7732,(R Z167 u20 20)⟩,⟨Z1094,(R Z4947 u86 86),Z1094,Z1094⟩,⟨Z2135,(R Z6064 u70 70),Z2135,Z2135⟩,⟨Z2992,(R (R Z6978 u70 70) u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u88 Z396 88),Z4072,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1361,Z5136,Z1361,Z1361⟩,⟨Z2364,Z6306,Z2364,Z2364⟩,⟨Z3177,(R Z7133 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z611 108),Z4368,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1536,(R Z5405 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R Z7263 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4716,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u108 Z1853 108),Z5803,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2793,Z6836,Z2793,Z2793⟩,⟨Z3575,Z7575,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R Z7584 u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4732,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5810,Z1871,Z1871⟩,⟨(R Z2803 u86 86),(R (R Z6849 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u84 Z179 84),Z3817,(R (R Z7751 u40 40) u104 104),(R u84 Z179 84)⟩,⟨(R Z1100 u24 24),Z4953,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2171 106),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3005 106),(R Z6984 u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4092,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,Z5153,Z1371,Z1371⟩,⟨(R Z2374 u42 42),(R (R Z6323 u40 40) u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3197,Z7142,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),Z4462,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5413 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2624 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R (R Z7636 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z934,Z4764,Z934,Z934⟩,⟨Z1922,Z5863,Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R Z6889 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R (R Z7802 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5012,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2241,Z6140,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R Z7031 u70 70) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4170,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5183,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u49 Z2510 49),Z6460,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3229 u110 110),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z689,Z4574,Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5615,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u20 20),Z6736,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3399,(R (R Z7325 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,Z7664,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4867,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),Z5972,(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨Z2896,(R (R Z6916 u70 70) u82 82),Z2896,Z2896⟩⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,⟨(R u26 Z1289 26),Z5034,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6194 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3108,(R Z7052 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z539 79),(R Z4280 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1481,(R Z5344 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),(R Z7224 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4608,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1786,Z5683,Z1786,Z1786⟩,⟨(R u113 Z2727 113),(R Z6761 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R (R Z7382 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7696,(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z4912,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,Z6028,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6945 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z4036,Z349,Z349⟩,⟨(R u26 Z1305 26),(R Z5084 u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2344 u110 110),Z6248,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3140 63),Z7109,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4334,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1505 26),(R Z5381 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R Z7246 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4692,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z5781,Z1817,Z1817⟩,⟨Z2773,Z6819,Z2773,Z2773⟩,⟨Z3528,Z7443,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7590 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R Z810 u96 96),Z4739,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1894,Z5814,Z1894,Z1894⟩,⟨(R u63 Z2808 63),Z6855,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u84 Z186 84),Z3829,Z7766,(R u84 Z186 84)⟩,⟨Z1142,Z4964,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6094 u70 70),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6990 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,Z5157,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6404,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,(R (R Z7155 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),Z4478,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6713 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3328,(R (R Z7288 u82 82) u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,Z7643,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z4790 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1930,Z5868,Z1930,Z1930⟩,⟨Z2859,(R Z6898 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z250,Z3868,(R (R (R Z7828 u40 40) u104 104) u110 110),Z250⟩,⟨Z1235,Z5018,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6148,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3071,(R Z7035 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z496,Z4178,Z496,Z496⟩,⟨(R u84 Z1428 84),Z5187,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2517 49),Z6472,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3237 63),(R Z7190 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4579,Z694,Z694⟩,⟨(R Z1733 u42 42),Z5628,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u84 Z2683 84),(R (R Z6741 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3433,Z7334,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3721,(R (R Z7671 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z1023,Z4874,Z1023,Z1023⟩,⟨(R (R (R Z1976 u70 70) u104 104) u110 110),Z5988,(R (R (R Z1976 u70 70) u104 104) u110 110),(R (R (R Z1976 u70 70) u104 104) u110 110)⟩,⟨(R Z2906 u104 104),(R Z6921 u70 70),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3988 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1293 26),Z5051,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 Z2288 108),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3112,Z7070,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z550 79),(R Z4292 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z5353 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6558,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),(R Z7228 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4634,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z5757,Z1791,Z1791⟩,⟨(R u113 Z2738 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3491,(R Z7419 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3771,(R Z7708 u110 110),Z152⟩,⟨Z1081,Z4919,Z1081,Z1081⟩,⟨(R Z2107 u42 42),(R Z6044 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z6967 u70 70) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4046,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1311 26),Z5098,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2351,(R (R Z6266 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z7116,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4354,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5386 u86 86),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2572 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4704,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1828,Z5785,Z1828,Z1828⟩,⟨Z2778,Z6826,Z2778,Z2778⟩,⟨Z3540,(R (R Z7471 u40 40) u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7598 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4745,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1901,Z5828,Z1901,Z1901⟩,⟨(R u63 Z2820 63),(R (R Z6867 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3842,(R (R Z7779 u40 40) u104 104),(R u1 Z199 1)⟩,⟨(R u88 Z1158 88),Z4983,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2203,Z6107,Z2203,Z2203⟩,⟨(R u63 Z3031 63),(R Z6998 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5162,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6420,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R Z7168 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),Z4498,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5471,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2652,(R Z6719 u70 70),Z2652,Z2652⟩,⟨Z3359,(R Z7292 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,Z7649,(R u1 Z40 1)⟩,⟨(R u84 Z951 84),Z4809,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1934,Z5872,Z1934,Z1934⟩,⟨(R Z2881 u24 24),(R (R Z6905 u70 70) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z263,Z3880,(R (R Z7832 u40 40) u104 104),Z263⟩,⟨Z1273,Z5023,Z1273,Z1273⟩,⟨(R u108 Z2276 108),Z6168,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3095 u44 44),(R Z7040 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4254 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6496,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4587,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1737 u42 42),Z5648,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2691 84),Z6747,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3445,Z7343,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,Z7686,(R u65 Z115 65)⟩,⟨Z1038,Z4892,Z1038,Z1038⟩,⟨(R Z2002 u40 40),Z6000,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),(R Z6933 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4014,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1297 26),Z5055,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2302,(R (R Z6218 u82 82) u110 110),Z2302,Z2302⟩,⟨(R u108 Z3117 108),Z7096,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4302 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z5361 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2543 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R (R Z7234 u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),Z4644,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1801,Z5764,Z1801,Z1801⟩,⟨(R u113 Z2745 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3498,(R Z7430 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R (R Z7717 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z1085,(R Z4942 u86 86),Z1085,Z1085⟩,⟨(R u106 Z2115 106),(R Z6059 u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u26 Z2969 26),(R Z6973 u70 70),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4060 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1349,Z5130,Z1349,Z1349⟩,⟨Z2358,(R Z6280 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z7127,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4362,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u26 Z1517 26),(R Z5393 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2595 49),(R (R Z6642 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3298 127),(R Z7256 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4712,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z1846 108),Z5791,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2787,Z6830,Z2787,Z2787⟩,⟨Z3564,Z7486,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R Z7628 u110 110),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4749,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z5856,Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6883,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3854,Z7796,(R u1 Z211 1)⟩,⟨Z1168,Z4990,Z1168,Z1168⟩,⟨(R u108 Z2223 108),Z6124,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3050 127),(R (R (R (R Z7018 u40 40) u70 70) u104 104) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨(R u26 Z1398 26),Z5171,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2478 u40 40),Z6438,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3225,(R Z7175 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z669,Z4510,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u20 20),(R (R Z6727 u70 70) u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3380,Z7305,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,Z7657,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4860,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1944,Z5959,Z1944,Z1944⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨(R Z1283 u90 90),Z5027,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6186 u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3100 108),(R Z7044 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4266 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u31 31),(R Z5323 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2530 113),Z6512,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R Z7216 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4600,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u106 Z1756 106),Z5668,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2700,(R Z6753 u82 82),Z2700,Z2700⟩,⟨Z3460,(R (R Z7363 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R (R Z7690 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1063,Z4903,Z1063,Z1063⟩,⟨(R Z2024 u104 104),(R Z6014 u110 110),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6938 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4030,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1301 26),(R Z5079 u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2338,(R Z6228 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3126 63),Z7105,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z573,(R Z4310 u86 86),Z573,Z573⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5376 u86 86),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2547 49),(R Z6588 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7238 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4679,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,Z5776,Z1812,Z1812⟩,⟨Z2762,(R (R Z6811 u40 40) u104 104),Z2762,Z2762⟩,⟨Z3517,(R (R Z7437 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3810,(R (R Z7734 u40 40) u104 104),(R u84 Z173 84)⟩,⟨Z1095,(R Z4948 u86 86),Z1095,Z1095⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6068 u70 70),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z2994 106),(R Z6979 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4074,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1364 u31 31),Z5137,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2368,Z6307,Z2368,Z2368⟩,⟨Z3189,Z7134,Z3189,Z3189⟩⟩,⟨⟨Z612,Z4422,Z612,Z612⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5408 u86 86),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,(R Z7264 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z767 15),Z4718,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z1858 108),Z5805,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2796,Z6839,Z2796,Z2796⟩,⟨Z3578,Z7576,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34092 ok34092)
