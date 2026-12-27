import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s15008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 972875382422962226) (lf 57349) (lf 57349)) (node (lf 131954281660560) (lf 990910672525819992) (lf 131954281660560) (lf 131954281660560)) (lf 68725718605853) (lf 3375485)) (node (node (lf 42333143932939) (lf 74774575808520) (lf 42333143932939) (lf 42333143932939)) (lf 66524816023577) (lf 7986798679) (lf 1117004865827602456)) (node (node (lf 48929945329673) (lf 118754235842572) (lf 48929945329673) (lf 48929945329673)) (lf 98531217821732469624815622) (lf 8658067521) (lf 1116988373153251374)) (node (node (lf 12953329809) (lf 108858899480612) (lf 12953329809) (lf 12953329809)) (lf 102158438002440724053245970) (lf 3440961) (lf 131955220676686))) (node (node (node (lf 1409359877) (lf 122610042896472) (lf 1409359877) (lf 1409359877)) (lf 33538661834773) (lf 778327) (lf 1116971880478343184)) (node (node (lf 13892968591) (lf 81371645247500) (lf 13892968591) (lf 13892968591)) (lf 138001260044443) (lf 136905775325369) (lf 105563585773596)) (node (node (lf 12550643867) (lf 7969795161945964691476) (lf 12550643867) (lf 12550643867)) (lf 57730333745161) (lf 3318163) (lf 105565330604086)) (node (node (lf 22542605918217) (lf 972868784883204134) (lf 22542605918217) (lf 22542605918217)) (lf 12544200349672429731860) (lf 3178833) (lf 74773166129160))) (node (node (node (lf 11208351879) (lf 945830694041518088) (lf 11208351879) (lf 11208351879)) (lf 12148162708) (lf 13282160193960348811304) (lf 7896134284241535614992)) (node (node (lf 14161207443) (lf 91266444738572) (lf 14161207443) (lf 14161207443)) (lf 68723839311901) (lf 68727329366077) (lf 864791188308672552)) (node (node (lf 121506840682645) (lf 91266444738596) (lf 121506840682645) (lf 121506840682645)) (lf 119860593516682) (lf 3391773) (lf 138550948364346)) (node (node (lf 11678343306) (lf 828760191998033970) (lf 11678343306) (lf 11678343306)) (lf 66526426882133) (lf 3277145) (lf 6375833612))) (node (node (node (lf 110510650499205) (lf 74773770305544) (lf 110510650499205) (lf 110510650499205)) (lf 31339772813337) (lf 131957436039342) (lf 327704)) (node (node (lf 98966516703378) (lf 111055640952844) (lf 98966516703378) (lf 98966516703378)) (lf 12953526433) (lf 2105595) (lf 13825065000)) (node (node (lf 1826977) (lf 891813885987192868) (lf 1826977) (lf 1826977)) (lf 5302231113) (lf 3522857) (lf 117661166649416)) (node (node (lf 11142328850567594852366) (lf 108858899480636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16644776136) (lf 3309929) (lf 122605479460884)))) (node (node (node (node (lf 90119) (lf 990900776048754758) (lf 90119) (lf 90119)) (lf 92487031319405306755432466) (lf 68725718491165) (lf 3506557)) (node (node (lf 5167620109) (lf 8117540244724680163336) (lf 5167620109) (lf 5167620109)) (lf 136902151184567) (lf 16577650871) (lf 14362001432)) (node (node (lf 84628054252196339615170568) (lf 7785480204) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 963883583378350214) (lf 17249050873) (lf 7379562419573154644020)) (node (node (lf 3557105701) (lf 115455969345572) (lf 3557105701) (lf 3557105701)) (lf 14631485651) (lf 3547567) (lf 14362001492))) (node (node (node (lf 2483200005) (lf 7248609375) (lf 2483200005) (lf 2483200005)) (lf 64324987412501) (lf 1827023) (lf 963849490866176016)) (node (node (lf 10035172900632860393480) (lf 4026826764) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 4362575931) (lf 136905708208312) (lf 10469670940)) (node (node (lf 14698373275) (lf 828743703081713684) (lf 14698373275) (lf 14698373275)) (lf 14564270217) (lf 3293449) (lf 113261912113206)) (node (node (lf 57727112241161) (lf 891803992932794406) (lf 57727112241161) (lf 57727112241161)) (lf 103367511432038939215151174) (lf 3293521) (lf 122604673794056))) (node (node (node (lf 1122313) (lf 74774038544392) (lf 1122313) (lf 1122313)) (lf 101717107957927) (lf 8389501035) (lf 117657408552976)) (node (node (lf 7748434236364146507923) (lf 945849385739436044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389107741) (lf 114852675792886373586534460) (lf 1135009369000722472)) (node (node (lf 120956816408724) (lf 891806189405683748) (lf 120956816408724) (lf 120956816408724)) (lf 5167996941) (lf 3522845) (lf 9150503900445091135552)) (node (node (lf 2885984269) (lf 97864319991858) (lf 2885984269) (lf 2885984269)) (lf 66526426882073) (lf 3490139) (lf 111057050353676))) (node (node (node (lf 109960827576454) (lf 747672308961034248) (lf 109960827576454) (lf 109960827576454)) (lf 66524816023607) (lf 7584194665) (lf 12080021528)) (node (node (lf 1237015) (lf 7785119756) (lf 1237015) (lf 1237015)) (lf 614467) (lf 2105535) (lf 14362001448)) (node (node (lf 1826971) (lf 101162317971492) (lf 1826971) (lf 1826971)) (lf 5302198289) (lf 3440943) (lf 138551887888456)) (node (node (lf 16040452267) (lf 118754235842620) (lf 16040452267) (lf 16040452267)) (lf 104575551798932480008470554) (lf 3482023) (lf 111057050353700)))) (node (node (node (node (lf 1138821) (lf 111057922941002) (lf 1138821) (lf 1138821)) (lf 100067639189650) (lf 121510733389981) (lf 3441023)) (node (node (lf 9731956875) (lf 74774576168968) (lf 9731956875) (lf 9731956875)) (lf 136352328261814) (lf 66528306077753) (lf 16912449560)) (node (node (lf 1946378251) (lf 828743699055018004) (lf 1946378251) (lf 1946378251)) (lf 1646665) (lf 17249018049) (lf 112162266251316)) (node (node (lf 88859811084653856798556166) (lf 120953259130916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 64327403610195) (lf 3260743) (lf 16912449620))) (node (node (node (lf 2617319431) (lf 666607512983797768) (lf 2617319431) (lf 2617319431)) (lf 31339638464533) (lf 7047274567) (lf 98965710602256)) (node (node (lf 1204243) (lf 118753161674764) (lf 1204243) (lf 1204243)) (lf 4094124061) (lf 8389615675) (lf 927837185984806952)) (node (node (lf 33537050976269) (lf 81371645575188) (lf 33537050976269) (lf 33537050976269)) (lf 99740291233317385855918146) (lf 3293461) (lf 136351656640566)) (node (node (lf 57728185999369) (lf 91267250585638) (lf 57728185999369) (lf 57728185999369)) (lf 119311441748167) (lf 3277139) (lf 990866691188293640))) (node (node (node (lf 13745036271621) (lf 747672307484622856) (lf 13745036271621) (lf 13745036271621)) (lf 7010591510958326464662) (lf 13429788193594314408012) (lf 85764591550488)) (node (node (lf 46732801155093) (lf 93466273333260) (lf 46732801155093) (lf 46732801155093)) (lf 516143) (lf 140754468946140) (lf 1116998268757737512)) (node (node (lf 221207) (lf 93466273333284) (lf 221207) (lf 221207)) (lf 7315496973) (lf 3178789) (lf 136352327729216)) (node (node (lf 7315218445) (lf 101162049568824) (lf 7315218445) (lf 7315218445)) (lf 66526426767385) (lf 3318163) (lf 120952655151116))) (node (node (node (lf 2885804043) (lf 747672312719130632) (lf 2885804043) (lf 2885804043)) (lf 35737953542185) (lf 7852679251) (lf 12482723864)) (node (node (lf 12282159251) (lf 972888576092618764) (lf 12282159251) (lf 12282159251)) (lf 1646725) (lf 2023663) (lf 16912449576)) (node (node (lf 2214830105) (lf 115454224334884) (lf 2214830105) (lf 2214830105)) (lf 7583932433) (lf 3309875) (lf 131955086458956)) (node (node (lf 8781505959233624260750) (lf 7785480252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 121510733439131) (lf 3342709) (lf 120952655151140)))) (node (node (node (node (lf 1204363) (lf 115455969452114) (lf 1204363) (lf 1204363)) (lf 33538930286643) (lf 138553297944732) (lf 12080144436)) (node (node (lf 11745222795) (lf 81367887151116) (lf 11745222795) (lf 11745222795)) (lf 94905178124558541550600218) (lf 113643749955258445950812216) (lf 1116978477548240924)) (node (node (lf 6107127819) (lf 81371108507668) (lf 6107127819) (lf 6107127819)) (lf 57729259986953) (lf 3195139) (lf 119858847760436)) (node (node (lf 11678310534) (lf 765703203366191142) (lf 11678310534) (lf 11678310534)) (lf 64327672078421) (lf 3195211) (lf 136355548954736))) (node (node (node (lf 9597689991) (lf 828737101985054728) (lf 9597689991) (lf 9597689991)) (lf 64325524299813) (lf 57731273269289) (lf 7527172381168909221904)) (node (node (lf 10403094675) (lf 828753594659684364) (lf 10403094675) (lf 10403094675)) (lf 35738221977629) (lf 16846119099) (lf 864790088797028392)) (node (node (lf 85837127663781805736280076) (lf 801731996492808228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 113813212455051) (lf 3424537) (lf 9298059835337991585850)) (node (node (lf 7181033515) (lf 945849387484594218) (lf 7181033515) (lf 7181033515)) (lf 9076798002144061571222) (lf 3359063) (lf 6375637004))) (node (node (node (lf 79791760605869319544422404) (lf 74770817515528) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 9076653868811560468630) (lf 7449731119) (lf 100059182333976)) (node (node (lf 99516339626131) (lf 972878680487821324) (lf 99516339626131) (lf 99516339626131)) (lf 1564847) (lf 1056887) (lf 13422362664)) (node (node (lf 86441664369572614215221262) (lf 97863514603556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1071978770998051014) (lf 3326245) (lf 8855355999663247949896)) (node (node (lf 7315365901) (lf 909828287046959160) (lf 7315365901) (lf 7315365901)) (lf 14564376776) (lf 3260771) (lf 7785406476))) (node (node (node (lf 13624369291) (lf 828737105206640648) (lf 13624369291) (lf 13624369291)) (lf 66524279119913) (lf 13724918087124272185396) (lf 1116998268757737496)) (node (node (lf 14429905047) (lf 115455700910092) (lf 14429905047) (lf 14429905047)) (lf 47834058006599) (lf 9445859000902036996286) (lf 112161863598126)) (node (node (lf 4362346521) (lf 7248248868) (lf 4362346521) (lf 4362346521)) (lf 1513271052682756112) (lf 3473723) (lf 963883575726997582)) (node (node (lf 16174817425) (lf 990902975944425546) (lf 16174817425) (lf 16174817425)) (lf 9224371956382669815962) (lf 3506553) (lf 14966161444))))) (node (node (node (node (node (lf 90117) (lf 6980100156) (lf 90117) (lf 90117)) (node (lf 16107700368) (lf 118754504409176) (lf 16107700368) (lf 16107700368)) (lf 68725718556749) (lf 3391869)) (node (node (lf 1946296333) (lf 891787500258377736) (lf 1946296333) (lf 1946296333)) (lf 66524279021593) (lf 7986667575) (lf 13825064984)) (node (node (lf 84626873552489231146975240) (lf 118754504278028) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 118211393167559) (lf 8658034801) (lf 9150666020136072118318)) (node (node (lf 303139) (lf 972888576092618788) (lf 303139) (lf 303139)) (lf 102158438020455122562727954) (lf 3473729) (lf 136353267253326))) (node (node (node (lf 2483101701) (lf 122610311299164) (lf 2483101701) (lf 2483101701)) (lf 64325524299827) (lf 778319) (lf 85771570872336)) (node (node (lf 7600842263877932630150) (lf 91262015537164) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 855786745484361882) (lf 141303956054201) (lf 109961632350236)) (node (node (lf 14698127515) (lf 801722104512135188) (lf 14698127515) (lf 14698127515)) (lf 14564270279) (lf 3326211) (lf 9150449851752004452406)) (node (node (lf 57727112241189) (lf 91266444918822) (lf 57727112241189) (lf 57727112241189)) (lf 12544308438262711230484) (lf 3211601) (lf 122604673400840))) (node (node (node (lf 13355835527) (lf 972852292208394248) (lf 13355835527) (lf 13355835527)) (lf 12349513876) (lf 13282196222757367775272) (lf 8043708236831480463376)) (node (node (lf 12013756563) (lf 91266713174028) (lf 12013756563) (lf 12013756563)) (lf 4094074909) (lf 114852675792889672658419804) (lf 12214255656)) (node (node (lf 87971467575444) (lf 91266713174052) (lf 87971467575444) (lf 87971467575444)) (lf 1679437) (lf 3440925) (lf 109964048269376)) (node (node (lf 12483649674) (lf 828760195756130354) (lf 12483649674) (lf 12483649674)) (lf 48934106603545) (lf 3391835) (lf 14965768204))) (node (node (node (lf 79174032212100) (lf 74774038741000) (lf 79174032212100) (lf 79174032212100)) (lf 66524279136309) (lf 1974385) (lf 136347495235608)) (node (node (lf 98966046916740) (lf 118753161871372) (lf 98966046916740) (lf 98966046916740)) (lf 17248559289) (lf 2105591) (lf 1117005965339246632)) (node (node (lf 1269911) (lf 909828284765110308) (lf 1269911) (lf 1269911)) (lf 7583948877) (lf 3457325) (lf 119860189937736)) (node (node (lf 11142328850567594819598) (lf 111057922768956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1794139) (lf 3178861) (lf 6375833636)))) (node (node (node (node (lf 286739) (lf 122608834904134) (lf 286739) (lf 286739)) (lf 102816619602099) (lf 12839492372788973043788) (lf 3539325)) (node (node (lf 1171471) (lf 972852293282758664) (lf 1171471) (lf 1171471)) (lf 136902151184565) (lf 2039929) (lf 14630469656)) (node (node (lf 84628054252200188107210760) (lf 7785512972) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 113263121064070) (lf 17249050865) (lf 105565196386356)) (node (node (lf 10773132748219717271556) (lf 118754235842596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 119861130453138) (lf 3162439) (lf 14630469716))) (node (node (node (lf 10000343173) (lf 14966161512) (lf 10000343173) (lf 10000343173)) (lf 33538930286629) (lf 942183) (lf 9664004112)) (node (node (lf 9731956873) (lf 108856349065228) (lf 9731956873) (lf 9731956873)) (lf 35738222026781) (lf 1153058410315055288) (lf 131951865233436)) (node (node (lf 1286173) (lf 972858889278554132) (lf 1286173) (lf 1286173)) (lf 118760746303624) (lf 3326217) (lf 12214501430)) (node (node (lf 31338833158153) (lf 945847188461338662) (lf 31338833158153) (lf 31338833158153)) (lf 103366625961301253300994070) (lf 3342673) (lf 891787499385962504))) (node (node (node (lf 13745036271623) (lf 74774575415304) (lf 13745036271623) (lf 13745036271623)) (lf 101717107957911) (lf 8389533805) (lf 131951059927056)) (node (node (lf 1220629) (lf 972870983906312204) (lf 1220629) (lf 1220629)) (lf 532543) (lf 140754468946140) (lf 918839882200645672)) (node (node (lf 120957017759892) (lf 972870983906312228) (lf 120957017759892) (lf 120957017759892)) (lf 59928551710733) (lf 3440927) (lf 113262583201856)) (node (node (lf 7315218469) (lf 972875383832248370) (lf 7315218469) (lf 7315218469)) (lf 66526426865737) (lf 3539291) (lf 115455096930316))) (node (node (node (lf 109960827576452) (lf 7969741112153366380552) (lf 109960827576452) (lf 109960827576452)) (lf 31339772715033) (lf 8657969257) (lf 864791188308672536)) (node (node (lf 3691192343) (lf 972886377069330444) (lf 3691192343) (lf 3691192343)) (lf 680003) (lf 2056439) (lf 14630469672)) (node (node (lf 1237135) (lf 101162854842404) (lf 1237135) (lf 1237135)) (lf 7583948817) (lf 3457327) (lf 113263388508236)) (node (node (lf 11745419407) (lf 118754504278076) (lf 11745419407) (lf 11745419407)) (lf 104576584825608357357961242) (lf 3178869) (lf 115455096930340)))) (node (node (node (node (lf 1204357) (lf 972892974609006674) (lf 1204357) (lf 1204357)) (lf 102266662445202) (lf 139103053766813) (lf 327715)) (node (node (lf 9731956871) (lf 74774576201736) (lf 9731956871) (lf 9731956871)) (lf 136352328261812) (lf 66528305946681) (lf 810733698323644444)) (node (node (lf 3959660571) (lf 81367887282196) (lf 3959660571) (lf 3959660571)) (lf 7047028807) (lf 17248952513) (lf 113261777895476)) (node (node (lf 88859811120682653817520134) (lf 7248609316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 48933972369429) (lf 3293511) (lf 131955757547606))) (node (node (node (lf 4764803079) (lf 74769206706184) (lf 4764803079) (lf 4764803079)) (lf 64325255864357) (lf 7047274535) (lf 100065222246416)) (node (node (lf 3422724115) (lf 6979616780) (lf 3422724115) (lf 3422724115)) (lf 8389107771) (lf 8255135803) (lf 11677319208)) (node (node (lf 51129237020685) (lf 945837292856688660) (lf 51129237020685) (lf 51129237020685)) (lf 99739700883462732043010058) (lf 3326229) (lf 9150666024534118629430)) (node (node (lf 10920940896786378440712) (lf 828755797172748330) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 135804116164807) (lf 3293523) (lf 122604674154504))) (node (node (node (lf 22541666230281) (lf 765686706262540296) (lf 22541666230281) (lf 22541666230281)) (lf 9076653869361651925158) (lf 1957999) (lf 810733698323546136)) (node (node (lf 46732801187861) (lf 101159096745996) (lf 46732801187861) (lf 46732801187861)) (lf 1581247) (lf 16980590812) (lf 918844280247222312)) (node (node (lf 221199) (lf 828760191729549348) (lf 221199) (lf 221199)) (lf 14832738507) (lf 3195173) (lf 138551351017536)) (node (node (lf 4093943821) (lf 101162318004280) (lf 4093943821) (lf 4093943821)) (lf 12691900403601495457864) (lf 3514795) (lf 6980100108))) (node (node (node (lf 11476787339) (lf 765686710691774472) (lf 11476787339) (lf 11476787339)) (lf 35737953542169) (lf 7852679219) (lf 918839882200645656)) (node (node (lf 14429642899) (lf 990902974870536204) (lf 14429642899) (lf 14429642899)) (lf 1679493) (lf 2023647) (lf 1117024657037197352)) (node (node (lf 2214830097) (lf 118753161871396) (lf 2214830097) (lf 2214830097)) (lf 7583899665) (lf 3424567) (lf 136353133035596)) (node (node (lf 12953444497) (lf 7785513020) (lf 12953444497) (lf 12953444497)) (lf 120410684874907) (lf 3252619) (lf 6980100132)))) (node (node (node (node (lf 80273610948740) (lf 990910671653404760) (lf 80273610948740) (lf 80273610948740)) (lf 31339638579237) (lf 1135028616763637916) (lf 79167521751056)) (node (node (lf 13892706443) (lf 945837291111350284) (lf 13892706443) (lf 13892706443)) (lf 102816351084699) (lf 113643491687329514818043960) (lf 1134992876326158364)) (node (node (lf 6107389979) (lf 81371645378580) (lf 6107389979) (lf 6107389979)) (lf 7047159881) (lf 3219847) (lf 131953475846196)) (node (node (lf 12215181446) (lf 828753594928267302) (lf 12215181446) (lf 12215181446)) (lf 64327403610133) (lf 3260747) (lf 138554572243056))) (node (node (node (lf 10134560903) (lf 74770817318920) (lf 10134560903) (lf 10134560903)) (lf 64325524299797) (lf 66528037642281) (lf 109960827043856)) (node (node (lf 12013707411) (lf 91263491948556) (lf 12013707411) (lf 12013707411)) (lf 68723839311925) (lf 138555311210682) (lf 98961684070440)) (node (node (lf 85837127663780156267462668) (lf 828753594659684388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 119860593524939) (lf 3473689) (lf 12482936890)) (node (node (lf 102816082649227) (lf 972870985248866346) (lf 102816082649227) (lf 102816082649227)) (lf 9076798002144061472918) (lf 3424599) (lf 14965571596))) (node (node (node (lf 79791760605869320014209030) (lf 891787497707962376) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 1515577) (lf 16175194319) (lf 105557411561496)) (node (node (lf 99516339626117) (lf 101162049536012) (lf 99516339626117) (lf 99516339626117)) (lf 1581121) (lf 1007727) (lf 112155823800360)) (node (node (lf 1319067) (lf 97863783039012) (lf 1319067) (lf 1319067)) (lf 999912930287337614) (lf 3162407) (lf 113263120072776)) (node (node (lf 1351139265865924620) (lf 972878681561825336) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 16644776150) (lf 3309923) (lf 14966226956))) (node (node (node (lf 13624500363) (lf 828737105475076104) (lf 13624500363) (lf 13624500363)) (lf 66524279119897) (lf 13724936101522781667380) (lf 109956800512024)) (node (node (lf 963870385950048390) (lf 115455969345548) (lf 963870385950048390) (lf 963870385950048390)) (lf 47833655336967) (lf 2105473) (lf 9150503890549486485550)) (node (node (lf 4362346513) (lf 7785119780) (lf 4362346513) (lf 4362346513)) (lf 1728595) (lf 3350935) (lf 13825114190)) (node (node (lf 12886327440) (lf 111057923014730) (lf 12886327440) (lf 12886327440)) (lf 1810525) (lf 3539321) (lf 7785406500))))) (node (node (node (node (node (lf 155653) (lf 7248535612) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 7785513064) (lf 1466419) (lf 1466419)) (lf 51132995575837) (lf 3416479)) (node (node (lf 5167521805) (lf 909801898767892488) (lf 5167521805) (lf 5167521805)) (lf 106115288719541) (lf 16712130775) (lf 1117005965339246616)) (node (node (lf 84628054144109948558278664) (lf 120953527566348) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 113812943986823) (lf 8658034753) (lf 100067638165556)) (node (node (lf 319523) (lf 111057922768932) (lf 319523) (lf 319523)) (lf 102158438020456222074355730) (lf 3506497) (lf 138552290541646))) (node (node (node (lf 1409392645) (lf 120953527591004) (lf 1409392645) (lf 1409392645)) (lf 29140480991253) (lf 1827035) (lf 864770297587630096)) (node (node (lf 1187857) (lf 93461307228172) (lf 1187857) (lf 1187857)) (lf 1126004372998078618) (lf 140754200477912) (lf 112160655638556)) (node (node (lf 12550627475) (lf 801722105317441556) (lf 12550627475) (lf 12550627475)) (lf 13490512009) (lf 3178761) (lf 109963377180726)) (node (node (lf 31338833174537) (lf 91266713354278) (lf 31338833174537) (lf 31338833174537)) (lf 1761367) (lf 3244369) (lf 74773166325768))) (node (node (node (lf 11208417415) (lf 990866690986311688) (lf 11208417415) (lf 11208417415)) (lf 1499191) (lf 13282196226605859799080) (lf 113259361976336)) (node (node (lf 14161240211) (lf 93462515236876) (lf 14161240211) (lf 14161240211)) (lf 8389107765) (lf 114852675792889672121417788) (lf 1116992771199516712)) (node (node (lf 990879889489084564) (lf 91267250044964) (lf 990879889489084564) (lf 990879889489084564)) (lf 6241755211) (lf 3473693) (lf 9298059838636526469184)) (node (node (lf 102266259726474) (lf 972875381952970802) (lf 102266259726474) (lf 102266259726474)) (lf 66526426882121) (lf 3440987) (lf 108858027065356))) (node (node (node (lf 900799099506311300) (lf 74774575611912) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737953558569) (lf 7584211053) (lf 819754091852234776)) (node (node (lf 810733704834072708) (lf 6979813388) (lf 810733704834072708) (lf 810733704834072708)) (lf 1153027620231119008) (lf 2105583) (lf 688168)) (node (node (lf 1269903) (lf 972878680487821348) (lf 1269903) (lf 1269903)) (lf 5302231057) (lf 3359023) (lf 131954818023496)) (node (node (lf 11745452199) (lf 972892974139195452) (lf 11745452199) (lf 11745452199)) (lf 51133398278219) (lf 3285391) (lf 14965768228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 108858899685446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 100617462112403) (lf 12839352759550854397980) (lf 3383707)) (node (node (lf 3154255887) (lf 972852293551194120) (lf 3154255887) (lf 3154255887)) (lf 105565532897460) (lf 66528440393833) (lf 16107044888)) (node (node (lf 84628054252200188107194376) (lf 747678904554389524) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 117661167575174) (lf 17249050817) (lf 109963242962996)) (node (node (lf 1368103) (lf 118754504278052) (lf 1368103) (lf 1368103)) (lf 14363025554) (lf 3211591) (lf 16107044948))) (node (node (node (lf 1122437) (lf 14966227048) (lf 1122437) (lf 1122437)) (lf 33538930286613) (lf 942187) (lf 1116971880478474256)) (node (node (lf 10805715081) (lf 111055640756236) (lf 10805715081) (lf 10805715081)) (lf 68723839311931) (lf 140754200232120) (lf 136349911810076)) (node (node (lf 15944730714125) (lf 81370840268820) (lf 15944730714125) (lf 15944730714125)) (lf 1663051) (lf 3457297) (lf 1116992771199762486)) (node (node (lf 57728185999397) (lf 972868785957175334) (lf 57728185999397) (lf 57728185999397)) (lf 103367511432038939215151126) (lf 3162451) (lf 945830694914506760))) (node (node (node (lf 22541666164743) (lf 666607514057605128) (lf 22541666164743) (lf 22541666164743)) (lf 135802102669491) (lf 7584194637) (lf 136349106503696)) (node (node (lf 29139004497941) (lf 93465468026892) (lf 29139004497941) (lf 29139004497941)) (lf 516155) (lf 17181942010) (lf 927847081589604392)) (node (node (lf 270363) (lf 93465468026916) (lf 270363) (lf 270363)) (lf 7315628109) (lf 3490079) (lf 9150512907644345892928)) (node (node (lf 4093992973) (lf 97864320352306) (lf 4093992973) (lf 4093992973)) (lf 48933972287513) (lf 3244381) (lf 118753631862796))) (node (node (node (lf 1138699) (lf 747672311913824264) (lf 1138699) (lf 1138699)) (lf 66524279136297) (lf 13577380161132323242088) (lf 12214255640)) (node (node (lf 5838675991) (lf 108858631045132) (lf 5838675991) (lf 5838675991)) (lf 1679561) (lf 2056431) (lf 16107044904)) (node (node (lf 1826959) (lf 108856349261860) (lf 1826959) (lf 1826959)) (lf 7583932489) (lf 3506479) (lf 13690896460)) (node (node (lf 16040452263) (lf 118755041148988) (lf 16040452263) (lf 16040452263)) (lf 104576584825608357357895706) (lf 3277173) (lf 118753631862820)))) (node (node (node (node (lf 1138823) (lf 990907373118521426) (lf 1138823) (lf 1138823)) (lf 102266796662930) (lf 139103053652125) (lf 548904)) (node (node (lf 11745239183) (lf 81366276538380) (lf 11745239183) (lf 11745239183)) (lf 1531963) (lf 66527500640313) (lf 85767544438812)) (node (node (lf 6107144219) (lf 972858889278357524) (lf 6107144219) (lf 6107144219)) (lf 4899528713) (lf 3162371) (lf 12080283700)) (node (node (lf 100067236438150) (lf 7785480228) (lf 100067236438150) (lf 100067236438150)) (lf 64327672045651) (lf 3342663) (lf 136353804124246))) (node (node (node (lf 2617368583) (lf 747672307484426248) (lf 2617368583) (lf 2617368583)) (lf 64325255864341) (lf 6912794663) (lf 105562780467216)) (node (node (lf 5570207763) (lf 7248052236) (lf 5570207763) (lf 5570207763)) (lf 68723570860061) (lf 16980599003) (lf 1116988373152940072)) (node (node (lf 85835946946058649289785356) (lf 972858891157831700) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 99740291179273090748661770) (lf 3375385) (lf 7379562422871689527354)) (node (node (lf 1400875) (lf 93465736609834) (lf 1400875) (lf 1400875)) (lf 9076798002144061571270) (lf 3342675) (lf 74774039224328))) (node (node (node (lf 40134926082057) (lf 801715503818375176) (lf 40134926082057) (lf 40134926082057)) (lf 9076653869361651925142) (lf 7584211023) (lf 10469212184)) (node (node (lf 83418980840614172431630340) (lf 891813885987192844) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1564859) (lf 17181941980) (lf 927851479636181032)) (node (node (lf 188431) (lf 97860561813540) (lf 188431) (lf 188431)) (lf 14765629642) (lf 3260709) (lf 918844280784126024)) (node (node (lf 7315365925) (lf 101162854875192) (lf 7315365925) (lf 7315365925)) (lf 12691900403601495359512) (lf 3162467) (lf 14966128652))) (node (node (node (lf 13624270987) (lf 801715508247674888) (lf 13624270987) (lf 13624270987)) (lf 66524816023605) (lf 68727597867093) (lf 927847081589604376)) (node (node (lf 12282159239) (lf 111057654333452) (lf 12282159239) (lf 12282159239)) (lf 13691846788) (lf 1958111) (lf 1135043453861691432)) (node (node (lf 4362346525) (lf 120952453562404) (lf 4362346525) (lf 4362346525)) (lf 1513271052682756168) (lf 3359035) (lf 138552156323916)) (node (node (lf 16174817455) (lf 108858899759174) (lf 16174817455) (lf 16174817455)) (lf 138003407790235) (lf 3424633) (lf 7248273444)))) (node (node (node (node (lf 1089541) (lf 122610042863704) (lf 1089541) (lf 1089541)) (lf 64325255864371) (lf 138553297830044) (lf 864770297587499024)) (node (node (lf 11745222791) (lf 81370839941132) (lf 11745222791) (lf 11745222791)) (lf 138001260109995) (lf 113643749955258445145505848) (lf 98966515908636)) (node (node (lf 10537361555) (lf 6789167512429386874900) (lf 10537361555) (lf 10537361555)) (lf 5973286921) (lf 3285391) (lf 136351522422836)) (node (node (lf 100067236438150) (lf 828753597881057318) (lf 100067236438150) (lf 100067236438150)) (lf 64327672045589) (lf 3293515) (lf 138555109113976))) (node (node (node (lf 11208302727) (lf 891787497707765768) (lf 11208302727) (lf 11208302727)) (lf 64324987297813) (lf 66527500509225) (lf 7600977371862391160848)) (node (node (lf 14161191059) (lf 945847186716147724) (lf 14161191059) (lf 14161191059)) (lf 4362575901) (lf 2072701) (lf 12080021544)) (node (node (lf 85837127663781805736230924) (lf 91263491948580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 113263389532298) (lf 3490073) (lf 131953878499386)) (node (node (lf 102266259726474) (lf 93465736970282) (lf 102266259726474) (lf 102266259726474)) (lf 9076798001593970114710) (lf 3490135) (lf 122606686879756))) (node (node (node (lf 79791760605869320014209028) (lf 945830694041714696) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 35737953558581) (lf 16175194287) (lf 112155286634520)) (node (node (lf 810733704834072708) (lf 101162317971468) (lf 810733704834072708) (lf 810733704834072708)) (lf 11806492703664705601568) (lf 974959) (lf 13690830888)) (node (node (lf 1319063) (lf 97864319909924) (lf 1319063) (lf 1319063)) (lf 1071978770998050958) (lf 3309863) (lf 13422461000)) (node (node (lf 1351139265865875468) (lf 972878681830260792) (lf 1351139265865875468) (lf 1351139265865875468)) (lf 136354006221000) (lf 3178857) (lf 81370236092436))) (node (node (node (lf 909820593553129611) (lf 74773770502152) (lf 909820593553129611) (lf 909820593553129611)) (lf 35737953443865) (lf 8121147479) (lf 13422362648)) (node (node (lf 13745439023113) (lf 115456506216460) (lf 13745439023113) (lf 13745439023113)) (lf 98531217821735768226848834) (lf 8658067577) (lf 113261375242286)) (node (node (lf 10805813393) (lf 972886377069330468) (lf 10805813393) (lf 10805813393)) (lf 50033618231379) (lf 3375425) (lf 1117005965339295822)) (node (node (lf 16107700398) (lf 115455969525842) (lf 16107700398) (lf 16107700398)) (lf 68725718605909) (lf 3187075) (lf 91266713640998))))) (node (node (node (node (node (lf 548869) (lf 14966161468) (lf 548869) (lf 548869)) (lf 92487031301390908245950482) (lf 68725718556701) (lf 3441021)) (node (node (lf 1946263557) (lf 945830695786921992) (lf 1946263557) (lf 1946263557)) (lf 136901614297269) (lf 16712130743) (lf 688152)) (node (node (lf 84628054252200188107210772) (lf 7248609292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 117661570236615) (lf 8657969217) (lf 102266661453876)) (node (node (lf 417827) (lf 115455700910116) (lf 417827) (lf 417827)) (lf 120410953375891) (lf 3522881) (lf 9150666037728258162766))) (node (node (node (lf 2483134469) (lf 120954064437311) (lf 2483134469) (lf 2483134469)) (lf 64324987412517) (lf 1827031) (lf 918813493921382416)) (node (node (lf 1140957193) (lf 101158828146700) (lf 1140957193) (lf 1140957193)) (lf 1126004372998013082) (lf 140754200477880) (lf 113260167282716)) (node (node (lf 12550627467) (lf 828743699323617300) (lf 12550627467) (lf 12550627467)) (lf 119310502125705) (lf 3211529) (lf 9150503894947532996662)) (node (node (lf 57728185999399) (lf 91267250225190) (lf 57728185999399) (lf 57728185999399)) (lf 48934106587207) (lf 3260753) (lf 801715506838388744))) (node (node (node (lf 13356032135) (lf 74773770108936) (lf 13356032135) (lf 13356032135)) (lf 93696104730989123407757334) (lf 7315742795) (lf 9664364560)) (node (node (lf 14161436819) (lf 891806189405683724) (lf 14161436819) (lf 14161436819)) (lf 68723570810909) (lf 114852565098911132447113276) (lf 12482723880)) (node (node (lf 120957017759898) (lf 93462515236900) (lf 120957017759898) (lf 120957017759898)) (lf 7315497035) (lf 3490077) (lf 112163071557696)) (node (node (lf 4093992997) (lf 97863514685490) (lf 4093992997) (lf 4093992997)) (lf 48934106505241) (lf 3473755) (lf 122608834625548))) (node (node (node (lf 109960357789828) (lf 6789149491433807593480) (lf 109960357789828) (lf 109960357789828)) (lf 35737953558553) (lf 7584211049) (lf 864790088797028376)) (node (node (lf 98966516703364) (lf 7248248844) (lf 98966516703364) (lf 98966516703364)) (lf 581699) (lf 2105567) (lf 136347495596072)) (node (node (lf 1564827) (lf 101162049536036) (lf 1564827) (lf 1564827)) (lf 7583948873) (lf 3408175) (lf 136352864600136)) (node (node (lf 11745452175) (lf 115456506216508) (lf 11745452175) (lf 11745452175)) (lf 104576584825608357357961290) (lf 3457393) (lf 108858027065380)))) (node (node (node (node (lf 1106053) (lf 122609103339594) (lf 1106053) (lf 1106053)) (lf 102266796671155) (lf 12839492372788972978204) (lf 3408255)) (node (node (lf 5301985295) (lf 74774039298056) (lf 5301985295) (lf 5301985295)) (lf 136351858475188) (lf 66528306077785) (lf 16643981336)) (node (node (lf 1946378259) (lf 801722100888141844) (lf 1946378259) (lf 1946378259)) (lf 117661570228358) (lf 17249018097) (lf 9298059832039456702516)) (node (node (lf 30239724216359) (lf 118755041148964) (lf 30239724216359) (lf 30239724216359)) (lf 14631461010) (lf 3227975) (lf 16643981396))) (node (node (node (lf 1220741) (lf 7785513055) (lf 1220741) (lf 1220741)) (lf 64325524332597) (lf 13060808272824844697634) (lf 95667175669776)) (node (node (lf 87970662170760) (lf 115454224138252) (lf 87970662170760) (lf 87970662170760)) (lf 4094124085) (lf 8389615707) (lf 138548935098396)) (node (node (lf 18143888187405) (lf 81371108704276) (lf 18143888187405) (lf 18143888187405)) (lf 50032947060747) (lf 3277077) (lf 131953610063926)) (node (node (lf 57727112224777) (lf 91266713714726) (lf 57727112224777) (lf 57727112224777)) (lf 103367511432038939215052822) (lf 3227987) (lf 972852292678778888))) (node (node (node (lf 40133852209159) (lf 666607518889443336) (lf 40133852209159) (lf 40133852209159)) (lf 101717107859607) (lf 8389501005) (lf 138548129792016)) (node (node (lf 46731190542357) (lf 93465736462348) (lf 46731190542357) (lf 46731190542357)) (lf 516151) (lf 140754468946140) (lf 12885426216)) (node (node (lf 270359) (lf 93465736462372) (lf 270359) (lf 270359)) (lf 6241755149) (lf 3522847) (lf 131954281152576)) (node (node (lf 7315365931) (lf 972878680487854136) (lf 7315365931) (lf 7315365931)) (lf 66526426865689) (lf 3277149) (lf 122610042732556))) (node (node (node (lf 5033271307) (lf 747672312182259720) (lf 5033271307) (lf 5033271307)) (lf 66524279136281) (lf 17181843694) (lf 1116992771199516696)) (node (node (lf 5838921751) (lf 108858899480588) (lf 5838921751) (lf 5838921751)) (lf 13758963845) (lf 2056415) (lf 16643981352)) (node (node (lf 8191210140627507527822) (lf 111055640952868) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 5167980561) (lf 3162419) (lf 117661435084876)) (node (node (lf 131403384971407) (lf 7248609340) (lf 131403384971407) (lf 131403384971407)) (lf 121510733439179) (lf 3309941) (lf 122610042732580)))) (node (node (node (node (lf 1204359) (lf 122609640210514) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 121510666272924) (lf 12080021539)) (node (node (lf 13892722831) (lf 828743699054886924) (lf 13892722831) (lf 13892722831)) (lf 94905178124558541550665754) (lf 113643749955258445950943320) (lf 10469310492)) (node (node (lf 6107127827) (lf 81370840072212) (lf 6107127827) (lf 6107127827)) (lf 48933166964745) (lf 3187075) (lf 117659824472116)) (node (node (lf 12215238823) (lf 7785512996) (lf 12215238823) (lf 12215238823)) (lf 64327135158293) (lf 3162443) (lf 138552827412566))) (node (node (node (lf 4765048839) (lf 765686706262343688) (lf 4765048839) (lf 4765048839)) (lf 33538661720085) (lf 66527500754985) (lf 9150449830861283524624)) (node (node (lf 10134659219) (lf 7784923148) (lf 10134659219) (lf 10134659219)) (lf 4362575925) (lf 16980598971) (lf 819754091852234792)) (node (node (lf 85837127663781805736280084) (lf 81371109064724) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 120410416455883) (lf 3408153) (lf 105565599039546)) (node (node (lf 3959808043) (lf 891806191956049962) (lf 3959808043) (lf 3959808043)) (lf 8191327264458147414166) (lf 3424597) (lf 81370235961356))) (node (node (node (lf 79791760605864921497911300) (lf 828737101985251336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 9076653869361651826838) (lf 7584210991) (lf 98959536488472)) (node (node (lf 83418980840616371454885892) (lf 909828284765110284) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1564855) (lf 1056891) (lf 109956800512040)) (node (node (lf 516111) (lf 972875381952888868) (lf 516111) (lf 516111)) (lf 5302214727) (lf 3309861) (lf 112163608428616)) (node (node (lf 7315169293) (lf 891813888537444408) (lf 7315169293) (lf 7315169293)) (lf 136903762043081) (lf 3195235) (lf 7248535564))) (node (node (node (lf 11476885643) (lf 7969822176946659196936) (lf 11476885643) (lf 11476885643)) (lf 31339638497305) (lf 68727329169461) (lf 12885426200)) (node (node (lf 14429642887) (lf 111057922768908) (lf 14429642887) (lf 14429642887)) (lf 1630279) (lf 1958079) (lf 98967723868206)) (node (node (lf 2214797329) (lf 6979813412) (lf 2214797329) (lf 2214797329)) (lf 12396716463577138528272) (lf 3391803) (lf 9150666036628746534988)) (node (node (lf 16174669969) (lf 972888577434910794) (lf 16174669969) (lf 16174669969)) (lf 9224371956933029609626) (lf 3449251) (lf 7248535588)))) (node (node (node (node (lf 872488965) (lf 118754504335448) (lf 872488965) (lf 872488965)) (lf 33538661834789) (lf 778331) (lf 9663873040)) (node (node (lf 13892706439) (lf 81371108376588) (lf 13892706439) (lf 13892706439)) (lf 138001260109979) (lf 113643749955257345633878072) (lf 102265050841116)) (node (node (lf 10537361547) (lf 801722101559345172) (lf 10537361547) (lf 10537361547)) (lf 7047028745) (lf 3293443) (lf 138550545711156)) (node (node (lf 31338833174565) (lf 828753598149492774) (lf 31338833174565) (lf 31338833174565)) (lf 12544308438262711230546) (lf 3342667) (lf 9298276037806919712880))) (node (node (node (lf 13355786375) (lf 909801896485683208) (lf 13355786375) (lf 13355786375)) (lf 101716973740181) (lf 13282196226605860044872) (lf 112159850332176)) (node (node (lf 12013723795) (lf 972868784883023884) (lf 12013723795) (lf 12013723795)) (lf 8389140541) (lf 68727329366109) (lf 1135006070465789992)) (node (node (lf 121506572230805) (lf 972868784883023908) (lf 121506572230805) (lf 121506572230805)) (lf 119860459298954) (lf 3375389) (lf 136351925076026)) (node (node (lf 12483674283) (lf 93466273873962) (lf 12483674283) (lf 12483674283)) (lf 1777753) (lf 3539287) (lf 97862910623756))) (node (node (node (lf 110510650499207) (lf 972852292208590856) (lf 110510650499207) (lf 110510650499207)) (lf 31339772813353) (lf 16040714415) (lf 113254932480024)) (node (node (lf 85771907383428) (lf 108856349261836) (lf 85771907383428) (lf 85771907383428)) (lf 11806492703664705568800) (lf 115457138689183988937637950) (lf 1117004865827602472)) (node (node (lf 1319055) (lf 101159096746020) (lf 1319055) (lf 1319055)) (lf 1071978770998018190) (lf 3457321) (lf 1135017065582329928)) (node (node (lf 1433647) (lf 101162318364728) (lf 1433647) (lf 1433647)) (lf 136354006221000) (lf 3211625) (lf 972858889748545556))) (node (node (node (lf 1946263563) (lf 74774038937608) (lf 1946263563) (lf 1946263563)) (lf 66524816023593) (lf 8121147447) (lf 13690830872)) (node (node (lf 31337759285257) (lf 990910671452045324) (lf 31337759285257) (lf 31337759285257)) (lf 98531217785703672605851654) (lf 8658067569) (lf 11677630510)) (node (node (lf 12953329821) (lf 108858631045156) (lf 12953329821) (lf 12953329821)) (lf 102158438020456222141603906) (lf 3408193) (lf 117661569302606)) (node (node (lf 16107552912) (lf 115456506429522) (lf 16107552912) (lf 16107552912)) (lf 51133398294557) (lf 3219847) (lf 93465736896554))))))
set_option maxRecDepth 524288 in
private def p15008 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb240db8a328c170ad4305478987920f3c3c443c594521a3c33e83c50d1128a65148a2b0f2929e607c83bc81830314060816e94ef19341b2878294eb0b54090816e94af027c22d8a5694e704841534a718f3219341b5878294df117c050835e94db00bc07145778aee15fa535c0310325289e25784c48d5b1ab420487728c0303e41dd4567836e180214cc1b7144e159c14c41398a9204e22b3c5770acd182e08984b10c1604e2291c1530a45175628d85d48437052410d8147015e00ac02f811c94d302e40714a678056179c00d4a658bce018a531c08f036a1162530c02d05e9297e0a9858105bd297643f89a5034225e252dc9c10655296601580e294af0c141af4a5586fa0f9a08ec11d023e006a22cc45903c128ee2218a398a36154a307c2c10c1d28ce08984b10531176e28082dd098a176c2bf4a31836e0a622fbc5f702152896506825687f312e41fc460b898a15262a4860a9197232c0eb89ba8e4700f40cc461181da042a307c50105b90fde09183f68c1b059405743ed822a100425783ec8c0b0cdc1ae4601896213140ab86010a820782301c30306b517fe181835f09e20eea2fec1750a0e0b722c1c45d08dd077616e81dd0ac6160a2fbc53d0b090fae08a84af06fa0faa2f9c45903c517b625783ea8bd303b408345e7807200ec0b745d388b60d7a2e8c45b08dd172618183ba8b130b5c51943e9883e0fa219ac0211449046e20f811a86030b44518426984d21c8a16fc2cb05bd078616881e085fb0b9c17e42e985ce0c02123c2cf048d064e0c28192832306140c841e385a2078a104c2e90669062e0c1818a830f061c104438185d60e0217fc2e705fd0dfe175837e870b0bac1c243ed883e0fb21f3c41f07cd152e2c4854a8b0f16242c345618b1215820acc5d302b1151e2e985468af7174c2e4453d8ba614f2006c57b001915662bd85588a5715ec295451f8ba2147a2d4c5d10b5116ce2e885b28bcb17a42f3456b8bd215aa2b1c5e90ac5157e2f4855e8b6f17dc2db45bb8bee16ea2edc6050c05170e30285c28aef18142bb45b98c1a16e22bac60d0ae917662f285ec8b9f17942e745c18bca17022e6c5f30b9916962f985a48b4717fc2d1454f8bfa153a28ac5fd0a2916b62fe85ac89bf183c26f45d78c22137a217c5d9085d17562eb842e8a9f1754217454d8bb610ba0acc54d02b1152e2a781588a47152c0ac400d8a46003228fc51f0019146628c800c8a2b14540064297859a0a5a14cc2cd05310fae20f83ea875310841d443ad88420eb21d5c42107550ebe21083ae94170db4505433385d20cca198c2e906610e0e17583828bc70b4c51c453985aa28ea0f8c2d903e10d6e214835a86b310a41ac435f88520d7a129c2d704a5095e16b825684b30b5c12c42a385aa0a8a1dec42707790eee21383ba8773109c1dc425185ae094212ac2d704a90ed621383b4876f109c1db42e585a60b921fcc42507f10fde21283f68a5f109c297421d85ae178a0a9c5f70a7104d60b98083043a054c09a45bd8ba616f22b9c5f70ae5294e090814294a3079c527c0730381293629885ee8d83011c187466b896e085204ec09d0132006a2a4c5890a91046e08d84b306fa0faa1e0c3cf07821a222fac5f70be909a633586c10cb609a432c46c1850209bc360466b850609b413f866a948f00ac03147238e46291a525c0c707190fa608a837d07d1292634786ef00a61932152c2d505491c8e391827d04ce1b12391c6d104d61c8a523c66f0cc6099433c4a45817a0e3a521c01700c5290621383da947f10942138388840f061c1034a3d817a0e3251dc4b7054928e628682e4946f1784294c5d10a5128d601580669467095c07a8066946302340f142a785aa0a9a517c121028d28b603d81c294570f443b04a2987920f1c3b345318ba214c2299c57b0a65289e22b82d1011a0782512c101073603522b7c5fd0add288e04b80ae944307b40cc4565849227022a0c60d0ac913463028540882712d420984d086bb10a4050835c943f109416a84b909f1052e0638210829305240ad814a943b049400d4a1b80ae149e2a984ad8bfe149a254c4ad09c612a21cec4bf073a11ea50cc0bb003516c62d8896491b3130423d45b18b6227722f1c48901f209522d8c1d711b1156e1cb80b501ad14be24480f90771039e2f2852e81c314f42e985f880d7039c00980e080d301ac007806880070d1c00140dd8172037226ac07b067902e605c80b702dd134e2d8855a86bb117c1ae400789a6138426a4003800e000c2f14a1788520d7250ac55d0b2717442c9459783ca07fa2c5c5fd0b2d145e28b858a8b6317f42ee458d8b1a166228ec51d0b61177e003800108620bfa28dc51b0bbd163628d858c8bc7111c19a459d8b2e17f42f145218a421672509c5fd0ab5284621984428a5b17a42964a0f81e603dc00d4a0d81ea03c400d49c1808e066a0abc15702a612c414c84c50aea183430042dd85960b724a9c0bb0421087604180a88437057c0b28146843308644e0821d12f6086c4e4421992a608bc10c822b12b9270e27484e102420a9210ec21d046625524e0c9c112a7270c111823912a5270e4b5821f138527064af89c1044e2752505c3670ed528261b783610c89281e1b683630eb500960128a07003e008c44a4a07804a21340138830804b008401280291065) (q (ReplayFast.packedGroup 6 0x11e61b186e088b31f3c0eb882088930c44033443f835e062a197c43108660f8c2138429065d10f6509852486970d2c33444378bba10fa217c0190022037a212c21700d5106e1ab830887cb00ac52180e2832310cc01881a903210f8e1f1880703a61fe21f1c1d903ae1f92001c31300050e2e21383d8870300ac19ac03d00cd0c2601b843505fd05860b087d506a220aa0b0c3350702139c279816102da2074252830907921e3a184c82d066a05840b6881d09e6139c2528309101e13bc213838b06a6208c41584cb097e1e5a1c5c4270edd0c26184880b0702109c21483570efa0f243bc416d884e0ca41ec41618f661f5419a816d02c202bc0538646866b20b419a87e1072e28fc40b4335905a05b42138161066a205c1ca8391104620741ec832306521f54057880b0f66029c1f183570716203a1f1c427084a10a4320837d0c850c262138429007e0c94184438b86a60f8a1c0c381147e205c1c5837d0d0d0f8e212842906750e9605d80e2871710943454383811e11621c0c4270d110d2e1e48716866b109c21280bd07150cbe3e386c10f790bee01f8308854f12e409482a6848f011c18642078a1e12aa0c3c15b0c19055e324864c82630724439412f8a1e03f6252808189e211ba01ac02d005e0bcc178803501020e5c07e890b072e22dc096c1d511d103f6040839701fa265c0ec897a81fb02041cb81d703a627ca073c3e1009e143c27c408181fa039c0eb81d91225013e1f0848507b101360f281c0806b013401a804f010203f644f889503aa2262040c08101cf24640e9892e80ab01bc2238054809f213c42681d7106100d600e8011001e0cbc01a804f10c620cc2ef8858809f11c405a82eb030608f4027884901fa0e041c183a507c60c3419f883d107e10c422383e5085e21142ec80e708f6156c25e812b083503f611e81830b6a14742d685590bd6062c23d8479086e1124217404f847a11c402785b50b5a14cc2ac85eb0ab6062c23c843d01121d52027c1d708e202d41c08383074a0f8c186833f110622141d3806f111a145417d83490ea900d623880b50be2013c01a823d035e062c2a885570aaa16b429885d907020e0c19a855b08f611e41d283e3025604cc25e848b07ba106c0eb8a00806b020401a40d588620c6401982fe806b11c405a82eb0fee1fd44ad82290ade081c0c385710bde11ec540847909fa12c4245848d069616d4299855b01aa04c4097812d026603f426286070c1215cc0ac8157006a1244123457188e202d42c985b307020e0c1d283e3061a0cfc4c0898508620c642c6456f88e202d42b8856f0a6216cc2f5833508f2122c1a5404f809e1b5c0d881a9010225a448489428bbf08ec2ef81310bde14c42ad434b88e202d41c08383074a0f8c186833f07ba26344c1897d06960c643aa404f816a0bac0c1823d035e013a2f8c471016a1b6c2f881af031615442ab85550b5a14c42ec838107060cd42ad847b08f20e941f1812b097a1004245841b07ba23fa2f8c6db116a22742f849098492066a2f8c5f10bbe22a244ec8b508e21b6c05a8533066a22c445485df0bd616b41c083a507b1224e25b84cc909710cc53546db847a08ec454432f865e212c45b81af0daf0c7c36b432f816a0074175832f132e224c0d786db046e27ca36dc9970306224c027c04f03150cbe04081d710c902061a8831f0ea901561a58208809f155c29880d500aa013c36b405581021b6a026c01d0026003c44e8a8f009a28144ca81d7121101360268a031316075c480404d816a0074008800f009a264c4478907047a0cbc2da85330ab203542ad818b01120152197c471016a0074008800f07020e0c1d283e3061a0cfc4fa89fb006601bc28a404d88e202d44c888b3108e08f40268515126e0e041c183a507c60c3419f88ed11ea0cbc5484937847a16d42d685330ab217ac06a818b08f6113c02ac0550ea9013605a803311da0c341d283810b6a14cc2ac80d5009a062a28ac23d030611c405a82eb0a2a00342f585b5126d26460eb8991047625da4c8c1d710c211c405a8a93070216d42d685330bd6156c23d839d025612f420e89909527075c1d2830d152625fa49bc38108f20e9424583dc913b24dc48b81d711392a4e1a88a91862a1d52547c3bf06f62a3c18683a50a5e2a54549888f1522281254ac909108e2a460808a9095272a4c08081d710c12a4e54881d713292a4605a8471070216d429980d5042e08a411e821112b12a3e54788ed12fe075c4fa4a8f95220c5c5474a918cf60404547c88f10c2075c4234a79891229e20c2c4730316081c2b7855080b3040402c40718a0a0b7a01ac18500e200d40064a8d817a037a46cc3b10619177e1cb847111b11636019858c8883015c51b84408b1b0d5c17f400386ae000c2c685de951710c42204a89801e005c07145d580f60712221c5d5088528e651c8440949b1dbc3b983c90cfd035e059822901ae293419a40d78452035a2c8c3810a3a164251dca3b031519261e4864881af11cc54040818aa2155c28a85310102035a3adca090eb60d9431d419d808e0672543c48b07c10bf621882fc950b0ec4541c03f06192a06247839b08f129fe063821485d300cc1744a3d876228f253ec0bd01c529ee01e819494671d943ad836b0c7528ae0be814681270244049801a852f044c25882969453) (ReplayFast.packedGroup 6 0x15442a985170a360bf422287c5091e0c8c3e640e5847a03943db4437864a0ca43e287cd08620bf42478517086d039610b822701ca02ec3df4819802200d42b98818912b00b41928894900b075c3ffc1d310091ff6013818b0392068c3ff87fd009b01ec02647d38fe61f4c0eb88288823107c2088762918b0044031482f847a10fa295c3b1071101be211841f00dd149620f852a881728f43f6437f883e1084238837e872b107c2108471072a102c292837e8ff7208c06f440b883e12fc1ca840a8a5712fc20543318846107c223833088f7015c29585aa86f30c9403342fd8846108417e4333835a11ea037c06f0665019621185a706f2029403247d9905e1fec0eb87d88eb7007c02b460f86d61c4a2fdc75b0ead15862b085fa85af0b5c24384f8808f011c18545f388ea183a261c4af07fa130a16ec17b057e0b72047c08f0be5063e0c78300914b144414584ca8e1f0c0c2e4816b06bd17be07683c90bdd136626c82de8e130c0c53743bb82fa02ba02ec50b08dd016e24283ba80030174000805a856f0adc38482bf0e1d0ade15b82c50e89227e0328039007e0d7a44ec993039f25340e78976912b00fc032413982e60b2404181388ef300bc17a474989da138423742ab85561de23a1c7690e860b0435145058a06141221fc023087d125e24484968ce70d441a388d68cbb197433988950e9119ce13f82830ce521a63c48868912b09f434048238026005c033474f8e9e1e2641187889043264c4108906904707640e781d511491e263c488a9039623123c4c1d71045148e23487ce86c30d8429143c187821e222afc55f0a7521e6181856e90cf27a44d081a312e50d8650583610ee10db61b686ec86c3282c1b0878088f31bb423c86dc901f203c433487384fe1a3a436c72104d619da374c3c30dd121ae1e086e4900f0c64019880684cb09f4132866c90d325a446e81c91365214e445886b0346217a411c1d103b2251a40bc8531045203e40b880e90a707440eb885290cf26ec48181c9131921161a8834711e10eae07683aa8e6f1cdc4d789930342223a39bc73710c6068c4374737835e211234fc69f0e6d214636782bd0d2d213e45981a11181212e14881a4906f06042f1443d806210f241ac8350346211a36fc8b30352228a365c8370521197632e86df05021b2a422c9430352264a41fc243106f092412041a5834a20dc4308851034e215a41bc837035a067c4364837906e21e20d2c83f036206940d58940907f20fc49d81a912cd20fe0d781a1133920de0d18866906320c443e8859034621a2418c83112ee06a449e4831834206bc4d1480b8342202a416c0df048119f63b083c30cf920ae1b386e08a47148c3ab43d18cc20f443774823906e072c419481d903a253a410c1c9137904c6424813110c520760e68978902f072c465480f916207444a5480b8062201a3c4c7890f1d201e0118a1b03151cde35082b10e6d1fe646e834913b11fd64f588e30fcb075c4b947d58faa1dca3f0c5790ad60e0a3eac67f079e1db23e7c8e503ae25da3a7c8e7136a07244bc4523940e1d921e6c7430a461d3a1e5c3cd0cfa1a1c1e5868e8f8f141c16f47898f121a1a3dec17902091ece39782670d191d0620a818714551a7e15e82a90d3d152627284f1094d0ea60ae816b015d0ab623e83a885570aac15682c10d3d0aae3a082ab0d5d13162a484c48f471e643c183670ecd13d627b84f5038b07143d1807302dd064e01b81928f530c0c1de455d86ca1e02088c1110ab9031e063838e8d83082c36082a4879b0f341e883cf0eb916d633e83670d05048609085b505491e8e03b81c48f2b0f842d847798d421cdc15a87528d5b1ab43ce476f8f321a341e487928eab025c1ad45058a0a1d3a37ec3630d4d190e321867e8df31d3c3a583630e8d1b6e021830a8daf195406986688d83058c12a43cd8f1e0f343b345bd8b7a161235dc0cf0d751a561f083ba8b8709cc38e40f584aa094c07a819887d710841f584af09bf170c26f449989fa11d424c468b8476263a344c22912ad127e50783ba8937127c26c849a8c93048c1c74539877614e41da46438eae0f443b9464181a21a522a4c549026d183e23b871c8c1b033c09d46018df20d9437e45fd81f20962077c0ef075917c614484a68b9b0df41d640e181d609bc07085cc8a7303cc1c74519841614e2256c057095a14622f7c47d075d041e07581068ba700cc2e98a8a8aff02e407d452386ce1d2a085c523020d0386070810a8a3f04a4092838e892f03e412b414f8bea125a0a6c023004e212209ec5c30afd04e608a8139144d04ee09d814d0279043627684e509990426086814f02110446088851e8bd7011c0cc45df83821776008801500cd0be617c83ae8ba728dc02b45cd88fe12722dac23f028510f621e80568b6705f40a14515807e0c2a0c2c22703090f061e0851488f700a423d43eb87fe0faa1f4c3ff07d116be15e85fc8b5b06a44254297856a0a5a2c9c1750c1d163604b85d28ae70fbc19f421b82fa086a2b8c03f064e28d22b7c4890c01156e51985578aae0da41b987808aaf19141b3864a8aab10441c74533941218fc1b4876a8a6314c4325836d0c7d14c61b9836f0ee110a6214809702dd14962e685ae8a2b1a3c1e1879489df142425244cb82fe0b92246c7a903a61e8a23dc2310315))) (q (q (ReplayFast.packedGroup 6 0x3060b080c088b30584533442d82c2179a06ec16101b902e60b080b88857058427c416f82c205ba213c6610dd21b921c5c31507150f8e1ae81c087170d5c019847b06ed0026216842b0412002417f432f94ee1dca0b0c161084d05b63c983670efd05860b687bb091a008c21383e302c20cbc0d78a4107160c442458a3a884f109c22c87ee884f109c27384f309490f8e39083e30fb51c8639082390f770f8c3dd472187c61f0a213c42707811b7e13087208c0f1f143bd45ed80220064071457b86d61dea12ac6090af6181c2dd85ec82b70a140ad86c104aa138436f47c9921607244df47c586d61e323e0c6610dde0f3c37247b583f209a226dc2a7042903ce3da80f3076d07860f084db14611efe0e88996880306dc3f08a288273100409c422992f608a44aa409f813e006a3dcc5eb06ba011a3dbc36b0c551ed62b78210896b12d42664059805e29f2010c02100b10d2e1a5871c8f6326640e488c282d322e40d188da82cf059c0b445fb87b60caa299c5330bf509461438250841b03c410647af835e201a3d2c7a5115114060d381ad12850b7628082dc8f5b267c4ef81a312d11eae0bd87c68f4f14ac41a88328f4b068c47244d7819a042602981088993269c4bd81a11101131e26484d7098d1e8614284ca82b713ac271815b05491d8e0d481af127d1d5e0f281fc8e9713c427284a489070e142e840ef890603ba387c509094d1b7e0ae82e48263205c09846b982fa28ba352c48704ad17b61be83ad02a217b226fc47d09be046a31dc1790f8d03be1be80ee8c5f09dc141871c8aef144c265417582ea045409b42978aee0a5a0b4c16909f1180624382528bfb08e411b8934832710d40c9456789d613322acc2b30acd154e2ac85528a5714ac36f415b82b60b922ecc17f0bc5173e22d835884a3082c128437587ae0dd22e4c4070d49088611082390aa50886110891b0446243a110c221047625722e0c20b052516ae22d85148b5309ec35c4227926a245411389208b4703cc2d144ab8a2212aa04cc2d9013201e40b745a7890a122414745a58a1a224a2d1c4850771167e11089588b3b0d943a5459b86ca1b822ccc6010c5d00d601a82f48b1f025c17e457f891217f22b9c07b038115661138239047a247a2a9c553044a08dc4e445539262087c492454d83d606620a2c17d028914c6346867f06c61a0a295c1af109d1496288818105c9148628884ca86ff14441bf451d882a001a28dc285092d12ae1448487095513160638a7889830ca453041b3887606ca25cc10902f2297a239c4f10e46095a228c57f02dd071e45a81c7119d11260ec88a6887f0d244fd4439908a240c1a489f6886f15bc2f5849684a3121c12a420d841a0942211c11d0285108605c8a588823005446243b5890a0ed21fcc53107f10cc61f083db06060cc41af440d819a1c521bfc28909950c1e181837e825304a41838a4b0819103e094840d89720a92205c48507ae17221fcc7570c760dc43b2439d82ba050a1cac62b06e21bb21c2c4e509c61c3a1bfc3b7076a05ac278835e866305ac1de430782520fe217ec45b142d0bce04b835e85d707942f5406f805e2a32032c0cf0989002e2d2858e800b1f64037800510520c4c18f880d0f6a00fc0168448800b00143f981d5100500161888313063e0c6c234806505fa00d42058343000a1fa40eb87c8800b11c4175841f0842111c19882f30b3e166c29084c10ab214741bf838508ee002c002854d0872062c3f142fd860e10340eb87c50f422a143e642f3888e0cc42ce845080cb0c6c18f831306220bf403282f514c2003c3d587af11b21eb2032c30705e60d4c03243078f4a1f9c3f68a850fd501961a18395060e0cdc0328473073a2a0c2078813018e20021cec7ad018e1e9a183c3070a2a1ebc1d887ac872b075c3e2406580ca1ebc29587ac80cb11a401f8a83072a103c4098a4500ca1f7c2ec823d0739103e1d8840d83ae1f2a1cac8150762206a17ec469063e0c4c188841f084211c401a839508160d0c1a987b1101200fc28a80650672147417e801a88170c4417a4395869a0e52037c7d900de1f4a1eac5a30b310f4e22d83798a1e11ba1bac50f090a12921a7c45b113d0bf6058838485e300fc1bc4133802e037a072c32900d101be037846901c901be211806f05e20dd42d085a90a2e178417e81330fee203419283230f6a207c0d7848f088904ce09981d703b21f8a178c0e506a204ce3dc843704721f02072c7f70ffe1f5a037c06f0eae03941a8834d068e1f443e482f5002200d42b987ca81cb1f5c1a78349104a204440c82f480df01bc0958423083e0d0c1768375082216ac2d383550ab2173c09980e50fae2094207840d08ee1ff2072c41f03ae03943e84133883e1fdc3f880e5897e103a037c423083e03943fb87b908d20d441ba85a10b4e145c2c585c10b9e0bf403787e70fd20bc41e9875706a61fc41ca84bf081e14943f581330732102c3ee43d388420c9419187a50fda123c1ea83d302020e443ee8a8d0fd50bc617882f30ead039640287d708d20394009802f005a00d43db87a10f9608f40d7838d087e15442a985170a360bf422287c5091e0ec43e640e58fae11a4211841f01ca10dc17a834306ea16842d585170b16156417e8331087e1f143e487a10a2a0cdc3b14437886e1e8401181af0316) (ReplayFast.packedGroup 6 0x15600181f70ae6163c28a40038006035440881f708c6029402a89f511de220c390801f0382071c00a81991351015600180d5102207dc23180a500aa066400a81c102620bfc4104055902206540e6813100aa22d44a1801f038d073640881950ae6082402a88b5130a0d240e74195904215cc15440d580060352004c34711e9000e00482b70012060c0fb800308de07040e68194839f250c20d8984832b029423181f7000611bc3918009101215cc15481f9032a0c4c18a87f31006073a0cac1f7001207e40ca431583ee15cc0fc8313069226140e989e2862700b439184f108c60294406865d04d20bb42c442a98552241a0e7c8b5118606b4269400986ee000c23780090f1207dc0e081cd8bba0ca43a5400983ee000c237858d03f2118c18980090f1101b60e781cb03ae2332004c0ab015a13dc2768573038206fc004807702de0a4412582a480170f0440740038a1e07e40fb8463014a0c4c0368003039a002c410872102620bfe02a831480170adc2b980a50716264c45a8863130a10c4019834906ae002c17f438b814a0e2c483805510910e2e05281d30526085c43f87af13dd0aa64fd89af0692106a104c7f71001073603680d583ee118c3c480d506ed071e0d4844081ab15cc18980a5038e0734456883311660d1c06a41cd8ae6029440c41c78ae602940eb81cc800701b40fb831308c6029400181c70412208439081310fd20aa418ac81d11690aa60a685d2841302940e38573056e08244c28993116a218c1a4801f03620e2a104c209035606b44474209829a082448385d3109108260e989e310fe0d241c541c793ae25a443d89df00ab05343ed400380da07dc18984630f1202942b98055038e0c540e688ad106622cc0018806839b075447288e1107606bc00183470715071e40c820880ab1fc4339805511ae235446d88a700061f6a02ac1d700aa25820c1c74f038e07340e9894e80db01b422381f703f2143c0ca81f70a1e0c4c0c1850b09c207e43a782a914e61d0a0cac2910bbe0ca42b783c10f2501b622381f703f2143c0368195056f20144c04195888e07dc0fc858d09c61384285850f0626118c0ca85df10d21d3c13482b70d820aa20cac0a500be0ca40ca856f0d99065613481950da91b3636683c113191b361e089f713ba280c1ab81ad0cbf197c37182810d991b563f9880c888f07dc3c4857306ee118c0fb81f90b1a143c2238313014a20643c485df06520a443fe85a191621eac471458b8f4a22ea0c1c32903061fe2223c31300da00241bbc209062b0c54455420983ae07644b6406d805a15cc434826900da0ca40c1c7fd101d01b627183350b11002617380a500da1fcc02a88d711b6229c22383570862060c004405583ae01544b1406d814a1e2440c86d503aa22b4223834706ae0ddc2d081c10b1601b410446d5814a206445488e510261f640d686d49033075c0ec896f102b0d4402a481384d20294194856f10260f0447888b112020d5c0d686e09027075c1a880550782260a406c9d90836267a403c1b10ba5201647781d313c11f6e0d785d2862b075446f4313900a0c4c3ed89928627201c189897f063e216a189c313062a2182403c8070e420c4c0e74805901a1c8418988210396075c402480d900e2034408c81113ea0c7c441481186260c54447480d83ae203442383131079203618f831511d92026403882106261c82403c3110bbd201639083131199200e1228268900321bc44188850837106c1ab800a8fff0aac3a747fd8ade0f023fcc1f907ab1ed4148886880ab0d5c02a83d506ed1e4e4f58793131919de43986768fef21241a488848fe719cc3fc47f19072215c0eb887a8fdf074c46e47ed83aa075c46947eb80ee006a3f4c1b1035622723f3c1bd01f607123a2c417096a107232dc80f086e0f1213ac6570cb609d4331473990be075c4214735931606c442f452b90621cdc0ea81d90a5620ca154c2a90e8a0acc39a42a9857e0aa439c44d39516134c0c947e384de09ec382449d8a06127207dc01501f51f8619c8a1689e714442794773808a065236fc487050e1c3a0a5c50905ad03ce0a580f28d131c2c36f8676844f089c3b98689131d055e0ab861e81f7006407d44a38942128c21544938fc21f8c4f8849313d11f8e248849513d91f864ea89d1091e273a2a7c4cd09d61c3a266c5090999145e27584e1094d00261bb85a10a2e162c004854e8d971b2c14940d586ae0354005c00b06ed1f7e07d816e8fbb275411e89268fb70c4c4c04441806210cc22047d991c20d5c46f4235846a25ea3ebc11d02dd1f4e50783bc8fa302fc07d47cd941e0eda3e5c23d13d91f161b3879a8f870d9c35347bb8e1a1c4c1b3871a8e431c843dd88ef039226da3ddc1cb03ae231a150c2a103851eae0ea879383a6240a3b9c227047a08944e54721915626040e889488dd3049c50e43698c560da437040c981e203222a9c093015d0a9e15380c68453154c11489128bef014c0bb827d0bee1eaa2f8c6ed0db20d9c31582f30dc1056e105815a898f11d420384c68bcf02740f84045808a01040b740dd80560372267c4b7099d13e603b816e89e7121c2f8449b88760a0c24d44e782fe294a0b0c16114c902660b0809888a30584228448d82c229a20e2c161038910860b0842085af058416b40e782c2039a23dc16114e9)) (q (ReplayFast.packedGroup 6 0xec17a80d50942060c1de830f071d060e03e83d8824f1f3c4f740e993d611a44f4407d81aa03a403e8291065215ba092c4e90181040e1b8855c81e3167431a40e980fa0ca41e080df8a021fd203ec07d065204ba03ec07d0405016e1eb805a81330d244fc407d81320a3403080ad0156017c03e8293090e14a4074816f01e2163406f40e982c609640f2872281bf017c03e80ab015a018404c828d0a520374149848702de03e412780de81cf1c4438d83630e25037e110832909de1af406482b910cd032638a84f50cd1026603e806100be02b405580a501aa0c44114801b00ee01ec0b78099052203e412783db078210e4064879303b21f92064c9031202032447840998132086c030805f015a108c065807d015608a400d807702de03a406a807b06b6000c12d8049050e0bfc1eb8485076a155425284fb0df214c40bc8a5f02050326475841b117d026605680ab00fa018402f80d500061684114801b00ee05bc14382ff07ae0ed40fe81bb14fe20b203ec06100be02b40558099084602e407180ab00be018404c811d015a108c05c801b00fa0c9c06a80c9052203e410d806100be02b421180cb000607f4537825b00920d4c20440c980be018404c811d015a108c05580b9003601f410d80d5000607f453781f90b520ed41f78353067503063c481828133037c149828d090e026419484ee8133037c05580ad051a000c0fe806100be030400d80e700f2026412582a30ffd030606e80bf0182032409287fe81bf000c0fe8061015a02ac11480df0522049c086835703e1049e06f80ab015a08a406a832900c2017c00d8003015a02ac17682910ade07f4537825b0092039c04c824b0482032c20440e7824e01f206fc0ab015a08a4030828701be134c41640df86520a1c05580ad04520354030805f01be0904073848509b614e2073c2870452006c0738127824e1ffa2d4c3d703f1168614882930a5208a4416440988121be428285070f3107e6143822903f2006a2cfc1fb0b06080a2c7c00303f916360718422845302e405f824084430884114440988121be425c85308a53092c05f87eb02dd076e04481da873b058c1ce45018f2607642d0441b88d2106a204ca4d0ede14c41b184090f05030e38e80c30e3a1adc137865687a313141ed40bf817e0f4227bc4870949030e14184f68047030c05f8023041d097e12f866e84c318bc13086c485af16d43464225844a167c4bb42758e36183c318405780ae09d416b82810b850b5e2d486d08297052c146419b85ae066a27ac3c30e2d057e1ad835914de057c0b584f489ef09b4332434786a20d1c47944e989d215ca276c28304d61cb2274ca6f09a9138631f876b06d61dc2269c66b099912d627584e10949111e35187c30d55111637687b70dc1073610582a509d60732009c013148508961128237043e248a112c9c7044a24b212ac3fd04a9110604880ae882f0fbc1a9833f00320e3a204c3c90efd0fc620186ae858f0ee435442c1850618da15dc237047224a215cc2b9058e0aec160869c87ab0fc41ea4405802a06621f9c27f04fa1a121f8c67704fa0a0c3a843d58d9e1bbc1408660858f1c2c16386a085731abc3a982b90e3d097634483d50cd2097433643d584ce09cc38243d1818605ba1dcc40508121e421c5c007096a105a1bbca0f07710dd622e8196808b01140cc435781be20fa138c27104fe1c72193c17d0156017c03087d6862b036406d801a8627214c3b189ad0342262a0d8c1b112ee06ac43e41b1835a06c442c42a98552257c49e81a712ed0aa615481ad033e268a187c3f307e20d5217fc1630fa2114412042f192ca276c0d7887685ab00ac3fd42b78afe17ac53c42a99336068c4e84149828e0524015811c8413058c03e8a0c83f301e407341f78d4a0f6a0e7c3a904a105160c38144832b198436782670d8505a605c80de81cf10b43ef40578c5e015c13882790cf1015e02b871c81ab00b41784057850609fc333405582d2229a011c2d502dd000e00180550a1e174423780e700aa143c2e8848b01aa07dc00185eb08c602940ca8737104204c418f84450bc214a401180310f62250a011c75b00ae008c45a41958382005418783750615039e01f85ab06ea0c3a02ac0d5030607e402a8291039e0ea40fc81f7000617ac04081cd037d015606a808103ee000c2f580e7092e095c1d48055104221a40ca8327101e1404435419587be196a02ac08103ee000c2f580e704ae01541d440e781aa07dc00185eb03f2118c05283d50f6a25a44cf88dd13be009c0e78195063e071a040c4e3010103563c480d508b61394278800303ee070400a830b061e039c1eb84a481cf08240fb80d508b6000c0e08015061606fc1d484f10bd607e40e682910f6a069419182b681ab1e2410483a901aa11bc287850b09d2138c0fb80030bd607e415482ff052214ac2f58323014a0a4c07381cd042e05f415587c10e7225cc40589a085ff07dc0fc800308de138c28780d504120aa419183a90bd6069412b87b5056f1f042d842a9875217ac0df86d9039a212a104c789039f000c02ac32500a9039e0e681c481ab03540738817063e01b2073c3a9062211bc28784e909c2138c0fb80030bd607e40df81cd0f6a0a440d283d101ce16c20e6c2570b8209620cac1f90f6a0a443f840d58622000c01f802d00cd) (ReplayFast.packedGroup 6 0x824239436d859a0db4377862f04d60e2e398815b0e7d0db616681f304b6017c001836d0de61ad434c85d90dea13fc1a683fb02910db6166833304b620dc3ce82b305510d3622b844b0ab10cce16681f30e45019625881710226101c03242cd86660f5213fc2cd04fd0cce12d832909510ade1b6847881f703ec269427f8966107c26f424b8a120e2a078c32f01e209fc27641bb803200440dd85e6848f117c0ff40ff86461ee2000c1af066603fc2938000838f029c0e3421b842e1084110413f89c6159a090c2930a320a4208fc3cb0f29047627a82f48047092c01140e38a4611a415b85a081b3000c034403f895e295200bc02f002e0364071828b024204fc08e811f0246086c01f83e1071e1f32090c0d9002e060416984590bba0ca406c81f301c603540c0830b048e04842758538861706fc06042b783aa148a071c01714d9036601780170302154a00bc1f3005e06041698019002e02e406c80bd017602ac15b828f01c60d341eb830a895b1f0406f447b8dda140c37740e3805e29f4297828f0b46038a215c1c101810fd604b86da86170604511830a873b0a2403e436d800614c413e86f884bb097402b4297852e164a1b3c003079a000c16b82670f660d9c392434d890a1f4a0a3c34d0dc9036e03482f0812705f40a380d901b6024a107c20f099907c60f8843885cf12fc3af41c788d2071a0e2c39d038a0e7423d42df8afe03e416f816e853b0a74215403385ce00cc25641f18ae6203a049c0930281059e1b686dc80f301e41fa81668307060c0f8421d898a08722e1c1d910b10fd61fa833e85bf0a6c16f45058dfa1aaa10cc2190f750e5e1cb850486cf0d9c394436d86da1b622dec0af012a07ea2d0c1d911650fbe06083ef0a5501b6036882083b7113c0ed425f82e2097a2c6c2af058a1b22274c1cb11a102a60aa80a887fb0ff447240f38ade03ca15fc2bf0bb5138604783010c790ff641d81a911750e5e16182c50d3508ce007801704650d362c686f0868f0d9438943058c8e0d943bd42ff93da27941cb892a84cb0994436418b9472062a15dc7150e3e0ff438c4235869a0d1a0afc23502be29c211ac6070c8d08661158953043108ce182809e82130a0c0844231834a1112117c11d028d07be0f78a4e845b13a438a422b846208ac1168235122508b6117822d123508c617f82bb12d608ec488422b846208ac1198930879f0f3c2fe868b1229087e10f8830854f0a9c120440f8b1e0a421e7c92b0f9625ca1c9c3cf0e1906761c9839b13cd011e023835d033905260bf8148813f027c1af43cf8e360dcc3184377885e2a341bb429f8036027c3f0415f879e0d8a051c5d502bd010e02180a2849b05fc2114247847e103a0cec2470a5e0672081c10309c1092e125824d053e059c0b741a1912206844d84223835e068c438421f8b7a087c11185a1127206a44ac45c192ee25cc247897a86c7187c341836b0d19040e081864506c6192a1cac3950db9027e04d809e88ab115c22a86b08b7b20c410f85a88283050409f816e853f05bc14f82de843f087c11c8875035e27322dac0a7115116ae2de85ee858f0b1c3b6420f896e083a2d4c865132a06a44a245a190ca088c42a459d922e08ec4ca4193942a064a2cdc28b00f90846355862306d61a9a011c023042107c653789c103e1163e142807c854f0a9c53f42a385461c42280c21104410a8e151871a87e70fcc3a682830a010a8635480830c8d01de03b82a08b1b101c34b436f86de1b722aec55d0ea60b24350455d857e0af435744f98b921dd2269c07309f10b0616084d28977143c001859e853b0a7425d45298a920de21b7c36f0c550da61b486d8841305ac10445058a0a1afa250c69705921bc2134c269092e0f6a130c4a10cc1097e0b9861e8187098412f80c289db13b436e450585921a4a12ec60104b90b06282827d0581141630e827f0c4114061f9867484c3098406140f181e21d1a27ac00f061913be33e875c89db166c31544e98e3a0f3c33440bf817e084226dc5130ba1117e537844483e3117c05081f089a7186c31682810c491286361826f0ddd0bc617880de889313b4343441b88360a0c13587268837106c34042f189520bc41e0443783ca0fbc0fd815b037d0bc6254844905e2079421b83ee85e31f041788868889312a40d287c088370ed4330440980a618fa1dac28307690fbe0f281968267003c09943dd916e1efc4a8435794de07fa16cc35705b21fbc4b443c9906e07fa1e2c0bf04290ed6136866c86af0b643f6844886931e741e487968273112c27f813884f709ec35e43278c5e1bba131c75710d10986130866304c61962130c27b04c10c3e0f481c085e31fa409841ab83560bc20fec2d303f906ae39a81ab035a222a17fc7dd12bd0b7e05f821285b3234c4af81d713a5097e317827904bd0a8e1b8863084531f1c16f85050f3101f603e81fd85b207ee2c781fa830728b41ae40c783a6241a03ec07d00d202b441185dd01aa00b417a801b066a10b40c18291018e15bc0fcc3c501bd031e1ee857f14f20c3c063418380fa01a405685dd104600b400d842d00760cd40c18487050e0964109829b0181060e03e8069015a1774411802d003610b419a800303fa02ac14681830e9612d40f881c30536048416a8240830701f403480ad0bba208c016801b085a)))) (q (q (ReplayFast.packedGroup 6 0x860d4802081a7076c06942a5894e121c0cb429f909220cc0ea883a837f079c0de410b83d206fa002c00502150a7600285d682b300140ac4297800a152a14ac77906820d52124c249032d0a0e011822084ef16f40f9818704ed050e0498142833b082c0ce82fe83fb1a1c20686a8835b05f402f85bc834f025c02f80ae80ab07f402a419f834e067c0d689ae83fb07f40cf81ad1181069e4c981a7128507f645981a71145039603e80e503e6017c2ee842a82c307f40b0428183fa0f120b4c1fd02d1024e0fe8092804707f4011427d83fa0b7a13dc1fd053901160fe8044828307f40a0427983fa128a13bc1fd0ee509ce0fe845084df07f4246426b83fa10a2129c1fd085902e60fe80b882df07f40b742518db218ac1b986ec845f000c15b422786c2000c299410782e2041a112ca6f03f503ee537857301f5086620486dc841724bc44c81d7122504b6096820b12f6075c4f9420b83a607644cb412d916e04b448540a982e604ec2a1854502a614b4054810481a71a1c32880d30cad08261d3859105d1081601e838100be291a018c50f0b0500860188021091e08120b0c07d05c20582010c3210041081651b81a91421078e086805c828705fc0a141cd80be018a0e2c2e1144601220c1c18303fd064e1e58312809301240f980c1030202bc04881c082db07cc2d2830a823f0c7c36c40f79066170c43140e788ae078a004c35100110106020854c81bb017c22040cb842e140205fc251039902ae13b84d680cb02941b7405983260c22027c4ff0699012606e805f00060b5c0528515009e016402487a30d2a047c27880e68093013c02f802d01ba012419a84968093017c02784a9077e037424284a70a2213ec0018049038a032c121821880b3017c016805901b9013e02f802d01ba013c02cc0f700cd013e02f8515005a037400180bf0912121402783cb076e016420780ad015601940f985df054d01663dd80f300b2089a05fc05f0a2a00b406e80030d2a0ef42cd8a7d0f7602ac05f807c81cf0a0c2f840dd81ba017c104836700060b5c1e682810f4609cc3dd86df04b6039c13e8225088e05b407682fb014a0124135822f0b2616040a987bd019e081401e8a210be108162438253040a082c14b873a84d7037402f820900060b5c13783cc841307cc02f800305ae037412d82fb014a09ac3d18209050617c401684f10e461622135c25b0a49089606e805f00060b5c1128279079a09ac36c42798006017c11280dd05ae09be13e86d8844b017c001826f044a0f32137c00300be037417d82d7014a07cc13584610be109ae13b82830f7622943d1422580be000c16b80dd04fa07e641580030dd90376024800300be0b5c0b680dd079a07e40bc83c70c22054c2c0863b0092000c02f82d702da03741e681f902f20f1c30881530b0214d42dc80ed0f02136417c41f980be000c06e83cd00920b5c0bc816d01ce18440a985810c761d920b6c16d0ec10376001805f01ba039c1ec85b081cf0b5c27783c702d90376001805f01ba1eec14581f881bb000c02f82d7042e037441180e701960344273821307b21d74112831b044d039e02f80dd0bba02ac0f980e704d6139c4888897037a072448e426b842e0604169842081cf085c073805f04d5037610b818105a6017c05580dd04d707e405580bf842e06041698525073a02fc11041f987be07e2117c7c50f0908062888200843713e416341ef83de246a0f8c1c103ea01f20f7c8a103a624c20c5c4330315071600182d7079a0d9c25c41a391660754472414981e6292a07dc35903de0d6a032c2d304dd01860d1822e80bf0194194807d00c2017c0f981f081cf01f416980ad0156108202fc0c1015602b4032807d03e6017c16980e70b1e03ec0e280d50ae61d54030834305c6000c3a28148838b0b4c00b81c48293052411a8505011223dc1a2890481cf019403e832901aa09ac030834300ca01f419480d505c60b4c05680ab00060a3c3a5835f0046086c073426b85121ff2030c06500fa0ca40f980ad0156017c03080c104d609e2117c22f03ae075445d427986520bb43ea80de84df005c0b440fb81f60702135c07d05c60b4c2cd82890e9612d425280230b4e1f9c37482a4845f26940e988c280cb019416c420d84561c72032c25b059a149403241db83b6190434941db819a1aea032c2cd04b602b42f180650d1e019434881db04da019433681db041a0b2415982cd015a09e403282d30156017c030822f0dd2056c0b78653141a17b4273422f80ca19c2106c1db04b60ccc15441db8cc201961668065050609bc10681db0d8e056c361420d859a096c41b806505061bc41068065050613f416681f3015a017c03080030d2e1bb4359822f07f60d32106c06505060b340f9825b000604ac41b847b028e1bb4359834d0de1082613782830d85076e032828304f50196193829f06da0b3412d8003106e076c37986f50562112c27f80650dcd076e12d82cd106e1e74001806100be096c16681f306da0a7c41b826b03b613fc15a817104b6112c0328449052a08341044295889613fc09586ad069a182c04486fa84130a54104877d08021c020edc2950e061e7c39982b1145206dc10685790ac615ac0ed83830eee08243c3429f864e0a7c13586ee853f0e2c1664209837e0822106c1990419082600d829f0672) (q (ReplayFast.packedGroup 6 0x255207fc8a912f207240138859003e24f4234831f0b6a04940e2835312de205407f896c838b04941aa81c9004e216400f893d009a0302092c00f004e21642da81c912da0c644bc8469102a04944b741bf8a1e06de2e88226835700ac0e3405b805a016a0d3c0d103f9068e24886ee8343112c378419f84f6090205cc8b5035e241a050c3490d21010e2b8804302fa16f402180b906460fd2021c0a10406010c191852907c1028602185770172010c2b881ff03d602841184043834202e402181ff03ce0302021c2e303ea067c45285ed0ba2010a0d0c1fb040600c40cf40b982fe02e40cf88a514d9067e19183e0833b048c02f83e482f3144c0bc4189831206740f782391099067611b823b10c9062610584c9047a21620aec0150022071a094c69100a6193a068c6d7019e034434e4063850a018a089c203019b03340cf86fe819b062435480cd0c8e1e340d0879106e21db4145851102721e2c2bd8373066e1d74089873b05ca04a40ae840a82270b2408984b1033906860ef80cd05160f220cfc18905421aa406686470f1a06843c8813908961e2c0cf836b0c0a1dea0d0c28b0a9d067e097841d120903360c4806b0d0e1aa438a80cd0586082a0c4c8a50e2a14443c686e50312067c449851d0e761db4157844d12f1067e45287150f1a1b940c4879108960b144bc418f88ae063a0cec2990c8d062e48088b1031622fa051c0a303f6025403e83ba80cb01940018166830711941f5405d8a1201742ec828903c6060a02ec2030a3a089c22d805c8307156c1fc8415099e060a0cdc481086a0eba0c8c70903f506161ae81fa82f30c3c23740eb85c2008a002c0eb000904d614985b080e305e42d580708157014c16180ab019a04d20b0c3dd03ae13a2027c6ed0de21acc02786c682b7017c3a041498346241a05dc0bb14d904be097821a827b06842d440a980a602a201ac3fb000e00d2099c593027a0fb2024c1810091040e2fa829c81eb07ac2f540f387860782039c073037d032e27b80ca817f056c05f40f1949e05ba059c2db0451024e0cf87ac8103024c2d94069814601a2032c36f0db1018e14082408093028c0d3804880b7094c0e3403d8b4a070a01dc05b0006052401d84c1010200f422d845d09da06941ba80f50006114c22d845d0b32063427085690b6e03cc1ba80b3065e1d241df83db07a229e41bd81e303220e7c1fd83f7043500f6237851300b6089401d814908de144c260800309da03c40d281fb03ca21a201dc0630006052401d803d0c8606aa031c0030c4e00f403286d2807b00f402dc003026500f6001832b007700b402d802d00760e542768a5700c500ee44a802d0292040c0408411038e127c01d803d149a095c20d85b08207040c44a8356829312a40a4800f02c20ca40d285490a2e0de40c28103046629bc100819a830b15241bc81490652003c0b081a505e601040578181045e098a0b0c54906f20e54179847882931de411582430e2104ce007889505e103de14f80f703ae074c43f412f87720fc4163412787320b9a091c069014601f2079c45d08b6101419e40e9802200542f6842281ab15042ba81b6818b121c5124099846a026448240b3860a1db2056c3f90b9e14ca051c0c103e601242b983e30bba071202dc22707f2000c1a74027824e028c02d802700ce0c94194805f01820b6424a80ad0102081c3778205055102b612385970551028e03383290fe9016e0138067065200a612180a2804f019c19480270b360e74192805f005a018c00983e5007600f402d812f0052032c064402990ce091a013c027005202b403383250652017c01680b3007605841e083b7018a04cc12040b3805a071a013c0ad00ce0ca4016802710ce00f40e3402780ce0ca41888217064a27a44b9805f005a071c01e89a1048e118c0c5802711c500a6056823f0416163c10b8067064a0ca401680290782017c009841102c21f3428f82148053017c18889e912e600a4031803d10ce2684074818a815b019c1928329005a02b41d280f302920f040ce83cf0e2902b6033805f07ca082c016806706520c9402f80ad04421704116802913da27140598063051e00f41228867030902b638e8221029206743c740a3892612a4106406780d200e601c802d018202b403383350bba094c0e181c1053607cc120807d04ba0b6201cc2d5005a03540338015007600e40a0806914561ae40918295014603020e4c127018f07240638992839307542d04021864200820e3c1cd00cd06ee00c81bb0425007e00f831f038d06463b684750ee9026611a8098818b0314324411d842e0a0c11540358de2100c372400f823a003c1918035131223ec0c881c913710646191800f023a130417a8011006a1de449989ff13fa221c4c4882f0aa2284c0e081df03ca06444d541cb846e08e40f7411d86460ec408e400f86460bd401a877909820094007830d07620a9c15a82b303950ad6457885d130e0d4405384690eb2000c31c41cb856e11a40eb88fd113608f40c588bd03960bac46442b3856e06bc15942a7864600d426082f5001e0c341d882a7056a0ade0eb88f8856b0c7c159c1d710810a9e42e831f130d052e0a58292814729bc0514265842e01ac110419584ca06520f0c0ed0b9906de08981b703c104d629b853b09a214b409a420988960afa0edc4310411) (ReplayFast.packedGroup 6 0x2941b280b880cb019c178804d001e02b2026c08501821354026800b0a560192042c06700161354060407b850e065a038c4bb052501be0d280ba80db00440b44009801210fc0a44001878217fc000401583ea066400a842a80d7144c0db405d8e2a1c1438c80ef0e2d015e2a780570a120a2c06e4057899a145c02b82e100ba03a401e80c080bb0174176824a80bb078c02e806b09e6083c13280d480d7078c04340578a120372023c50d082500d653d8a5a80670d1c03f4025806a203a010ca6f0121006e168808d052d002e019848307a6006c19280fb0015006e00d803305e1006e01984db00fa0cac1e9825b0906006c1888293042e00940104039808e293443580a1010a113c01c402185ee118c1e0805706261bbc0c58021014e217c0eb888c80430084035807100d9015e1e082eb101d00ce26d83d303220f6a00dc2ed0ba2138c1e9845b003600cc03783308067006c2e8850b083a04bc1e9845b04660e141e088ff14020d4433f81ab0dba2224029803280370f4c22d801b0022006404d809f05fa0c0c03d83c107b6203a00dc5d10a260f4c22d8233062a015c017845b04660c542e8851309c60f4c00d8a7d016e1ea419883c102690006000815e81ff000409440cd80020332078c00102250176000805c815b000405640e38002086206ec0010b3d036e00080da81af000412f40d580020e4a069c001054502fe0008362817b000412840bb80020da2058c001065d02be00084ec814b000416040a3800209d204bc0010421004e0008012812b00041ca409180021112047c0010b2d022e00085568113000452440878002080a040c00103fd01fe000863080db0004314406b80021892024c0010c99011e0008156808b00043254033800218fa013c0010c550086000861a803f000431940178002191a003c0010c45000e32780018002009c0014001800605f4000802101ba0eec0c38095008e001c14985b3002e0f6c1e081c1101d001e0018001000e0a240d640078002011c024828c8007000400f80010006012414940038006072401080f7000e01ac0d780d30415000e0018397004200042ae828907dd000e0238033018200841d48001000601cc08580af030207ec3ab828d029613ac12c81bb038500d6036848f010100ce0108187000212dc2d284cd024100a607b831f0391009e0518001808a00a40008033004e05b40a3403382da1282013c04500061bb401083a9000206040f980e3030e09ac37086b3004e00cc29f846b0a82298c0364033808a198401486970122008417880010dca033c1d48187030209ac37080030dda07cc22a816f01161acc18886150c260efc01385430a7e15142a385b70a8203542f2860907460e841c1808f0d8e11b423881b90866169422184c70de1009e02280210002060404880030752061c135847905de154c058866100521a5c17886e5019e1b8419181f30d660c440b88613077e02943068137010e01fc0a880270ada0e0c0da8721006604c2013c53d020a00cc4f0400181220c44022866100521a5c0b880030dda008405288510d9e141c2d785850a8e025c36e8089006a113401388dd120e000409d409785da024602280290d2e198401080030dda059c36c81f91446060442886cf03f616bc30285850dd6151c0488175019e1b92048c003008a059c36c81f90042288c0c081fb0c0a1bac014869707fe1b92014c02102fa02bc0be80450042000c0b2816b012e0254048847903f21b642de815b02861af401480bb017a16340de874e817b270c26540298006025c23c81f90db2056c010817d0b7a02540a284e707f600a2022c02105e202fc0be80bd008a02bc24b816b03ed011605f817d01ae059404a804481af035c05f40bd817e05f401082770179035e0be8021015d02fe16c802103620b6405f8525032a121c06b870f0571035e01086df039e0aaa05fc2d9017e011c06140bf85b202f41ea818105ca139401081f30bd60bcc00180470c5e0b5c29885fb05de29e410e83870aa502f601081a481730fcc32f406180c20722000c001109102d63d383510e6d02061ee81610f91017e42381d9111d013e1e185e8808f011c00f82d9004203041d48187009e06040f980f0809f0084178826900420ea43528194803f017c0278021003e000c1f782ed08f1017e02780c1003e008407d830307de109c19180de809f008407b801f03920fbc08f4005859e001200fc04700420ea40c38081048a0a1405f80210006029434f81c901ee0c7c41886ed01c626944bc814d003d011e21b80c0807302e442440298006013a013c2bd01120772010c05f0071007e21e85ac800f25e407f8973004e216418e81c9005202f44b880ff12e600840038029003e1de2010c97b08e203fc4b98391004e21641058021016a076c4b6401f88d202f401480ff004e21641a988a90b6a25bc00f8815127a011c4b640bd805203fc4b9802710b2035c080820b005e1de405e838d03920ecc19080070aaa0dda003c97b000e25d2080c0ff12e600a44bd839b004e2164080831d0cf5035e4b681c901ae25d407f8973004e216418b802912f6001e003812681af03fc4b9802710b20c5c20b896f115216d42348814805322a40e480ff004e2164195801f127a07441758946804325ec0e480ff12e6009c42c820b0052008406b893d0aca))) (q (q (ReplayFast.packedGroup 6 0xe00f8009000e0ca4001808300420014011801d0349008e145868e80430ca4161801d07f9007e00483290076000e02480570005006600480070dde003402b86f0802f007452e4009891600241ed400d804a009c1b8813906d61b7437586050dc1001e01086550042001c34b8329007500260108009001a01c2004c009004a1c24042400987ae0ca41df8017019e008c004808901ed002600e82c3000a146c16482b10032007c083853d0bf2002401a85a50061002600486f10b4a1b1a00fc6c3003e0134029843b00bd005e06b801d012a1e3c00b85030dca02ac029843b000a038428d872a80470f5c19480cf01ee0224010820b085e1d3c096803d08ea03fc37840218182294400880c1004a07a40148329004600e40218025050a0fbc010403980460ca409688a505b200740d281a3039100a6273801a8047030401281e903ce0044002817f00720b8c0118221151200a41bf83d704f201dc1394029818200940f3817f007200a41ed4039818200940f3817f003a0b6429080c304fa0f6a008c00f002a00e401b8010807300dc06d40118022122c00e8069032500de543801080570b0c0024029803a09f41474011806e00a401b801101be0c6c0e44011818200dc09185dd061e004401585711046027c03240378ece015c04c800f00ce1cdc00ec06b0181006e00882e305c204740318004802308ac1218004801b1c24012400988fe09b421d849c800b00e403d8009000a1c74008807b010e01fc1b5837306720cdc01f85c50b8e172c2dd856b001a006c002871d00fe0dcc1b58011010e01ec19c8337007e172c2e285bb0b8e15ac006808b0e1221e437b86bd031e1c1200dc0c909560172006c7190c2e186403d808b077e0f5c02e87170cd2025c14480ed01e605dc1be84dd00b20bdc53786f70602006c0c68309006e046408b80c50b2a0074006403f80f6021c19b8719065a004404580050e3a011c02b83d70e3e1c5c04b82bb007d011e002871d00f6021c19b8057057601ec04383370e320cb4002871d0116015c38f84af07ce01d438a4011808e004434e80050e3a1c2c03d8087065a0cdc38c813300f1011e03f80050e3a024400880d10cd202042be85410b0216ec0a985850d3a1c2c0bd82cb0c2e186403d808b06ba1bdc22b808d0602011c38b80c901da013c2fb819b0f7a05641338051009629ac08781108103004434e870b000a1c742c9807980ae1c7a008c07b0022061203ac37b06fa0c1c38b40598e2e19a406483aa802301fc03d8087066e1c64385817b0116004438f82bb095e0822023c40b02d6180a002c07f000a021c03d86050049001603d808b008e1c2437b845705a21c64043850309161c54334822d000a147438f84af00b21f8c382847f0206126202cc7150916021c04580050a3a1c7c2f98047045a19a403d830310f2122407c821d07a2096c12c86bd031a014c24d8561036500162458047045a19a403d808b0e121bdc04683030e321a740b98115034e001443c848901f208741e8825b04b21af40c680530212157c0d940058fc6001438240478e3201ec045836b06e6122c38b804705b605ec1a5871506fa01640fd8a6f06ba0bdc19682ad07d216fc34e858700220b7438f405986fa11f424585c50b8e172c2dd856b0b0e0eb407782ad0102055417b827114de016407386f6808f1c2c38b8719010e140c245871506fa011c2f9871f0a3a169434e870707fe09fc2328467071227f2023c71509160d2c38b847d0e32021c28180470a3a1c7c12a844b0985011e38a848b06961c5c23e87190a061a741ff80470e3e01d408d827f0b8a119c0a740758e161694383404787fe11f428184bd04aa106426188270305006624583b504c1004600a817f0a1a011c28e813f021a0cec03c833f0466004400c8075049a027c2f683030f4209ca04cc76908960262004c35d00490006004800080430024010409980121d9204bc00901990256004878c81230024078408f80121bb2045c00901a9021e00480d2810b002405f4081801202ca03dc009014501c6004809680df002404a406b8012023a032c00901150136004872e808b002434640418012011201cc0090e3500d6004873c806700243cc403180121e6a012c009010100560048086801f02f4004c00905da003c1f083cb01bd003e25d800f0a1e1744034828907de02ea007c50f097607d4152850f0ba20364037400b8b52088c09e400980620024005806500f9002e019800b010a005400783bf015e02c405a8437004900ce1e5800e8063143c00783bf01f9005600480c1002a03dc0ae81f0802b0054071867e802b00c40358014806300540328033001600540fa800f077e00d40184033801600540fa81e3001e0efc0048289007215bc2f58031816a02ba00ac0710011003e042804d0872078c026800f0b9e1d2400480e5006202140578033016a0f6c00a804103ea0a140cb40418d960a441278a79148a01040a083f6802b002400a82928067013420e812f013100c60428009012206fc0058329006202bc05a819900f609245448221006502460268439010b19fc07180850cfe038c004807d01ed021607b8065818205740bc403b80a603da004c04d00ca002c01d87f30a5202c404283290012125421c4085810a019400580af002a0692042c03b00ca002c02687f30a52) (ReplayFast.packedGroup 3 0x37a00cc005002a0a141f7400f801a0074030400d801e000c25686e5011e00640d0800d0d2e006c00a88a5000a0b1423b89f280370064378400d801a009a00cc06f0a3a006434b400d802a0064041801d003e00342c580550592031c00d843b0f39003600686f0803f00c4164801d0b16023a00dc28b005600742c54019802a0064060815d00790066008800302560bc406082e10a1a043409f85a5007a01cc036801b023a169450f819f0009005e00180368013072c2ce400380060052003c2e301d5000e1df80070012005c0198041011e025c0418003008a101c16480cf0151005e00383290032000c164844b002d)) (q (ReplayFast.packedGroup 2 0x1f4002c017002a0024001821705c203a40028007151200bc50c821f001900161708217000a0884017826f01ea0caa004c009084a000a004c01d0006001e006800f106200240c4800b035208ec4864005849207ac0f6800680070044001800d0032001400a801300d20a2c1708025005a016c04e81630002) (ReplayFast.packedGroup 1 0x2003400e80930552076402a40018022001c17182e10006085c002819d0652004c02d816302ca0f3c0658000800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15008 : (runProg 6 (evenMask 217) (s15008,get4 s15008 0) p15008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h98 h104 h106 h112 h114 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u114 (R u113 (R u98 Z2573 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2575 98) 113) 114)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6431,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z7844 u118 118),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,Z2358,Z3873⟩,⟨⟨Z256,(R (R Z6838 u94 94) u122 122),Z256,Z256⟩,Z1413,(R u63 Z3035 63),(R Z5027 u76 76)⟩,⟨⟨Z580,(R (R Z7028 u70 70) u116 116),Z580,Z580⟩,Z1789,(R u63 Z3268 63),(R Z5492 u106 106)⟩,⟨⟨(R u79 Z792 79),(R (R Z7263 u82 82) u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2107,Z3616,(R (R Z5832 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6684 u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1294,(R u63 (R u15 Z2420 15) 63),(R Z4749 u76 76)⟩,⟨⟨(R u79 Z346 79),(R (R Z6900 u70 70) u122 122),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1493,Z3107,(R (R Z5144 u48 48) u112 112)⟩,⟨⟨(R u79 Z647 79),Z7102,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1838,Z3326,(R (R Z5604 u48 48) u112 112)⟩,⟨⟨Z973,(R Z7348 u94 94),Z973,Z973⟩,(R Z2158 u34 34),Z3689,(R Z5955 u70 70)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6725 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z2670 u50 50),Z4877⟩,⟨⟨(R u65 Z447 65),(R (R Z6929 u70 70) u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1516,Z3195,(R Z5236 u84 84)⟩,⟨⟨Z710,(R (R Z7185 u82 82) u116 116),Z710,Z710⟩,(R (R Z1923 u97 97) u117 117),Z3452,(R (R Z5704 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z7567 u94 94),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,Z2245,Z3729,(R (R Z6059 u70 70) u94 94)⟩⟩,⟨⟨⟨Z180,(R (R Z6761 u82 82) u116 116),Z180,Z180⟩,Z1397,(R (R Z2855 u115 115) u117 117),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z6984 u70 70) u94 94),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u88 Z1649 88),(R u127 Z3248 127),(R (R (R Z5288 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z7229 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u40 Z2031 40),Z3515,(R (R Z5775 u48 48) u112 112)⟩,⟨⟨(R Z1153 u24 24),(R (R Z7703 u94 94) u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3799,(R Z6160 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6587,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1260,Z2368,Z3878⟩,⟨⟨(R u22 Z267 22),Z6874,(R u22 Z267 22),(R u22 Z267 22)⟩,Z1427,(R u127 Z3063 127),(R (R (R Z5043 u48 48) u76 76) u112 112)⟩,⟨⟨Z589,(R (R (R Z7035 u70 70) u116 116) u122 122),Z589,Z589⟩,(R Z1813 u97 97),(R u127 Z3291 127),Z5532⟩,⟨⟨(R u22 Z875 22),(R (R Z7281 u82 82) u118 118),(R u22 Z875 22),(R u22 Z875 22)⟩,(R (R (R Z2130 u97 97) u106 106) u121 121),Z3620,(R (R (R Z5839 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6703 u116 116) u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1298,(R u127 (R u79 Z2447 79) 127),(R Z4778 u84 84)⟩,⟨⟨(R Z374 u24 24),(R (R (R Z6906 u70 70) u82 82) u94 94),(R Z374 u24 24),(R Z374 u24 24)⟩,(R u22 Z1502 22),(R (R Z3121 u116 116) u122 122),(R (R (R Z5174 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z660 79),(R Z7117 u122 122),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u98 Z1859 98),Z3357,(R (R Z5628 u48 48) u112 112)⟩,⟨⟨Z980,(R Z7368 u118 118),Z980,Z980⟩,Z2210,Z3694,(R Z5988 u94 94)⟩⟩,⟨⟨⟨Z141,(R (R Z6729 u70 70) u118 118),Z141,Z141⟩,Z1369,(R u22 Z2762 22),(R (R Z4890 u48 48) u112 112)⟩,⟨⟨Z455,(R Z6940 u70 70),Z455,Z455⟩,(R u22 Z1520 22),Z3203,(R Z5257 u84 84)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z7193 u82 82),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,(R u40 Z1928 40),Z3458,Z5723⟩,⟨⟨(R u22 Z1082 22),(R (R Z7587 u94 94) u122 122),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2252,Z3739,(R Z6071 u70 70)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z6768 u94 94),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,Z1401,(R u40 Z2871 40),(R (R (R Z4975 u48 48) u76 76) u112 112)⟩,⟨⟨Z512,(R (R (R Z6991 u70 70) u94 94) u122 122),Z512,Z512⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3252 127),(R (R (R Z5299 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R Z7236 u82 82) u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u40 Z2037 40),Z3539,(R (R Z5785 u48 48) u112 112)⟩,⟨⟨(R u88 Z1159 88),(R (R Z7724 u94 94) u116 116),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2317,Z3830,(R Z6203 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6623 u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1285 u81 81) u121 121),Z2383,Z3883⟩,⟨⟨(R u79 Z328 79),(R (R Z6882 u116 116) u122 122),(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1445 u76 76) u84 84),Z3086,(R (R (R Z5053 u48 48) u76 76) u112 112)⟩,⟨⟨(R u15 Z620 15),(R Z7041 u82 82),(R u15 Z620 15),(R u15 Z620 15)⟩,Z1818,(R u127 Z3297 127),(R (R Z5555 u48 48) u112 112)⟩,⟨⟨Z940,(R (R Z7287 u82 82) u116 116),Z940,Z940⟩,Z2139,Z3647,(R (R (R Z5849 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6713 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1302,(R u49 Z2597 49),(R (R Z4822 u48 48) u112 112)⟩,⟨⟨Z406,(R (R Z6912 u70 70) u82 82),Z406,Z406⟩,(R u22 Z1508 22),(R u63 Z3128 63),(R Z5214 u84 84)⟩,⟨⟨Z688,(R (R Z7127 u94 94) u122 122),Z688,Z688⟩,Z1892,Z3418,(R (R Z5648 u48 48) u112 112)⟩,⟨⟨Z990,(R (R Z7396 u116 116) u122 122),Z990,Z990⟩,Z2217,Z3703,Z6015⟩⟩,⟨⟨⟨Z152,(R Z6748 u82 82),Z152,Z152⟩,Z1388,(R Z2774 u50 50),(R (R Z4904 u76 76) u84 84)⟩,⟨⟨Z475,(R (R Z6945 u70 70) u122 122),Z475,Z475⟩,(R u63 (R u15 Z1573 15) 63),(R (R Z3227 u94 94) u118 118),(R Z5266 u84 84)⟩,⟨⟨(R u15 Z731 15),(R (R Z7201 u82 82) u122 122),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u40 Z1940 40),Z3488,(R (R Z5748 u48 48) u112 112)⟩,⟨⟨(R u22 Z1086 22),(R (R Z7640 u94 94) u116 116),(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2262,Z3756,(R Z6087 u70 70)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6778 u122 122),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1405,(R u49 Z2920 49),(R (R (R Z4998 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z550 79),(R Z7011 u70 70),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u114 (R u98 Z1754 98) 114),(R u127 Z3257 127),(R (R (R Z5309 u48 48) u84 84) u112 112)⟩,⟨⟨(R u15 Z759 15),(R (R Z7242 u82 82) u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u40 Z2046 40),Z3560,(R (R Z5811 u48 48) u112 112)⟩,⟨⟨Z1181,(R (R (R Z7731 u94 94) u116 116) u122 122),Z1181,Z1181⟩,Z2328,Z3849,(R Z6219 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6667 u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1289,(R (R Z2397 u106 106) u112 112),(R (R Z4407 u48 48) u112 112)⟩,⟨⟨(R u79 Z340 79),(R (R Z6890 u70 70) u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1471,Z3094,(R Z5071 u84 84)⟩,⟨⟨(R u15 Z633 15),(R (R Z7051 u82 82) u118 118),(R u15 Z633 15),(R u15 Z633 15)⟩,Z1828,Z3319,(R (R Z5577 u48 48) u112 112)⟩,⟨⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z7305 u118 118),(R (R (R Z966 u81 81) u84 84) u115 115),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,Z2148,Z3663,(R (R Z5869 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6719 u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1306,Z2657,Z4859⟩,⟨⟨(R u65 Z437 65),(R Z6920 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1512,(R u127 Z3166 127),(R Z5224 u84 84)⟩,⟨⟨Z695,(R Z7175 u82 82),Z695,Z695⟩,Z1901,Z3434,Z5671⟩,⟨⟨(R u22 Z1027 22),(R Z7477 u118 118),(R u22 Z1027 22),(R u22 Z1027 22)⟩,Z2238,Z3716,(R (R Z6035 u70 70) u82 82)⟩⟩,⟨⟨⟨Z165,(R (R Z6753 u82 82) u94 94),Z165,Z165⟩,Z1393,(R u63 Z2826 63),(R (R Z4924 u76 76) u84 84)⟩,⟨⟨Z491,(R Z6977 u70 70),Z491,Z491⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z3233 63),(R (R (R Z5273 u48 48) u84 84) u112 112)⟩,⟨⟨(R u15 Z741 15),(R (R Z7224 u82 82) u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2024 u104 104),Z3496,Z5758⟩,⟨⟨(R u22 Z1096 22),(R Z7665 u118 118),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3771,(R (R Z6099 u70 70) u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6826 u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1409,(R Z2989 u50 50),(R Z5010 u76 76)⟩,⟨⟨(R u79 Z557 79),(R (R Z7024 u70 70) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1770,(R u127 Z3263 127),(R (R Z5477 u48 48) u112 112)⟩,⟨⟨(R u15 Z764 15),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,(R (R u40 Z2054 40) u48 48),Z3594,(R Z5817 u106 106)⟩,⟨⟨(R u88 Z1228 88),(R Z7813 u118 118),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2347,Z3863,(R (R Z6228 u82 82) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6523 u94 94) u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z7846 u116 116) u118 118),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2365,Z3874⟩,⟨⟨(R u22 Z261 22),(R Z6854 u118 118),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1414,(R u63 Z3037 63),(R (R (R Z5032 u48 48) u76 76) u112 112)⟩,⟨⟨Z586,(R (R Z7029 u70 70) u118 118),Z586,Z586⟩,Z1796,(R u63 Z3269 63),Z5506⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7267 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2108,Z3617,(R (R Z5833 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6692 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1295,(R u63 (R u15 Z2421 15) 63),(R (R Z4764 u48 48) u112 112)⟩,⟨⟨Z349,(R (R Z6901 u70 70) u82 82),Z349,Z349⟩,(R Z1494 u94 94),Z3116,(R (R Z5153 u48 48) u112 112)⟩,⟨⟨(R u79 Z648 79),(R Z7104 u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u98 Z1846 98),Z3327,Z5606⟩,⟨⟨Z974,(R (R Z7350 u94 94) u116 116),Z974,Z974⟩,(R Z2162 u34 34),Z3690,(R Z5956 u70 70)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6726 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z2671 u50 50),Z4878⟩,⟨⟨(R u65 Z449 65),(R (R Z6930 u70 70) u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u22 Z1517 22),Z3198,(R (R (R Z5243 u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z7186 u82 82) u118 118),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,Z1924,Z3454,(R (R Z5713 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R Z7577 u122 122),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,Z2246,Z3735,(R (R Z6060 u70 70) u94 94)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z6762 u82 82) u118 118),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1398,Z2859,(R (R Z4935 u76 76) u84 84)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z6987 u70 70) u94 94),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u88 Z1650 88),(R u127 Z3249 127),(R Z5290 u84 84)⟩,⟨⟨(R u79 Z747 79),(R Z7230 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u40 Z2033 40),Z3531,(R (R Z5779 u48 48) u112 112)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7710 u94 94) u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2295,Z3810,(R (R Z6191 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6592 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1262,(R Z2369 u48 48),Z3879⟩,⟨⟨Z300,(R Z6875 u116 116),Z300,Z300⟩,Z1433,Z3071,(R (R (R Z5047 u48 48) u76 76) u112 112)⟩,⟨⟨Z590,(R (R (R Z7036 u70 70) u118 118) u122 122),Z590,Z590⟩,(R (R Z1814 u97 97) u115 115),(R u127 Z3292 127),(R (R Z5538 u48 48) u112 112)⟩,⟨⟨(R Z888 u50 50),(R (R Z7284 u82 82) u116 116),(R Z888 u50 50),(R Z888 u50 50)⟩,(R (R Z2131 u97 97) u106 106),Z3642,(R (R (R Z5843 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6704 u116 116) u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1299,(R u49 Z2515 49),(R (R (R Z4780 u48 48) u84 84) u112 112)⟩,⟨⟨(R u88 Z385 88),(R (R Z6908 u70 70) u82 82),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1503,(R Z3122 u116 116),(R (R Z5187 u48 48) u112 112)⟩,⟨⟨Z671,(R Z7123 u94 94),Z671,Z671⟩,(R (R Z1869 u104 104) u116 116),Z3359,(R (R (R Z5634 u48 48) u106 106) u112 112)⟩,⟨⟨Z984,(R Z7386 u118 118),Z984,Z984⟩,Z2211,Z3696,Z5995⟩⟩,⟨⟨⟨Z146,(R (R Z6730 u70 70) u122 122),Z146,Z146⟩,Z1370,(R u22 Z2768 22),(R (R Z4898 u48 48) u112 112)⟩,⟨⟨Z459,(R Z6941 u70 70),Z459,Z459⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z3224 u118 118) u122 122),(R Z5259 u84 84)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z7197 u82 82),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,Z1934,Z3463,(R (R Z5728 u48 48) u112 112)⟩,⟨⟨(R u22 Z1083 22),(R Z7626 u122 122),(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2256,Z3741,(R Z6079 u70 70)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6774,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1402,(R u40 Z2876 40),(R Z4980 u76 76)⟩,⟨⟨(R u15 Z518 15),(R Z7004 u70 70),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3253 127),(R (R (R Z5303 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R Z7237 u82 82) u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u40 Z2040 40),Z3540,(R (R Z5792 u48 48) u112 112)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7725 u94 94) u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2318,Z3842,(R Z6211 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6655,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1286 u81 81) u121 121),Z2384,(R (R (R Z4237 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z331 79),(R (R Z6883 u118 118) u122 122),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1446 u76 76) u84 84),Z3087,(R Z5059 u84 84)⟩,⟨⟨(R u15 Z621 15),(R (R Z7042 u82 82) u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u40 Z1824 40),(R u127 Z3299 127),(R (R Z5562 u48 48) u112 112)⟩,⟨⟨Z941,(R (R (R Z7290 u82 82) u116 116) u118 118),Z941,Z941⟩,Z2140,Z3649,(R (R Z5857 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6714 u70 70) u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1303,(R u49 Z2598 49),(R (R Z4834 u48 48) u112 112)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u22 Z1509 22),(R u63 Z3140 63),(R (R (R Z5218 u48 48) u84 84) u112 112)⟩,⟨⟨Z689,(R Z7161 u118 118),Z689,Z689⟩,Z1893,Z3420,Z5650⟩,⟨⟨(R Z995 u24 24),(R Z7432 u118 118),(R Z995 u24 24),(R Z995 u24 24)⟩,Z2229,Z3704,(R Z6020 u116 116)⟩⟩,⟨⟨⟨Z158,(R Z6749 u82 82),Z158,Z158⟩,Z1389,Z2806,(R Z4907 u76 76)⟩,⟨⟨Z478,(R (R Z6971 u70 70) u94 94),Z478,Z478⟩,(R u127 (R u79 Z1589 79) 127),(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z5268 u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z7215 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u98 Z1955 98),Z3489,(R (R Z5749 u48 48) u112 112)⟩,⟨⟨(R u22 Z1093 22),(R (R Z7641 u94 94) u118 118),(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R Z2263 u48 48),Z3763,(R (R Z6091 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6791 u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1406,(R u49 Z2921 49),(R Z5003 u76 76)⟩,⟨⟨(R u79 Z551 79),(R Z7012 u70 70),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u114 (R u98 Z1757 98) 114),(R u127 Z3258 127),(R Z5310 u84 84)⟩,⟨⟨(R u15 Z760 15),(R (R Z7243 u82 82) u94 94),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u40 Z2049 40),Z3575,(R (R Z5812 u48 48) u112 112)⟩,⟨⟨(R u88 Z1216 88),(R (R (R Z7732 u94 94) u118 118) u122 122),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2339,Z3854,(R (R Z6223 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6675,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1290,(R Z2399 u106 106),(R (R Z4734 u76 76) u84 84)⟩,⟨⟨(R u79 Z341 79),(R Z6895 u70 70),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1490,Z3095,(R Z5072 u84 84)⟩,⟨⟨(R u15 Z634 15),(R (R Z7052 u82 82) u122 122),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u40 Z1835 40),Z3320,(R (R Z5581 u48 48) u112 112)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R Z7332 u94 94),(R (R (R Z967 u81 81) u84 84) u115 115),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,Z2152,Z3666,(R (R Z5870 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6720 u70 70) u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1307,Z2665,(R (R Z4864 u48 48) u112 112)⟩,⟨⟨(R u65 Z440 65),(R (R Z6921 u70 70) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1513,(R (R Z3175 u117 117) u121 121),(R (R Z5228 u84 84) u106 106)⟩,⟨⟨Z696,(R Z7176 u82 82),Z696,Z696⟩,(R (R Z1918 u97 97) u117 117),Z3436,(R (R (R Z5689 u48 48) u106 106) u112 112)⟩,⟨⟨Z1063,(R Z7481 u118 118),Z1063,Z1063⟩,Z2240,Z3719,(R (R Z6036 u70 70) u82 82)⟩⟩,⟨⟨⟨Z166,(R Z6755 u82 82),Z166,Z166⟩,Z1394,(R u127 Z2840 127),(R (R Z4926 u76 76) u84 84)⟩,⟨⟨Z502,(R (R Z6979 u70 70) u116 116),Z502,Z502⟩,Z1606,(R u63 Z3238 63),(R (R Z5278 u84 84) u106 106)⟩,⟨⟨(R u79 Z742 79),(R (R Z7225 u82 82) u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2025 u104 104),Z3498,(R (R Z5764 u48 48) u112 112)⟩,⟨⟨(R (R u22 Z1100 22) u24 24),(R Z7679 u116 116),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3773,(R (R Z6100 u70 70) u122 122)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6827 u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1410,(R Z2990 u50 50),(R (R Z5014 u76 76) u106 106)⟩,⟨⟨(R Z562 u76 76),(R (R Z7025 u70 70) u118 118),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1774,Z3264,Z5479⟩,⟨⟨(R u15 Z766 15),(R (R (R Z7247 u82 82) u94 94) u122 122),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2083,Z3613,(R (R (R Z5819 u48 48) u106 106) u112 112)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z7815 u116 116) u118 118),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,Z2348,Z3864,(R (R Z6231 u82 82) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6527 u94 94) u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1235,(R (R (R Z7852 u116 116) u118 118) u122 122),Z1235,Z1235⟩,Z2366,Z3875⟩,⟨⟨(R u22 Z263 22),(R Z6861 u118 118),(R u22 Z263 22),(R u22 Z263 22)⟩,Z1421,(R u127 Z3050 127),(R Z5034 u76 76)⟩,⟨⟨Z587,(R (R Z7032 u70 70) u118 118),Z587,Z587⟩,Z1798,(R u63 Z3271 63),(R (R Z5517 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7270 u82 82) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2109,Z3618,(R (R Z5834 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6695 u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1296,(R u127 (R u79 Z2443 79) 127),(R Z4773 u84 84)⟩,⟨⟨Z353,(R (R Z6902 u70 70) u82 82),Z353,Z353⟩,(R Z1496 u94 94),(R (R Z3118 u116 116) u122 122),(R (R Z5161 u48 48) u112 112)⟩,⟨⟨(R u79 Z656 79),(R Z7106 u122 122),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u98 Z1848 98),Z3351,(R (R Z5613 u48 48) u112 112)⟩,⟨⟨Z978,(R (R Z7351 u94 94) u118 118),Z978,Z978⟩,Z2189,Z3691,(R Z5963 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6727 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1341,(R Z2673 u50 50),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u65 Z450 65),(R (R Z6935 u70 70) u94 94),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u22 Z1518 22),Z3201,(R Z5245 u84 84)⟩,⟨⟨(R Z720 u94 94),(R (R Z7187 u82 82) u122 122),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u40 Z1926 40),Z3455,Z5716⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R Z7583 u94 94),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,Z2250,Z3737,(R Z6067 u70 70)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z6763 u82 82) u122 122),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1399,(R u40 Z2862 40),(R Z4966 u76 76)⟩,⟨⟨(R Z510 u106 106),(R (R (R Z6989 u70 70) u94 94) u116 116),(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1655 u94 94),(R u127 Z3250 127),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112)⟩,⟨⟨(R u79 Z748 79),(R Z7233 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u40 Z2034 40),Z3536,(R (R Z5783 u48 48) u112 112)⟩,⟨⟨(R u88 Z1156 88),(R Z7718 u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2300,Z3823,(R (R Z6192 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6595 u118 118),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1264,(R Z2370 u48 48),Z3881⟩,⟨⟨(R u15 Z308 15),(R Z6876 u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1441 u76 76) u84 84),Z3073,(R (R (R Z5051 u48 48) u76 76) u112 112)⟩,⟨⟨Z591,(R Z7037 u82 82),Z591,Z591⟩,(R (R Z1815 u97 97) u115 115),(R u127 Z3294 127),(R (R Z5547 u48 48) u112 112)⟩,⟨⟨Z917,(R (R Z7285 u82 82) u118 118),Z917,Z917⟩,(R (R (R Z2133 u97 97) u106 106) u121 121),Z3644,(R (R (R Z5847 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z6708 u116 116) u122 122),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1300,(R u49 Z2518 49),(R Z4782 u84 84)⟩,⟨⟨(R u88 Z396 88),(R (R Z6909 u70 70) u82 82),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1504,(R (R Z3123 u116 116) u122 122),(R (R Z5188 u48 48) u112 112)⟩,⟨⟨Z676,(R (R Z7125 u94 94) u116 116),Z676,Z676⟩,Z1871,Z3395,(R Z5636 u106 106)⟩,⟨⟨Z985,(R Z7389 u116 116),Z985,Z985⟩,Z2212,Z3697,Z6007⟩⟩,⟨⟨⟨Z149,(R Z6731 u82 82),Z149,Z149⟩,Z1371,(R u22 Z2769 22),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨Z471,(R (R Z6943 u70 70) u116 116),Z471,Z471⟩,(R u63 (R u15 Z1569 15) 63),(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z5260 u84 84)⟩,⟨⟨(R u15 Z726 15),(R (R Z7199 u82 82) u116 116),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u40 Z1938 40),Z3465,Z5730⟩,⟨⟨(R u22 Z1084 22),(R (R Z7631 u116 116) u122 122),(R u22 Z1084 22),(R u22 Z1084 22)⟩,Z2257,Z3745,(R Z6083 u70 70)⟩⟩,⟨⟨⟨Z194,(R Z6776 u116 116),Z194,Z194⟩,Z1403,(R Z2881 u24 24),(R (R (R Z4987 u48 48) u76 76) u112 112)⟩,⟨⟨(R u15 Z519 15),(R (R Z7006 u70 70) u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u114 (R u98 Z1750 98) 114),(R u127 Z3254 127),(R (R (R Z5307 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z755 79),(R (R Z7239 u82 82) u94 94),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u40 Z2042 40),Z3542,(R (R (R Z5798 u48 48) u106 106) u112 112)⟩,⟨⟨(R u88 Z1162 88),(R (R Z7726 u94 94) u122 122),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2319,Z3847,(R Z6215 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6659,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1287 u81 81) u121 121),Z2394,(R (R (R Z4239 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z334 79),(R (R Z6884 u70 70) u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1447,Z3091,(R (R Z5066 u84 84) u106 106)⟩,⟨⟨(R u15 Z622 15),(R Z7048 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u40 Z1825 40),Z3317,(R (R (R Z5568 u48 48) u106 106) u112 112)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R (R Z7291 u82 82) u116 116) u122 122),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,Z2142,Z3651,(R (R Z5858 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6715 u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1304,(R u49 Z2610 49),(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1510,(R u127 Z3153 127),(R Z5220 u84 84)⟩,⟨⟨Z692,(R Z7166 u122 122),Z692,Z692⟩,Z1894,Z3432,Z5653⟩,⟨⟨Z1023,(R (R Z7442 u94 94) u118 118),Z1023,Z1023⟩,Z2236,Z3706,(R Z6023 u118 118)⟩⟩,⟨⟨⟨Z161,(R Z6751 u82 82),Z161,Z161⟩,Z1390,(R u63 Z2814 63),(R (R (R Z4917 u48 48) u76 76) u112 112)⟩,⟨⟨Z483,(R Z6973 u70 70),Z483,Z483⟩,(R u127 (R u79 Z1595 79) 127),(R (R (R Z3229 u94 94) u118 118) u122 122),(R Z5269 u84 84)⟩,⟨⟨(R u15 Z735 15),(R (R Z7216 u82 82) u94 94),(R u15 Z735 15),(R u15 Z735 15)⟩,(R (R (R Z1974 u70 70) u104 104) u118 118),Z3493,(R Z5754 u106 106)⟩,⟨⟨(R u22 Z1094 22),(R (R Z7642 u94 94) u122 122),(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R Z2267 u48 48),Z3765,(R (R Z6092 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6817 u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1407,Z2977,(R Z5004 u76 76)⟩,⟨⟨(R u79 Z555 79),(R (R Z7013 u70 70) u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R u127 Z3260 127),(R Z5312 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R Z7244 u82 82) u94 94),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R u40 Z2051 40) u48 48),Z3589,(R (R Z5813 u48 48) u112 112)⟩,⟨⟨(R u88 Z1217 88),(R (R Z7794 u116 116) u118 118),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2341,Z3860,(R (R Z6225 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6680 u116 116),Z35,Z35⟩,Z1292,(R (R Z2400 u106 106) u112 112),(R Z4740 u76 76)⟩,⟨⟨(R u79 Z343 79),(R (R Z6898 u70 70) u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1491,Z3096,(R (R Z5111 u48 48) u112 112)⟩,⟨⟨(R u79 Z645 79),Z7070,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u40 Z1836 40),Z3324,(R (R Z5582 u48 48) u112 112)⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R Z7340 u116 116),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,Z2155,Z3668,(R (R Z5871 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6722 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1308,Z2667,Z4868⟩,⟨⟨(R u65 Z441 65),(R Z6926 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u22 Z1514 22),Z3177,(R (R (R Z5231 u48 48) u84 84) u112 112)⟩,⟨⟨Z697,(R (R Z7177 u82 82) u94 94),Z697,Z697⟩,(R (R Z1920 u97 97) u117 117),Z3437,(R (R Z5702 u48 48) u112 112)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z7486 u116 116) u118 118),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2241,Z3722,(R Z6040 u70 70)⟩⟩,⟨⟨⟨Z167,(R Z6758 u82 82),Z167,Z167⟩,Z1395,(R u127 Z2841 127),(R (R Z4928 u76 76) u84 84)⟩,⟨⟨(R Z506 u76 76),(R (R Z6980 u70 70) u118 118),(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1630 u24 24),(R u63 Z3241 63),(R (R (R Z5281 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z743 79),(R (R Z7226 u82 82) u122 122),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2027 u104 104),Z3505,(R (R (R Z5770 u48 48) u106 106) u112 112)⟩,⟨⟨(R (R u22 Z1102 22) u24 24),(R Z7680 u118 118),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,(R (R Z2292 u76 76) u106 106),Z3793,(R Z6103 u82 82)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z6836 u94 94) u116 116),(R Z244 u70 70),(R Z244 u70 70)⟩,Z1411,(R u63 Z3024 63),(R (R (R Z5017 u48 48) u76 76) u112 112)⟩,⟨⟨Z567,(R (R Z7026 u70 70) u122 122),Z567,Z567⟩,Z1786,(R u63 Z3265 63),(R (R Z5484 u48 48) u112 112)⟩,⟨⟨(R u79 Z786 79),(R Z7260 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2084,Z3614,(R Z5821 u106 106)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z7840 u116 116) u118 118),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,Z2354,Z3866,(R Z6287 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6528 u94 94) u118 118),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1259,Z2367,Z3876⟩,⟨⟨(R u22 Z264 22),(R Z6872 u118 118),(R u22 Z264 22),(R u22 Z264 22)⟩,Z1424,(R u127 Z3051 127),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112)⟩,⟨⟨Z588,(R (R (R Z7034 u70 70) u116 116) u118 118),Z588,Z588⟩,(R (R Z1812 u97 97) u115 115),(R u63 Z3273 63),(R (R Z5528 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7280 u82 82) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2122,Z3619,Z5835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6697 u122 122),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1297,(R u127 (R u79 Z2446 79) 127),(R Z4775 u84 84)⟩,⟨⟨(R u40 Z366 40),(R (R Z6905 u70 70) u82 82),(R u40 Z366 40),(R u40 Z366 40)⟩,(R Z1497 u94 94),(R (R Z3119 u116 116) u122 122),(R (R Z5168 u48 48) u112 112)⟩,⟨⟨(R u79 Z658 79),(R Z7107 u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1853,Z3352,Z5623⟩,⟨⟨Z979,(R (R Z7352 u94 94) u122 122),Z979,Z979⟩,Z2191,Z3692,Z5979⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6728 u70 70) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1366,(R u49 Z2706 49),(R (R (R Z4885 u48 48) u106 106) u112 112)⟩,⟨⟨(R u65 Z452 65),(R Z6937 u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1519,Z3202,(R (R (R Z5254 u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z7191 u82 82) u94 94),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,(R u40 Z1927 40),Z3456,(R (R Z5721 u48 48) u112 112)⟩,⟨⟨(R u22 Z1081 22),(R (R Z7585 u94 94) u116 116),(R u22 Z1081 22),(R u22 Z1081 22)⟩,Z2251,Z3738,(R Z6068 u70 70)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6767,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1400,(R u40 Z2865 40),(R Z4968 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z6990 u70 70) u94 94) u118 118),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3251 127),(R (R Z5296 u84 84) u106 106)⟩,⟨⟨(R u79 Z749 79),(R (R Z7235 u82 82) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u40 Z2036 40),Z3538,(R (R Z5784 u48 48) u112 112)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7722 u94 94) u122 122),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2316,Z3829,(R Z6199 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6620 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1283 u81 81) u121 121),(R Z2372 u48 48),Z3882⟩,⟨⟨(R u15 Z320 15),(R (R Z6881 u116 116) u118 118),(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1444 u76 76) u84 84),Z3085,(R (R (R Z5052 u48 48) u76 76) u112 112)⟩,⟨⟨(R u15 Z619 15),(R Z7040 u82 82),(R u15 Z619 15),(R u15 Z619 15)⟩,(R (R Z1817 u97 97) u115 115),(R u127 Z3295 127),Z5550⟩,⟨⟨Z922,(R (R Z7286 u82 82) u122 122),Z922,Z922⟩,(R (R (R Z2134 u97 97) u106 106) u121 121),Z3645,(R (R (R Z5848 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z6711 u118 118) u122 122),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1301,(R (R u49 Z2524 49) u50 50),(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z6911 u70 70) u82 82),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,(R u22 Z1505 22),(R u63 Z3127 63),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨Z682,(R (R Z7126 u94 94) u118 118),Z682,Z682⟩,Z1880,Z3417,(R (R Z5647 u48 48) u112 112)⟩,⟨⟨Z986,(R (R Z7395 u116 116) u118 118),Z986,Z986⟩,Z2214,Z3701,Z6011⟩⟩,⟨⟨⟨Z150,(R Z6746 u118 118),Z150,Z150⟩,Z1375,(R u22 Z2773 22),(R (R Z4900 u48 48) u112 112)⟩,⟨⟨Z472,(R (R Z6944 u70 70) u118 118),Z472,Z472⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z3226 u94 94) u122 122),(R (R (R Z5264 u48 48) u84 84) u112 112)⟩,⟨⟨(R u15 Z727 15),(R (R Z7200 u82 82) u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u40 Z1939 40),Z3467,(R (R Z5747 u48 48) u112 112)⟩,⟨⟨(R u22 Z1085 22),(R Z7638 u94 94),(R u22 Z1085 22),(R u22 Z1085 22)⟩,Z2258,Z3746,(R Z6084 u70 70)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6777 u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1404,(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z4989 u76 76)⟩,⟨⟨(R u15 Z531 15),(R (R Z7007 u70 70) u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u98 Z1751 98),(R u127 Z3255 127),(R (R (R Z5308 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z757 79),(R (R Z7240 u82 82) u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u40 Z2043 40),Z3553,(R (R Z5803 u48 48) u112 112)⟩,⟨⟨Z1171,(R (R (R Z7730 u94 94) u116 116) u118 118),Z1171,Z1171⟩,Z2326,Z3848,(R Z6216 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6664 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1288,(R (R Z2396 u106 106) u112 112),(R (R Z4405 u48 48) u112 112)⟩,⟨⟨(R u79 Z335 79),(R Z6889 u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1470,Z3092,(R (R (R Z5069 u48 48) u84 84) u112 112)⟩,⟨⟨(R u15 Z631 15),(R (R Z7050 u82 82) u116 116),(R u15 Z631 15),(R u15 Z631 15)⟩,Z1827,Z3318,(R (R Z5573 u48 48) u112 112)⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z7292 u82 82) u118 118) u122 122),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,Z2146,Z3661,(R (R Z5859 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6716 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1305,Z2656,Z4857⟩,⟨⟨(R u65 Z434 65),(R (R (R Z6916 u70 70) u82 82) u122 122),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u22 Z1511 22),(R u127 Z3154 127),(R Z5222 u84 84)⟩,⟨⟨Z694,(R (R Z7170 u116 116) u118 118),Z694,Z694⟩,Z1899,Z3433,(R (R Z5659 u48 48) u112 112)⟩,⟨⟨(R u22 Z1025 22),(R Z7459 u118 118),(R u22 Z1025 22),(R u22 Z1025 22)⟩,Z2237,Z3710,(R Z6031 u70 70)⟩⟩,⟨⟨⟨Z164,(R Z6752 u82 82),Z164,Z164⟩,Z1392,(R u63 Z2815 63),(R (R Z4923 u76 76) u84 84)⟩,⟨⟨Z484,(R Z6974 u70 70),Z484,Z484⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z3232 63),(R (R Z5270 u84 84) u106 106)⟩,⟨⟨(R u15 Z738 15),(R Z7222 u82 82),(R u15 Z738 15),(R u15 Z738 15)⟩,(R u40 Z1978 40),Z3495,(R (R Z5757 u48 48) u112 112)⟩,⟨⟨(R u22 Z1095 22),(R Z7658 u118 118),(R u22 Z1095 22),(R u22 Z1095 22)⟩,Z2276,Z3767,(R (R Z6095 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6824,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1408,Z2984,(R (R (R Z5008 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z556 79),(R (R Z7014 u70 70) u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1765,(R u127 Z3261 127),(R (R Z5427 u48 48) u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u40 Z2053 40),Z3591,Z5814⟩,⟨⟨(R u88 Z1218 88),(R Z7810 u118 118),(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2345,Z3861,(R (R Z6227 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6683 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1293,(R u63 (R u15 Z2417 15) 63),(R (R (R Z4747 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z344 79),(R (R Z6899 u70 70) u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1492,Z3097,(R (R Z5134 u48 48) u112 112)⟩,⟨⟨(R u79 Z646 79),(R Z7096 u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u40 Z1837 40),Z3325,(R (R Z5583 u48 48) u112 112)⟩,⟨⟨Z972,(R Z7341 u118 118),Z972,Z972⟩,(R Z2157 u34 34),Z3670,Z5872⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6723 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1317,(R Z2668 u50 50),(R (R Z4872 u48 48) u112 112)⟩,⟨⟨(R u65 Z446 65),(R Z6927 u70 70),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u22 Z1515 22),Z3194,(R Z5234 u84 84)⟩,⟨⟨Z704,(R Z7183 u82 82),Z704,Z704⟩,(R (R Z1922 u97 97) u117 117),Z3451,(R (R Z5703 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z7488 u118 118) u122 122),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,Z2242,Z3724,(R Z6051 u70 70)⟩⟩,⟨⟨⟨Z174,(R Z6759 u82 82),Z174,Z174⟩,Z1396,(R u127 Z2852 127),(R (R Z4929 u76 76) u84 84)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z6983 u70 70) u94 94),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R Z1631 u24 24),(R u63 Z3247 63),(R Z5283 u84 84)⟩,⟨⟨(R u79 Z744 79),(R (R Z7227 u82 82) u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2028 u104 104),Z3512,(R Z5773 u106 106)⟩,⟨⟨Z1129,(R (R Z7685 u116 116) u118 118),Z1129,Z1129⟩,(R (R Z2293 u76 76) u112 112),Z3794,Z6151⟩⟩,⟨⟨⟨(R u22 Z255 22),(R (R Z6837 u94 94) u118 118),(R u22 Z255 22),(R u22 Z255 22)⟩,Z1412,(R u63 Z3025 63),(R (R (R Z5025 u48 48) u76 76) u112 112)⟩,⟨⟨Z579,(R Z7027 u70 70),Z579,Z579⟩,Z1788,(R u63 Z3266 63),(R (R (R Z5490 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R Z7262 u82 82) u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2104,Z3615,(R (R Z5824 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z7842 u118 118) u122 122),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2355,Z3868,(R Z6343 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15008 ok15008)
