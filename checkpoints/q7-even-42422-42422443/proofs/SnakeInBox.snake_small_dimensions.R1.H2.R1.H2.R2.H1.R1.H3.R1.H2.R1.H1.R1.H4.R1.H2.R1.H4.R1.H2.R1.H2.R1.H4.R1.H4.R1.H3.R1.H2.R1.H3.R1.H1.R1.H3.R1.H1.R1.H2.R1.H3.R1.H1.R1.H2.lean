import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300893853155356) (lf 16375218218) (lf 57349)) (node (lf 126455515504774) (lf 1008908577555300376) (lf 126455515504774) (lf 126455515504774)) (node (lf 186923151294484) (lf 7379562422871689527354) (lf 186923151294484) (lf 186923151294484)) (node (lf 1056887) (lf 127550328922192) (lf 1056887) (lf 1056887))) (node (node (lf 109960827576454) (lf 112163273834560) (lf 16376070224) (lf 109960827576454)) (node (lf 101717107957911) (lf 810733702887145500) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218701) (lf 981897982155374670) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326229) (lf 134152767733768) (lf 3326229) (lf 3326229))) (node (node (lf 1220629) (lf 837748699420753936) (lf 1098993771087544390) (lf 1220629)) (node (lf 1728707) (lf 864793387331960872) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 122608700391436) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 118760409694220) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 8265069165716397735952) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410282221707) (lf 8265123225404600696878) (lf 120410282221707) (lf 120410282221707)) (node (lf 16309182643) (lf 134152364744754) (lf 16309182643) (lf 16309182643)) (node (lf 3375481) (lf 81371108868116) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 102259078152232) (lf 1098986073163857970) (lf 1597587)) (node (lf 11142328850567594852366) (lf 113263388508184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 981886981401952314) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056431) (lf 14497079404) (lf 2056431) (lf 2056431))) (node (node (lf 1206980094371930122) (lf 123158994116704) (lf 107757508788284) (lf 1206980094371930122)) (node (lf 33539064487979) (lf 8043681221830785957916) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 963883578008715342) (lf 1827035) (lf 1827035)) (node (lf 3473695) (lf 8560181037701221892104) (lf 3473695) (lf 3473695))) (node (node (lf 98966516703364) (lf 8043564121643404345360) (lf 127557845188688) (lf 98966516703364)) (node (lf 127007486189767) (lf 927851479636181032) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541542600) (lf 122605479264276) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211601) (lf 16376332300) (lf 3211601) (lf 3211601))) (node (node (lf 778263) (lf 837755296490422296) (lf 778263) (lf 778263)) (node (lf 14765629636) (lf 9298023803242437673012) (lf 14765629636) (lf 14765629636)) (node (lf 7986896951) (lf 122609640030268) (lf 7986896951) (lf 7986896951)) (node (lf 3359103) (lf 8560090982201348735014) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1543577607) (lf 8053391395) (lf 990889781804892210) (lf 1543577607)) (node (lf 100617462112403) (lf 119854821228568) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357895706) (lf 7896134310629814681664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034753) (lf 16376389740) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745222791) (lf 702640708586242064) (lf 990907372917112892) (lf 11745222791)) (node (lf 68723570860061) (lf 8265105201110486532124) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 1135026961187274842) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260715) (lf 1099005861554880520) (lf 3260715) (lf 3260715))) (node (node (lf 10330320810210796666888) (lf 8043600150440423374864) (lf 134155989614696) (lf 10330320810210796666888)) (node (lf 44535120453641) (lf 1135020364117164072) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639378441399517284) (lf 134153237741606) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473755) (lf 101165002358804) (lf 3473755) (lf 3473755))) (node (node (lf 8191210140627507527822) (lf 113254932480024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 927840487338524724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 1044942872669577284) (lf 8389615707) (lf 8389615707)) (node (lf 878301992559493136) (lf 1098993768940060710) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 22541129293831) (lf 878304194132918326) (lf 990899682509815876) (lf 22541129293831)) (node (lf 101716973740181) (lf 1134992876326158364) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057755) (lf 981896882375311432) (lf 68725987057755) (lf 68725987057755)) (node (lf 3318163) (lf 74772159741960) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 6420169578360718196752) (lf 1044942872669454404) (lf 1204243)) (node (lf 1441187619047702560) (lf 1008901980485435432) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315726437) (lf 122604673957896) (lf 7315726437) (lf 7315726437)) (node (lf 3522875) (lf 118759201587212) (lf 3522875) (lf 3522875))) (node (node (lf 12550627475) (lf 864770301345923088) (lf 12550627475) (lf 12550627475)) (node (lf 1044953874296258756) (lf 7379562416274619760686) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1657395038999380072) (lf 127556167467050) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3309923) (lf 882786896194338836) (lf 3309923) (lf 3309923))) (node (node (lf 15101075617) (lf 864790088797028376) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020456222074355730) (lf 7600923349557583544374) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727732019261) (lf 111057050402890) (lf 68727732019261) (lf 68727732019261)) (node (lf 100060054863896) (lf 909834881834975274) (lf 100060054863896) (lf 100060054863896))))) (node (node (node (node (lf 155655) (lf 112163273539612) (lf 16375447594) (lf 155655)) (node (lf 162730472685576) (lf 927847081589604376) (lf 162730472685576) (lf 162730472685576)) (node (lf 12617996332616565440534) (lf 864793391090106426) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1007711) (lf 16375341136) (lf 1007711) (lf 1007711))) (node (node (lf 1812045835) (lf 981891934036115520) (lf 115461069832274) (lf 1812045835)) (node (lf 7010591510958326464662) (lf 7379535384781250838556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520908) (lf 981902380201885782) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3473689) (lf 74774038937608) (lf 3473689) (lf 3473689))) (node (node (lf 1946361877) (lf 927820693310341136) (lf 134153707028550) (lf 1946361877)) (node (lf 112713432342661) (lf 1008908577555300392) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 14967046156) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 134153706717196) (lf 3293511) (lf 3293511))) (node (node (lf 120957017759898) (lf 963849493148254224) (lf 120957017759898) (lf 120957017759898)) (node (lf 129206509461643) (lf 8264961099116549947444) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554908754148) (lf 14497079480) (lf 138554908754148) (lf 138554908754148)) (node (lf 3473785) (lf 1098993767732101140) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 109955994943523) (lf 891810590002561074) (lf 1409359877)) (node (lf 1071961176664227982) (lf 13691191320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159866687688) (lf 918844288031850560) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023647) (lf 16376332383) (lf 2023647) (lf 2023647))) (node (node (lf 1140973579) (lf 981897981551394894) (lf 134153572483132) (lf 1140973579)) (node (lf 94905178124558541550665754) (lf 927853683893977116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695248) (lf 9298140911126400680014) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211559) (lf 990866690986868744) (lf 3211559) (lf 3211559))) (node (node (lf 3691192343) (lf 6715425569931664982032) (lf 127550597431376) (lf 3691192343)) (node (lf 127008023109831) (lf 109959216431144) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638249672) (lf 122610043224084) (lf 15638249672) (lf 15638249672)) (node (lf 3391829) (lf 16375447564) (lf 3391829) (lf 3391829))) (node (node (lf 1319055) (lf 927827290380009496) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 8265042163909842763828) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 127556167467068) (lf 16577781975) (lf 16577781975)) (node (lf 3473791) (lf 945857087958302758) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9597689991) (lf 138551552344104) (lf 107764488110140) (lf 9597689991)) (node (lf 133603213631667) (lf 138546787581976) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 9298086860234290741312) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050849) (lf 828743704423596040) (lf 17249050849) (lf 17249050849))) (node (node (lf 1187857) (lf 819734300642705424) (lf 16376332348) (lf 1187857)) (node (lf 68723570810909) (lf 9298140883638609985564) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 12819300447) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 81369229328396) (lf 3457327) (lf 3457327))) (node (node (lf 1261025489527668744) (lf 7084387473004291375120) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 57729259970569) (lf 1135024762163740712) (lf 57729259970569) (lf 57729259970569)) (node (lf 909359) (lf 12819300394) (lf 909359) (lf 909359)) (node (lf 3318163) (lf 118759605043220) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 8053391384) (lf 6509830173) (lf 6509830173)) (node (lf 5436465169) (lf 963869284357554228) (lf 5436465169) (lf 5436465169)) (node (lf 8255135803) (lf 134153573490756) (lf 8255135803) (lf 8255135803)) (node (lf 878307490117713936) (lf 12348522538) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 22541666230281) (lf 1008913531129298998) (lf 108863999836230) (lf 22541666230281)) (node (lf 134702322573461) (lf 7600842270470639566876) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605853) (lf 7896134315027861192776) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 801715505831755784) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 7084252365015470014480) (lf 1098993770953326660) (lf 5570256915)) (node (lf 1441222253865320480) (lf 900818886352863272) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638241477) (lf 1004423672310235144) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 12348686348) (lf 3375425) (lf 3375425))) (node (node (lf 14698373275) (lf 8043681215233716191248) (lf 14698373275) (lf 14698373275)) (node (lf 1044953874296258696) (lf 8265042160611307880494) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657395038865129552) (lf 122607492366386) (lf 1657395038865129552) (lf 1657395038865129552)) (node (lf 3178861) (lf 1098986071150592020) (lf 3178861) (lf 3178861))) (node (node (lf 417827) (lf 963869282075574296) (lf 417827) (lf 417827)) (node (lf 981902380672499858) (lf 8265042165009354391606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020102025499227422780) (lf 122610043666506) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 109964249595928) (lf 107759387836458) (lf 109964249595928) (lf 109964249595928))))) (node (node (node (node (lf 1138821) (lf 1008913529384468508) (lf 1044936280565940274) (lf 1138821)) (node (lf 32438747488267) (lf 105561169854488) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804250415315) (lf 963882482926272570) (lf 135804250415315) (lf 135804250415315)) (node (lf 909407) (lf 1044950569250971730) (lf 909407) (lf 909407))) (node (node (lf 5033517067) (lf 1135014321366990912) (lf 16376332472) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 7379562406379015110684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135028616763637916) (lf 1008926176989413466) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3375389) (lf 7748515291257270468616) (lf 3375389) (lf 3375389))) (node (node (lf 83417800140907063963435012) (lf 79172890591248) (lf 134153975234634) (lf 83417800140907063963435012)) (node (lf 1026930679425286276) (lf 112163071459368) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 16376389644) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 14496169996) (lf 3260747) (lf 3260747))) (node (node (lf 270359) (lf 9298140877041540218896) (lf 270359) (lf 270359)) (node (lf 8634058123378647646346) (lf 837768494790950964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135041812513980596) (lf 14966784108) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3219847) (lf 134154915315732) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 13690757160) (lf 118759201833010) (lf 4630683653)) (node (lf 1581201) (lf 1008919572671741976) (lf 1581201) (lf 1581201)) (node (lf 123159866687688) (lf 900825486644019264) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445859000902036996286) (lf 134155183292479) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301723147) (lf 1008923977362178134) (lf 134153706717244) (lf 5301723147)) (node (lf 137451705688242) (lf 112160655999004) (lf 137451705688242) (lf 137451705688242)) (node (lf 12987084341976450596896) (lf 8265123247394833252438) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375401) (lf 972892977360420872) (lf 3375401) (lf 3375401))) (node (node (lf 12282159251) (lf 7600869285471334072336) (lf 118761349546066) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 119860458373160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 105013293449236) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 909808493555695636) (lf 3359063) (lf 3359063))) (node (node (lf 1269903) (lf 1134992876326060056) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 963882482523619380) (lf 131405532717255) (lf 131405532717255)) (node (lf 1693423836756623464) (lf 891820484734795844) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 117660831105059) (lf 134152767979558) (lf 117660831105059) (lf 117660831105059)))) (node (node (node (lf 11208351879) (lf 963877534318641198) (lf 127555697705020) (lf 11208351879)) (node (lf 1089973376486105234) (lf 837755296490520604) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138003407855771) (lf 9298122889031309770816) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 7748299118475156291592) (lf 3162371) (lf 3162371))) (node (node (lf 10035172900632860393480) (lf 112159849906192) (lf 16375447612) (lf 10035172900632860393480)) (node (lf 516155) (lf 810743593928343592) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1004400582565707784) (lf 1925351) (lf 1925351)) (node (lf 3277107) (lf 101166210138124) (lf 3277107) (lf 3277107))) (node (node (lf 6107144219) (lf 8264979093723850162192) (lf 6107144219) (lf 6107144219)) (node (lf 110514274869385) (lf 1135030259721961512) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 111057050353706) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 134152767832084) (lf 3473761) (lf 3473761))) (node (node (lf 4362346513) (lf 900815587817930776) (lf 4362346513) (lf 4362346513)) (node (lf 6510223377) (lf 9298140896832749518900) (lf 6510223377) (lf 6510223377)) (node (lf 16980598971) (lf 122608834707526) (lf 16980598971) (lf 16980598971)) (node (lf 981891930814890000) (lf 14497021994) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 79791760533807327459983364) (lf 927848738104918074) (lf 134153707651142) (lf 79791760533807327459983364)) (node (lf 16443154581) (lf 6862999529118679597084) (lf 16443154581) (lf 16443154581)) (node (lf 8389369885) (lf 8265105225299742343240) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 101164197052424) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 7895909104260166680592) (lf 134154915708996) (lf 12013707411)) (node (lf 1597507) (lf 1008905279020367912) (lf 1597507) (lf 1597507)) (node (lf 1876165) (lf 74774039224328) (lf 1876165) (lf 1876165)) (node (lf 3506497) (lf 12348915724) (lf 3506497) (lf 3506497))) (node (node (lf 33537050976269) (lf 927853683088670736) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175256455500754599946) (lf 963882482120966190) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 97862910869554) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 909808493958610964) (lf 3285391) (lf 3285391))) (node (node (lf 15302295684) (lf 1135006070465789976) (lf 15302295684) (lf 15302295684)) (node (lf 6241804357) (lf 1008918478931623990) (lf 6241804357) (lf 6241804357)) (node (lf 141304224719069) (lf 134153975357514) (lf 141304224719069) (lf 141304224719069)) (node (lf 119859854393368) (lf 1044946171204288554) (lf 119859854393368) (lf 119859854393368))))) (node (node (node (node (lf 1204359) (lf 100059182333987) (lf 882803388868755506) (lf 1204359)) (node (lf 10994736881380117200906) (lf 981894675969933336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804116164807) (lf 1135019268766662714) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 134155385585746) (lf 2105583) (lf 2105583))) (node (node (lf 15944059559947) (lf 109964249989192) (lf 127555697737832) (lf 15944059559947)) (node (lf 12416630964) (lf 8265006121918684200988) (lf 12416630964) (lf 12416630964)) (node (lf 778331) (lf 1135030265090900064) (lf 778331) (lf 778331)) (node (lf 3522845) (lf 882780301003620360) (lf 3522845) (lf 3522845))) (node (node (lf 85771907383428) (lf 7379481334988652527632) (lf 1098999268914200650) (lf 85771907383428)) (node (lf 98530627489893313900199942) (lf 1008911876090232872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032745) (lf 122605479100436) (lf 8121032745) (lf 8121032745)) (node (lf 3408207) (lf 16375218188) (lf 3408207) (lf 3408207))) (node (node (lf 221199) (lf 85764591550488) (lf 221199) (lf 221199)) (node (lf 120960038027460) (lf 7896071253637961613364) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147495) (lf 122608700391484) (lf 8121147495) (lf 8121147495)) (node (lf 3441021) (lf 134150351585300) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1220741) (lf 117660831105064) (lf 945853785531105330) (lf 1220741)) (node (lf 63225878437907) (lf 1008923970718318616) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694811) (lf 981896881838440512) (lf 67626072694811) (lf 67626072694811)) (node (lf 8658067553) (lf 127550597431391) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745239183) (lf 119854821228611) (lf 120952453726268) (lf 11745239183)) (node (lf 35738222026781) (lf 8265069172313467502620) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942040) (lf 9298167937122211463254) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522857) (lf 118756383490056) (lf 3522857) (lf 3522857))) (node (node (lf 14429905047) (lf 810727105817378832) (lf 1099005866520936530) (lf 14429905047)) (node (lf 44535120453701) (lf 963883575726948392) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250187) (lf 105015709843494) (lf 16846250187) (lf 16846250187)) (node (lf 3539287) (lf 134150351044628) (lf 3539287) (lf 3539287))) (node (node (lf 1564823) (lf 102258474024984) (lf 1564823) (lf 1564823)) (node (lf 1071978770998051014) (lf 1135019268364009524) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693423836756623464) (lf 1004418178778546244) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 878297594512916496) (lf 1098986072358551590) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 13356032135) (lf 112162266054691) (lf 909834889216999492) (lf 13356032135)) (node (lf 169328817643570) (lf 927827290380107804) (lf 169328817643570) (lf 169328817643570)) (node (lf 9224371956933029609626) (lf 9298167925027583557696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 1098959682065825800) (lf 3227907) (lf 3227907))) (node (node (lf 10035389081661512712200) (lf 1008885487810838544) (lf 1098987173883461700) (lf 10035389081661512712200)) (node (lf 1564859) (lf 900815587817930792) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 891787499385962504) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 5369053196) (lf 3359031) (lf 3359031))) (node (node (lf 10537361555) (lf 7600923328666862616592) (lf 10537361555) (lf 10537361555)) (node (lf 128107668906181) (lf 810743598491795502) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976937) (lf 14497079338) (lf 7449976937) (lf 7449976937)) (node (lf 3162467) (lf 990873288056471572) (lf 3162467) (lf 3162467))) (node (node (lf 12953329821) (lf 981880382318559256) (lf 12953329821) (lf 12953329821)) (node (lf 5839151123) (lf 918836590779252790) (lf 5839151123) (lf 5839151123)) (node (lf 16846250171) (lf 1044943972181205062) (lf 16846250171) (lf 16846250171)) (node (lf 107212852920344) (lf 5369200682) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 110510650499205) (lf 1135014320964337722) (lf 14497022032) (lf 110510650499205)) (node (lf 11437260579116744491030) (lf 7600869292068403839004) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709890977949) (lf 1008916275747618888) (lf 123709890977949) (lf 123709890977949)) (node (lf 3457297) (lf 101164197216264) (lf 3457297) (lf 3457297))) (node (node (lf 12013756563) (lf 9297861653864642740240) (lf 1098989373040967750) (lf 12013756563)) (node (lf 680003) (lf 112162400288808) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 122605478772748) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 127550328635404) (lf 3195205) (lf 3195205))) (node (node (lf 85837127537679366701088780) (lf 112159850692624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410416455883) (lf 927837188803641390) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 118759201955890) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 945837291111841812) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 1008906378532012056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 186923151409220) (lf 8043744286519220420662) (lf 186923151409220) (lf 186923151409220)) (node (lf 140754468946140) (lf 14496292944) (lf 140754468946140) (lf 140754468946140)) (node (lf 85766403588124) (lf 14496170026) (lf 85766403588124) (lf 85766403588124)))))) (node (node (node (node (node (lf 90117) (lf 878301993364799516) (lf 127557845188650) (lf 90117)) (node (lf 126456052375686) (lf 1135009369000722456) (lf 126456052375686) (lf 126456052375686)) (node (lf 1761367) (lf 918839889582620730) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 7248535632) (lf 1056879) (lf 1056879))) (node (node (lf 109960827576452) (lf 927848738507571264) (lf 118761350168658) (lf 109960827576452)) (node (lf 135802102669491) (lf 9297969746852769595420) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890863261) (lf 1008919579919646798) (lf 123709890863261) (lf 123709890863261)) (node (lf 3375385) (lf 882780298319200264) (lf 3375385) (lf 3375385))) (node (node (lf 15944596496403) (lf 864770297587630096) (lf 1044953874094161990) (lf 15944596496403)) (node (lf 1613893) (lf 900822184887795752) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 6375997452) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 1044942872669356044) (lf 3211591) (lf 3211591))) (node (node (lf 87971467575444) (lf 927820696129224720) (lf 87971467575444) (lf 87971467575444)) (node (lf 129206375243915) (lf 981880384332185646) (lf 129206375243915) (lf 129206375243915)) (node (lf 9224480056519836713138) (lf 134155385323570) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408249) (lf 134150351355924) (lf 3408249) (lf 3408249)))) (node (node (node (lf 873778601320824964) (lf 107214866432040) (lf 891810588123512882) (lf 873778601320824964)) (node (lf 11142328850567594819598) (lf 117661435084824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 1008908579166224442) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056415) (lf 14496399455) (lf 2056415) (lf 2056415))) (node (node (lf 1206980094170578948) (lf 13691805816) (lf 118760409694268) (lf 1206980094170578948)) (node (lf 67624059232307) (lf 8265042150715703230492) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 9298122896727891165262) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 1098987169856929800) (lf 3490079) (lf 3490079))) (node (node (lf 1237015) (lf 8264925050528321617936) (lf 14496399440) (lf 1237015)) (node (lf 113812943986823) (lf 963880277192015912) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638249700) (lf 1004418175557320724) (lf 15638249700) (lf 15638249700)) (node (lf 3244369) (lf 120953527566348) (lf 3244369) (lf 3244369))) (node (node (lf 86441664369572614215221262) (lf 864776894657298456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 918844287226544180) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 14497079356) (lf 7986667575) (lf 7986667575)) (node (lf 3383707) (lf 801732000385220646) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 8053612584) (lf 1044932977333436466) (lf 2617319431)) (node (lf 133602945179827) (lf 1135026961187029016) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510733439179) (lf 8043708263219759530048) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056865) (lf 101164196659208) (lf 1056865) (lf 1056865))) (node (node (lf 13892706439) (lf 79167521751056) (lf 134154512121916) (lf 13892706439)) (node (lf 35738221977629) (lf 963856090218020892) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 105013293342740) (lf 876645) (lf 876645)) (node (lf 3309867) (lf 134149546278920) (lf 3309867) (lf 3309867))) (node (node (lf 1261025489527685140) (lf 8264961079325340647440) (lf 16376332396) (lf 1261025489527685140)) (node (lf 57729259986953) (lf 981902372551442472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 134151559438374) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 882806691967041556) (lf 3490139) (lf 3490139))) (node (node (lf 2214830105) (lf 117653515862040) (lf 2214830105) (lf 2214830105)) (node (lf 5436465225) (lf 9298086853637220974644) (lf 5436465225) (lf 5436465225)) (node (lf 8389615675) (lf 107759388057668) (lf 8389615675) (lf 8389615675)) (node (lf 878304191582781456) (lf 1044953871946678310) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 22541666164743) (lf 112163273752630) (lf 1044942878038360132) (lf 22541666164743)) (node (lf 134702591025331) (lf 6641611578635998052380) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555816989) (lf 1008918480139583560) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326211) (lf 1044909887320309768) (lf 3326211) (lf 3326211))) (node (node (lf 3422724115) (lf 6641530507245635469328) (lf 107759387934788) (lf 3422724115)) (node (lf 1441222253865320508) (lf 95665565057064) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7047258181) (lf 1004418174752014344) (lf 7047258181) (lf 7047258181)) (node (lf 3178813) (lf 134152364376076) (lf 3178813) (lf 3178813))) (node (node (lf 14698111123) (lf 9298023783451228373008) (lf 14698111123) (lf 14698111123)) (node (lf 972888033719779464) (lf 918839888777314350) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657385143260479568) (lf 16375341098) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3342691) (lf 972885281584218132) (lf 3342691) (lf 3342691))) (node (node (lf 1008911880453062800) (lf 900818886352863256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 133605361377491) (lf 8265006136212335362102) (lf 133605361377491) (lf 133605361377491)) (node (lf 68726792364093) (lf 122609103142986) (lf 68726792364093) (lf 68726792364093)) (node (lf 102258473984024) (lf 107757508788266) (lf 102258473984024) (lf 102258473984024))))) (node (node (node (node (lf 155659) (lf 927848736091652124) (lf 101167015788594) (lf 155659)) (node (lf 162734700568614) (lf 963875879145439256) (lf 162734700568614) (lf 162734700568614)) (node (lf 12618104422856248672278) (lf 918844287629197370) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007679) (lf 16376389712) (lf 1007679) (lf 1007679))) (node (node (lf 2885787659) (lf 1008913531800387648) (lf 134154512957522) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 918836589034422300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197264028) (lf 1008923977966157910) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3490073) (lf 134149545885704) (lf 3490073) (lf 3490073))) (node (node (lf 1677893637) (lf 963849490866176016) (lf 945866977925791818) (lf 1677893637)) (node (lf 1026932878649893058) (lf 102262634922024) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 122610311200780) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 118760812396556) (lf 3162443) (lf 3162443))) (node (node (lf 120956816408724) (lf 9298122862643030704144) (lf 120956816408724) (lf 120956816408724)) (node (lf 8634058124478226456770) (lf 7379535397975390371892) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135041812513980596) (lf 14967046328) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3506553) (lf 990910675210174484) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 109955995164712) (lf 1098987172675502130) (lf 4630585349)) (node (lf 1581231) (lf 138552156323864) (lf 1581231) (lf 1581231)) (node (lf 123159866687688) (lf 7600959383852160712768) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023615) (lf 16376389848) (lf 2023615) (lf 2023615))) (node (node (lf 1140973575) (lf 1008919579315667022) (lf 108857020432444) (lf 1140973575)) (node (lf 94905178124558541550600218) (lf 963882480913006620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600452128) (lf 1008919574282502222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 1044909887320621064) (lf 3227943) (lf 3227943))) (node (node (lf 5838675991) (lf 7084360451406527102992) (lf 134155988697168) (lf 5838675991)) (node (lf 118211393151111) (lf 1135017065582231592) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638233288) (lf 1004423673115541524) (lf 15638233288) (lf 15638233288)) (node (lf 3424597) (lf 1098969578475929620) (lf 3424597) (lf 3424597))) (node (node (lf 1564833) (lf 981870486713761816) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929465358) (lf 900818889574252596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781943) (lf 12818677820) (lf 16577781943) (lf 16577781943)) (node (lf 3506559) (lf 118759605190694) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10134560903) (lf 878301994572759086) (lf 12348686396) (lf 10134560903)) (node (lf 837769598330101906) (lf 783712100156768284) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 121510733373595) (lf 8043744292016778559552) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050817) (lf 666607515668217864) (lf 17249050817) (lf 17249050817))) (node (node (lf 9346855575561) (lf 837748699420622864) (lf 120953527566396) (lf 9346855575561)) (node (lf 11658630518499585720348) (lf 1008892086491807772) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1925349) (lf 12818571324) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 118757188075532) (lf 3506479) (lf 3506479))) (node (node (lf 1269787) (lf 918836588229115920) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 1008926169741606952) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 107764957872170) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 990893083024130068) (lf 3375457) (lf 3375457))) (node (node (lf 2214797329) (lf 138546786926616) (lf 2214797329) (lf 2214797329)) (node (lf 6510223433) (lf 9298122882434240004148) (lf 6510223433) (lf 6510223433)) (node (lf 16980599027) (lf 134153572704324) (lf 16980599027) (lf 16980599027)) (node (lf 112163273441296) (lf 107764488110122) (lf 112163273441296) (lf 112163273441296)))) (node (node (node (lf 40133852274697) (lf 1135014320695902262) (lf 118760544862278) (lf 40133852274697)) (node (lf 12416622741) (lf 7895990175650529263644) (lf 12416622741) (lf 12416622741)) (node (lf 8389402717) (lf 8043708267617806041160) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 7748434226463977652232) (lf 3227913) (lf 3227913))) (node (node (lf 5570453523) (lf 7379400270195359711248) (lf 990910678431400004) (lf 5570453523)) (node (lf 12953526433) (lf 112162266054696) (lf 12953526433) (lf 12953526433)) (node (lf 1908965) (lf 1044940126038065160) (lf 1908965) (lf 1908965)) (node (lf 3408193) (lf 14497021964) (lf 3408193) (lf 3408193))) (node (node (lf 8043618171440365453450) (lf 8265042144118633463824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1044953874296242312) (lf 900815591039369262) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1990771) (lf 882810542271004722) (lf 1990771) (lf 1990771)) (node (lf 3244397) (lf 7748524305053594992660) (lf 3244397) (lf 3244397))) (node (node (lf 1482885) (lf 981883680853491736) (lf 1482885) (lf 1482885)) (node (lf 1089988771729391762) (lf 9298059833138968330294) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020088513050138345532) (lf 1004423676739420234) (lf 14020088513050138345532) (lf 14020088513050138345532)) (node (lf 13691805720) (lf 134153572483114) (lf 13691805720) (lf 13691805720))))) (node (node (node (node (lf 1204357) (lf 1135014318951071772) (lf 101167016017970) (lf 1204357)) (node (lf 58827831894059) (lf 1135012667535654936) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441748119) (lf 981896881435787322) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138689183988937637950) (lf 122609640243282) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13624270987) (lf 112163609403464) (lf 1044956072177893468) (lf 13624270987)) (node (lf 106115288719541) (lf 918839887569354780) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232406172) (lf 119860458618970) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3391773) (lf 972885280778911752) (lf 3391773) (lf 3391773))) (node (node (lf 99516339626131) (lf 1134986279256391696) (lf 972892981789605962) (lf 99516339626131)) (node (lf 1026932878448541828) (lf 927847081589604392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032807) (lf 1004400583371014164) (lf 8121032807) (lf 8121032807)) (node (lf 3293515) (lf 120952453726220) (lf 3293515) (lf 3293515))) (node (node (lf 270351) (lf 1008885489422041104) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 7379562419573154644020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554908639412) (lf 16376389816) (lf 138554908639412) (lf 138554908639412)) (node (lf 3375485) (lf 990873289130475540) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 13691805736) (lf 1044932977064804402) (lf 10000343173)) (node (lf 12886327440) (lf 113257751363608) (lf 12886327440) (lf 12886327440)) (node (lf 15034163400) (lf 9298059838636526469184) (lf 15034163400) (lf 15034163400)) (node (lf 2105473) (lf 134155183317084) (lf 2105473) (lf 2105473))) (node (node (lf 5301985295) (lf 1135024766928781398) (lf 118760812396604) (lf 5301985295)) (node (lf 1126004372998078618) (lf 1135019266753396764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474265) (lf 981902374564741206) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424553) (lf 8117513223126915891208) (lf 3424553) (lf 3424553))) (node (node (lf 14429642899) (lf 7896017190651223769104) (lf 134154915823698) (lf 14429642899)) (node (lf 8486466154191170060422) (lf 123158993305640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266859) (lf 122605479493652) (lf 8255266859) (lf 8255266859)) (node (lf 3408215) (lf 81369229508628) (lf 3408215) (lf 3408215))) (node (node (lf 1564827) (lf 95660598951960) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 981896881033134132) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693423836756623464) (lf 1004413780731969604) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 119859854393379) (lf 118758396362790) (lf 119859854393379) (lf 119859854393379)))) (node (node (node (lf 13355835527) (lf 981891932828155950) (lf 12348915772) (lf 13355835527)) (node (lf 1089973376620322962) (lf 864776894657396764) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 8265123235300205346880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 8117233999950018412552) (lf 3187075) (lf 3187075))) (node (node (lf 10035389073414974177288) (lf 927820693310210064) (lf 891820483728162884) (lf 10035389073414974177288)) (node (lf 516151) (lf 819750793317302312) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 105015709597704) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 134151558971404) (lf 3326259) (lf 3326259))) (node (node (lf 3959644179) (lf 9297996761853464100880) (lf 3959644179) (lf 3959644179)) (node (lf 128107668906183) (lf 138546787581992) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 6375997482) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 882786895388966932) (lf 3490145) (lf 3490145))) (node (node (lf 6509830161) (lf 112161863352344) (lf 6509830161) (lf 6509830161)) (node (lf 12396644407632502259728) (lf 1008905280631341108) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846315739) (lf 1004418178912763974) (lf 16846315739) (lf 16846315739)) (node (lf 1008913528579162128) (lf 127555697705002) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 79791760605864921497911300) (lf 963877535123947578) (lf 111063023321162) (lf 79791760605864921497911300)) (node (lf 1098979476296319124) (lf 7084360458003596869660) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861148) (lf 8265123239698251857992) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293453) (lf 882806691161735176) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 8043483056850111528976) (lf 1098999268511547460) (lf 14161191059)) (node (lf 565315) (lf 98964099989544) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 122604674187272) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 16376070156) (lf 3522881) (lf 3522881))) (node (node (lf 51129237020685) (lf 963882480107700240) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328513094792527882) (lf 1008918478394753070) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 122607492530226) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 7748542319452104507412) (lf 3375473) (lf 3375473))) (node (node (lf 1368103) (lf 837769590141796376) (lf 1368103) (lf 1368103)) (node (lf 6241804309) (lf 112162400829494) (lf 6241804309) (lf 6241804309)) (node (lf 1153060609606975708) (lf 134155385520202) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 123158389325848) (lf 111057922768938) (lf 123158389325848) (lf 123158389325848))))) (node (node (node (node (lf 1597575) (lf 100060054863912) (lf 972885283597484082) (lf 1597575)) (node (lf 1433647) (lf 1008916274136809496) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 8043744288718243676218) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105567) (lf 122610312216668) (lf 2105567) (lf 2105567))) (node (node (lf 15944059559941) (lf 113263389466702) (lf 134155989352552) (lf 15944059559941)) (node (lf 12886417590) (lf 864776898415689756) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 138552156323960) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 1098986070345285640) (lf 3359007) (lf 3359007))) (node (node (lf 98966516703378) (lf 918829991159250960) (lf 118761349333072) (lf 98966516703378)) (node (lf 98531217785703672605851654) (lf 105561169854504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047028777) (lf 882810540257738772) (lf 7047028777) (lf 7047028777)) (node (lf 3457359) (lf 118761349333004) (lf 3457359) (lf 3457359))) (node (node (lf 516123) (lf 783712100156669976) (lf 516123) (lf 516123)) (node (lf 13758972100) (lf 8043645206227906461748) (lf 13758972100) (lf 13758972100)) (node (lf 8121147479) (lf 12818448444) (lf 8121147479) (lf 8121147479)) (node (lf 3473789) (lf 909818389160345638) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 123151745089571) (lf 1044953872751984690) (lf 13221666949)) (node (lf 92484965266054652776169490) (lf 117655797940248) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825608357357961290) (lf 1008918479602712640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067521) (lf 134155989409896) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892722831) (lf 1135026965952036954) (lf 127550328799292) (lf 13892722831)) (node (lf 68723839311931) (lf 927827293198991388) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714764448) (lf 1135024762164019286) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 134154915217416) (lf 3162411) (lf 3162411))) (node (node (lf 963870385950048390) (lf 9297969740255699828752) (lf 134154512334930) (lf 963870385950048390)) (node (lf 57729259987013) (lf 981897974504865832) (lf 57729259987013) (lf 57729259987013)) (node (lf 137454927306954) (lf 122610043371558) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359067) (lf 828760197903564820) (lf 3359067) (lf 3359067))) (node (node (lf 1826967) (lf 105557411561496) (lf 1826967) (lf 1826967)) (node (lf 999912930287337614) (lf 7896134304032744914996) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 206716776947816) (lf 118760409915460) (lf 206716776947816) (lf 206716776947816)) (node (lf 810727101253836816) (lf 972886382303821862) (lf 810727101253836816) (lf 810727101253836816)))) (node (node (node (lf 7305658333200028598407) (lf 112162266177588) (lf 107764488208452) (lf 7305658333200028598407)) (node (lf 169328347856916) (lf 963856087935942684) (lf 169328347856916) (lf 169328347856916)) (node (lf 9224371956382669815962) (lf 1135012667536113728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 101164196904968) (lf 3260675) (lf 3260675))) (node (node (lf 9731956873) (lf 79172890460176) (lf 972888583340376132) (lf 9731956873)) (node (lf 1564855) (lf 112161863352360) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 1004411577682149384) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 14495858700) (lf 3424567) (lf 3424567))) (node (node (lf 10537361547) (lf 7896071233846752313360) (lf 10537361547) (lf 10537361547)) (node (lf 119310502109321) (lf 8264961095818015064110) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976913) (lf 14496292906) (lf 7449976913) (lf 7449976913)) (node (lf 3195235) (lf 1044916484390223892) (lf 3195235) (lf 3195235))) (node (node (lf 15100813469) (lf 1008901980485435416) (lf 15100813469) (lf 15100813469)) (node (lf 7718264915) (lf 8264979114614571089974) (lf 7718264915) (lf 7718264915)) (node (lf 16846119099) (lf 122608834936902) (lf 16846119099) (lf 16846119099)) (node (lf 2684641304) (lf 14496006186) (lf 2684641304) (lf 2684641304)))) (node (node (node (lf 79174032212100) (lf 900827140743299136) (lf 120958627840080) (lf 79174032212100)) (node (lf 11437512784544503578646) (lf 7896017197248293535772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139103053766861) (lf 9298167929425630068808) (lf 139103053766861) (lf 139103053766861)) (node (lf 3490065) (lf 118759604944904) (lf 3490065) (lf 3490065))) (node (node (lf 14161240211) (lf 783705503087001616) (lf 118760544010310) (lf 14161240211)) (node (lf 1614019) (lf 981884780365135912) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 122607492284428) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 7248248844) (lf 3227973) (lf 3227973))) (node (node (lf 85837127663781805736280084) (lf 1135019265948090384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129206509478091) (lf 9298086850338686091310) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 1044940128856637490) (lf 16577880243) (lf 16577880243)) (node (lf 3506545) (lf 118757188567060) (lf 3506545) (lf 3506545))) (node (node (lf 127005875298439) (lf 1135007169977434136) (lf 127005875298439) (lf 127005875298439)) (node (lf 1531274456344330260) (lf 8265123229802647207990) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 139105000128732) (lf 14967046224) (lf 139105000128732) (lf 139105000128732)) (node (lf 107212853018652) (lf 120952453726250) (lf 107212853018652) (lf 107212853018652)))))) (node (node (node (node (node (lf 548869) (lf 878304192388087836) (lf 16376332330) (lf 548869)) (node (lf 1035927981531652230) (lf 900825483422728216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834326425623) (lf 7600923351756606799930) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056863) (lf 16375218239) (lf 1056863) (lf 1056863))) (node (node (lf 1138699) (lf 963875879145439267) (lf 990907379091210322) (lf 1138699)) (node (lf 100617327796375) (lf 918834390011133980) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 113263388852302) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408153) (lf 74772159889416) (lf 3408153) (lf 3408153))) (node (node (lf 1677893651) (lf 900799095143464976) (lf 1098999268645765190) (lf 1677893651)) (node (lf 11953940559313576148996) (lf 112162668757032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 122609640030220) (lf 16040911047) (lf 16040911047)) (node (lf 3227975) (lf 107759387836428) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489084564) (lf 9298086833846011674640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314800843) (lf 1008901982096457774) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104664576181) (lf 107764958822468) (lf 139104664576181) (lf 139104664576181)) (node (lf 3424633) (lf 972892978165727252) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 105557411561507) (lf 8117459203021131530290) (lf 1089541)) (node (lf 11745419407) (lf 119860458373144) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 9298167921729048674362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056383) (lf 14967046252) (lf 2056383) (lf 2056383))) (node (node (lf 1206980094371930116) (lf 138552156905596) (lf 1044942872669356092) (lf 1206980094371930116)) (node (lf 67624059232299) (lf 900805695434719260) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 8265123242996786741326) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 945830694042075144) (lf 3522847) (lf 3522847))) (node (node (lf 1677910035) (lf 783705508053106704) (lf 16376332368) (lf 1677910035)) (node (lf 127008023060679) (lf 981894675969933352) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 118760074805268) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227987) (lf 134155183292428) (lf 3227987) (lf 3227987))) (node (node (lf 1319067) (lf 900805692213133336) (lf 1319067) (lf 1319067)) (node (lf 44535523139655) (lf 7600959377255090946100) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880279) (lf 14967046204) (lf 16577880279) (lf 16577880279)) (node (lf 3408255) (lf 882806693175001126) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764803079) (lf 138546786926627) (lf 1099005864373452850) (lf 4764803079)) (node (lf 102816485367955) (lf 123153356161048) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003542139091) (lf 8265069192104676802624) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056833) (lf 74772159496200) (lf 1056833) (lf 1056833))) (node (node (lf 13892968591) (lf 783705503086870544) (lf 127557845188668) (lf 13892968591)) (node (lf 68723839311925) (lf 8265123215508996046876) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 12818571306) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 101165002031116) (lf 3326251) (lf 3326251))) (node (node (lf 1261021641035644936) (lf 819734305072136208) (lf 1099005867192025180) (lf 1261021641035644936)) (node (lf 57729796874309) (lf 1008923970718318632) (lf 57729796874309) (lf 57729796874309)) (node (lf 909419) (lf 134155385225254) (lf 909419) (lf 909419)) (node (lf 3539291) (lf 891813891221798932) (lf 3539291) (lf 3539291))) (node (node (lf 2214830097) (lf 119852807553048) (lf 2214830097) (lf 2214830097)) (node (lf 6510223439) (lf 8043744285419708792884) (lf 6510223439) (lf 6510223439)) (node (lf 8255332411) (lf 122608700719172) (lf 8255332411) (lf 8255332411)) (node (lf 864770297587589136) (lf 118758396756006) (lf 864770297587589136) (lf 864770297587589136)))) (node (node (node (lf 13745036271621) (lf 927848737836482614) (lf 107764488437828) (lf 13745036271621)) (node (lf 12148170901) (lf 6715398554930970476572) (lf 12148170901) (lf 12148170901)) (node (lf 8389369947) (lf 112163608789064) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 134149545738248) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 6715317483540607893520) (lf 134153572581444) (lf 5570207763)) (node (lf 11806492703664705601568) (lf 1135002771930857512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 118756383383560) (lf 7315693637) (lf 7315693637)) (node (lf 3277117) (lf 12348522508) (lf 3277117) (lf 3277117))) (node (node (lf 12550627467) (lf 918844284810625040) (lf 12550627467) (lf 12550627467)) (node (lf 1044945627757707400) (lf 864786794020339758) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657395038999380048) (lf 16376389674) (lf 1657395038999380048) (lf 1657395038999380048)) (node (lf 3178857) (lf 8560172037099036901396) (lf 3178857) (lf 3178857))) (node (node (lf 319523) (lf 112162266054680) (lf 319523) (lf 319523)) (node (lf 133605092909203) (lf 918844287360761910) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020102025499227553884) (lf 1004418179181199434) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 107214866432024) (lf 118760409694250) (lf 107214866432024) (lf 107214866432024))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877533110681628) (lf 118759605289010) (lf 77978150488493595035746308)) (node (lf 1333122667058085896) (lf 981890277923356696) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12618104422856248573974) (lf 9298059835337991585850) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974959) (lf 118761349439570) (lf 974959) (lf 974959))) (node (node (lf 5033271307) (lf 105561169854499) (lf 127557845844072) (lf 5033271307)) (node (lf 9076653869361651925142) (lf 8264979100320919928860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 117661435363414) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522841) (lf 7305793433487435923464) (lf 3522841) (lf 3522841))) (node (node (lf 3556974613) (lf 981863889644093456) (lf 118760812445770) (lf 3556974613)) (node (lf 918844288368394372) (lf 1135009369000722472) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 127556167467020) (lf 15503777959) (lf 15503777959)) (node (lf 3195211) (lf 134153975185420) (lf 3195211) (lf 3195211))) (node (node (lf 120957017759892) (lf 8265123208911926280208) (lf 120957017759892) (lf 120957017759892)) (node (lf 8043708269824413548682) (lf 918836590645035060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 138554908754100) (lf 127555697705055) (lf 138554908754100) (lf 138554908754100)) (node (lf 3539321) (lf 1044953870738718740) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 109964249595944) (lf 8560199075189475590194) (lf 1409392645)) (node (lf 1433745) (lf 963883575726948376) (lf 1433745) (lf 1433745)) (node (lf 15034163414) (lf 8043681241621995257920) (lf 15034163414) (lf 15034163414)) (node (lf 1958111) (lf 1044956066809110620) (lf 1958111) (lf 1958111))) (node (node (lf 3154255887) (lf 1135020368882270286) (lf 118760543928380) (lf 3154255887)) (node (lf 138001260109979) (lf 981896879422521372) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 9298167932724164952142) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309863) (lf 74774039101448) (lf 3309863) (lf 3309863))) (node (node (lf 3691175955) (lf 7379508356586416799760) (lf 16375447632) (lf 3691175955)) (node (lf 8486466157489772093634) (lf 113263388508200) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 1044940126843371540) (lf 1925227) (lf 1925227)) (node (lf 3490133) (lf 101165002211348) (lf 3490133) (lf 3490133))) (node (node (lf 1826977) (lf 1008892084880637976) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929432590) (lf 9298059832039456702516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577650871) (lf 16375341116) (lf 16577650871) (lf 16577650871)) (node (lf 3539327) (lf 1044936279760633894) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11208302727) (lf 112163273687086) (lf 14497022012) (lf 11208302727)) (node (lf 1089973376620331187) (lf 810733698323644444) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 138003407855819) (lf 8265105220901695832128) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248821441) (lf 7231790284410349322248) (lf 17248821441) (lf 17248821441))) (node (node (lf 44531361898505) (lf 864770297587499024) (lf 127550597431356) (lf 44531361898505)) (node (lf 11658900734477227950108) (lf 9298167905236374257692) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990885) (lf 115461539487826) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 81371108376588) (lf 3162419) (lf 3162419))) (node (node (lf 1946378259) (lf 7896044212248988041232) (lf 1946378259) (lf 1946378259)) (node (lf 119310502125765) (lf 119854821228584) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943823) (lf 122608700391466) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 1044936278552674324) (lf 3408225) (lf 3408225))) (node (node (lf 4362346521) (lf 810743593928343576) (lf 4362346521) (lf 4362346521)) (node (lf 53331750363153) (lf 8265123228703135580212) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980599019) (lf 134155385471044) (lf 16980599019) (lf 16980599019)) (node (lf 927848735286345744) (lf 111063023042602) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 40134926016521) (lf 900827140340645946) (lf 1044943977549987910) (lf 40134926016521)) (node (lf 16443187381) (lf 8264925057125391384604) (lf 16443187381) (lf 16443187381)) (node (lf 6510321693) (lf 8265069196502723313736) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 8560090965708674318344) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 918820095554453520) (lf 1044953873959944260) (lf 10134659219)) (node (lf 17248559289) (lf 927840484519739432) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 1044909887320743944) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 120958627840012) (lf 3440961) (lf 3440961))) (node (node (lf 1286173) (lf 900799098364952592) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 9298059828740921819182) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 1004410480989077554) (lf 7986896947) (lf 7986896947)) (node (lf 3309933) (lf 891794097328144404) (lf 3309933) (lf 3309933))) (node (node (lf 1876149) (lf 1008905279020367896) (lf 1876149) (lf 1876149)) (node (lf 1089990970752647314) (lf 927853685638807606) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025498287898684) (lf 1044946171204460618) (lf 14020102025498287898684) (lf 14020102025498287898684)) (node (lf 113262784528408) (lf 909835981346619434) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 1597573) (lf 98959536488483) (lf 134152768077874) (lf 1597573)) (node (lf 10994736881380318601250) (lf 112163608395800) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 135804250415303) (lf 1008918479200059450) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105595) (lf 134154512121919) (lf 2105595) (lf 2105595))) (node (node (lf 13624369291) (lf 963880284506996808) (lf 120958627971164) (lf 13624369291)) (node (lf 105565532897460) (lf 7600923335263932383260) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 1135026966556016730) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 8117450172732132589576) (lf 3473693) (lf 3473693))) (node (node (lf 99516339626117) (lf 6641611572038928285712) (lf 1098993771355979850) (lf 99516339626117)) (node (lf 1630279) (lf 963875879145439272) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 105015709696020) (lf 8121032805) (lf 8121032805)) (node (lf 3342667) (lf 127550328799244) (lf 3342667) (lf 3342667))) (node (node (lf 778273) (lf 9298167898639304491024) (lf 778273) (lf 778273)) (node (lf 121509793849541) (lf 918839889179967540) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 107764957872188) (lf 2023543) (lf 2023543)) (node (lf 3391869) (lf 1098999265290321940) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122437) (lf 117653515862051) (lf 134152364621874) (lf 1122437)) (node (lf 1466419) (lf 1135020364117164056) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 927853686309896256) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 134155385667676) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956875) (lf 1008926176385433690) (lf 115454224498748) (lf 9731956875)) (node (lf 137451705688218) (lf 7896134290838605381660) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709890961569) (lf 9298140915524447191126) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457321) (lf 1098993766926794760) (lf 3457321) (lf 3457321))) (node (node (lf 12282159239) (lf 8043591143241168617488) (lf 1098999269451071570) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 13691191336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 134150351478804) (lf 7181262891) (lf 7181262891)) (node (lf 3424599) (lf 118757188255764) (lf 3424599) (lf 3424599))) (node (node (lf 1826971) (lf 98959536488472) (lf 1826971) (lf 1826971)) (node (lf 131405532717199) (lf 1008918478797406260) (lf 131405532717199) (lf 131405532717199)) (node (lf 206716776947830) (lf 107758515519556) (lf 206716776947830) (lf 206716776947830)) (node (lf 107212047581200) (lf 134151559151654) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 11208417415) (lf 1008913530592428078) (lf 16376070204) (lf 11208417415)) (node (lf 1482805) (lf 900805692213231644) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 981890279936835648) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 8559955857719852957704) (lf 3195139) (lf 3195139))) (node (node (lf 10035389081661512728588) (lf 963849490866044944) (lf 972886384317087812) (lf 10035389081661512728588)) (node (lf 516143) (lf 837765192095219752) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 882780300131205128) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 12348375052) (lf 3375413) (lf 3375413))) (node (node (lf 6107389979) (lf 7379562399781945344016) (lf 6107389979) (lf 6107389979)) (node (lf 119310502125705) (lf 918833291707449390) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040714415) (lf 14965932074) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 81369229656084) (lf 3514795) (lf 3514795))) (node (node (lf 6510092321) (lf 927837185984806936) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 122610043633734) (lf 16846315707) (lf 16846315707)) (node (lf 85764256006168) (lf 12348915754) (lf 85764256006168) (lf 85764256006168)))) (node (node (node (lf 79791760605869319544422404) (lf 981891933633462330) (lf 134153976086602) (lf 79791760605869319544422404)) (node (lf 1499191) (lf 7379508363183486566428) (lf 1499191) (lf 1499191)) (node (lf 123709890977997) (lf 981894677983346760) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326221) (lf 891813890416492552) (lf 3326221) (lf 3326221))) (node (node (lf 12013723795) (lf 8264843985735028801552) (lf 1099005865581412420) (lf 12013723795)) (node (lf 581699) (lf 1135006070465789992) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 134149546172424) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 5369200652) (lf 3547567) (lf 3547567))) (node (node (lf 51131384569877) (lf 981896878617214992) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519691862294538) (lf 112161863958574) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 1004418177570586674) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 972888580119150612) (lf 3441009) (lf 3441009))) (node (node (lf 30239724216359) (lf 864791188308672536) (lf 30239724216359) (lf 30239724216359)) (node (lf 5570600981) (lf 8265069186607118663734) (lf 5570600981) (lf 5570600981)) (node (lf 140754468946164) (lf 115455096930384) (lf 140754468946164) (lf 140754468946164)) (node (lf 138551552344088) (lf 134153975185450) (lf 138551552344088) (lf 138551552344088))))) (node (node (node (node (lf 1204363) (lf 107214597963816) (lf 8560172053591711318066) (lf 1204363)) (node (lf 25841409253391) (lf 109959216431128) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 8265105217603160948794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105535) (lf 127557845188703) (lf 2105535) (lf 2105535))) (node (node (lf 9887580933094851559428) (lf 117661435977814) (lf 16376070252) (lf 9887580933094851559428)) (node (lf 12886417588) (lf 918844285615931420) (lf 12886417588) (lf 12886417588)) (node (lf 778319) (lf 8043744299713359953998) (lf 778319) (lf 778319)) (node (lf 3408159) (lf 891787498379329544) (lf 3408159) (lf 3408159))) (node (node (lf 98966046916740) (lf 7600842263873569800208) (lf 115455969345616) (lf 98966046916740)) (node (lf 98531217821732469624815622) (lf 1135012667535654952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 1004413777510744084) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490127) (lf 134154512121868) (lf 3490127) (lf 3490127))) (node (node (lf 778267) (lf 810733698323546136) (lf 778267) (lf 778267)) (node (lf 14765629642) (lf 8265006135112823734324) (lf 14765629642) (lf 14765629642)) (node (lf 8121147447) (lf 6375997500) (lf 8121147447) (lf 8121147447)) (node (lf 3506557) (lf 801731998506172454) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1613957) (lf 123151745310760) (lf 134154915561522) (lf 1613957)) (node (lf 92487031319405306755432466) (lf 1135024762163740696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104575551798932480008470554) (lf 112163071918144) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056889) (lf 134155988697183) (lf 1056889) (lf 1056889))) (node (node (lf 11745222795) (lf 123158389522528) (lf 7248412732) (lf 11745222795)) (node (lf 33539064504349) (lf 9298086840443081441308) (lf 33539064504349) (lf 33539064504349)) (node (lf 9445746397716005191840) (lf 1008926171352268890) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195179) (lf 990866692060708872) (lf 3195179) (lf 3195179))) (node (node (lf 13745439023113) (lf 7084369458605781860368) (lf 134155184308316) (lf 13745439023113)) (node (lf 40136939708425) (lf 1008919572671741992) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501035) (lf 1004423674323501094) (lf 8389501035) (lf 8389501035)) (node (lf 3391835) (lf 801722104780570644) (lf 3391835) (lf 3391835))) (node (node (lf 1564815) (lf 109955994943512) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 8043708256622689763380) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056315) (lf 122610043617348) (lf 2056315) (lf 2056315)) (node (lf 810727102260609040) (lf 891803992932794406) (lf 810727102260609040) (lf 810727102260609040)))) (node (node (node (lf 1122313) (lf 107214464286772) (lf 945863686236028996) (lf 1122313)) (node (lf 169328817643540) (lf 1008892084880736284) (lf 169328817643540) (lf 169328817643540)) (node (lf 1810525) (lf 927853686846767176) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 882780298319052808) (lf 3285391) (lf 3285391))) (node (node (lf 10805715081) (lf 1134986279256260624) (lf 1098989372906750020) (lf 10805715081)) (node (lf 1564847) (lf 963865983540641832) (lf 1564847) (lf 1564847)) (node (lf 1089999768121016514) (lf 1004413776705437704) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522871) (lf 16374906892) (lf 3522871) (lf 3522871))) (node (node (lf 12550643867) (lf 8043645186436697161744) (lf 12550643867) (lf 12550643867)) (node (lf 128106595131529) (lf 9297978763947629002798) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944145) (lf 14967046186) (lf 7449944145) (lf 7449944145)) (node (lf 3228003) (lf 81371108704276) (lf 3228003) (lf 3228003))) (node (node (lf 12953329809) (lf 95665565057048) (lf 12953329809) (lf 12953329809)) (node (lf 7718199315) (lf 7379562420672666271798) (lf 7718199315) (lf 7718199315)) (node (lf 9298289549712696230074) (lf 134153706922054) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 4496621592) (lf 127550328635434) (lf 4496621592) (lf 4496621592)))) (node (node (node (lf 900799099506311300) (lf 112163071459363) (lf 127555697705040) (lf 900799099506311300)) (node (lf 11437512784544503480342) (lf 8043591149838238384156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510733389981) (lf 1135017065582624840) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522833) (lf 1044936277747367944) (lf 3522833) (lf 3522833))) (node (node (lf 14161436819) (lf 810727101253877776) (lf 1044943972181082182) (lf 14161436819)) (node (lf 1630403) (lf 1008906378532012072) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 12819300364) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 16375054348) (lf 3293509) (lf 3293509))) (node (node (lf 85837127663781805736280076) (lf 7896134284241535614992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113813212455051) (lf 963865985822670894) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315731) (lf 1044932977064927282) (lf 16846315731) (lf 16846315731)) (node (lf 3539313) (lf 990873288056635412) (lf 3539313) (lf 3539313))) (node (node (lf 100067236438150) (lf 864793387331960856) (lf 100067236438150) (lf 100067236438150)) (node (lf 186923151409172) (lf 981884782378696758) (lf 186923151409172) (lf 186923151409172)) (node (lf 140754468896988) (lf 120952655151184) (lf 140754468896988) (lf 140754468896988)) (node (lf 878297595318222876) (lf 127550328799274) (lf 878297595318222876) (lf 878297595318222876)))))) (node (node (node (node (node (lf 90119) (lf 900827138327379996) (lf 134155988697130) (lf 90119)) (node (lf 57727112241161) (lf 112163071459352) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248672326) (lf 8265006138411358617658) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007735) (lf 16376127568) (lf 1007735) (lf 1007735))) (node (node (lf 1006739467) (lf 963877535526600768) (lf 1044950574619754578) (lf 1006739467)) (node (lf 135801968320663) (lf 8264961085922410414108) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053652125) (lf 1135020369486250062) (lf 139103053652125) (lf 139103053652125)) (node (lf 3424537) (lf 1044909887320457224) (lf 3424537) (lf 3424537))) (node (node (lf 29139004497941) (lf 112159850037264) (lf 1099005865715630150) (lf 29139004497941)) (node (lf 125907840344261) (lf 981886979388424232) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 14497079308) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 134153572483084) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489084564) (lf 8043744265628499492880) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410416439435) (lf 1135002771931463726) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104664461493) (lf 12819300432) (lf 139104664461493) (lf 139104664461493)) (node (lf 3449251) (lf 8117513229723985657876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 107215269134376) (lf 8560181060790966075442) (lf 872488965)) (node (lf 16040452263) (lf 123158993305624) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509769) (lf 1135009369001230394) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023663) (lf 16376332479) (lf 2023663) (lf 2023663))) (node (node (lf 1171471) (lf 963883583041880142) (lf 107759387836476) (lf 1171471)) (node (lf 67623924883483) (lf 9298059818845317169180) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843297) (lf 981897976518230094) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 118756383260680) (lf 3162407) (lf 3162407))) (node (node (lf 1677910023) (lf 9297942718657935556624) (lf 134155183292496) (lf 1677910023)) (node (lf 118210990497927) (lf 1008916274136809512) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 118757188689940) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277139) (lf 134155988697100) (lf 3277139) (lf 3277139))) (node (node (lf 1319063) (lf 112160655245336) (lf 1319063) (lf 1319063)) (node (lf 61028331806795) (lf 8043681235024925491252) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880247) (lf 120952655151164) (lf 16577880247) (lf 16577880247)) (node (lf 3441023) (lf 101166210482214) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4765048839) (lf 138546787147816) (lf 134152364851250) (lf 4765048839)) (node (lf 133603213615283) (lf 1135030259721961496) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439131) (lf 927847084408291392) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657838145) (lf 134149545492488) (lf 8657838145) (lf 8657838145))) (node (node (lf 7600842263877932630150) (lf 810727101253746704) (lf 14496399420) (lf 7600842263877932630150)) (node (lf 68723839311901) (lf 981870488727535644) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 105015306608690) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 81367887151116) (lf 3359023) (lf 3359023))) (node (node (lf 1261025489527685128) (lf 9297978747454954586128) (lf 134155988729960) (lf 1261025489527685128)) (node (lf 44535120437257) (lf 117655797940264) (lf 44535120437257) (lf 44535120437257)) (node (lf 909391) (lf 122607492284458) (lf 909391) (lf 909391)) (node (lf 3277149) (lf 101165002522644) (lf 3277149) (lf 3277149))) (node (node (lf 4362346525) (lf 123151745089560) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 8265105214304626065460) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255266875) (lf 134153572483135) (lf 8255266875) (lf 8255266875)) (node (lf 864770297789153296) (lf 134152364376106) (lf 864770297789153296) (lf 864770297789153296)))) (node (node (node (lf 22541666164741) (lf 981891933365026870) (lf 134153573433412) (lf 22541666164741)) (node (lf 16443154611) (lf 918829991964557340) (lf 16443154611) (lf 16443154611)) (node (lf 6241869853) (lf 1135019269706186824) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 7231925392399170682888) (lf 3178761) (lf 3178761))) (node (node (lf 5570224147) (lf 6862891436130552741904) (lf 972892981386952772) (lf 5570224147)) (node (lf 11806492703664705601568) (lf 864790088797028392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 122610043125768) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 107764488110092) (lf 3350935) (lf 3350935))) (node (node (lf 14698111115) (lf 7600959357463881646096) (lf 14698111115) (lf 14698111115)) (node (lf 8560262138234951729288) (lf 918844286823890990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1657395038999347280) (lf 105015709941810) (lf 1657395038999347280) (lf 1657395038999347280)) (node (lf 3211625) (lf 882786898073387028) (lf 3211625) (lf 3211625))) (node (node (lf 352291) (lf 927840484519739416) (lf 352291) (lf 352291)) (node (lf 1089990970954113218) (lf 7600959378354602573878) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 14020102025499227553852) (lf 118760812568650) (lf 14020102025499227553852) (lf 14020102025499227553852)) (node (lf 107215269134360) (lf 1044942872669356074) (lf 107215269134360) (lf 107215269134360))))) (node (node (node (node (lf 1106053) (lf 981891931620196380) (lf 990893085037396018) (lf 1106053)) (node (lf 162734700568584) (lf 1008911876090232856) (lf 162734700568584) (lf 162734700568584)) (node (lf 119311441748167) (lf 927853685907243066) (lf 119311441748167) (lf 119311441748167)) (node (lf 974943) (lf 122610043732050) (lf 974943) (lf 974943))) (node (node (lf 2885902347) (lf 105561169879104) (lf 14497022060) (lf 2885902347)) (node (lf 9076653869361651826838) (lf 837755300651417628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9298167940976811278492) (lf 1135024767532761174) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3244315) (lf 882780299124572168) (lf 3244315) (lf 3244315))) (node (node (lf 3557007381) (lf 1008885487810969616) (lf 990902974870585418) (lf 3557007381)) (node (lf 8412634141899923931268) (lf 900825483422728232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 16375341068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244363) (lf 115454224498700) (lf 3244363) (lf 3244363))) (node (node (lf 270363) (lf 981863891657768976) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 8264979113515059462196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 134706416615604) (lf 12819300460) (lf 134706416615604) (lf 134706416615604)) (node (lf 3187075) (lf 118757188796436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 13690535971) (lf 945853783786258482) (lf 4630618117)) (node (lf 12953444497) (lf 981897974504865816) (lf 12953444497) (lf 12953444497)) (node (lf 14564376776) (lf 8265042170506912530496) (lf 14564376776) (lf 14564376776)) (node (lf 1958079) (lf 122610311331932) (lf 1958079) (lf 1958079))) (node (node (lf 5301739535) (lf 981902379597906006) (lf 1044943972181000252) (lf 5301739535)) (node (lf 104466155454618) (lf 1008918477186793500) (lf 104466155454618) (lf 104466155454618)) (node (lf 106390194929471084095471648) (lf 1135020364117508174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326247) (lf 134149546049544) (lf 3326247) (lf 3326247))) (node (node (lf 5838921751) (lf 918833289694183440) (lf 990910679370924114) (lf 5838921751)) (node (lf 7896134315035445444742) (lf 117661435084840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 1044916484390510612) (lf 7315742795) (lf 7315742795)) (node (lf 3539285) (lf 81367887331348) (lf 3539285) (lf 3539285))) (node (node (lf 1269911) (lf 85769960259608) (lf 1269911) (lf 1269911)) (node (lf 100949364644899552838074382) (lf 927853685504589876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1112522164304265398) (lf 16376389692) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 109964249595939) (lf 101166210711590) (lf 109964249595939) (lf 109964249595939)))) (node (node (node (lf 13355786375) (lf 927848737299611694) (lf 120958627840060) (lf 13355786375)) (node (lf 1089971177462849682) (lf 819740897712603164) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 120410684874907) (lf 963875881427320896) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304157438144) (lf 666607517010395144) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 44531361882121) (lf 900799095143333904) (lf 134155988697148) (lf 44531361882121)) (node (lf 532543) (lf 1134992876326813724) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 127556167467103) (lf 1876163) (lf 1876163)) (node (lf 3227955) (lf 134150350864396) (lf 3227955) (lf 3227955))) (node (node (lf 3959660571) (lf 8043618164838932889616) (lf 3959660571) (lf 3959660571)) (node (lf 128106595147973) (lf 123153356161064) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 111055640977450) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 101165002752020) (lf 3440993) (lf 3440993))) (node (node (lf 6509830169) (lf 819750793317302296) (lf 6509830169) (lf 6509830169)) (node (lf 5436416017) (lf 981883682867068980) (lf 5436416017) (lf 5436416017)) (node (lf 16980599003) (lf 108858027147334) (lf 16980599003) (lf 16980599003)) (node (lf 963877532305375248) (lf 12348686378) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 40134926082057) (lf 112163273785402) (lf 108864000065606) (lf 40134926082057)) (node (lf 134702591025301) (lf 783712105122873372) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057693) (lf 9298086864632337252424) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 1098976174740488200) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 7600761199080276983824) (lf 118760410021956) (lf 10403094675)) (node (lf 1153027620231119008) (lf 963869282075574312) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007269) (lf 105012488142856) (lf 2007269) (lf 2007269)) (node (lf 3473729) (lf 127555697704972) (lf 3473729) (lf 3473729))) (node (node (lf 33537319477261) (lf 9298059812248247402512) (lf 33537319477261) (lf 33537319477261)) (node (lf 12175328519692063694914) (lf 927853685101936686) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 1004411580500721714) (lf 7718199347) (lf 7718199347)) (node (lf 3342701) (lf 1098987170662236180) (lf 3342701) (lf 3342701))) (node (node (lf 1876101) (lf 98964099989528) (lf 1876101) (lf 1876101)) (node (lf 8929206034056095482002) (lf 963882482657837110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067245789) (lf 122609103372362) (lf 139105067245789) (lf 139105067245789)) (node (lf 117660831105048) (lf 134153706717226) (lf 117660831105048) (lf 117660831105048))))) (node (node (node (node (lf 1138823) (lf 98960543219752) (lf 134152364458034) (lf 1138823)) (node (lf 10994736874783047434250) (lf 927851479636181016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441649815) (lf 112162669264954) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105591) (lf 134154512228434) (lf 2105591) (lf 2105591))) (node (node (lf 111061010333835) (lf 981894683016511560) (lf 134155184046172) (lf 111061010333835)) (node (lf 105565532897460) (lf 8043645193033766928412) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 123158993502304) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 8560172030501967134728) (lf 3490077) (lf 3490077))) (node (node (lf 810733704834072708) (lf 6715398548333900709904) (lf 134154915758154) (lf 810733704834072708)) (node (lf 98531217821735768226848834) (lf 981890277923356712) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121032777) (lf 122607895740436) (lf 8121032777) (lf 8121032777)) (node (lf 3359055) (lf 7248412684) (lf 3359055) (lf 3359055))) (node (node (lf 221207) (lf 1134986279257047056) (lf 221207) (lf 221207)) (node (lf 120960038027460) (lf 7600923348458071916596) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147507) (lf 107758515421244) (lf 8121147507) (lf 8121147507)) (node (lf 3416479) (lf 1099005862360186900) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 117653516083240) (lf 8117513246216660074546) (lf 13221568645)) (node (lf 32439284441139) (lf 981902372551442456) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398278219) (lf 963882483328925760) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 127556167499880) (lf 1056893) (lf 1056893))) (node (node (lf 9731956871) (lf 119854821228579) (lf 14496170044) (lf 9731956871)) (node (lf 35738222026805) (lf 8043708243428550230044) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345441441) (lf 1008923972329013334) (lf 141302345441441) (lf 141302345441441)) (node (lf 3506473) (lf 1044953869933412360) (lf 3506473) (lf 3506473))) (node (node (lf 14429642887) (lf 8264952072126085890064) (lf 1044950569519480914) (lf 14429642887)) (node (lf 1646665) (lf 138552156323880) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 134155385077780) (lf 16040943819) (lf 16040943819)) (node (lf 3490135) (lf 81371108556820) (lf 3490135) (lf 3490135))) (node (node (lf 1237135) (lf 100059182333976) (lf 1237135) (lf 1237135)) (node (lf 131405532684431) (lf 112162266611764) (lf 131405532684431) (lf 131405532684431)) (node (lf 206716307161192) (lf 122608700489796) (lf 206716307161192) (lf 206716307161192)) (node (lf 878287698908119056) (lf 882796793678037030) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 13355901063) (lf 1135014320159031342) (lf 891820490707484740) (lf 13355901063)) (node (lf 33538661834773) (lf 112160655343644) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 1008911877701107776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 666607518889443336) (lf 3219847) (lf 3219847))) (node (node (lf 10035389081661512728584) (lf 981863889643962384) (lf 8560181070686570725444) (lf 10035389081661512728584)) (node (lf 1581247) (lf 864786790262095912) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1004410478170505224) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 111055640805388) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957988797898440714) (lf 918839886764048400) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 128106595147913) (lf 8264952088618760306734) (lf 128106595147913) (lf 128106595147913)) (node (lf 1076488969238724782) (lf 122609640030250) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3539297) (lf 118757188403220) (lf 3539297) (lf 3539297))) (node (node (lf 10805813393) (lf 963865983540641816) (lf 10805813393) (lf 10805813393)) (node (lf 6107619411) (lf 1135006070466347060) (lf 6107619411) (lf 6107619411)) (node (lf 16846250203) (lf 1004423676470984774) (lf 16846250203) (lf 16846250203)) (node (lf 85766403489816) (lf 111055640952874) (lf 85766403489816) (lf 85766403489816)))) (node (node (node (lf 110510650499207) (lf 1008913531397734458) (lf 115461069619280) (lf 110510650499207)) (node (lf 65424633258023) (lf 918833290499489820) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 9298140907827865796680) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440913) (lf 909828288926007304) (lf 3440913) (lf 3440913))) (node (node (lf 14161207443) (lf 702640714760290320) (lf 134153572810820) (lf 14161207443)) (node (lf 614467) (lf 900819985864507432) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 134155384979464) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 14496006156) (lf 3178821) (lf 3178821))) (node (node (lf 51131384569869) (lf 1008918476381487120) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233317385788735498) (lf 1135019267961356334) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 118760075051058) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 1098989369685524500) (lf 3457393) (lf 3457393))) (node (node (lf 30239724199943) (lf 112162400288792) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241689621) (lf 927841586850152502) (lf 6241689621) (lf 6241689621)) (node (lf 1153060609606975708) (lf 122609640030288) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 85764591607836) (lf 115454224498730) (lf 85764591607836) (lf 85764591607836))))) (node (node (node (node (lf 1597579) (lf 102258474024995) (lf 882803390747803698) (lf 1597579)) (node (lf 11142328850567594852390) (lf 1135017065582231576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8191327264458147414166) (lf 8265123232001670463546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 127558315868264) (lf 2056439) (lf 2056439))) (node (node (lf 1206973497100812292) (lf 119860459233370) (lf 891820483057057852) (lf 1206973497100812292)) (node (lf 1531963) (lf 7600959364060951412764) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 8265105228598277226574) (lf 1843423) (lf 1843423)) (node (lf 3440927) (lf 972886380290555912) (lf 3440927) (lf 3440927))) (node (node (lf 810733704834072708) (lf 7895990169053459496976) (lf 134154512121936) (lf 810733704834072708)) (node (lf 118211393167559) (lf 112163608395816) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 81370236452884) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539279) (lf 127557845188620) (lf 3539279) (lf 3539279))) (node (node (lf 188431) (lf 819740897712504856) (lf 188431) (lf 188431)) (node (lf 120960038027460) (lf 864790092555223092) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986896983) (lf 14965932092) (lf 7986896983) (lf 7986896983)) (node (lf 3539325) (lf 8117369124431514189862) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 123158389325864) (lf 8560280139982768406578) (lf 1105927)) (node (lf 102816619602099) (lf 1008926169741606936) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961242) (lf 1135019269169315904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034785) (lf 16375447647) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892706443) (lf 1135030264486920288) (lf 16375218236) (lf 13892706443)) (node (lf 68723570860085) (lf 8043744272225569259548) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 9298167939321234718810) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244331) (lf 1098999264485015560) (lf 3244331) (lf 3244331))) (node (node (lf 10330320810210796666888) (lf 918834389205827600) (lf 127557845221480) (lf 10330320810210796666888)) (node (lf 57729796874311) (lf 113257751363624) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389501029) (lf 122606687453222) (lf 8389501029) (lf 8389501029)) (node (lf 3440987) (lf 1098976175545794580) (lf 3440987) (lf 3440987))) (node (node (lf 1826959) (lf 13690535960) (lf 1826959) (lf 1826959)) (node (lf 1071978770998018190) (lf 8265069185507607035956) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615731) (lf 1004423676336767044) (lf 8389615731) (lf 8389615731)) (node (lf 819734301515366416) (lf 134151559315494) (lf 819734301515366416) (lf 819734301515366416)))) (node (node (node (lf 13745036271623) (lf 1135014320561684532) (lf 118760410644548) (lf 13745036271623)) (node (lf 12416622771) (lf 85769960357916) (lf 12416622771) (lf 12416622771)) (node (lf 6510321755) (lf 963882483865796680) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 909801896485928968) (lf 3293443) (lf 3293443))) (node (node (lf 87970662170760) (lf 702640709391581200) (lf 118760409792580) (lf 87970662170760)) (node (lf 1581121) (lf 981880382318559272) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 74773166686216) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 945853783786012684) (lf 3359035) (lf 3359035))) (node (node (lf 14698127515) (lf 8265006115321614434320) (lf 14698127515) (lf 14698127515)) (node (lf 128107668906121) (lf 918836590242381870) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315726417) (lf 122610311200810) (lf 7315726417) (lf 7315726417)) (node (lf 3260771) (lf 134150351192084) (lf 3260771) (lf 3260771))) (node (node (lf 15100813457) (lf 1135002771930857496) (lf 15100813457) (lf 15100813457)) (node (lf 63227757748243) (lf 918839889314185270) (lf 63227757748243) (lf 63227757748243)) (node (lf 2072701) (lf 134155385487430) (lf 2072701) (lf 2072701)) (node (lf 100059182293016) (lf 16375054378) (lf 100059182293016) (lf 100059182293016)))) (node (node (node (lf 109960357789828) (lf 112163071483968) (lf 12348915792) (lf 109960357789828)) (node (lf 101717107957927) (lf 8264952078723155656732) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 963883583645859918) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178773) (lf 101164197445640) (lf 3178773) (lf 3178773))) (node (node (lf 7748434236364146507923) (lf 819734300642836496) (lf 134153706799174) (lf 7748434236364146507923)) (node (lf 1663171) (lf 100063611633704) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 107764957872140) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 107757508788236) (lf 3342661) (lf 3342661))) (node (node (lf 121506572230805) (lf 8043708236831480463376) (lf 121506572230805) (lf 121506572230805)) (node (lf 129207314784459) (lf 9298122879135705120814) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315699) (lf 122607492759602) (lf 16846315699) (lf 16846315699)) (node (lf 3252619) (lf 1044916484390387732) (lf 3252619) (lf 3252619))) (node (node (lf 126456052433063) (lf 112162668757016) (lf 126456052433063) (lf 126456052433063)) (node (lf 1531274456344330260) (lf 1008906380142968886) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 1056891) (lf 122610311200848) (lf 1056891) (lf 1056891)) (node (lf 810733699330375708) (lf 7248412714) (lf 810733699330375708) (lf 810733699330375708)))))))
set_option maxRecDepth 524288 in
private def p32407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f624f84bc88b7128422d44578942115a22ac4a108a911662508458a2bb0bfc8ae44bb893e12ea25cc49f097112fe24f84bea4e30bf49385231860248c28fdc4ef23f5467e251919ea3530b6c8d4476780761d9a93ec033246e045a93dc14324f31d3c343c7870d0d1a7634e81a28b17139c29184d30b151ace3c386b28e6f1d5439b46db8f0e1b6a93bc15d030549d60fe81ff001e13240f85273a3b21ac2938c0590a1a0cd205ec0c1017a008a937c4970c8e12b2936c64708da042492991d324d149ae15c926a87d70c041f5526b88da491a934c1c70572499e0a7817aa4cb059c05a81c0a4c718fc24d925f07ae1cec39e87a30f2e1d2c39984ad0322102a930c63f08da494c0e4875702f61a6637a8698a48f0754923525f82aa17241eb843ea4bb174415844b1892e12c2188c037062110a6251849f0851496e2818526a4b3125c31f84ad24af16c492ac74f0f0b1e1c3c25253892e072423684ac90471fec413883f10460ae492352518a06148a927c03300f549367ca90f307ea44d21f5c58107d5492e5478ac7159623dc24c85c902aa47f43a587a30e761102924c15b03053f0625185a9064a108a795cf2b1f820fd47dc50c39a6e38641fa8dcc943b3d7c86183f521510fae07e83ea92db2874034896ca48f125c32384ad23760b9a922c15107ae10f2921ca45169e01a44c9524189aa006c10142b385b20aca91fc035009a01ea362c6e70d890c4e1ca8312a47b00f4189523b81e60fb291cc015003601ea919d22f246548de00c807aa46b128c24f842ca467013410152318942128c1f3522f8a16141c318522d860203cc1f5522b8ba20aca914cc3d15620ae460b52278a62079c8d542ef8c960bba912c30107d5488e019807ea443436486e83a521c915b628181fe89f302b4111427789f215b413b8665898e07e43328762a43f075c243921a856b0b6415a521d85b2174415a521b82ba062290cc6350bd1485e0458531013a485690792128aa7154c2a784dca427079c0458218a42314c40f3808b23ee0864907c7270cdd483601c8116a41718dc2f4517d85ee14d48be9206a4130b642b985770561481e0f3809104311bf63a486fca40b13c401e81f0a40713bc2c546818dce1a02900c1db0c46185424184be8bbb134426985dc8b2714342c946c7821e05ea35fc2d70c9a078417746798c9a12fa2d0c64b0bf104b61e881d30c86125c2a482d5015a0a7c3a587510f461de434d86c70f4219e43bb91ff0446035406b85650ace13dc021808b004e14c427082190d861afc3a4877f0cbe1d74355800d098e07e409685a10346184c0a585bd056947fe2a482d5015a0882172c63b05c947f624b864307a212ba8fdc27123dd47e617984e5060947de04591ae8983193426051f58452024c062838ea3e7024410b46cd8f1e1b328f8c26b23df00e40f844c1893e078426051ed8176037a8f5d12d23d3139487251e781fa0fba13dc2d304f501c6015830500e2479633486f8a3730b3c8dc51e380560c128f0c2270401477e0af815b071947762519167004605640e051db87a20f144b851d98f461b1a8ebc1ab037a037a8eac497095e05e48e9c74d0d271e5c34951d18b3a46da3b9c5670ee61c5a8e7c5cd0b9613728e6c5370aad472e16b82eea393139c29151c78b9e11fc2fc51c582a211028e1c5490acd47062a481f504450ef625280c5077946fe23f85faa37b125c0ea91b9095e46ee37887538eaa1d4a8dcc1d505d146de16981f50a92088c0cf827ca36b128416c85db0c6146ce2c080fd049d06362b8858e8317062c0d2818ca357131c8d58540a34f13ec023831c8cd31e4433451a3a346469a8d8c7310f461a0a8d7c027019e027a8d6c6530ded468e8d1908ea3571da43c78758a34b0c142a086fb0ed71dfc3b546bba34a1aea8d4c5ad02720a328d3c4eb21191c2e38591a58f1e1bda8d1c55f20f146860178eeaa33f16b409c8420a33b1c2c3c7866ea33704ac2cd9199828e465e2dc91958d161d543c5519386be0202090c2d30252167413e85b90db21e8c3c0411b8b9e115a041c1210026046a040c083001e02028c8c49f0981463e8ba8116a31b14bc2a0518b9ebe09b47a0518185f60d6418845d98bb20ac28bac0ef01da0702353c51f22ea1a9a1dec555077917f6252855507810c3617d830c8bf717ec30a85fc800b001400191808d5f12941de46658cca1aba384c7490e11462630985670f421dce3d18772a30f1e3c385470185f60c4a329c6530e01461617d84f1062545d63c787648ecf0bec8ba47278f1e1aea386c7030e19197632e87268003001400084f50635195e32b87668da319743685183804e00ac77f47038cae1c0a8c0c52f06e545fe17d8310a2fb0dcc8bdc6610d8545e6385878f0ed145de31b85668d531e44354517589da0c4a389c0f1023d19863308712a2e718f42da51718f1e1a9a367c6cf22df1dfc35f516d81e6047a8b5c75122d31de433c5167826604dc0115165826a04c401151638b9e057c22b459380b2080a173c2cf05cd16362c984cd0b1945862bb824ea2bf069c0d78188a2bb056c0af8390a2b7186c30c82fd05fe0f028acc61d0c3605fc0c081c0a2af06a40d88188a2ab0fc48455153913e45461eb889ca29f187430a815d05654536828855f20a5452e63183d112c945261e583c31905) (ReplayFast.packedGroup 6 0x4d262ba922ca68f1cf438c53458a3601b49485343a4f205229a0c6170c3e17e299fc5410edf19d43b7533d83164cee8fd85faa67324e45ac82330c86074c0ec91f315e64cde98e91fca66b19242e885f8a6671694318457b8af618c2998c54b04414cbe0ec921aa65b1bc43a984b0a65719843505329805e028a993c04f00f947ce22e846123e60622992c5cf08ee17e2991c2c705c94c863138228a63f11bc31c84aea63b1d443bb91690e9647640568549238613e410380d6a63712042fc531988ba118c2fc85cf179d4c5e2e182aaa62b1dc4375531380d6035a988c6750d454c3e2e7930d82be4b5a95fc1d5257d4c2e9538564a61312c493c8146a60f0db41d553058c9212049575303a2d612c2980c2e725ff4a8c0a352fda2ca0a3a97dc5db08b5168e0848142825f168c097840ca5f31d343b885e8a5ef0f4495f52bd8a8e4af297ac0af075a0d0c2b352f385ce4b1406a52f18d0e050a34cc6990f3d4bbe0aa85c9055505f60be869501a94bb60aa84408f570db41bc87ab179d4bae0268200a553078495445038a060802974c12b028d4b9e22e8475179e17042f452aba5560502972c15f08b14b8e2a383aaa5c306c406f52df82a211a496ec5c108814b6e54089ef053a020c08484711e954b66373879ca5af0de422c52d588d64afa969c37907794b460ed8483097d4b3e18f83baa59b04240bd52cb863e0efc301c627084515a60a0868d0e89158e2b486030ac54b260e382e0a58f11e425f52c58cf61bc2952c48525494b0e32382e6a58300d40f846cb8ea61b2a95fc64705ce46ec25752bd815e0eaa95dd16901ad4ae69538566a56f139c29352b58eee159a959c6f30ef94ac632886f6a55f077c25f52ad806a497a955c6930d094aa625f8481176d4a9e94c84b0a54b076c25f52a38d161bc2950c1510b824a7e1eb843ea53b151c2b3529b895e4a663a9877aa52f19f43a251a580da08ac5ac80ad0c6e146c1e791c3234a035a94ac23101014a4e2a58222a523035c8d285668d2b45a434a528f8b8210fa946c7710e994a2e8fe9289a2d6035a943d265097d4a160ed9190a4cb120c5db46fd8dfa1a82362c6c50d45498e01c925f89d607c2922c3a107360de424651f58eba1d2a8f9c15f179d478e331874aa3ab012402581c0a38b117425f51bd83461d828d2c67d0ef945f6275836a8f5b0c7c21147ab8b821bd23d4c0af01ad1e9e07e858104a11e960078019023d04b616c812c8f470bcc8d247978b36498a13bc1e504ed1e560e491d480e30bcc038479185fe47d23c7c499248912b631f84ac8f0f0b3c8de477f894249923bcc49924bd1d56048917c86270bfc18944f985aa13e233cc49f0cf10b9616782e48e930bcc8f147438a6a47ca37ac499238908ee0f4823a85d30b3c174422185aa088210ac1e7042908660f38218842f079c10b437785ee0dda257c497095d0c5e17a8316863b0bd418e427d85a609f20fcc1e503f1088e16a822286e70bdc1b9427985a609e210fc2d5043d08f60f4823c85c70b3c17142e1859e0b82182c2f306090c6617a831886370bd418d43e185f20f8221ec4990879110624c8440875712741d5443b893210ea34dc6f50d351bce37a86f28dc31bd437046dd8dea1b7235cc6f50d711a3637a868c8cfb1bd433e41a38eaa068a396c7550e591a5e3aa86968e3b1d5438e46e78eaa1d0a33dc7550cf51a2e3aa868a801b1b9c00646758dce19d2336c6e70cd91b4e37386d28cbf1d2432f46738e9219ca3bbc7790eed1c6e3bc871a8d931de436446b58ef21ad2395c7870e551cd63c387348ee31e5c3ca473d8f2e1cf2394c7970e511b5e3cb86d68ebb1e8c3ae46638f46198a39dc7a30e751cc63d187308e2f1e8c38b46df8f461b7a36cc7a30db11d1e3b887468dcb1dc437241578efe055a391c77f0e451c3e3bf870e8ce31dfc33847218f221c82352c78f0d4919463c786508c271ea430947a18f5a184a3b1c7a50c251d863d586128ebf1e9c309475d8f42184a263c75f098d1d6e3ae84c68eb31d6c26346a58eb2131a351c763098d1a863b084c683471a8c0d1469f8d42068a34dc6a503451a3e34f81a28cc71a6c0d141578d1e055a006c6630019197e32f800c8cb7196c00646598cb2003232ac65500191946328800ca507170c2f442a985a20aa2155c2d1055510fe24c843e880f126c203440b8936102a204c49b0811103624d840c875f12741d743ad893a0eb21b8c2f706e10dd617b837486df0bdc1b75281892e12b2254c497095112ae24b84aaa4df0754937525d85b24972188c2fb0621046e250811a85df0b5c177523d85f648f2915c2d9245548ee180923aa3fb074c8fe527f8c8e46e2903c535240d477e17f91dea3cf16048f351a785ea469a8c0c4e92301176616c85d8a2c711fc8b1422985ba08a21e0c4a507810c3e17d830e88a71284229430b85f60c2a1c9c2ff07250e3617f838c87170bfc1c543bb894a0eea1dcc4a507710efe25283be85170b6c145428f85b60a3a148c2db05210f9e18083e685630b6415842af85b20aba1f7c30107dd0fa618083e886670bf4199442589461092211c4a308451086251842085130b6c144428d85b60a3219ac2fd06690cc617e8330865b0bf4196432f85fa0cba1c7c2ff071d0e4617f839087db0c041f6441d8946107220fc4a3083d)) (q (ReplayFast.packedGroup 6 0x93412584cd2783004c0f853bf85b60b749dec04d03f94eee2a48564a7730b442e1875ca5e706a40d8818298db19140e892f292cf259c63683c912d5259e1e883c512cd4ede53a8bad05822e2a2bfc3e5084915ee2bf857aa76b15241e78566a76706bc22d536783a602bc9b384b0a763075c0c453af8a220d929d6c1690bb6115a9aac63926a94eae05a80b70045469632491a4a58b4b1417453a989024ea233cc1e10cf14ea632485f8a74f16ac14853a58c72118425753a383be46429d0c1d3078e47129cfc1d3079a12c29cec12b0b36102a9cdd1650046090414653998b364e3c3c587530e6e12c49cbc19108154e5628b8b52a53b146494e5393827210929c8c1cf028d4e3e2cd85b481ef03ec07b81c0a71b28ac23789a6a71718fc984c1cf26114e262e0846524154e1e0e69385858a0b929c1c2d902ba07029c0c15d05694dfe035934c932711ac923498393060f441e48caa9307264c1e28982a6fb155406283bea587075496152ed8b924bb2987c47b261d4de69bc8978a6f70574915537987a2325a9bbc5770b1d14ae0e891ff0c8a476437482e88a5314a4264852aa66f18dc0e983d108d64cda9bac1c507a2190c2369336a6e745ac06a537183a64c0c06b51e3892e04ac8f184b083f3010c0fc536f80d6051a9b6c107038605ea9b5c03300f94da62a3936787564d9638d8750a6c704e42115355a5f24a025bcc0af015a2de2995c30105fe1152973c15d030d4b6e1bc92008e3f1a6c38f528d82c60702900c6150c32430622c8bd783621aba34ac0d70d2a05ea347c6870d1d2f4e34c85e8979f054421f4bc9836211625e0c6570eb12ede1d683ab09ea4cac1ba4bab82a60aa25cfc02f060a2e4604f8af38cea1bfa4f7c219008624e632f86c290bb062c8ab8189179e037a3d5c9ef0f56217449c89ef0f562bcc1e88bd303b64a9425f8bd70c9a2e7c15d921b172124e64f787ab176e217649c81d717922f0405d885d17a612fc25d8619077e2eac1aa91ec97572f245e080bb0f56075c4f7885d17a612fc30c83bf23da062c027922290bb2f245e087ab03ae27bc579885d07962eac8f6818b03122f3e0198077269d2f263d581d713de2bcc1e28bd3255e127c30e818b22ae45d406f803302392ede4f787ab15e621741e883cf07922edc5e98bab1782076c9529201097e12ec5eb86330c9a109c5cf8bc903a20b9c37886e7261a2f3c2e083d708ca430421f877923ce052c1598b9093df27bc5db51b9a5fe0ba24f7c45d0f56120c2438bd317ae4a3431c89ef039e4a043ab86f323724d52946c7ab09062f4c57983d1127147ce01991d500453d668ea807a95034a3494047aba3e61eac7ac8a8117a6077c25f864925b62f5a540ca8108da47cc5cf864725cd4d8601b830c9eb33d645db535b8d0e4d5e37682e89eb347cc5cf86451eb211742408bd325cf2a048f98b9f038e3e1e94087570de646e27accbb7150247cc5cf81c717ae0b1c22e9357248e2f4a3d5d1f30f564b9c5db8939173e2a04579885d07a20f3c1e48bd317562f0432484bf0972069421389ef01062f2408492d7179e119c1eb8f591f0e0ae48f3922b17214b5e2e792d6a5cf1eac49c8bb715e612041e88bd28f572f5c5db8939150211c457983c917824b9c54091f3173e071c99186f10dce1eac1ce52e7a6b62f4c54091f3173e071c99186eb0ee218ec16392e7176d4d6e54091f3173e4d0e0e393230de21d4c237926ea5e30c8c1dd5265839204249a19252a3e708c45408939038a2bcc1e883cf17a62edc5d581e10c9a130425f848108ea109c22e8bd7179e27bc5e48109254204ac978873e95e72bcc9ad81d710ba08c45cf926523e64a945e9878708ba062c0c48bb7006605640ad83a1004617ec276807722fd47ce5eb91f3176d4d7e0199339a2ea0472943c15f08f206228f9d1f317a62bcc1188b9f250e4d6a8f9caf304622e7c9ad81d723e61e1a932caf304622e7c9ad81d701be455c22e933915e64d6c0eb80df24ca455a9aec12b07ae10229adcaf304622a044f7829d010604247a353598996135c2c75357a64618ec375877125cd4d561188b9ea5ab139c2c751a5890212fa579c939234a2bcc96a8bb6a6732f4c3c3c6470f0d4b569528bd3090e17ec1d0839d09da0db42c785cb0aee15d42fc861b229e458c5c88bcf0b92055422f844123fa2d6639e874c95e72f5c5798b9f234a2d645e98bb7250f076c24181892436057c5c88bcf0576119485c4b5995e62e7c31d893903a2469496a82bb1722057415a85db179e11843c34af384562d6457991a512724a1c5eb92a517a6074c321931d23fa117499e5287845646940ec933917a619349435319839601a406b52978d2e1bc28e2c0af01a946965db91c517ae46945cf929717a6191c90283a108ba1e1a954c75508814a5e32484810bf60e842fc84ed0b96163a8e2d1a5173e2a0449c81c526461bc43a9931f17a61bac3b8863b058e2edc973847121714696540822b15e62d648d28bd70c9647149548bd2a38b24e40e28643263a4c648fe51a5927208ac5ac80ad15e62a040e28637234a4c745d5931f17a619340f084c1238a12fc21389ef176e11d45e48069179e4a8494b80d6a54b19249525353809a008a9a8c4eb0a4d4c5e0a79316a69f05640ad8022a62f0b0498b534d8252051a9a5c15f0311) (ReplayFast.packedGroup 6 0x45e6aa81171abe3534a2f83f11aad045e6aa8cdb1c3e517c69e853109c20bcc01781171a3215ac6b983f11c3135ce277827128ee164269ece1f09ee13d48fd8d3c9a3300bc179853103ce1d6c8d5867108e24f6a08bc1e70072387c25084a51a3238d4277827128ee16442b584d70eb60e4c338801d022d35568fd945f240a09541328d651c3236bc6c1856f01d6339a699cd3323f6390269fc6ff0cea4fea08bd3db02da045a690c255010534761d2948a99e72bcc0514ce1893e128469f4695838a1a5266ec55f1c1510a601992370239000669091fb19c210a46908cf30a5e023466e8cdb0002387c270849f0942347469fc6ff0df619d43b580a30a8205b4a3c4ce785425132670d1fb1be533760008cf31c3e33742af8de299bb1384311861b093e1284046852f0abe33742a0876d0ce6028c0b6848d240a09c42fa4cdd89e2127c25085df091a05b46cf8e0b04e216442bb8d55282e35ca000c025005e009c0008db31a7e3372000c027005e33cc0008cdba3f63732000c0251c3e13c48bf8d3f19c2000466d834d19cd34fe27882fb28be18b431181bf0c36127c0da8629094252048fd81f104ca17d42c180970a76123426e811326a6143a679cd9119e600bc9028dc499e7376c6798d3f1bde364404682f727fa1bdc37f8675007235fca3f811e9aff0384078865103d235fa9fecd91007247ec0f8920509be34746e24ddb9bde00cc6c893fd1c3e00cc046807b00fe032404f86750dfe376c6e284e31bbd376e1ad8e249b2309ac6c84d3f8946129402280431bb649c469f4f878b3a1d72000c33f0001377e1828dd186920cec1a28dd119c251c46fd4d1d860a34747154dd383aa191c7c34d2995e60c12690ce1f1a662ab62af8d2092fb48d46944429955a34dc55681bf093e06b425084a51a46524ca2f94971c5610a41a6835b01be25f46fb8dd319c60e94067898108be25fa4becaad2926525c71584291c1606fc0d6834d06b6377c06f8cf7074a033c4be549999c652046e95497893e128c2168de8a9272ab4a2f94931c3152563418146a927348c55683f11b991c7e38f83aaa8e3128c2529470a83b0f1c05793709bd70c541b24d3b8946129469d92711ba936e60198d45809a01fa69ec4a3094a35149388dde9a5703c41284d1d893e128c19b84309a33128c25284f709ea34f49388dd6955b387c68c8d1d155a348e70f8e2f0abe37fa556cd23011a48c41cc8aad09c600bc1f88df7068a0c1437f86750146127c250846708da3242556d231093e06b40da84a11b7210dc648846d03122ab2691d2311bca37ac1f88db29a3b0e743b34d19a46234ac68e8d231a661384297941d230e1da48c685e31a3152462bb80f104d20942a47c5b1291b1e143af4c71878a31c2a45c04709f60c6aa44c49f09460d6c215465b8cba196aa43c659290b1c3ca1e497d89461284252897d07ae25fa92cc1cf24b1520e07880390239520625184a5009e0d44197547f82da028aa3ec4d707dd51ee2bb8250a8f3177c2464e1f893e128c2168e1e8bcf4c542f351e7894612848f354778c46186c2fc54758aee1642a39c1ad036a0622998c0b3266151c61aa9458a8df519c257546d8ce219aaa35c6450a8e07441e492b5a56a0ba2a34c64307a247f4a33d2990acd51963388658a8c7191417152b5a56a1bbaa30d3150bd1517e25184a128b54836078920ca8bb0fd46888d05246315d4918545b81e60fa28f3c30123cd5166027832ea8af18e42f654558b3604ac32082e90dda1a1c39a8785028e10341a185b8a8a7176c0b482b493fb0b1c16089fca8a3125c23584ad289f49542da52e1834a4b82a0ec08d2839513611e86cf27ad512e2808330a893173c2295447819e44b204ec05f0139511606780a4a887023404f54418912057c249543d811a50f2a1fc16d27cd50f6297837284ff09fc101543b8ba217d20fcc4f703f150e613f824ea86f100c21754358b0e17d29c9c5ad272505960b282aea6ef09a49bb543384de0a52a18c443247550be17386d30b6950b699186630dd14fce9f98760a85714c42a046d38de61e32351c23d0da61a8a371c23d0d9a1b8aa14c641284f16d43c686f305d1509632082e8a847132c26b858897b32a145ef82b917b1508616c82db0aee099c126541f85ba0b5c119541d886e0dd2a0dc69b0e724e72002c36922fd00061d280050e1a0002a0cc70d06e5505e9ec94158d8619cc9ed4d399a724efca09c2dd05ae475c11954118aea48926a5c2a11a951c2638486a0a81f1aec18253f98ca64fe2a06c3490e91502e095938f281346540a1540788860f9aa02c04500e9500e337809ca80300bc1828af327b54ffe00793fd803204729fdc08b013d4fe637b830497832f0428f53f78a621a929fac73708194fce24e80b303454fc63818654a7df0d4418853eda52e05ea9f5c67301450c5e27a8316a7d3024429a8374a7cf023405153e586b214a29f1c5750b114f861ac93df89d20c2a9e3c2db05ae0a6a8c0c0fd0b02094a187c35d006e0c3a6a0c03b230134e69e38d3904da35029eec2670be94f6e04580a2a7b30a849ebc53124254f561a184f5008a0c729e9c4ed06214f46079811ca79f13b49e6c35b06214f2e1ae84e906214f262ba923a852b0b6c16b8294a78f0b6c16b82951a714f1601a93c389de07c2125c2d905b6))) (q (q (ReplayFast.packedGroup 6 0x54aa172c1c7058e0b9436994c0aaef05443315575890a17e2ab9c4d309ae155aa6fc1c329be0b9aab8c109039a0b1c23882e529bf1bb437886870d2e537aab7c1290b3a50229f9c1290b3a4fca34cc4710d3155b6094927aaad713642ab556983d2045a363c14f057a1b1aab3d279250155960e79450aac70424a04556182ba08fc159555fa4aa16daaaec1c325021d3c3a686870d26537ea6f8142aa5f54bc940555ba73a55661fe87290e65555e9dc85c3058255563c985e8aaa7126c95085c12aa31cf43b1554f89fa148aaa6c62f0c5a05fc08a93ab0381552e27e8520a7ef15449fb554988da042425592790281551e24192aeaa8b18bc31691750231550e8ca948aaa830434a04553f84da17d2a9ec30105fa1072a9dc303073549ee0e7810924f6494aa9cc5c902aa10faa9bc10d029154d608685190c7a0522a99d167084518062ba858e8b6f16ec30085b6aa6311ec22c552f8e9e1d343c287710b6a181c90c550d8846543420e552d821a2baa531c10d0212298a34cc5e90d3205ea980c12b260137ae02e8deaaa570b14923552982721dfaa93d07d20d20cec82d552587ae447aa91c47f25c95196a3280a2a81350242da55218c7e12c27fecffd06923f8aa8fc1390521515e0f091a4824307d40904a819502515aa8ec1cf0396243a78ace451e2a0d2477f551b809e0eeaa8cc10728e1545e31c846b250154561eb840aaa27075ca495511858e491aa87c42726c5543609983ec8cd308fc91546558cd21952a85c45908a6058c91255098b361032a83c7710f05541632184b0aa0704a40a155018c8612a2a7fc47708b153f61e18c44a9f70c7c2ab468f8d1e050aa7cc59d02524662a7bd195028d53d62f19096a9e705a40b083eca9e3051c8ca85b4a9df04e414754ed8f0a16c2a75c1a7084553a60d39190a9cf1cf437554e581ee0fb2a71c3c5162553861eb9132a86b188430c9434829316ec3c5868b028b05240c88144a9bf065c0bd54dd87aa0ff2a6dc90929b30f144875301839a4c02a6bc7a7052153560258424a9a718fc05254d188f617caa67c0590401533636982e6a32f16748cb937ea9970734a64c2e7298f1b4c2dc54c58b3a5142751cea31d820cec74d415782ae1962a61c66700e50976086825ca98318d42da54bf8022005c03f51bd8b3a04a48de54bd809a012c14854bb8c7e52e60e784b0a4af075492b54b7a4f612c2a5ac10d0285495e323932d258547d62e491f4814b495c25840a18b3a16e2001c0a5000602828f2c02b23c9512e1ab804f2895479603991e50e9152ce92a84b0a9631e143ba54af83ae060aa56c75d29571e042da52f5879e4bd208bc2f9022d478e0e791e28f4713943d154a38b4a528a6edc45f1bb5514631a9450a88b009ca225367878e4d9a9bfc1cb26fd48ce9df92328f230b743c8547f839251fa946c1d325194636272918ca5ef074c97b52a188ce4a823c7c4670f1d12b624b84aca3830b548e054a98c7e0482a53c26b052907e610381f88aff16942bf53a98ba24ea2963c1db258d4c8e0e39322a50f076c943531f83924c7a96bc47b25ad4c3623e930c8e87079c3a151638942458aa06c4e3281952960458531042d528e26d916700460c9c211526f88be49ba42ec1d710b952861be80bf0775527e01984ed06a245fa911c04f06aa488a9b1c5ad26c5527627e84ff0c6143f62bb82630b1d0c3e274830e9303167413d49679302259a870c15f08ad435e0ed84ba87c7174c1f1432f80ae0cba749ce93068e0d0486a4e939d3e0ce474943e382be0f8c23e845693030f3c1e583c31301434e23e83ec9d4314141984e9d80a6070274bc3cb079e25da2a5c0b30a960eba746ce8d1d2e435c1a18ea09d2f3a3474e8e8f067e3a5a746ce8d21ae434c7504e8d9d3a3a32869d0d70696434a750cea121c1435e1a38349067a43f2750c34b0682435a74ecea11d560cec74e4ea1868a0ce4750549b84c2061aa4bc57b04a1524e25280bb0381522e0e68142a8ff118c94047ef8fde1372a3cc1c703a207344604cb7892e126c65b5471821a26ba9fed3fd28bf043c08489e0a7fb268c0868a72a5eb151c05786f10dde19ec38e877725ea035a9fbc54d09b94d4e23a837925b612fc0d281a908b21884357528d815a0f449b991fc9c6b02bc1e48547075912f60f0864d0979383e04a844b0721382e250928c9bdf174411f82b3035e0a226f1c1d723d9377e0ec91ca9bb71de45ac84aa9b9b07240bd4dc58c7e4e3a6dec4f1247936de01a807e9b674e3c6cfc7310f0135762778d5c9aff14445568cdd99ba127c2518d7e99cf127c251842d1b79337666e9231246a383a66eccdd1a320fd40728dcd1b7a339c18a849f094614441b2842a9a9b13bc136858e99cf33e49e28d991ada09542b78d4d1a02339c6e24cdd89e2367c9e68cdd1a76362a66eccdd1c81367e68c83150a2200f48bf923506d136462fa848c9aff10b47154d73803a0e4a002c4f1007a00126aec26d03e1336e278803d19b535560808aac9a7b09b49e24d3b84da4812699c4f509ee346691a8d3a99f313bc13392c0955b00045568cf899c348d46844cdb869a45fa556d1fb1a211a8e0f384e127ed045e075856f0d45000670f8d33155a387c0008d331aaa045c66d855f1b6d336e66d92351ab9336e01784e11bbe14c4045802f19c1) (ReplayFast.packedGroup 6 0xc2c7508a9cab07538c05c930503be08b47b285570616552c7508b1ea9c702e40ef822d1eca155c98284272a9e037c05b95c11b7a0d928f6c61927453d960ef91ec95331464558472f8572305205cc72f0c42186405c94350bea552c219953f15312f8e31086190bea08b4b17850700aa58da54cd5fb045a58dc2838f64817350d431086190bea553c05c82310c4e57ec11683690a0a533cb1194e2817357fc31086190bea10b4a1a954f0b0a1cbc118822d017256ec87d953f2c92141c9fb961f2b06315c5f18a0f2c7a2a62ac1c3c50c862a54623958314112ffeb0486450dd21bbc8ec87770ace14645c28bff195602cc8e05649827258daaffd4350c4218642fa954f0bf2117439782312bf64b8411680b921f6374ca9f96370a0e4f749158bdb2c3d141e28381fe97b74534b248bdb2bfe2912b24d609229a1bb45ed86872bfe04a4a458109159558de3138267051956ceb1b960897b72a1c15c8bda8d8b14d43628742a537190c94d85648e5f188430c953f0e5e17d49ee82711cf63bac826908f201a3f447a495b32beb05c4a0b472f886654fc39794e3a7ba39ec775904d211e40347e8907905424842397c6210c3208c49ee953f2c8217e422e95fb25c208b405c95bb056a58543978fcf2096402cb1082a11ba62c02397d0fb085a189cb1f95f506060d3421283d507f21cbc379914d2c12538cb105299a5325822b23c23f24b959169c9842cac47098cb1156438a5e14c47e64ea181be47b474680b71d41537e08494deac8313acaa753dd8c4218649ee553f8c421864a9f563f96660f14596563d821218f4ab7563ba3ee483ca52556b8c7e494aaa6d0791cf60d2c84640b983ae57ec97080df23da52bc0c480b92ad65532b1ccb21078a2c9ab1bd2b32c0558d605c80deac674a6417056319c860d24773510786920cf48835455839a515294cd2b325313ad61f88eb4907f04e421641dd83ba0bba411c823107e0754413562f8a0e08028f0c50723c1422e83383f5211558b623d816aac57396474d83f51d6958a6212842cac4f05a491556258a321b4ab11c2910535588658c8a5d05722c22a37c64328dd587e83e8fa7040e39e27fec3c316593f9e82d8e79069241f27b2cfab211a081c73d4e639eca0d1c72a4e5d9fce397473183451cc13f9e7fe834b1fcd3a0eb0f8e871d060d14742561fac3e0d2c1a490a0ac3f42941a390baac3b138427290eca39b0ec48e64fbd808a010c7de561b805e4cfab0cc42501fb160407e55fd805a4cfe298808b267e027aafad5fd0a6e0e6a87dd5f521f5585631086190bea50d4b0a56178c4218642fc56158b0a4fdab09c64328cd5536089954cac23549c1a2833f20ad2f7e61e8a93140e2f7cb07c63d2b0956b60e69608a1f743ecad646d38c821b4c174560d81ee0fa2b05d5050a2e519ab02c5170acd55d631086192ae953960ea81cd14352fa65f495ff18f118b6317862d29c937360a884631b9953f6a7e9605185d53f61e594fcac1319141745607878a317294cc6450ac92f9e5f483c517cd158e94c85629fcf0d1c7f35605878a30aa985c6432615560eac18be0a96352c42b056038c8a1582b00c379077557fe320859d284d57f61b2836b29f610b2afdc1a7036e037a203c59b080d57e628b8560abef0bf417d8362abeb43ec0e681c713592a36afa82bb058e2a32afacc2505722b32613c5c102a211a421f45538c4218642fa94350b0a154a567cacf05760b1c5474acf959e0ae461354fb8a0a53eaa59c63f29663712af9d5e312c51b76168859d046e1e8436e86e12be326040cb82a8a6ab11ac9aa55ef857e300a9c3c6d3270d57b624083a08da71b4c2db55eb8f4e4e4aaf4c06b028953de09594f7271d579e3108619090e17e2988c5970b324c42966c4712599578eaf188e9058225227e0cfc109b9579618f8424a5cb11e497255e385760b1c47355e1839a070c47455df83aa12c2aeec7710bc9029631f859b014903f607e83ecab2b08fcaca82b2a9d753ac8c8531b8c42186498d55db834a12faaecc32b00b5575e31086190be9575615f8a88aba7044c0c155d1a0d6423419d905eab035744ac08a1aaba30f2c1e18a30ab9f0af460055cd847e0592ae5c64105cd56ee17e95baab932a6460382c118b1571e15d8a8a81e703cc08c4279825209e2ae2c2bb1511570e2078364ab83141419a55bf863e10b2adec6210c3235342fa55bb85fe55acadcc0bb07751d56837905320e63f5480983a505421d52a38c10f28e156de1e28c84a9931904a6455b5816e016aad9c02700523b2aa65c641299543ee0ea81c9039e268a749ce931d4e437c19e90faab63139caa545578992155aad7c257202954cea9e95329f7713dc7dd55ad941e070c54c55ab98760f1461a45578996155aad4d2092405569e0a8814f184156961629054aad71354ab555a38a6e0e3aad0c5772405567e0078011018d56760298330ab374a64a8055998b36555aacbc9ad021e27b2acac1af0519564e00e8118aaef55dc341555b87ae556aac8c151034547d624b91f528fd54be31f952eab1f0c049d688baab1b52c42db558b8e6e1bc2ac4c12b0b365502ac3c6352b0b070cac1c1092add168e0e185a2ab030f1450b526182124982aaec46d2ab955fe4c086d9295555f638e86f0aaf70fd4204557983a60f1c258552b88d6)) (q (ReplayFast.packedGroup 6 0xf4a69ace2919ea34d46e58df1093a126cb3b8d351b9613a46f8849b24b6149c6a18501234e3772714cd352cfa372a1a8c35100fd0c5e24e849b062d34d669a8e289ac700d403d4d359ac634d40188df12cf238cc6f8849d09361bdc329967f1c7a0d4c1af967a9a1f033c6874e33acfe14a471e4371811a0dc26f8c3371be2372c1a3833919ea377470bc04f1b6d37c619b8d631a6a1274b3e8cf506960d040148e3d1bba38a4274850122fe003c1998d0f081e033c70b83f327be38cc1ca8e3f233a37c2b3ece3f279659f2b3bc34f2ced59fe2af8e3e9f830bec1838fc09ac738fc6b18dcb1c523504b3ec55f1c7959ee67a96779bba36b602283189b0315bc1f04d639a1e59dc67a8d63067238a49118ddc9ac759dc67a802f1c7e47e437b87270abe38f495682651b5a358c9ec8d80acef00bc24e84972cee033c1e987210df259e68fc8e3eacef0d2c1a38e3d1b96350471441538e4e023c10c81530ca159d624385fa86eb14bc1ba5673a58213249754bbf87a20f245df46c583ce1b12b38c4770cf1549e0fa9527014159be35c878cacdb072c034919a8a1b0164286566b91fa01ac4da566993c601a4496450d8a1a0cc2b33c06f00da231ab32c5a90845598e52a8069134959862be85790c61597e2d286310afa1092b2ec1c3038a2342b2dca1512ca01a458f56598ae615c4318565783a25852b2ac5c108ca179297cc113022a02f2949c63908d6170c97c84a89b1702cc9494d899b1636240e0565383aa5852b28c60d0b7146c608481432362102ab1ec2e9033e1bb4343936eac370c549be56198a8e0f242b252c583a24b12a21c1d1015e19142a383c9252150f62cd85b88f5b0c7c3d681b7077d4676a21919d28794b1696280d6ac2b166ca145509825654229b7c1cb26dd4a8e9519608ac0b190cb025613863e4df2b08c63d07a258143a787512c171e143bb85b10c1a159ab02c1d307a212c2afec1150315579e2848630abc3132c1c955d189e245fa89cc3f1227157265d2892d078624c25d2c3cf07922e92ae0c5172b1a5502990d321052156ee24190d6ab431524aa0557583a20b9aaa0c63d2c09548e96280d4a9ff074436954d58a0214825f1cbe321e931b61e48c6ca573145c28d8b4c930f531c174497f8ab617924a7c1a9036252bcae98115275525062a383c30acd04862e7898f0b9e53544ae89210ba2253c16885bd0c3e152446b897f126a04844c68497121a1464a91859b0b3a261c4a0829302722f7c8d48bdb2c31048631e86bf052624344a08519024125fe2e794d512ba235c31e89210a9217444a782d10b7a53fc95c897f130e166ca56497f8b9e17442e5861f0d7e25faa9fc63d0796582a4bfc8d7131a073c12a863d021a55bc4a08139235234ac3d3842512fe3d1a95cc5cf0c7a235ca7f8255124215242e8894f05a216f430f94ef121a1464a91859b130e535c95c898d084e25a40379534a57316f42e885cf1242152431e94ef129e0b4446b94ff121a1464a91859b130e04e412a861f039e54fc14887a7084a4ae44bfc3c5079625fc18f8968aa7f173c486851903e616dca93c78d0d72082aa6bc13926c6467c5ed94d6aa4718f4a4754ff834206543079540a9df095414c54e5853a46a2a6ac2df0465533e320932d83aa4cb493f4d7f9afe387a330c50106ae14921eec2f906e61c54330800d07ba1a82a1ac2bb14a118be17e862ea7bb2a5460282c118914d165298b1d05822c02546ca8d2b914cf6a93961120c60ce4836479788be1e5a906c1cb2bc1477613395a0a34309949064bff8b9e53fa5f4c5cf2a452f7e2d694ee97b71434a67457f826615fa38fc49d0e3d13f61e7934486bb121c99e40b9a86a0d7405c86210c320c442fc845d09fa2f7ca9f81dd0c4e4e8c01a93dd00fe52f400d804f2c2a41e4ae894fd29ca374c5f444fd8c42186427e8bdb0be92f7e05c835d2c9e188430c86270bea17e42c2843308ee10bc1f68db7009e53525edc5870a4d18b6b09950486bb02e45ed86210c3217d4316835d2a7e177c0648271211e3d247758fd1211a00b4270933e97b75904a9f86210c3217d41388585286a18b419b85df01920d8417e850509ba14b48478bff09c257f48d087a28c5f141426e462d8172037406d835f06b654fc2ef80c90c4218642fa85f90b0a18bcaf3847b2b8218b4b0d87559e9e42241fa90648c5f188430c85f50b0a08b4add9435017201dc06e91e101b60d541af835b2a7e01e40ee80c90c5e189c9ee827127ee0a2c3aa9575249247742164755a4ba186431085f908ba177c2a18bdf1ba62f6c23b963d0eaa586e5ff855f09c2586a5ffd06309ca59423aac75520fd2f6e5ef90fb17b62ffc599561b9dd23f3cb0d905aaca33bbc7e9961b20c557f67738fcb2bfa3d0a69fcd3f0609593e009801900fd593610686b30dd9592e52b8b0505722c42b24c63d024158f629b838a8d131ad43445637863e4d8ab11d23b08fe03caaffc1cd144d57060199544a15f0ce41a290aeab07051c95182e0a9c70134b1751ed8c42189c21281af08ad3a8604a844f02d52f8e89c83f51f2d155e2368467169502e605c91ed01724a94a9f80b903be08b47b2855729c6552c118862717c610bca7793050616560cae093dd25c23a84b0f922b1816453415c8bdeab8302e40ef822d1eca155ca71954b260a) (q (ReplayFast.packedGroup 6 0x1c8c30781950342181424b89ab03ee0b941bb831f07760efc17f8379070a289c64b88b90aea107620e84dc9173189c9c991ed084a2fc422581a72ade04040848183155d0dde1bb82e5086518be1a2834b19a90b961bb88b90c5e109c0fb92c726a6183c304819d032a068430282e50776103c5eb8d9708ba2ff439295630a2e466452b4725945627fc4d382c10a2e482ca8385b085cb0ddc45c862f03ee4d4c21392c70c1e182424a819d032a181439283bf082a2ffc5fe8c21198628ac4d382e5140d330e307819503421814ab18ab315162a4c15d94f10696532a610c2d70cf211243184bd388e22f4a5fecc67153a2854605847105822f4e5e992cc8e4b1c8c9a9830b0c1e06540d086050e4922e6317872303ee4d4c1bb842706164b1c30781950342181423b85d7097e069408d840f077e1c9645c8a9d2ac62852317c72303ee4d4c1bb842706164b1c317872508ee12fc0d2811b081e2ff2392c37703ee4b1c317872326a6109c185872517fe2ff65fe83be97ff10541d891b48e4b0ddc0fb92c70c5e4d4c2138bff0e4a196e39184952cb2196a5ffc72306162ff645c8c648e4b0b5c9148cca8c5f1c8c9a9842706160eec2eb840f17ae365c22e83e0861713b418543e1945231945588c9b17fe305a0fbc9ab06ee1c8c24c81f707c21abc1dd854d05fa103c18f862f17021c941cd8c92970313b426e47258e4656c45c084990e492e0628b860f093206540d086051b8216c470883470f160fd41f88ced0d1634bc7168141006612d451292d12a8918be2a687230932125c31784ed073632421f0c1f706ee1c8c3078499032a0684302849705fe0f84213831f197a28fc1df93f7083b13b4273836500ba53c21f0c2ff03ee26ac1bb87230932125cb4483e1081e0efc9fb84e7116e1c9463943e18e4607dc4d5968909320f8420e87258e4a2862521c4e70b111c9624c8c750c1e06540d086050e4926ae2a88329077d107645c83bf0652107245cc723076256c445bcdd9068a0cfc6d8465b89de162220ec41d068a157c6e1441d8e46107495b8dc0883b0ddc1df83e10e4612541a3841d256e384467683f507e234bc7168033096a59e48ba817f0231107695b8cce87c310cc1bb41f786ee1c8c30784990c0a125c2ba841d1702125c30281a1032a1264307872319e215d42bb856b092a126c4d588b711722904661965905ba0b6c16c8d39199a331c6628a4317062ff461081f701d60f8408582110cb5330e24c8497197a1c8c2ba83b12cf656c40d384bf19260e5495c8dd89357125c30281a1032a1264307872319e215d424a89ab0866290cb2c83b12cf656c40d384bf2812145c51283951bb1290e6619433199126ae24b86050342065424c860f19e2135c2198d0f144a133439184d30c1e126424a92d11356043c4f5858514860b9450682d70cf259641ca8527138a0ec428e8dd89a1f0404084860f093206540d086050b6a1e2c345814726de01746878f6511e5343e0ed92d122ba060a5c0c427063e32f49be939317022fec2da878123b21b648db8b4a883b0ddc3078499032a068430284970d5e0eec18f841d19e331cc50c8c750e4b50240848aa125a2318220ec4cd2a961c8c2ba85770ad610742af83450696370c9e78cf0883b126424d8ded1afa384407583e10e4a1c3c68743778e46126424d925b2d2e15ac2bb8575083a0ec46f38e0d1af203ac1f087250e1e0ddc6ad56978c4e54f49d9c72309de4fda92dd3b30e46126424a84970d5e0efcb55831f06525a2492d84e72d4a31cc25c93a3250a5a2c2409696ad4b5a946dd56978982126450c8c2d154255c463b525b85fe126426e837b24b64e8cb45568985fe13b4b44830aa7674eccb549696ad5759642ba96acad2f0efc19486af070a0bfc39184952d561374b4b96ad8ae206e421056ab85fe15d426e56a98e46388c273855f1c394eceb538723276615d4313953d27ed5a9e2778722ad4b0d1470e53b38c4e4ecc20e56978ba618c435785a52d2d1eb630c86170f595a6e26983292d355a8e9a98c8cad4306740ca849b186e2aac51182c726464a5c966569f82c6008ab4ec47d19055a6e9fb83b9077e0e140db966509b95a661bc8c8aa76718841d893b308415a5e1c284dcad2b06c41d9845a883b107c20e81b70c4e0efab49c48119115a462408c80ad1f0c842a883bead1b127424c8c80ad1731841e78974ad130dec26e568787720eec31395db836e109297dc5cf08b54aae23d8c8a97930ee41dd862117912f5e22984550c422f5a5ffc10917fd365e0b492fa97ff06740ca81a1058205ec95583471b2d175e32484772bb62ffa2e9c5d30bae13726eccdd9067237028ccc06f23315a1630781950c0a261ab41c0bb077d5a0601d917e86334fe418c567f893659f624b8c8aa333183c0ca81a10c0a4662b3dc62707621092b3cc41707660702b3bc34719d9564e0089592a4b7126424b8c90a33b0d5470b4e3f845a2f6a71ec02f06e21c2c1824377893a1264048853506ed38ce24e84990936125c658831f194938a632493a29be3192425c430d807a0c321a8c04f06a1377600c81189b97126424b847d090631ca6a1c01100f534d621384c086e3127424c83709a1f0dbc71c4cf5866e36da1b7c49d093214bc1b747238e4659fc71e47239c5233d46f8849d092e34d438287231a1e) (ReplayFast.packedGroup 6 0x1e0436c837703ee185424c81950342125c3088c53076a572a308c499092e0f3c118898c8baf0cac1f087890eee184430295f887c3183c30285b4876b4e1416382bb179a2b1460f914f2ac208d44c08bfa86ef0cac24d81f709320ddc3268c4b0a421c8c1f084e71c7214645a1437783ee1934324832b06161c8c3078499032a06843028377084e16d42c4878d09da139c37985d7141a30b4a78805d0769175e0ca860505d10dde0fb864d065612643d68377185a388c290c60f032a18142af898687c307dc324830b0b121c8a1bbc1f70c920c2c290872286570ddc1f0830b03ee1c8c24c864906561eb463a85218ae2162220cc1df09750cae0fb84990c920c2c39184b30b1213b41d08c92861707dc30e86190c2e1c8c24c84db0aee15d420c85d70c92193418584b3096e1c94317831f0656105c2c6852118ea33045208c55079e263cab89493158e57f49a7452183ee175c32487230aee106432687250c2e18642ba862f063e183c24c8195034218142da878b0d1614845068c2d281253c49b7810900ba25746f18a968e4b183c24c81950c0a126c65a8c4b196628fca17430b83ee175c326841906161c9251fc49909360b1c15d8abf229e306a443c5e9262a572a392c49b093232cc62585218c1e2ffa185c1f70bae192420c87230aea133426986190c2e18bc18f84210a42069c0db84bb0d5e117439296a5072a0c2a392c60f0c1212643028c7518ee16d470e87830abe57722ebc4190e4615d426d84cd03ee187430c86170932126c24b8cb10c5e0c7c63987250bae10840d781a7036e04cc51f86af06fa2f5c24a8e0d19ca4fbc8f9888697af126424b805d00d657ec4c645d7892e106424c81f70c2e18643918575093632c42eb862e8e4b125c20c84991921106639281f70c2a18643918575183a0de420c8457035e06c41df86170936125c64585d708411c960fb86150c321c8c2ba8c1d06f210649d690e108ae06c41df860f032a19243268725063e2f5c5598a9d15162a4c5588517057653225ebcbd7184228a4ab88c3c9843183c0ca86050b6a1e343798c21140e27f41704c218c1e06540d086052ac52f5e5158c9b18ce147459b441983ee1c8c30a86190aea30741bc841917ae59fa60ec3b92d2a1aba5ebd35303ee1c8c2f8864d083211e4392c49b2d42323a20cc1f70e4617c42ba84db099a134c30c86150c2e18bc18f96950d5e0e1c1bc8725233e10848b38bd708f21484391830b2d4a10625ebc723061617c424985750b1a045470688879b760fd469347258966175a317d5db077d175e18f84328ae31c8c27684e72d49147628e919883ef07dc3928bd7254a26ac0fb862f0e4a1c8c2b886210bae12fc0d288872656115c2ba93b2910f183c24c81950342181424d9563146d175e3928bd703ee126424d84772d2515c6b538bd70e4a07dc24c849b0ae219e4b3896928ae32f5c39281f70e46126424a849b183a312c44384770bae10741c284bf0ae213740d48509077d3076307862f17ff18142da878d0de606541744bd78e4a07dc24c849b17ae4b449638c8897af1c940fb89ab0e4a2f5c9a9862f03ee183c0ca81a10c0a126cab18a2297f314644e14bd78e4618bc2c6872503ee126424d8cb517ae312c51b958717f22ff614986be97af55c451b4b81986e323cab88a229357126424d8abf26a62aaa392c1f70e461c944d58b808ae715cc2ba90e09703126c24b84991962322c1bc8bd70aea16242768398935707dc24d8497093232c439189ab09da28e66458a1986f20e6a4d5c7230e4a07dc24d8497197212646588609033a065430285890aea322c1bc847d1b2e2b0460e82c117a628e2392c499092e126c0fb8cb10e464aac392496992d22b02392c499092e126c65885cf0e4925a60848a388e4b5a64a85857517ad196e3cf86f305cd18be0fb8cb703ee126424d96a3196510762e784770c6206ac25f43b3858e2f4a1bbc499093632ca0fbc49903ee06a405d837707660f848c8842718ea0f3c4c743e18932125c65e43b3892e12640fb8377076602ec4c6860f093206540d08605092e28fca78806916950ede27684e706ca0174a788a3e876707dc0d487232322109c25f83b3076e13b4185839509024f8cb4343b7876607dc0d49191084e0ddc05d83b707c2107419c808119b110760408cd487c30d1c1a08db0876f183c24c81950342181450c896929e201a459243b383ee06a48c884bf084e0ddc05d81bd0e46126424a83b707661054b2c86310bde1624276839b2d150ed631796771b810dde0fb80bb037a06a4391860f0c1212540ce8195034218141da9659083a0ddc8c892c7084e12fc23b830b08ba1624273865b077210548da83e117fa1c94ab183cf11d9196e391830b0766110c45b93930833319c5f28a15153a561c6324377876a07dc20e865b08320ee41c282ff0b5206f424a87232cb202ec1bb44198c3e1064b4a465b817606f40db84950c62196c18f849711733a5c631465b884a11341dc441d876a07dc0d892d7037a196a1dac62703ee06dc1db84250e4615d41da81b1083a4b5c2c484ed0735107631381f7036e0edc21287230aea0c04211854d0aa202ec30781950342181420e92c7084e56c45c088b7142a3194ab18a9c883b15342a883778e46183c0ca81a10c0a125c74b937905cb318c20e8a2683ef))))) (q (q (q (ReplayFast.packedGroup 6 0x31ae7108e2718d650846bb4c6b9a0e00bc6ac8e2718d6368c0b891fb1a4931aea0b8da298a713ac12a81f0985b135c1f64c2b8de21c741e48547015e4c1c1ce4c2189464cca60fc3c92c65307611282008837106c19a40d9817657ec96540d381a6064c06c4c1b8c7a1bb4b0586ee97ff0b4c094869a97f7289c1e28a2097af4a042008bcf8e521d325c8c0af18d92e062d3828f0522090c14e4b3b895e2d642204af38ba2168255ac31f2b71158e1e8856323f908de15f8236952f0a4c5ef4a818a9229c6321960507a2519a51fc44507cd28e68458f50945b03f49c94a1786b64d824d5c88100451fae3f58022931b14641064981828a22e60e6935a916f18ec3208c9a910f16b42174725839a585219fd0a521420cfc84f4611868a1842391caf300051b5627284e3228d18be28d85171669187601791f88c2334a4001460f89a2132c2914609a6c613a65ed8bde84830904144434f89d214041a785268c0b190409595432879179e9a781828ae336142b8826d1b9115c6a538d1b0ae235ac16c81ab0366179c6ca818319fe095c0b88a708bcf352c6ca45d7805a05c40514571a8423722290c2c1180512567c790ef07ea44c21f0c1cd03a223621bbcd231c5e342c2908dbf06ee00bc8fc86ff0cea0f8424a8521a7ca386a1bbc33706ee12ec6df451d83ce022c32844bb807a574225bc0171a8512560648dff093e12941d091db083b0f2464143e1a7f6357a1dbc3d116790ece5c8874886ef12946ff8dd106720d1c70f8dd7289633a212cc639150108de11b85c306ee1b5412c43778db21b7caf8430bac0a46ecb0442e582be076c23c818683ef11943bc41a188ce2f3a0cec73d0e650656abb81428237127408d81f709320c2c172849b193a109c6358ca7145e147459d411b86160b940fb860f093a06540d0860509360ddc23a811b084e3284516956328122ad408081db02be061a08dc2e506ee11d433c81f70c1e12740ca81a10c0a046c5048c47033a558c54a419d893a07dc172837708ea19e408d8c2b06160f8439192a5258e057c2b9861508ae162420784ed09ce22da08dc2e506ee11d4391811b254a15cc2c484ed0741046e0fb860f0c1212740ce81950342181408d841d076e2aec1d98a32876f0b941bb847503ee183c24e8195034218141db89a929e20d2c36943b783ee183c304849d033a06540d08605076628d416384711b4d0ece1d983b6883b31bc2eb8a9e82370b9418583e1092a19241bb91a5034a046c208931b08390f86217830a86ef0b9494381f70c1e12740ca81a10c0a0ddc55443b7aac632ba1bbca212ac63212185c2e50e460ddc1f0830b08ea0eda185c3b509da12ec0d293e306150ede17283e1096e0ed426081f70c1212740ce81950c0a0eda1f0c2e503ee182424e8499033a065430283e11902130462184810906179c654437785ca13040fb8609093a12640ce81950c0a0ddc62183e10a4232a42b884830bcf2adc1d98a2e8ae307dcb46452185ca07dc24e84992d210f8624e81f709320b942608c430c12065430290d709722adc3248ca707c232a21bbc2e5098207dc304849d033a065430283b50a4215c41d083768baf55c450b457185ca07dc304849d033a0654302847506ed148617284b703ee12742908475155114860fb849d05ca12dc1d08aa8896f11e486b43b786ee2aa21dac64908ee12e21bbcc35190e0ecc510430b88ae185425c411b88ee046a172c497093a07dc172830b15710cae0b3969e8617125c24e860f032a06843028cab2ac628c2172c1f7093a126424b8ca52d3a07dc24e84970c1e06540d08605146232ac0c58101281107de172830b0ae207dc1da87ad06ee0cac24b83b706f2318a1dbc2e5061615c41bb81f7076a1eb424b872309da0e6c631430b85ca07dc30b83b52a7a1eb41bb832b0616186424b969b076e13741c286af017622e21dbc1f706560c2c25b8722876b0cac18581f70e460ed41db84b7a5b617c42c443b789360ddcb3e43b586ee126c24b872309da28e419542e586ee0cac0fb86190c2a0b941bc83b9183a103c21642e58e4607dc1bb830b092e325c17285890c9630ecb42851916650b960fb86190936125c1bb8c8b076a103c19583b9070a1c8c64b88a10616183c0ca81a10c0a132427684e7116e0b921dac37703ee185c30c8433085a0c7c3174377865607dc1da84b3096e4d4c3268649061618543918609033a0654302858909da139c1db84270a420ddc45b840f275a175c64d8a29187a2b3c5e98ab08baf145c6e08e2d07e23842290c3b50e4607dc30a861d06160cac324864d096612dc90083b7084e162427384ed26a6183c24a81950c0a057cb3c88b718ca509c61443b7a6a60edc4d5815f21c24d240c343b789362e021dac32b26a607dc32686490c120654302849b076a0edc61b8c8f0a42117423c8aab058e221a290c609032a181424d90d715560f8616385210bce572a1dbc3b506564d4c24d8c8c876b1c8c18581f70c920cac2c4857126a61eb43268609033a065430283b521ae0dda1dac5710c1206740ca860508f20dde54e8c2918ce0ecc50a432b86560c2c0fb87230c1e12640ca81a10c0a126c24b837719620ed4639831f0b6a0edc3c685890de60ba43258c52876b0ddc19581f70932125c2eb83b5197e192c2908c52876b0cac1f0878d0de6) (ReplayFast.packedGroup 6 0x1ec62a385490f9a0f043dc43db82aa172416881d307a2376c45196050e961cec1e881d30932177c22f8b3b087e0f6c41c87b11eea16743ae85470a92229c1e088509eeb58143a887770e960f441788f750eba1594a3485990a5e3d8e28a91aa907358143ab874b03a60bf41808f631eea1d742ca842502461a6c05680af10713dd62a38549107321941e088389ec758143a581d30b3a1d742a385491ec60c2c3e44f6385fa0bfc1809687109d3c0645e82d111460bf41808f631142383444f87cb0f2e125c22f85c923fa3c0444e4f738b3a218a7b1cdc91ec6226a7b5c2fd0602166c2ce8e269ec7127445e82d111460bf418088a11c1a227c3cb845f078a172444e95011e034e4c3a58f8710c53b2e19c8f829d630bf417f83011ee63de41d28f6a9d4b04647c148a39b76228a74fc1cf296d220e1e288829d2b49e425647b78386072c3db484b85fa0c042cd884a9d270b149614e1d85fe0c043ae93b90b823872748c1d325113a3e28d83cb238535de17e83010b3616746bb48af893612644574dff815e02b46ff47e585fe0c043f24e518a3250f271cc2c124cd219617e830110ca4e4c45347c185fa0c043e04dd785fa0c0409581291bad38be31f82fd060216d46e2884b8b3a375a41cc2fd0602212c9c98850903b0bf4180883927262072448c2fd0602166c2ce88909c5b49fc4404e27915e4e4c4334c1fabba1d322b7c547183d03ae2b780ea9c4718ec9624e21859e0b543e488549c3b22d46cb88769c37151c2a48dff91560f0442a4d59815e02b46ff4d299022121c4504cf5a7da55d2661c0210036007c00a87d909061faa20fd4e9083d22560e3815102f51b3e2e0863b0bd119460da8630892b0bec18084951ab20fcc1fb90e6892b0bec1808f631f0a0fc47c5423d86020bec11e90e705fe436c267801503e2095424a82672146406c2b780eb1fc9125617d90f1047b0bfc24a911723f61942075c0eb054208f43679206892b0bec180889509ca450c8fd8494912b2254202801b19ea023401783050dfe19d404f80c9247122660ae82ae912b0c0444a8f1b1e4247ec1fa8eca912b0bec780482d9b2e12423f4c4c109191ebe09683d126391a8e21b8399113d194617f830122260fd47ba4525805e4fec2728d28880b0bec17e8e931c3657dc20292410ca21a8c26795f70a491a8e661882d040e388c7d546519c4639ea202c65105fa3a7cafb83012726225475884051c3639ec14988810fd222640e6864123711946afb8e211c3600ac3d782f105fa0c0470e8cc31c46420c8358eeb211e3f4427a808b281a1bdc32886a29c47133c8f8826d1bd93886afb882d099e0bec26a88990a4e14648764e1d899e149626a85249c37133c00a81f09c2313943a44e0d8a92151c6ffc84d0782226a6f6c2fb0602379e8788f9107ea44ca6ecc61f0be9375e43593931165374623d88889b930bf417f95b89b870bfc18092fa9b8302b46dfc1d301a936ee17d82ff073536c60e99373095d369e7fb83f51e65368e0e983d12535220617d82ff073622023e4c22d0f9136561e2929a9b0b11dc4444d7d85f60bfc243839e912f18f405783c90a8e146494847e58fe2365c3f2486d85fe0c044368d97112d35e617e8301025204ac6bbc869272622c26b5c89d17fe357e9c988628f831f049c987ce9ab706948e547b5a9761ed26a1d467095122f631e8643117926ae0ec82ee8f9308ac3e4489190064e4c406488b8c7a1464b36488985fe0c04a2448838a8e4c2a403cd43100d21ee97193470de9209e17d82ff072d1a6608786988f931f2441347e788f234ba3e4c3c11106151c3e483c9015e0bec17e92391112224431b8d5b0fce035c27e867b10f61dec9d78566911348e43e48d5b0782220c1e480af111226ac44547e783961f9a4d5c0210036007c00a89ab09020bec1808e8f1d4a0fc475448899abe22240e980d722d21d4422f91fc9abf0bfc18085cf08a611ec44043c18aaa0bf417f80c50781356e3e487e700d2209a6acc2fb060244bc87583f51f15350e3ec833700360bec00a87b700fa01ac6a18d4b1d2a0fd47294d4b87e60fc47264d4385f60c047288eb307ee3a42697c15f2655349e32581d91a4d17f606285fc9a4f526c6ef4d258b824a8431a873b2aa9348e0ac8113030d346e2388aae9a1f0aec9aa4b5996b21bd2685cf4d20c60fd48434d07847e0a7267fcf8307ea447a678c129272133b61e888f299d32c6c58582bb16a53396137829c8b0718542c14cd98886123266ac57507d90e2605f8388999f54b44df4ccd8b5a0a62665c64b2875332627782710b21331e0178304998b05c40014cc3a28209b4846448f8886123a660c031060932f617e8325026610841f284dc9973192424084b8996f086c5ed438987121aba65ac1c908c612ba659c487074132ae0e99520995316b4a8f4ca7888603f2650c3cf2b811d66a0a93d68e070c7cb4146a184da099c8d44651808a0be4329865107be4f521ecc04509ea0be401384e103ce022c29887590d421c0c32f83d927a9327627591f098eb59841f64c738aea110c1f643ab815e071c167849d2c1251ac37895910dde1ddc378871d0cf619140e896190a8e02bc27083ab01aa14bc04c854122f20dd2636c46d0f0d31aeaf591a8837b06f463592050ae106f671381ab036606e40de826d1b11)) (q (ReplayFast.packedGroup 6 0x226cb43889c8f9f136c267858905f60c04874843709b20bfc17e92210d460f5c24188a30f9e1f464568865115620043f647cf85fa0bfc1808dc92d0e1f3c1e888b08d47227c45484831b9222d41e887d089b310dc3fd84db099e162417d82ff060234bc87986a321d110de3fd84db099e162426c87ef10060bec18090f321d210dc40784712b1d200e26d84cf0b1205ec17d887910ea119487947ef89b6133c2c4817b05f60bf417f83011b2e2f24910887089b305ec17f830109b21f96416886e89b3136c267858905f60c0487484db099e16240bd82fb05fa0bfc180922109b212346cb887110ee37241e887c289b30bec26d84cf0b120bfc17e922102f6228c010801508ea1ff426c83d7101e046440187e489b30bec26d8021099e136426a8015101a04643f7880382123da23fec2fd05fe0c04201968710ca22b440595870fd91fee26d84cf0b120bec17f90dd09b6133c2c4817b05fe0c043fe911507e21fec401881d88fa365c437480389b6133c2c4830105fe44541f887fb05fa43e419c91170ffa200c241889f11260f5c213889c9007136c267858905fe0c0488a83f10ff60bec1cd848890031674ab247fd89b6133c2c48021002a0bfc180911507ea04647bb47fb85fe44623f9c63f09511fc617f91108547439488f83f51d4908f62ce85b483ef0bf41808873272621820d0c119249905ee45182a30b860b4417e8301047a05ec3f381a1113e12643f89393113a07dc37387b88fe30684151823d02f6228c3f3889f10c6167424c86350b860b44a6087811c1a1d723ecc1cb2add068611e82e702f7228c151863502f622440d0888105761f640e694cd298106860108015023205ec16f87c90ffa136c26781a10b12006c17d84d506021fc440182051e5607d43fd47f189b6133c0d085890fe20bec180829314711fc6151817b09b6133c0d0858900420bec00a8301023e200415f8a1c847b0a8c45182fd060236ec450823d27263dcc010801b003e0054ab287ea8f67170c0ea8d0e8f430bf41809393047b10b411e42a3834222940d0817b10260a8c45f82e78906209a151c1a111460b9c45d845f0546114e3a787851c5d0b9e0d0817b102634bc23e88a4854b0e6445242a3895a073c3fa417b89b6133c0d08589053e228c010801b05f61354180814f0fe6207422988bf0c7e0724940874b0e9a1d5c34986f305ce1e843e488570f66094c4358205054605ec0808f2b03ea2122151c2a505463f1a3d9c7f303421e843e488571102228c22988bf039218fc40e92810e961d5c37982e70b7a0bfc18085c91176116c0d881a50e9a1a4c363885f23b20a4c3f882a52396456c99888ac8f43228c0d087f308a622fc0e4863f103a4a043ab86f30f3f0ae496142e7839218fc24b884b05a21d742a488570f920ae41734453914606843cf87f308a618f43d0445385fe0c042de85c9117611d422947a191460b440d0879f0fe6207442582fd05fe0c043d088ad07824d4c42b9687115e22ec2a487b311651e8624e88a305a206843f9884b0a8e1e8434687f51bae168a40ec2ff06021174233846d117622fc9958453034a185425f47f385821fc60b684db099e06842c4802105f60054180811914391e7e0d0879f0b8622923cfc1a10f3e11c4452479f8342228c17e8301114a18d416085e90f261e7c8ec86f326461f24440884d04621f2c4198d591c1a47046af81a11146229444e8635093656620d0c8a303423614444845d0fe21fcc40e82311102071c15c92471aee1464a64481d8fe20684444845d0602458c6c2829f0462208a3f9c1a10602458c6e888088fe3068418091631ba21fc440446558caa01d23f8c01f0342374400a8dc30362052c6c282d11146008400d88a10f9618fc0e492531ab21d5c3f887eb092e0bf418091e31ad51fc617e82ff078e0eec44d47c18b361eceaa887788b8f18f428b91968343171c0d092a507b61ecc33c87c111011f3632094de8f83228c32080210036007c00a88090fd6119c15c94de8f6706841ed92a5101206842e388a30f661f2431e845d07b605542e4849905a2008400d801f002a0bf417f83011c1a21343dc86e70ef222749c996870fd6218c44d81c327e51ee631e82fd060238343b0859b0b3a1ed66af889c8f670ae422e81a107b6008400d801f002a4b24378869724d204243f545c78342227c1edc2fb05fe12041cb42f18eae1bcc93f41a19e0222f42ef82d111460bc40d087b3116a3dac24b83db11520f046e488530fa215240e983d12c0a2a043a5930b0a2614543ae85c50b8e46aa1edc4971ed60b4417e83010a8e0f141ed875d0b7a17142e387b5101e07240a792530eae49ac3e4885301661fc48f18bff1c4d1ed61e285470f66177c3da95df0ea21ddc0ea82f12616159c2898f628f6b121c2d0888087b71d2c9298d7d101d068645e82d111460bf418084990b920f6c6bb8e1b0ec21b9c3da8869272622c41eb81a08f6b126445e8e1b114635dc3ae86830f621fcc09485a2834306843d8cd29104d0f6e45e83db0f6237243da85470a92213c22f8dd30f911ed645e83db0f621ed41e285c909320b44451879708be12a43a5875d0b3a350c28c881c8f6b372416888a30f2e21942ce91f51afa202a3d8c5c909320b4445182fd05fe0c043cb87cf0f8216743d8875d0e961ed41e296870f99) (q (ReplayFast.packedGroup 6 0x2ec35747cf8c924c923e5c11b1aa50aae08d8d708553173c2d042138552084c15547c9823636723e1c15f08fa4ec2293c3530a4d1ee601793da8f6f07d428c94a88f6b07649a5427788ea19e2109c21304ed1ec60fa91c124e608323d0c5190acd1b1e05792c48d4711bc95f45ffac0617de95994628bdb07546ca41a183a219140d045eb83a258222b7c48322ad153e28c820489b711d41c944d983a215ba267c069028912562a78228890b190496243c18a320f02229c5ed0bfe17aa20fc61f0c2e356c15944058aaa568a1edd5b7192d0f060ea83c50753151c10243a7a87a367ca84430187ee0fd484242ff8c76518417142fd858a2aca17dc2071e550b9e29882a580561e8a151c46708e211b465f42619dea42e40b98f54840b191495a41f7a5c2060a0d0d2f52c11061e0e692a3291505ee31b82c90b821a6208bc647265901f623686c68043069c8e5401f859e0544a16401b8c724a0200ac30105fe05ec6cb81a10036061c0e788a30c7e01f400a8891003e513c256401582f6045c9bd82350ba20c0417f8d970036061c0e788a303ee0054ab0820510ce1bc422f87530959005603e84db0042133c00a82fd0602163c08e824f2c8a37b2102c17b02ba045c9bd85d1030e558443184871a4e38b20fbc63f0b3a04a4abf417b8342006c0c381cf114618fc03e811702f621bc40282051ba2121c43a845f095a1d3c34387850286040424a842d080608f40fb4205803605ec094812b03ed068645181870c7e006c03e82fb05fa0c04929874f0f0a49ec932812300ba1014219842d084a16549d785b8830f006c03e8117114238846bc8dd1116a061c3e981cb1bfe065403e88a10f62045a0cac4990329061e03e81171142374445a8499003635e4710817b10ee372490f88ab1022070c08481510d1e02cc1168854803f007c22f846d101d007e40884671169006e010801b003e00546dd87ea80fb045c010801b003e005403e83db0fd501f617e83010342045c324818700fa109c20f418785fa0c040d09393022e05ec45184cf260a21bc43181870b3a04a440481c30212050c34186d904f608d492e407d85fa0c040d09393022e01f4240848509b2218c3e587b71012126416981291ab20656084819480fb045c03e83db112501f600d801500fa081408b817b0042133c17d882710de1f2c0c3806b023209846a581091ca5081608b83db0409098601080150232201a0c3c5d10c9212149bd81db02ba17dc9bb8186840b068408b82fd05fe0c04952968704c1068608b83db254a0684102826191362024010801b003e00543f5811902123ac2102c11707b61364952880902a2068444e8d85115e228c010801b003e005417e82ff078256e41dd884d0f96029c16a81c50fd604aca0d41a1a2a2136208bc117040a204c0d084db099e162401080150fea04640848f82840b114c08b88bf05ce229208bc17b0d46081423882a5022e1364351820508e20b9c4074205822e1a8c0d084db099e16241304117822e228c31a83a7093a068426d84cf0b120bf418085c12caa1fc41028e050f260ea43ae859b0b3a1ed426d84cf0b120684232912709b6133c2c481a10d46008417d80150602120c15146a3822e228c31a8453074e12740d084db099e16240bd82fd05fe0c0443b8e211aee365c45a965521fe1e4c70e83a922210a9617f83011b2e1f9c4024261854a098426ac4272249098626c81a109b6133c2c4817b10da081401082fb002a0c0489390e5223e120c1fa81191d95081617e90fe822f228c31a8453074e12740d084db099e162417e82ff022e38846bb94c10f02444487f83a91c39045e351801b09aa1e843e48881040a1afc26d84cf0b1206843f8852f02f6008417d801505fa0c0487290ff223e47a47df83f503ca13ec7c1811d04c2095408b90348f431a8c0d084db099e162416f829b21011a8e35182fd06024e4c15246a385fa0c049c984530342136c267858902f60bfc43b88b11b2e549445a445388a6129c3d0445391460684229846b0fe61d3c3c286a30b3a5302351c2ff05f60e6c43144539146068418082ff02f621e46cb88bb08be114c3f944d982f60bfc180886f1b2e227a244c3d7086f102c0cb928e874f0e9c17d82ff0736068426d84cf0b1205ec17f830110de22944508d9708d6122489343a791460bf417f8301054a5a1c3fe889b03b6120c35142a58342136c267858900420bec00a830121ca447c1fa83f11f06449c08c84d90906454a0d0c2a5034236ec0bd82ff06021f920d0c2a5086e136c267858900420bec00a8301074e0fc40d043a780420054180913507ee04647c442a5886e1fec26d84cf0b120bf417f8301074e0a940ed84bf0c320ee435183a522020fc488246a382f6486c43842a5874e0bec17f82a5072e2282152c3a7054a34bc3fd84db099e16240bd88a305fa0bfc180846b220a44d41d286a32b720eec0d483d124361f0a351c7d107ae22a2152c2fb05fe0a921d3c16d09b236ec3fd811b09b6133c2c488a305fa0bfc18088a50912227c31a85c10d460f5c44e93932d0e218c44d82d30b3a0e9ca5646a38236228c17e82ff0602440470a83a511365a1c44e8cc30f721cdc9ce44d982f60bfc180881c886f05ec17f8301086e136440e84d9086e136c267858905f60bf417f8301244243a435183d70f9e) (ReplayFast.packedGroup 6 0x73c4664d699e123c1c19e8e469acb0fd478e4d5f8c62356e07b92249ab3425c1fb90668b4f16ac2d384dc9aaf174c22cc32b08b1355620a92708a7314e40dd433f867e42bc85d833b2155354eb188eee9a970d9420b836a9a8f175c26e4d178026345a6a1c0492a3534de69b88c7021e230269bc109021a238a699d21527f534be0d881b701fd34a604a81b488af0cac22b413b81ea04ea693c5e32259347e17a8d1887070e0c0114d19a7f614743374d17898a093a689c5390725114622886509a23446c8188ff9216e03ac8864d0fac9a0ba2684c5d308b13416428802307de340e1958381012d34060b0802299f70f2c40943cd879a045a67bc85101bd0bc617894ba99e3514c07e4ce79d16033c85f4ce380d2072c97f85ea8c8f043432382c32ab9008611f802099c311c490c445388e2114a66fc6350c0e16ca05ec0bd0451337602a8051036915360d891df22ba15341df4cd7878a23624a7c02b129d334612a920499872f7c1f54cbf803a047264fcf951f120fc47b44c958c7e02848ca8cf0992314642db4c7583b249da159c38f071a14e422b400180020aca59dc0011eb1219600088649137000444d4aad800231d24fec001267125f6000935e917f0004b0648b18002597a426c001292d18c600096608baf0004b2c457b8002463a2bcc00129391316000857a894b00049c140f7800203da251c00110990dde00091d485f3000491741c1800248ca0dfc00122e906ee0008630836b00040e041ad89a615e497582908003338417c8001037e06ec0d681b506ee48d464e8d8886ef0be44be4373898a0dca17cc37707ea0ddc01882f9094647e437f8675094a3594688808b0bae36ba252c37700620be425191f90dfe19d49188d571a0a022c2eb8da0894739049188e1285f30ddc45882f90946129419b833928b248d46ea48b1a46a37ea1bbc8b106ed22ee1e18c9e9163339ca4482f886ef0ddc71543dd815e21ca1bbcce711760ddc91882f9279e520401b84ed22fe0c4c9e583371c3e35fc69981e51a12000401688b11baa38946f48dfb008e14bc270808d074a0f72458c2f900ba52646f28df71c26219e68e83a5290a1c12311c0cf00e1186e1b184a18a02148a24fc4cd0a450be664a849f0942186c5568e1f13fa0be40d681b504da34ec6bf81831a0236644588cd68943186c55684a107ea338c9188cf6894327f44338623094212946ae8d4d0022135c1c948678c362ab470f89fd05f206b40da83f510ce09b49188d7f1a0a060c6d088b1840e05c452648678c36387c4588aad00620bcc66e945d03ca37cc45f940d011a4ac224fc1ad13fa127a311c1ad093f06d40c1849e8c37219c0d689fd036a060c136849f91760ddc311861b093e12846c8486789d627f40d681b5030622ec1bb86230c36127c2508cbf1b2118a6269858e85f3324417c923123ce360a17ccc951922219c6c18d751ad234f42778cd105f235fc31481bb03e60a44a778c9485f332544fe8c911a2600a407282f904aa48140f88d6d001e2cec67d8d6f02e201146a3851d0cde1ee2433c623036a0ad412a9205192a27f4861825509de219a64ac1bf037606b40da92351b11324612a8c9104ae325466191fb1a2d325669b8c951aa9330e55684e7046a06ec314829924a20a4265fc58f09a6472264acc9d1b25324691a8da49677128c2528a3f8a020cd24fecc9d1aa92646a3e8392929f033c1d948bd8a2e146c52f48ab91562a9a45dc8bb117a127c25082a3129e117c2328acc929f128424f82a3159211ac56248bf8946128407080e507d2386245ec45d28e522d62358990916722cc45a8c9091771174a3b48b588ca3262459c46b08be3252458c043008a3462457c4710bd122b623b92ae8bff14642ff48abab8a2a423ccc9fd13420aec4d1441f8f3a1b9c3cc873509110086149841f2b2a0a3430a802091532f6c9b148a789ce51d2452c5cf29a1228e33793da9143170423482fe913f190c2b3489d815a21ca43ac46910e91c3638691a68bb7193496842b380ae3a720b4c1690bb64eb41f582b2913721340c2489390c20612448c1d70309222606180229103067c0a3487983a64d5243bc57529e648aa43ac151251e539c991487387a2074c945487187925362384c709063521be2e785f490db1704230875d0e96006a435c0d701aa0114013808d00ea51b4051486980764f42433d3c128f5219628295e690c7166c22f83d7272e12b22a9c407033a10ea00ac0150aa5174e00a85d28657005419545e7802a179a430c015269d217e00a894e90bb005497c4857802a4bf242ac01527ed214e00a885c90a300549d5484f802a4e6a426c01523e5212e00a91ce909300548b24839802a459a011c0150045137600a84dc906704ac411482d8a32306a413c46f28d1208e0e695828fcb1f941cd46518366194240ec42d06d101f60e4807c8617075418548138c8e577a20dc509083520462be8a3e901f173ca9843e183aa0f82120c13104810e262a683888237046c68f480d823636d2405c11b19bd202608d8e00900f046c6fe48058236340a401c11b1c051ff608d8de08ff7046c6fa47f5823638223f9c11b1b9d1fc608d8df8817b005405e47ef85a646f23f6c1c32a911fae0e192cc8b7718d42dd47e78c7e4e620acc1592ba51f961d0847d07251f4e02e820e8fa3)))) (q (q (ReplayFast.packedGroup 6 0x4f72841c05d151a42143218dd32105458e8b18c3305922a42841d3092105466601a923f00f6012c024829b053a097c9908232a32f00b4a0b518f85b60a6a8bfc139272606d41f68447089e0e628bdc3a10736112468951798a3230c28bacc19187e0ae455951678a2e2d3a8b2cb2b161e0aec5815163858a0b0c553516196560b1c52a4c59980e0afc62c515d87ae21d286ec24702d5431e5308519159d431686390dd218942168428a8ca1bb157c85b4951932a0aec4a84fb99fd643747dc8d1d21b1456e4ab83c91869454e8a98995079232b28a9c3c507a22612882c033030205fc59d4ded9ba206d265dc59b29810b8e02e82e3106628ec2cd8b65163a294c6928b1696cb263428c86b50f12361251dcc4716ca315454d8a1101660b548824833962a313c28c914085c7017417186ed0dd21e148ec8a3b10664e3c5198d8b13b928ee37491d90de21a5c37686b300ba28ec4c68ded1b162b7251dcac319761fac51d4823982e326c61e8a290576208a842cdd321094546087810d134d0bf617e8b9514ee0b1c5dc42fd85fa30fc1648a9285fb0b0c17e5149959e2a6a89ad5ab13022fea897c32106f613727b9c1af1ee5446e1e88cd69e030f5c78051198c4e360a729ca2d0859108641c842106aa109207ac0f51ca535c68cf8355272535be6b7884a993f49346b88c9e9bcb189ca994aad8a720e2a228c451155909368b0857701f303e407a8de504993fde3d585170a322ba2317c62f1fed445629c8390a17342e487a4e158c96385229cc5370a7130b66168392a22723f41e88af0883b476c20e511188860fa2886c5311a653ff67fe8b1e9f1312047c492eaa20b04ac0ca5101965a0f244834c63a292318a5dfcbaf078a2ed2498cbbf12620f1449b50f983ae49da879c145039e559a66bccd711a543be46883d1144d22c649783d11769180e30188b0a1733e5c1fb91449aeb0b6c6ba4f13a1723c4c0b88f7ca1db08fcb1350eba44a379a874c47f0315439e5828b1105762cda86dc42d218746a4653939290af52fc6a288569487127c52145ab8b5616b42d3837b066942be236846b154d107620e8976a1473dec7888171216d318eb038c6289b7136c1d0449f89a6127a84fc3f12265421e15d8b08937326e415d89ca98030b1c6005085878a4f72841c799142541ce0d58182876f536c43883b6a06321541df501b920e0f445994ff7963e14646324d3f805e34fa7f3c44d088a0e627f2caa9078a2aba7dfc03726793eae2cd95529f2b146c28b8b1a9f230734b124f8988ea12cc2ee82f89f0f467c07e88a89f0b004c91b4f798a3225e27bbc519151d3dd691485192c951d0e3a1917b27d13dce0d38182929f0d1c4a74623868e188a457c2c9115d107e232841e9ed7073ca5a401f838e007a7b1c6352add3c760e68f1c9e03070c7804941879e56820d6c581035908f6320823c8bab19144a042478baa091a456c6491159229e13188a688370f2495e405780ae106a17cc1f305f133d60e28cf4832b070c0ca43ab87920eaa7acc1c32ac50ece01583b2803f126400f469985921a6278ec5492531054e0f381529e0304ac8d845ed8a8e17b2765c63d253934962338d248c23138c30846c585ee1b124a0c51b12813ac615f92929d4b16b4a6b44db89b60e6a6e4cdc9073537dea5e8df69c5f053c9b6484990920a3270ece2f1c3e374c70e4d7187e635c48744e9d87160e3426880170401394e07c81b4848f091c1584d179a2e07c2586caeb058a2cda530ca61268a0b1c15c8b0c94c32984a1a8a52848b09141574e2f944e38bc61d4e41aae22972717cc992ae22aba716d571193121be2fd886f091516ce31a85b29c572bc45a882c914b9389e15c8c0c97bb073c5034b61961e2d840fa8bdc9c4b296c1638b489c4329d45c982c717592ab607b8aac9c3f11ac2368ab2983f18e460f84ae9c3b30fc5038a930c724992610cc210375386e04a838c9c3318fcaaf92529c2b173c0dd4e1381fa06b41f64e0d825646e2704d2e12761184601786109c0b07cc0ff82f99a720be2701cca917b64e4a6bcc8651af122a64548ca89c033e941038e729bff2cac593846f14a937f60ef80de9aaf0c941938d569bf706bc04b88489bf331ac2164df785b6212401181b501f20a420dfc1bf023137d6236846b14c137ce5a989cb163a1c945a44db5963e36d45b348b19162599426e4351806e0d422d4c5a90a1d35be2d48d6e9bdb27045898833167137a659b8b11166a26fc59786352601379616c81b49593117c5644de19fce375e6eb834b068e418a6edc28f0522097c14e4dd79ce60d1473e4d07851e341c1484dd584aa16326e8c8490535373e26484d30b1137261c9844b0741370e04a832b072536ee7d7906f20e6347629a8091074a506468e4db583ea2f926d7cb0f022e2c9a6d2cb5124ae2c726d0c5ad02720a3c12f8ca89b3f26fc5998b3505e22c426cec799136136662d3828c9b2f169c1484d95820e1eaa65ed4a3197a15fa6c9c579239136463c2873e9b132c242e18b509b0b18f42dc4a6394c6266c08789cc837318ac0dc84229b07187c29d85a68c6318c49124d7f86fa1aba6bec1cf2a5d35e600083329aef33740fe4d758b4e06ea6b8c3f7193d308661085a909b935be192850e9adb0d241a190d890f3074c43c860728a122d622f88b49ad7) (ReplayFast.packedGroup 6 0x7c22dac63f0b69491e0ed84832435374614d8dd10521338e0958ce281df04740778188a48347cc45452399b2e0a6a5c5cb8b17260ae453a523787760ee4061962e9c4f48b4a2d84d31a1130364ed806915c1194681a82571f050ab6a29816507210a0e1408283055a19440da4c01a76e3004aea8aa698030b2415e8c0c915722ac7138c01053e0b044555235862a38d2919cc7d05922a9274dce9b069643d2918c08d076548be1e283d112b1488663d83c518dd2ace55982bf1515487e48283d1164d335e1e48c449463335c1e48a30a43307d4491521587620d9260cc2c9057a3062444c0bf1111452e5ca8a93057a300a544c2b715113a5e74b914aa40f44ac87283491d5d23be1e288eea40308c414e45a9a74e0a6a194c3290b5147d616a85490b3a18f4aa94ba9925a0f445d451f3830205fc0da51f1995246048cf4cbf802232fa8f6c42d23d332a48c09392a3cf18f4a588d84a3b7075c42f80dea3ab025c41c51cf81160eca8e5c2bb05fd470606786109847308c62b82b915950ab60da82ad05c546f61e48c48990332041e489749adf18846b751bb817a08ca8dcd58b2a1144e689c90f49a0b2bdc5958a551a0a26f284fd09f2279389e7138c329d6b3ad474d509fa13e43c262cc45f08d62f42612cc59058a0adc612508796a2421c58c51b5a8a603f415882af0afa53ca8ccc5192385465e0af8454959b2b342328ac4a31f01a44c0518181fa514c3d34ea181f63a828b1d2950261437686e83ee984323d41e48ab8849f187c313862b184103e607c824ea20f4df42c980c4a1b30a4c09845fd818a164c2fe4cf199e24602751c1390b5a11449c9472f98761cbc55743439d46441c86c834321e9116e2e9845aa2933b3c6b2cd651e0d431e1578a60a17311c452e4e1f883e595268dce1f1a363262851c63f0b61421642585f4a10711b46e9503b96222c7c59a89bf084e1c945974f8d82be17727c4cb19058a2d4278fcb1d022e2d42768d4f52139387609b8e1c9c5301ac4dd4e219206495c4874e1d81865762705d1631c4137ee48188df058e244a6accd591ea12c365868b109bef06dc6fd405784ce015a6f6c63f283937a65ef842c8a1f187c2874ddd838a23626edc1d3039223026cec7810b6126e64dc89ba9b17329c51c4d838a024d42501c3d721691e663cc8d9d14260ae45014acf959e45224c8c01913213416ac38b289a07077cb1a432d8a1a0cb263fc4ed27c52e06193805a88a311440da45a78af21372197c5a7051d0cb65ef832d065e142414740578516015c14440c58aaa03125b2c0e3047503160628228959338048314a3b837621942d74991802e05ac66e48a9801e3772443c5a7051520fe27184e5213120ce01580311c911ac67778e43040e3b4220cc0f504a50df603481cb112d0c462a4930a85c703d4128420990aa0ee20b3cb4f07a22442098d18f1a7a466406d80dd045a059c14d829d04be09ac45481312796127c1714131853646641168167053a097c45481ed04d6037406d8d3d006a04c4a5f964f1b6e35146e8804f06ee52f45c086270b4e360c8188209061a0b8a104c37f062104c68cc816706fa10649d1861704120a74135829b04be08b445480db1a7a36f409845ab94c2431c28c9148826300d41b08bdb1bb604c46fd91111bcd0df61049199053a09ac14d825f02ce34f46de803501ba01dc2f3822d1152036c02e836106fa38742fd80b91bce122c22187d086fb0cd426982e39ab6379a104c0352332037414e826b00ee179c14d825f1c2608b40b388a903da036c69e837d06a220fc44385ab2746106471486330c2e0e546fd81b51bb6052c0f982e300ba298410486b50dde26448a486b11065264686396091e3e40ec7c69003227e071c8cb4887853600d4a50968310aa3744a718b80907f0cac6818dec8b5707b411680db006a16ac2fd80b908ba0e546fd8d831bb607cc86290fb00ba20fc6e98a3b095a1d3c359820914a62c4c1e290a2907f588410486b50dde1e24b048c57189a18f472845ab891a0e741b6883f21910df601a80dd00ee08b445480db06c20e6c5ed85ab1bb637dc098837d066a134c6828de6862334f444384f10621221e6e4839b099626448f88de6907f2a348418823854611ac564477fabde30fa1f4c2b7058a30620b3c3e906b6059a1f4c29d04be0a6c6db88872979059e14e81ed04d6097c14d919d233208b406e80db1a7a00d402e807706be179c41f84271c26059c3249305017217d41df861f1096143c0f983e923711ac62cd8b6487d3592c914820916ca1ac42cd91d916e2362c63f4167806a0a6c14e825f233201dc709883f084e037413585e706be07b48ce822d01b634f40b380f70262382c50e8a61193e12447c48b81206246d20b3c03505360a7412f919900ee384c41f842701ba09ac2f3835f233a08b406d8d3d00ba008c1f48d0302ce1dfc04b8123210a287422190b91bd2146441151b9a1a246c68dd90bea10b42142218f75217142165309085236245268a48c090582316a1f4c3e9237228728ddc55f219d46e65308c9f092252848dad085147646c628c8be2947728ec6275085a18e2f8a709d5cd1a020aba41fd19901ba0a6c06d883f01ee35c4216483f80ee037401a80231c2620fc3bf4e13845a10b409c8e131ae1420e5469083210a374ca80819f26d2)) (q (ReplayFast.packedGroup 6 0x9c46108624a54f06f4000815b00454a260fb915983ae01e403b85e69bb3486421646258bf647cc8ac86249a8f139467940d581aa36fc82e46698c2e3762250c29d0cd20a6a0d5c4eb24b64a240c590e920e606ac94f86610a52148c24f835f09fe351a0d5d2a7094206aa953d28924be004c25092a6a0e706cc83952a79ee643a492d92a50a52148c24f84ff07da1094216861a83574a247b990e9254a07ac0d5826701fa097c29184ff084a10b484841aba4a2062c7b992f300b6499c2f381ab253e09cc2d48522a53f17c42f785790a45485e1509216a51347ec9318c9d2bae26ac089803924a246ec97c91fb24c617ec0c08113007233da92dc35d1b79169e2f885ef0bae169a6a3d50d24b5212e03589068bf318a42778d468be717ec2fc862909de212a206c63d0819172e9e4923b0b9617ca860c32d27250a0e14187b89f774f6c141c76f285503e614180f88f5b3eec3d642e3894a0b8a295c3cf0e6510e60a8929e854f1c5c20d4157983617aa074c751033e4aea047c63d0b36152405681cb05aa04ac24d95ad0a561bb437886e90d0e1cd40d1875d028e4e74047843901d20a9c02f806502ad1eb6213831f0f5a4a241df4733839601ac320963d2589066e2cd85c107ae4e7439987350e7a1d7c0cd928e9d97190c1e292a71d953eee18f86190c4e109ca7545d39f761d2a1ccc3790732430493b83070ba54bee321863d169d3a560e78e95028523e647c836aa5f314a419b92f5279603241188131211e3bac82f84e5005e331c37f867527f63f4210cc53104314bd61af8528a20708c40984fbb8e764bb25eecbdd2bfe30ea5eec1d517b93c2eaaf95169987330c6784eb7890e062a6eec9650792317227dc4fb1f76440a6b6c1b11bb9254e4a98d6d1e1531c62198eb697cf04a45f345838c2e160a634cc7118d14bc60eb8189022604544285033a2320a42733ce671cd240cc1a49018a5ab1834a6952cd9a320882964c32725914b2e26884da83ef075c0fb43318662109c19a51cd8c0e5302282c50523994b2641c95b485c70b8c1484fc3885a570c21944fb89ea13ec7e1450fabae143a6f5c49f25a9214642891f2954b37ac5528daea587174495fc6490be92e2e705922b15110cce4328332952322f40878ff695132e2c54882c315114ace9598a5ea2cf49546c24aa59f2a37ac8b348bd917a295428c8aa48c6306cc0d88630a57b145c2db4a2d945a46a2318c0f70c614ae6a298ccb09194ad62fd925d2c594aae2769680a0c341841808f4aa1eb1b5427090f48c63356cab986308c5313243145219849e109280ec6d521ea138487b4a91ab9e2a42736c5d92431399e80e8e6d068a399a80ec34b068e40722d7c4d109ae16bc29c4c79964e146463c4e1b8896386a8e7c4e5239d2fd61e18bf49bd737ac08b91789837145c60d5219848e13728bccf9522f137ae28c8deaa2cf045c8b346258c4a17d26f5c51b18f135ae343873525d237aca8443e187c235aa82ec3e12556072c4af4ddd836e03fc444477f838637721f4c3e90efd250e4a19219121d25164a2905d12494aae1f08d6b141d45160e5913f80d2083c89cc689028d42e6b2e8ddb155d41760fa89108a1f17d428790849f8b3c5c7c0817121793ae675c8fc5040e44fa66bc31f0411031e06383d119ad3f9e3038ef69ad7074c6b54f899fce0fba17dd62b05f62f8a191c0190645268ea3c89a29e370fcc82e4df59bea42e45a84c138b8617046094ef78c6a17920fdc1fb109d34067c48af082cb0abc0b28d009c2b385477b4bb5823a4f449554a3f976a11ac5dc48f9947e0d8a411c79900d223e2151c2a3104533ce6798cc69e1744e48a24d2f845234bc05e4edb864240c2747c093206138567708edb1e3603ac7854c5998b22f542328bcc8aa3190c74740c381864bc2194c5510651345e16b8e148427181c10947af8c861eba65ec4cd197905f60e2817c90db1264436470985ea1c22566c24b1a2d208e4118acca5672d342318b4e9aff0c8c6bf445188a21334916432386464a428eacddb095930860d781b723a923be61083d111dd4ac6827817702ea3b12477c8ef184133b6236845f19d9483e04593db241e085a957c86103113c4e18f836484c30984789504f9e82413c0b98ee4a55703b42124df99bd22f6c6fc5155a2aa419a94ec483031537de6fb828c9bb7073c6ed529b802e080a75fcbb9172a0aec5c6424f8c2e093a679c02f19e53ad61b0836b009e493a4d0ca5111ce01a44d0461b8c360daa4a9ceb51d7d15ee01c857a91f357ccaf18953057223e2949c3c9190d49de19085510771056e0ad8096a46f0f444ab4ce799ce3bf25d4d28b175136ce1de8bdb246d1abe42a86ae881b166c0958db30819098693b82609c4f3e0c88f83f3224d1146a2d815f1c4d09fea1c84d304fd104e209841108a1370e0d883bf1b854a4644483bea5170f3c1e5893688b70cac22d4d7f804622246bf52898352464293cc649255d26464c88200a40f42a4858833d1d153a6e9038e9b068a0d1c76040ef81de062a7bfcf611efe0d247274caf879232ba917c3c916dd18164ab89790c0a25ca063d22f12bd014e02980c6a4ef05d40bb8ec8a4e72174979526b8a32549a934ca7f07a2238a933c1d90bcd194632890be98332d4c5a7846f14bd2ace60c8ab2a4b70f9c6f3524d8022) (q (ReplayFast.packedGroup 6 0x15a47ba964b014205bc33981c3245218f430486c11b1a30a460182d10d9608b45b186250a9230dc2cd948d287918965ed950f0c49182619b806f0a52466c73e8c3717be08b45ed8fbf1a8905be914867305721824315945503e62f7c60840a1a45218f433981c317b205bc17486ed0f0a0282365c07322ea16f495f86248ad348a4339964b0ad20ae43208609066e01bc040898102e2390a2b4d64b00e645d42fd845d2452255c034888b02de30dc5ef81f3131a1adc3a991fd0ad230ea360c07322ea19a415b92f903da4944afd828e8c13302c03991750bf6117491486091296592c60186410ce6070c17486f10ea6222c1be91fd1822303c3d68c148c1308b47ba964b2452300c320867303862d7c17486ed0dd21b6c3c291d923a250f45ec8c110c12109c31246739562269c54981cd2c4a592a338c5c909321f02315c06f039a191428d8d0e856f452c3158a8b056e29da315c2b905862e32312cbdd0e5e01cc8ba886f0bf6117491484ad0e9e1e1431995d72c963dd46e98d85287a2a4c503860d186e4994a34806f12ae30a42fec7031d9630d22b4c0c92452592c7ba837d186a1eb46148529010214861e78eaa82df2f64914960f152502260f98bde810f04ac0e18467087204242b4407380e6571c5494073858e1482038c0711cbe440c7e64071819201c47cd8043010e02249028fe1005605bc7f8820700e6199c8b881f904ea0a647e6416f810e48147f080891fae03249318ed71e6205c47f984e50e463302044c337010e48147f08349067a3fc46c18fec810f3f341368ff480e33f5c76b85fd1fc203246a88d4f1fe613942f3822d1fe22f6c1a4940d1fda0ecc37b86ff008a13d404380890ca619d4038831d000604ac0b781710d1d184613580828bfb3f3469d8ff48bcf13ac92845cda5f20d5c9934583a5f20d5c0404541860a132605186fa86430b9c80a4007a3ca001c1d942e785ce39bc19084c90a8241149029021067a40ac191903c8a83132419082e71cde0d242a044c98642150482384c9193a411427082e71cde00ac3a486fb202e3b8c0518fc68993132480b4541a40a4082264cf3f208e3b8c0b884c920421394679808b1f8d132690283218992408481e904709760d641904527866e12ea264c26b1e7e405c7718171208e0b9c737903d09920d2419e9045064640aa264c4e50e921bfc33a944520690c8e27585010a4d0b9e82382e7064341142af903485cf4be48c9903c859b07f486c96728147022c8b786710ed64f5c05182c128550a0e14182c9058e2b9a141ca4d058a294a0ded3d905421b0437282cc835700c40178ece82ff496c0bf90651de200bc0b681ab0dfe19d43dc8fd4835706ac92d817f20ca20fc84c8305068a41fa0bfc28324b606ac83184e1037a05fc2ef816d1dce3f2c9e28fbb004e39ca141c1ab107e177c0b682831dde00bc7dd8fd2850706ac41f81bd02fe496c2ef93c50506390c6a982e71da90a0e2ef816d005e0a0c2a087a30eda0d2433987b91cb50a0e0b6852d2c8614c472d834919e602148fd90e91d6e0e420dec1ab24b606f484790f524b6417c77585df02da0a0c7e841ef811a46343b79328837b4a9421981ef251207bc952842d2bae10cc3819675064206f431985fb08ba26ac0808bdd210256ac1ed8bfb1ba655bc5f841efa54a06ac21684332bae59d492d81ef06450c96ad78f5086470d948408035083a0c8c03d4321a54a10cc21691bf2cea2f7c516831f1c7e0c920dec17f254a17d42e881bd064208b46fc909088432f7c5ed8c6a86434a940de85f50ba259d40bf9091086610b463581ef863e0c920dec5f5037a4a944d5967524b605fc0eb81c12bae06ac3349091086610b4381822d019205b493a8d6f03de0c849e88421210258fc56486b10c22426a190d1590641070665f9248837b46fcb3a89ab24b606ac95285f50b9a575c8488433085a06f42648233038217f4192c41d210107063c8929b072106f62fa90851ade0c9491f836483031b2c8ff417f830205fc0de925b02da40348478f49209a417c0188eeb282e3f420c0c18102fe06f413985ef0be206ac92d92a5086610b48d485e70b06164c0e083648bcf05fc8394583a54a0604216817f037a09cc2f785f103d6160c00a81bb082234ba2c1c9ab254a10b4219817f03d60c848ac8232864308cc0eb92492592179a0dec18108fe03f4133817f24b628e20c0c18b02ff05fc13885fa82ff04540de84d72c4606040bf8487022606ac4d5925b254a05b41908433085a160c67b8d4b04e208cc42e86248b0701742c184a30c5610822c1c337099613440808085071209c48428633226a416c77491eb19e50c861389090837b06040bf8487022604540d5925b254a05b495d8c21064206f4a5f84a28643308423f848724b606ac1b0910507160c7c19081ed04e20994a2d84dd0b064212882c16d254a06ac92d81150226121c0c092bb18420d8402792a702fe4412953c85f1ac5441608a8113254d30860b692a50356496c08a8113090e060495d843306aa308423f848707220e2c04983bf04e2575a610c1ab24b6121c952842d086605b408a811303024aec444910510be3082882c41d2209222644492cea20b361c88252bb99ee4aec219842d066e0d94193831f00461074042905b1dd220fc67952bb86d63a5c83c4c21822a) (ReplayFast.packedGroup 6 0x8ac8b1823105d60bb4122833706b601ec25b8f851676143c63480c302b6109c3188be31e5630846359101245e07d41e4851917ed31ae8a4901d21ca4004635940082b71074a20815a98d73f1485f81710509056e0c5826102b531a62a682ad02d63a842258c9e98433de4483404f806a013c70b804700f523aeb3188ea94a3086c0ff494f8116253c7c0434b9efe0d2c73147919eee29421a5cf7f06961e4203fc07f008e358a60ec3370a513056136826b0b89303e8a4849f07d9300e8be861a97eb0ddc6db45af87360b5c26084db084e16ba281cbdb0a060d925f3d1d90db247425ecc549044508360fa820c8f4318f43d04baba40a0d921b9c04506e52d8e23f80fc92fb135c65e443988ce10e206cc04701b10b36235897c80a3014460e4245809a0b320b0c16104892d7e82e83e1894e0f823bfc1c90efd21b697c80808f5f074c3d7460381f643720dcc1b90c05176631c886c855b17641564aad8b82118421d43e987d23afa545c47d0f69261e24085fa86a3378cb4183510741067621f819d273925f60e7801a8c270b4c31a859d0c2503a6074938a917700ec8b648ad87223a3c1c548878c7a18dc63e485d838607140e388cc90734ac48278eed02e23d2a3e0c04700fd0b6e0238432835b1f049104037808e318c41c916301ba036c116964f10ba0b6c09c8bdf065a43046a281ad006e45fa42ec047046253f4ac081cd00ba21741e58bf502524bfcb04485d808e08c4a7e9581039a0174ad686ed0d0e2f9c0a3483980ba011cac08839046253f40e692e90d0e1bb4ad6483998d20f2c45d47c187860f2c65647919caa0d14726476f938627144e5899922ba26ea3b6ca1b07a2233a06ac1d326060352385c3d1185d17361e5921e8b8b3e642e28f691f0613942e6870b1cb21d2437f86751d9e47dc79c40078692138c00345c58b8a1c2c72c45c58b8a3e621b9c08d004e033c1b994c28b8b3b3c7a892050b8a462c79c82a124223e0a397c255053917361a383451cb217347cb470b8b9a3e5c7cc855f1f051b960d585408b9b4f2c7b48f9909ca3e0c01a85cd1ede0ce476781ab1ebe150479c46cb808a4fc49ea46c1836206a40c246a7a54a16321b9d1870ca601141d28373063519c641c9218851749c41454289a0fe36ec7ea4135826a0a22312d155212d18463858e1085b30b641574609a4a2183c44345fd9da241522e2d2051a76097c190457b840e1a9c0fc42398b8a08e45d542d985b206940d8815d0af51316132948287bf406c6bf83b681cb03949f842859e4e06fe2af8f1882b7295c5588a9914ce2a1408ec63d2a4d011e881804681f30b5c06e80db12f9027e26280f8808f027c1ad8047211d03d6045802d01c605c428e9402808f027c1ad804725f2403477580c901ea157c7e99051054244340168f4d23f606fa07ad04b1f9e0a84886802d1e8e47ec840409fa5f2027c777811d1dd1027e97c83370192027c0ad905b20ca157c831409f811601e67e78077813e3f4a023c0dd01b601dc03c92f901920cdc023835506a20a14042802301ea33f40458d48850b3bac82f815b907e2e7a023d2f9008e33e484d4047866e032497c80db01ba056c1ef8047023b157c7784047866e032497c80db01ba056c1ef8047013f157c7ea4047866e032497c80db01ba056c1ef80790116157c8378d8f1f5e0bd402380f5050a027c68c866f0ca6469c201811d1e9e03941f59088823b099408e4285805e00b483282851e9d0f7e83f8fa720d2361c774907d1f9e13840f284f705ea011c04585310bfa027c68c866f0ca61a948d3856b07be100c6ad90768bfb00bc016905b1e8e0a16132920482b708b4b39815b06b641e40ad835b211e4be42af908c837f157c84d415b81ba08b49de807925d6142c03b884f2b9a036c11893bf25f206fc142815b073601cc290d14d209506fe97c80dd045a2f6c1b093bd00f24bac2858077109e4efc29091e101b60efc6fb81bf04e610b46e78649115a4c1455641bf81ba08b497592f917b60d8403b91e100f24ef42858df7109e4efc29080db077e10b40df92af08f2120c74e428581ea0a1469480228ad304240868a4c8a4354a451642b785a219c2147d1eb1e3233cc872416f84360802052d2f324ce3dcc02d40738ce6029415c8073140d029603989fe814319044c34073a45218f405080a500e61bb2052c67303860ba2039d64b014219cc15c86870f0a01cc4a58109099d01ce03991752c9648a405080a502de1cbc3248673057218f49d18f75084e50f4608416f8ce60ae431e82b700e645d40b7894b01720f04b298c0f0e0630420b7c069130205d46e940a58ce6028415c92292c96302c31e806f02122602050c0a10262592c3398f75014a30a4294806f0212184472a40a580e645d415b816f01723dd4914863d2c9619cc0e1828f0e5e02942fe8c36814b0e9c05283152d0656aa147c67300e645d432487cf274630e42138c370b363c020b7d2290c7a592c339895700d2222c1be8c37186a05bc3d692650e5d05beb2580a112ae01a47ba8131185214a429040a1a45218f433980a12b0a2f64b2586732452070cb12867300e645d415b81090b0e48a40e18f750c7a502c61b91a917be52449288f4c814348a433981c300e645d433485690c7a592c7ba80a102de18245ef828f186e466c02e95fa8c13)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c210acedd1e120a842989405042a08ec10d81f504ea15b4769444581c63c1c0b881110cfe1c9c9ec8fea863309b48a1824704da0c641a39124863309b460a809d048e07a4014900506320f9e37b91f886331c9c9ec8f2083d309b477e826d059642a41238319219e07a4a06431984da434416590a909ca091c18c8efd0e9207a637f867503d10c6613682cb007e481c19190c8859700f40069184813b097c1368320801b305412f826d0642091c0148319001a42a487b805b9e0e05c4165400d84da305402d82470632407404e833719821bfc33a800d1dfa07a61f390be801b09541368c1500b6097c19081e901c6091c18c901d013a0cdc66086ff088a19d41798029037e05c4006808b2012511420941bf837e3ca2222c675219e3c9c0b8944522550c6613683191e5209b418c912d182a09b418c90d1048e097c190809d019e450c1a6910905ea011407a900886333054136805b063211140b88f2704da06fa222c05b04da46c218cc26d06323bf460a82470052097c19080e3013a00fc67390c9069a42c417a80451a323f7a18ccc15048e00a412f826d0642016c222855f06323c9a222c26d182a091c014825f0642104e78c94172001091e136803f1d863a2c12f8321182a391c01681710825027601f826d013a091c723826d007e3b0c7458c1504be0c840168413a82e399218cd417200d091e25d824704da43dc8548c150052097c190809d1e0e0b2ea0b8fea848f016c13686d5182a0c0c01f8e9b19821bfc33a8247217e3a2c7ef91f71df9091e60a826d00b61b54181803f1d36330437f86750dee194c1fa824705963b0c8a1913b06324424a1b93d48633103c21742cb86063054136805b0daa00fc74d8cc10dfe19d41238c1504be09b41908cc10dee1c9c2af8f1927b24002123c09d00b600fc1368ec12256511479340918542024410c409d897602741368c15007e016c12382cb0632104c0b8855f1e51104e80e8efd068a330437f867507cf47dc7ef43199d1605c472342cba17e05c478c4247a19e05c47934175848e05d40b88f22848f3bec0b990ca813b09b4783826d182a05c4854400d8d0219d4088809d0019091604c805f001906ce9ca8b2a832701a450d415b819e1c8a02dc05b0a020296275852280b7016c0ad80a509d600fc60a825f04da09ac12a93e5032619a42fd8eb7130e11ec91583950c1e127c928950d07ce09140c181b30a1e05c470a4245aa1a0f9c01f825f04da095475d8d11019e38520d9c8e711e623dc47a879711e1064e275803f04be183c9288193030708c40c1419389d6148c27f80a5048a0e5424f820924a2590401f941327ca016c0ad803d182a097c13581b304aa130405382ed0fd215e42228192848b097c02d80a5055e00fca0993e509d63054136839d048a0bb429185790bba113467c424589d64944052803f0c1e00f4275825f0a46590427f8183036746ec00e8dd0830757ec91c405b814a12ec01f80a527ca06bc0ad84eb182a097c12a818325c206cc0d881af034a00f4275860f093e59049288fc12062356c02d88611b86064e122850e83074f94260852324a216a20adc527014904ce4088de682431394372411d845208ca053c1d90305029601f852918060e6c1b683a108ba091c18c829305ae0b2c27592512c82148c0ad8511182a09b413581eb0462029417582ed045615e422485dd085a047405381b5082604cc0c985bd0a2258ac6078f2b0196250c4a28121095a18fc5ac85ae823b180c371877f023a190c940844f0e96236c46288c317ce232208ec9f913b6291408e89c6889f113c1e88171217d1b8e46089ad1502266a301c1090c06072c0e788f48c07492c31e85af0c0604a42ce913f24b22972301ca6515022a1a2d7c8e111ca549c46f444f87a2190c6d843198a5213ac928803f053636842168c028597056c12f82ae848f056c275825f05960b5c0f0864d0a4646942bc83a108ea091a165c15b09d600fc12f860f0a4659042948363074257b42598475053635d4123c2af0bb9056e0ad8095073506e6316860d24b1056e275815b09a6148a0adc4eb036240c43078dc881d718f4935407b809e0d8201fc26b04da097c0ad813103da08c425b8f85006a0b5c1758b3b195a01ec024803f01020cdc91f804f05da0b7c86c8c1504aa03ac97a835b07420e6c22581b9091a05ac2d78247206106e61cd83a1203a05b4968842d080606e461690d3074615ac19081e901c6113c16582a11fd63fbc018831885971b8c165444fa19e42c48688fdf09ea14c438441b9a03a00d43388f2b17c614b427b8321143a06e488f855f227506e61fa956905423faa075c1ed046212dc7c2803505ae2cec03d8049009e09540dc8a8b0316113c6f3839521920c84899900501d6445a227c8bf21a61694a9941b9896e3e14656803500f6012c0278255037232f41ce8cf9089e180a67cd13d07e644ca65ec4c1072a1fa46a184472192091670a82451a2132b675b92b48c0705ac30196651cd931ae77f817121412fde0e394248c6343c41fb913c8a1f3ecc85b90b31fb63474856424582e223ba0adcdbd02b506e686490f10062450c79090052bea0c820add103026207b40ad803504da09ac1768081009e01ec7c283610096127c30781b921d5056e0f690d9006a305412f826d04d64bd48ce813105ae) (ReplayFast.packedGroup 6 0xcdc7c281af0362111c2d78e1b0492027c173923f05320a4430f82b1045240cc69e84df0ca2400433490e51e322e345aa821105ae33ca124c22702620bac0d7808101f2111c14c862706b60bb425b858b1f0a16bc148824904a2133413a424998ea514c12495bd09210b9e0038131010203e422382eb05da3e1425b835b25ea162c2d78e1b0362109c2bd809f0532052c22e8355066e34f46b1923f17c652f4610861f0cd24a4c15882d7153228741738fb90b8a0b9412b83f51902304c3d58bb1033a27922d7c007036211d49688dc922f60e6c0b58537013e0ac2223c08106b612dc2238dc9099609d2223c13105d60bb4040835b0b160a642d7842d0916111c6b845af8362057c2d4c00706aa10b47298ea31952089e11394e28b17017433c818b0742107413088ed15622aa46f68aae81f304c400680f9085115ee0038d5e8ae30de423e839c8adb327c9b58e9a8a3b09a4389450f98f22cac287851d120a130c0e98571160611ac2b684aa8ae315c463c851d120a074c2878b2b0c86545c5948c790e9a1dc43a591d90b8624140e984c3092e15ec9058c1f057e156457493b90b3616745918af7152e07cc11584f915b115ee22e84610f6a2c922b8c51d098624142878b2b18f2190c45e8dff263e1d343b8856d1606170c16085e88adb20ac414822b0f5e2b6228ec2310a1f2cac63c8b0f0a1e4d0c45e851d02ba045c00381d72c72374c6f1845d2c9e52fc44d451d961e2cac3d98b028a1f2c3c63c84c316520bc44de44ff87ee1712279c1cb2625130e90f85cd079e243a227c1cd269907ee28581fa889b095c2e24445a2f23e545874413940e01a458843ef8b3a0fb48ca8d8487db070ca814323839e070c557431baa7e145c1e592d48633071c50342f78b0a161c26e42dd879e0f0c4b842d782da020c15682cb8b1a1712156c16d021245444f24295a25e1aba142c5751a9909fe006827284eb0034960426b84d63d4c7a08c15240909ae7ae826b1eb6157c7aa426b84d6392c97a8f5684d709ac7ae84e51d8e1d2437f86751eaa47dc797426d801a0a62135c3471ea9097e4f882c71339092e01d83a0848f072c951936e847713dc2bd42159332043c4da41e59172522a003c1e50976001a0f4c2f7011a521a0f2d413008e507a0c1c85d241a268a0adc59d0b69001e0ad857105e634e40f2818303d2001c6d48e3719d613940158043284234346b08d7b0116505c051816d02e2196469680e1007209c408f400783d215c49e38cfd1a72334ca0f80c9000d07a60c1815b0ae247eca108d3d03d235846868da91c6e34b46bd802f2be907a667e802f1a9207a46d5855f1b3507a66b38d8f2bea34520c1c15b282607a40c18d8e83d338ec2af8e06837f05b46794007840e001a0adc2dd05ae056c119418385ae04c20bac0e30221056e97c91d6824317bc2f882f881cb103ca084091809a36e4023924e80b70034902403f801a3574009947a804b003490280e521ee003490280e51fd23274048818b214e3c142b892ad1d32048402d925f004a13ac9289201007e3edc80f804301c6095c52687ff11c61474034867f02210246072800d240a15c404880e5001a481487b40e5801a4ab40728ec301ca0034956812107ee3af4677809081cb056c191800d24be003c009817504fe3ef412582f302420094275803f240203d411582ed05d63074291849f2c822b3442691e909e6027ca2983ef2b3e0e8c7949109201244ec18d81e7011603920bac529093e35342758523001a497c14e84ff2c82127c090801302ea345c1f683f5227505d62758523001a4ab4a09925f24a20a741768579093e480402d8011240a32740ba8299274e06bc0db82af1db645ec53b88ed1566339a0bac0a718ea3e320adc00d1bd6450a01fc00d24be004c01f947b114e4804b0b8af3243a06c408e4121801a3274766920500b6497c0128013255a171479b808b1eba0484261815b24264fac361415b853e0a84a3d8f3c82433b3472b894f1ecd016e0068c9d255a016c72b8ecd0242033c7c04121993a016c79b8c9d00b600347668f5d02ee3e4c90292ad1cae497c01281211eda0c8c7c7412181163d747b38d31067a0ecc2618d330b8a0a8401f8f3c81eb003414e409dacb601b403788d080b7016c0068175052a0246275929f0b15016e86881711e5100fe45385f10bde364a014c2d30b3a523a006c1e9182a091c006826d005200fc6de91471e5205c487b91c1225900fe60a81e904da00a4794823b048e027400693e1064643dc88482f3008a4024a2380f480530b2c0f48c15048e00a404e826d00b609b40f48c15048e00a404e803f02e2104c1a3815b23f100fe01f825f001a09b460a809d01c6091c11d818304aa00a40f482ad1e323b741a391f905420a1437b86ff12962c1419187270d9a19b40348214807f09b416581e9182a091c014809d04aa06fc01f84451e0e0424a0b403f859608ec0f48247013a00fc136826b01223a6c1a3833d064643fa048c121012106fe76e90011fd63fd4067834709ca48c20c1c00d1b7a09b40c181e9182a09d40b881be84eb09b460a809d048e07a40648183007e09d480e8319037f06fc79343198192000c33a86ff1d361d2213ac0291e0e05c490b8fea830700fc12f84eb0c1e49440c140919e1a384435d80908477003413683191b7a)) (q (ReplayFast.packedGroup 6 0x1c567a78f411d8a3cb42a0c4e50a8119ce0ec92e68c5709542c6844f8106171213ec497292907d60fa84f90c1a09f219ac7150e8e2692145d1a9066a1424145432382565452175c5ef0be206ea117cab114ae08bc55582eb11da222c4d342eb956208bc555859b14ae2a646c2878d0de60bac1188a9285d756b44d3422f95620bac54e851706462a4c4d3822f150a16b409c8a570a5201bc31581f317be341c09886731d0d0c8e3b082eb153a2ac44d383cf257a1e2c345867b14ae4dbc0cf9318845f0bac4d38ab10b3a2a7428b85c71b0a23b43c686f32b5a2a4c1178a9d1562167428b8d850f021b648ec91d114ad0bae4d38323155e0bac4768ab10d36295a191cd3505d62ac454994790c82269c17486ed0d0e0c8c3b1950f089e2a123b1c04f05d62a4c5588641064651e417486ed0d66295c3b18511041d1d8e2138dbd06d50c8e17589a711da01a452b42eb934e1d8c17586190e061d9c7f242eb94ae0bac55889a7064608c4b128a928ec72ac44d387b30f922abca5d874f0f0a295c3b187a08f93269c3b3c2eb0c9a1d9c54947b3934e2ac43bd877d0ea61bcca5d8aaf05d61934ad68a92845f08bc5334767839a2ac4b0486ed0f0a324452b47638c1a2a646c28ab08ec308c4476475f87d62f7c8d9475d94b2237c52e81d311051d1e084810f13c51c56084810d14e91c465898b3f13821c9459c470f8092012c3014569ab36227a159d1df056508562b482148e131904384470785263a92382c2f305ea435236ec8f7132e21d44c7469f8cde4f9a34ec0fd10ed1a6e1e8863f00d24e2c0cf937089371a4c24d468f820e0b0c13545cd882a173217cc2f90401098e27782628c2745acb0242638aee163c131817e81f703ec309402981f600a20cdc0fb0335198e07d868e8cbb03ec8c4463181f62ffa2c5c0fb291d15fe07d86dc8ae703ec3f7452781f6555a28ec0fb2771127607d875e893703ec34e449981f61a7a0d1c0fb0345125e07d866288e703ec34d43f381f61d8a1b8c0fb0ec10dbe07d875c862f16142c38854855741ec84a855f212505ce9528432823f43c431884ff1f15046e8578c7b08e22a8a07dc0fb023647ec3fa40fb823e03ec1fb880681f71fc440182ab10120c5c3f987f502e61fec402811f09ca15d4181849b092e039420780fb280e20443fe839b1c7a322c19b84b3096a162a18bc805023e00bc19d87b285571fd40b987fb100a047c40184e5005e139c9f185df0f9205c47dd87ca82e70fd408fc80d0a4e047c402880d02360aac18b8805100e05cc1b787f509da48f21b7c7f509da127424c849b092e0dbc184837115722b1456083791aae2f221b8c8070fea13b403c93e307e61fea1b7c49d0932125c54f8aa326a62a8218bcdbd0976046c24e8497062e0dbc55c81710f910dbe1ca87f509da0dbc18f83b92d0e15d442a436f8236126c24b8968862f126424d8475062e1eb455f8109146d0c5e24e8499156e042451742ab831636f43fa84ed093a126424d84971b960e5423e8483061232946588e33111215fc66b411f900a1fd4155880d293e202c08f87f504e2020c3fa92ab069a435c92d8e330ae6332208fc0270fea00ec276831310061ff41b787150e2219d432e8271287e047a155c7f30fea20343b3847310120dc418b411f80761fd424c849b1176147408f87fb055603846c044738fea1d9c9e5880b0fd20dc638387050e8e1c3c1b888030ffa0e5440387c90932125c0bb85e308e51fa624e849b1b591ece8fc91ad062d084e2a480ad0a7a14fc24b928d10e647f4013874b23b21b7c8ff8bd90eb24f6c02193b90cde054c1094071811602340384791861a3a32391c5eb2afa38d2389c027282d1c260e895228dcb1afc11946e389a648ea366cd1714591b0e28c87a10c1a361225bc2bd1c5d0bae21393a280f319242408079096e12ea03cd3a9130e4c14952848128ae1924175827104ce12e49e7800d107208cc10d86c300f21b34150904b1ce23b94b1d90528d9b4044805855f20251b0e3c889a11cf90bae24089870c920bac2c7961705cd16a63d589b515ce1c945774373a10241d41b99070896f0d6425c43bb99f21712175c48109da17ea0bdc10704d503e658d8117169d027e0068131046203e409882ed05d602047c284b706aa0d6c04f817b07420b8c2c68c9f1ac646041088c6901850b8e9a096170772345c2d742278a9a029a0bdc13105d605ec01a84de82f704c4175808106aa027c0d781b1077e189c113817b04ea1334171829882f7027c040835503620eec09882ed077e189c25b844b0b5e089c0d7814b05d64bd41ad80f9053216a4148945701fa16345f186c30a321eac4d78a4111b629240e2817a8d8714643d595190b89001e0038bf48833001c20c46bb800e544a2fcc0070bf1169e00385a685c7001c17146af800e4a7a33fc00725e10cce00383328cdb001c4284651800e2642301c0072481177600391f28baf001c6c945cd800e28ea2d7c007222914e600385388b17001c6bc457b800e35da2bcc00719b90006003800089bf001c59d44a3800e2192248c0071135111e00389fc86ef001c45f42e7800e175a158c0070af103de00380f68493001c2514211800e0dda0ddc007037506d600381b4813f001c09882eb013e00d459d409f800e04c417582ed01f212dc040835b0b16) (ReplayFast.packedGroup 6 0x1bb436d86f104622c6c16789c9243a4974b23814b046a2bfc13c8129043904be05c821f266207cc59f8def2d061c0c57f8315025e2d1a07cc0e714be11b458580f9122247f43ab86f304261e7c58d421381ce297c0e4846d161603e448891fd0ea21ddc8b4874b23b21d5c2538167029e4bec4e4822b15c602b45408bd9277621cc279863109c208ea07ccb0b01ce297c11889c924da2c6a073c16d108621042dd8b530c7217dc07c82310456244457181d305aa02b42a48b3515162d3423093a5251a21cca378da30e9604b401384e10426476439d8b0b23fe2f640aa95390116028c021849701ce196207cc5f7094e03e22fbc4a702ce0f2c1e28b29167e011c6f145bb86ba2cd21e6c74f0e9a1a1c3498143032e05e2123c0792bd906ce4e48b53163655c452f41a182a206820a2c3cd028a3e542dd92a503660f3c0358e23033e091a1e6c3cf0a2e0f3497d8b4f273e1d448b485f70b750f3628b8b4f079a3e520a2c3cf0b76145c35f85f70cee1a1c2dd806b26fe051457f810d05263fda2fbc4f3015a08ac57145ed9392365452f45bb9392145c4de45338f2259a457441a1a6460b1c94b87ea81bf0684513853301be4e342dd8a071456544411740df8342289c2998a2b08d617fc0eb85f7034216ec5038a270bda288405d80df0f0d17fe0d085bb140e289c87787870a6628ac0d0846b144d17de0d085f717f614cc51585bb140e289c23587868bef14cc51581a1144e11ac2fb4211842201fa06fc1a1144e0f2c06f8047142917de2fb80bb03ae16ec50381a1144e26fc93f87870dda157c35987d301bd17de2998a2b0b76281c0d08a2721de17dc2f187868bef06844688533145616ec5038a2708d64bda2ddc2310b7517563b8920a8b7726fc2998a2b0342289c468822b266e274a186c7ff045d0686186822f0a660b5c2ea8a290342288c2cd8a2b0c6e4e3c3c0878b0dce4a8451285bb0db2476439b8bfd137e27dc8db812f2c36274a2ddc533145618dc51085470a3a16ea0d0c1a110c11756186822f0a6628ac2388a07058e0bfc3e585c30b77514c4ff430d8baa16ec1868a07137e068450a8533145628a428c85ff2b660b140e889e511a2217c0238dfc8bab0c3450389bf034228542998a2b0c6e18342a385491442274c3d6937d14460c545149625271e06449fa878a8b770c3450385f70b7615242ac89d3045a17522fbc53314560c3450381a1142a157c2ea80470bee37f442f89e5053a56922eaca2929fe23422ddc533061a281c4df81a1142a17542fb88d103a216ea2fbc0470b1a217c6fe45d5861a281c0d08a150baa07444688047210237f442f829c8bab0c3450389bf0b77153c514430d90aa152416a81a1142a19344df8533145618dc69a92c71452288c51285190b3617042c541a18b76281c19b8533145606840ef830d058a0aec16389e513fe08bc42f815d21f2044c6fe8249a97e0922186c1a1137e16ec50385d514423d9402e830c8bab17dc2ea430d866e0c34425886d009e0cfa425c337137e146c2948e868d73057411f82ae834316ec4688a07034228840e883370a6628ac31b89bf013a08cc28d88511a1d16ee2998a2b0c6e08c446883cf045626fc4e9851b23861dd43c285bb145114ce4df8a290a66281c35c92a5045e0c64b1246b997ba58922ebc22f0106212a299c9bf0a6614645144533945208c4468863d10ba192c2ef822b13a60b542a488651446166c6c287810f1a1e2402d91d906de1ae43bb820f23fe16f48cc93b50ac2033c29985f50bae0a9478148658456274cac688d10c7a46649da90ef10c334d450a485d8d7e289c4d5822f03ba23449ba88558456274a3ffc0830ffd21460f980c4909b24fc1e88bf090970ab41a24811858a13323fec18b0ff9203618a8e351469202e09691fc90130f3c4ab41c7838e074447148078a5e0a92402d683006d200e63d8dd318651ffe156826a8a47074426642b189d60ac429147fd84c208ba204c12b07ae556420447ef88620ce216ec2dd1bb9196e3f786a4899b18ec32d86ce8403134c26682011b2d087610e81a28ff712ec1ad93cb21891fd688c8df68fe723bc08487e884130dec104470f8e1e01fa3e0d2330f551b261ac93df256e373c03c8432893312643648220809b00d491f804d0f811fc635f84328487090c13f466188660ce2264c08327fa0d121a0c7af2c090cf60b88cf2867341e419c908d0abe423a19cc33d1cf60ce49e5905e8673423c272833d1cf641e48d1866120d60ce4775904d1fa2331c01784c8867b423c775802700ba0cf41a08fd1209a150482f47ef8b2e16fc31a836f29550d0683c8e7b240a1fbc775433d9cf60cf4aa6907906820d3c835433d866e39ec82f91a3067a0d2483594d521191fbe7e8904d211e4844150900d04ce42423f4d11b14610c0683083011e351f2e5038a2b1142289214bc29706890276b2d809d109626fa3c8d6672cd51d8e50b93e10ec60cdc3c847c98e4a2ec23d9c3d119311d9e0eb88928ec70d341864761807a1c523a3c0f307d609fa38ac00d24bd1a8e16386a28b073ba47e7907f20b6022c6a343459e8e3b141a28f430b06392427893cd1e91160e7a783451e86033c01392051e5a3d0488682a11e76099c2e243459d8a00bc1a28e49068e1c521a2c3451e9a00bc2c18f4506721c521a2c345005e))) (q (q (ReplayFast.packedGroup 6 0x47ec7388e431cb620cc05145758c3a390a26fc52909be39cc2a0c3590671137e181847f89660e82201c47d07cd0fae14e834487cf0c7c1bc8bc886eb073c3164357866a171219dc2150b890c3e46f890f08de244a124c5df0595083e2ad955282f70b240bd4175810634dc1a241118202062a072c3c90f51002e59083c912090026340803102ea083c0048111001619d41ab400980121a040188175041e0c8408880e100160fd41fb8675009a0fac97a8303282233540728403086a092463985a5061e0cec7d1855f1f390cee27183030b4a330437b8653234e408c2af9028861f40b47d0902720861c341ba42498062410481f8f9f204a0cec8d3865307cd0026340803102ea083c088800907ea092418743eba6523b7a187ce6b2072139481786231dbd0926018868102ea0fdc1fa811101c2083c190830f04910d5e9948ee0861f335427793e308f611fc1174249a06e15d46a6900e841f083c2bb84ef04ce163a107c0310d0204440058675041e4ca4790420f80621a04088800b0cea0c0c107824900621a04088800b07ee19d41f5840f061e4ca4794430f81fa10d418193291c8e35a47928ca71e1a18441ba424980621a040888009001619d40df824907d6103c99492f507d6100c2728f091e4e0cec27a93f906390926181820fa6523592106c0350e2a4be4436835f041a13041ab823326fa0cdc187805d0a22137c10786b70d6a19ec377854122b630d44ab858304921ea22a0d5ad01bd137e596890728862c42106d2f909be107474b835726fa0174288901b0a82213435780df025225dc48d81cf22720832357c3d116e602b43d84541a5f2137c74b835f0672436495644dfa5f2020419b92f5061e150486f41b1836206a426f4541a16e3c447fc9123005e1502331c1290cc506b6ac380e6823707348dc94248003046c4b782310002200a08dc1ad18f5000608d800112de31f463d8a1f186649fc37887530d5e49bc63b41ad8d362caa000cc7b18fa287c00087570de649fc1188c32800331ec0e7863f29764a0400081ad08be15c463b46af8c7e073c94094bb000255e42b88c6e8c031804520467f8a8e190c9b345a5866e3a3404084b99d1a440c99e44b389ce1abc52144478b4a16da19ec3cf0796236218cc475097109b601a8231009e0204136831900b61c541b04319867209b60df92f5067a09b418c433d846200d403f804904560cf40f086e50cf212cc5fe8447013e171410a92d1199d0cf619e804f009a00348f6433d809a37a20dfc1bf22c642720dfc1bf21ee0d6c8a141bf808e0cf479486bb2012022c33f86d5066e06fc93e46bb801a427233fc0350e2a427219ec5c522860d6c87b835f0daa0cdc80490d11e52022c19e42b986120ae47e0465988d62af2323c5c3239512de0e7928123a612da14ac29520610c9619290548c7314642a782e90c1a531a315c733138d180699194e725bd17fe27c89ef044117de1e887ed033e21ca2f6c5ef091912763c2849c8bab0a6c19c45d18672011c2ddc05b06d50dce77983731d01169e9c785a5a4aa12b22bec5c50642095c86744518c96471a1c3c451232d0d460ea81d312c10cfe84e8319a136157c84042f587a23702161c63d233104de09b8b80857316944be424983860c6211dc4ed0c01087e13780830b1a4a942168ccd053a098c14c81390522192c8e393c9272608761158bda842723dc56591fd0e961cec54792ed158d06ce17a86ca833711940cd41958afa3e220b3c23f1c25055e1e78156828b139c2d3412f8cfe52ba096caa520f903e61bc8db281ef1afc2164001825a03e42538c63025e057c07b96830fa20e1c0eb800108ba1aec0a2801301da1d9a07bc4a708ba03e4096812f02be188407b90e0828b075c2488de281ef075c63180bb01ee11746f18249112104be236822e825b129c74b40f98796117c63040e781ce2d3c07c864d139204b43d586bf052608c41158aff12222b8c1698129015a2cd49688a5f0cf2065423a8b4c825b2724096810d0c562cd40738b4f0bb603e2096c0f901ce2d3ca2b8b3481f3039c5a78b35048e039c5a7812d166a03e40d995bb0906491c2138ce903164a1c5a3945b14062d32096cb3501ce2d3c096812f0a522ca4982807901023a0a097c0e7169e04b49528a5f16360ae458593a9166904b60738b4f036604b46749247166904b60738b4f03662cd424180e7169e14a459480f921ae42ec0a289111c124a743fd9223067d03e60738b4f01f22ca41e783c312222cd459f93050366551c241861906a103e658d80e7169e03e43d5812d254a0a745a9858d2b4904b63d58b1b14be0b0c04185ed04d503e607c8a5f03662cd40738b4f1392042458d8cb9084e2d1c095818681f3039c5a781db166a4b4424186192bfa348c6bf8b3f0792214c48840e781ce129c07c8c1916a6297c0968b0b025e059c118891082cf170c16091fd0baa1d32097c0f901ce06ca096c0e701f206cc0968ae301ce129c07c8c1910862104118880b122104b607c80e7045606ca07cc0e7094e03e40978167025a2c6ca2992b30f0d04b6097891101f21744421884104562b8c09691fd08ba1682097c231163627240738a5f025e191c3d5412f84622c6c0738a5f039203e4b0486f10ea633ec59486e923b21bb439a822d15c61524109812f2c8e0a6a109c22d15c6) (ReplayFast.packedGroup 6 0x8b406e805d17be001c3138c5f01be30a45b3814b18ba04ac0e682cf016609f20b5c0db25f2011c881822d277a1e4206dc047220609d401b82db2c9e188c06e80db1b6e001c1cd83a10096112c241860302d60d148da908a812309d40239103006e1c3c0488bdf085e0ce216dc031008e188c88182db0fde013c40280351bc91d562228b611f591cce3aa855f1a1500de023879f0eda593c31180370e661dac3b9837b086610bc982858d03da00d402786708e67011c94a876d25f2037c02785a50f622c7a01bc623008e4a543b6910300624be401b87a91ffa1ccc06f87b198ca3e4461447a989b64c14a11479fa2060ce23c8cdb50c5e3eb23b9c76b18e60e823b6c04727a51dae9e9839a8c4f011c01a804f10ae189cb414347806a01fa015d0511df2433485d90cf1a7a3a1c02d90a5068e00ac8fc86ff0cea47dc7ee4767a55a013c13a83608e8f3e94773905710ce4162180cd5928220c02387c5290e1d1c4e6618a388e1f1c3c1cd8d8b07411c3e13983251fee426a2fcd3590bf119b67748f19050a19b47878f1907ea1c4a019c0330e1d1c4e8fd8ec88cdb3ba402d8efe86af16341ab4185819606140a581a28cbf170c670449985aa126228dd62b019e45221f4c0e307ea42d21b8c3711ce90e9619e876c86e710b419c4371874a39da14fc3e911320bf2141c01d002202f212bc125024e197a0bbc59d06e100ee04f8eae806300ec294803b097600c406480e309c6095c0bb8ef51a7e3f620bbc031046200ec064805d01c6138c12b91832bf64b8418286ff0df619d43b587a902ee3b64a1585df1e3247ec0fb8e0b001a3ba20bbc0c91a7e000c7e7816d02e205dc0068f331ff603c45c54257a306038c02e83491d06397478a9129221a4cfc15085df225647747334031806200ec12b4031806200ec8b192f90606032402784e30b4a3ba469f8fce84c318bc75540319d5e03248fd8e4f0062391430881f71d0a398475684e31d5605c469f94171cd2146c13382148077011c11895fb25c20a0c07181bd240a04bc13091fb00760994863829e84c3011cafd92e10506038c902812f037a00f402d822d04620dcc130907b14a6266452590790cda389c2fd8747084e37d2336c2670e250dce02395fb25c20a0c0719205025e016c0de83730cda26621b9c28301c6011c02d8dbd072a57ec9709205025e06f41168231066e41e41a6876714a6292c389826706e51c4e78e904b1cf23ba47e7871320151d9e14180e300b619b6273834480f30d34407866900f203f4b14428385061d9a078c039234203c4336476789c60cdc064877323f6400469f8f188507011c271823125c20cdc0648101006207dc66087910dfe19d43d4879f19821bec3b586ff0cea00c4064876727f650ac2ef82831e32298413382ae8f23138c11880f50f211ea60648f1727f63ffa271c30323d61394271861122511e460de83370192330437f86750f221e7e7ec8cc51db11e460de833719821bfc33a803101924fec7744773808e0cdc0648f811d923ccc8e78e4e8ecf00c466086ff0cea4fec77a475999162ccc64b86451ca11d26317907c8e67169470b8de087673bbc8318e7d107e0ecc0458fd2849b0a041264715821a0d12386c0830aea0d1236ac0df0b23042411745778c3a1d2472144d3807203b208cc60d0f4103ce28b851b01cd00ee07182570cd244941a6925b007636f403c80ed823203cc0769628853f481413890be851b094485f41ff83fe177c14641ff83fe038a146c2710b19095e25d80e284a3349c89341bd837a038c02d920504e242020dec0e3037a016c1a2907f00b63f3c2988251043600b4273920e84a3016c77441ff80b642020dec25101c6095c84086112c3e0a340ff920504ce095427684d30b12177c090826120963f3c83f8ee9037a402a146d20504ce2f6c01e86110d42001427687f506260a34afd80f704650a361468d992682508a12bc05b01c5094613a80e3a1ca038c80c82670aee13bc36a8f6118d63bfc0168fe321c61d6414f93c104a1038e36a8f6118d63bfc7f190a121c6095c15080e3037a4394a2685df09de15ac2c8800d20b51b568fd90e48d9f022c49c94a48d9716941b289048d93240c7148b0e8d7701a459b44f188364d948fe427589e24f3413a83388d6f4b6436746b5a39a3382357d0670c22418a340c10d0b89141601988a900fd0cee041833a880b10142824623802e004403f46118ace009419c460593662a044614583948e01a44ca4575ab2e04240868a7e89cf3ba40b8904a8967072c8e2447f89ae0dec66b430186020d121edc777043f151c10f43c7815e151c3b992e2804b1b2401242e39ada40c2012c47f004907765368a87135a592456540d5815e0f1c06a4025804a14a205fc22f02120d12012c5831486159c012835309ce144405f954f2d060f6c0ee8574817f160c2598a43004a1814325835323921074b4780bf05c518162b3835f09be160c28880df17ba181403484130da6039a302c9790da6255a2c1c4b31486159c1af83370a22109c93c8679254a037c81d822f09be042403486048aeb2f7436995aa8acf00346f5421f8c7a159a012c35f004a087c2ba84de843f087c25987fc804b009483f457586b2416c0158fcf066e13943a486fb1dd2028c82544df89be36f47398529066e39fc2ba86fb09ca)) (q (ReplayFast.packedGroup 6 0x20fe00388b08fd3001c3f444c3800e130a41cc0071bb520ce0038e20900b001c6fd4803800e254204ec00701391ffe003896c8ff7001c88047f5800e454a20ec00708391fbe00389308fa7001c88947d1800e3e123e5c00720350ede00383b68f8f001c69b47c5800e22d23e1c00710e11efe003965c8f7b001ca8e4429800e10a23ddc00712cd1ec600393788f53001c4c1479f800e490a119c00704651e6600387bc8f23001c3dd41e3800e078a3b9c0070f8d1db600387c48ed7001c49d4759800e24aa3aac00712591d1e00389288e43001c499470f800e24da381c007118d1bf6003890a8df3001c47d46cd800e241a359c00711f91ac600388fe8d43001c46f4669800e240a331c0071291196e003894c8cb3001c480464f800e232a320c0071241189e00388e08c07001c48b45d3800e24522e8c007124d16ae003891a8af7001c4914577800e24222b7c007130914ee003891c8a4b001c4694521800e2562286c00711b9134e00389548993001c4b744b9800e2412247c007119d11260038964882b001c48c4411800e25aa1e9c00713110ece003893e874f001c4bb4383800e25e21b8c007121d0d3e00388c28663001c4b9432f800e247a196c00711890c4e003892485b7001c49742ab800e238a151c00711b10a7e00388d48513001c4644241800e236a11dc007122508c60038946845b001c4cb420b800e24f20fbc00711d1077e00388c083bb001c47241d7800e23da0e0c007119904be003895a81e3001c4af40e1800e258206cc00711e1032600389568177001c4c540b9800e258a05bc00712f502d600389348123001c4864089800e235a03cc007131d01de003895c80c7001c4ba40518f7e001e003823101e900f68a78dde800f08c40034031a092414c7e485251dc9001e0318079000e57ec03b803d0062175c6f18bbf17f604341a2805101e2498c14f852080a3014403c807710a6175a03bc079240a0e6c03b80790112001c0eb81f70f860704af091ee81130e8422e8079007a13246e9870c80ef01e40318077007a4814922407980f2022403180b5007a00c47f295ab01222fea05ac00723b502468418e2c811301e4031803d000e57ec9708089074202d40978521091a514c04840b58112018c00395fb25c204bc1cd83a1007a1234224864f056102260288541011102460188a8d078a4f7484186591ba50226003805100c617441a695fb007a0b6c19f407980c6014401e8007017601dc03c95fb0112036418f8703156a59ecb008cd9248a0a8c9f282aa811300f41b9407986720144031807700f200f42164079800e57ec01e8703156a59ec2478d1b2c820aaa03bc0071bc501c630785e7065d018e0bf805100c601c4264803d06e605fc003803d0e1a57ec19c8dd308ba0e841a685fb268208ec212407180a2018c19c800725c248740f581ed017208b4afd803d02fe43ec018842d0e0601e40388643078a02242fd807708ba11ec1b68dd3250202442e98c42811309c41758839152a2aecb128a5880f302e400386170c3e19a420884150b5a093c702827104ce03fcada83830a7501c601e842d000e4b8490e80b9045a05fc0188071004a09c435082eb229a20e461196210a320772038c0b9007a10b4381800725c248740f581ed045a05fc2fd847b00ee0c4c03880172b26140c389827280ef001c97095fb02fe00f41cd807919b6134c13f4071807a00c400380c907260c4c3078365229a38fc03b962080c705fc2eb817f045e014401e8063192e30ec5fb86ed0dd21acc36d878523b208b45b98b330eb2474428c820b01122fc2031c0b902fe08bc06f803d0062420cad58c3d0e065a0c3218c37062a0e9c28c8b1080a3198401ec03d0976018c01e86bf0062001c028832d1bfa4b8405a852909724534038930522f615bc15a88aa80e3001c064862f0765018e0038f6480a300f4018800700a2360c6eb8f651bfa340c286959d016a4b2c3c840518d7e00f4018800701923d946fe8d03016e02d429481fd0b4a1e442908755260a15bc3d4807722c100f62538031000e0cdc01e8f651bfa340c05b80b51806140c0288353004a183c26d838f0512018c3a384e50aed018e018800701921bfc37c86750e420f4c1b88ef300e246ba028c0071bfa02dc681803d0a06300c05a8f65066e1afc06483650662134426d838f076640ec70086b1107e01c45cf403d807a0d341a785d0807b1afc90281df000e00f467b8dfd1a064b8405a8051048217540ef803d240a001c6fe8d0325c202d40288cf702c20384afd812f0d7e03246de8359260a148453085ab0f321ac48368fd31cfa018c0138d1e80a301440fd857a8b03080c2d6884e88972f6c516442f9332491c4dc42db89da4f8ca118dd88103001c040427d84fa3a24015855f1d0909f63088e8a84c71604a18418585e61bf430e416b8b5a1b32074c0e92975052e9bd82630bf5037614e817e81b7040409e818481670b4c3314091980e0f146024077a03a1ac46f08ac91a7e01da023cef10abe3bba01bc53d0cb5001e13a92f9000e013c25c400784ea011c94a822d220600dc97c805d000e26f45878645039a0ba4376868701224ef457b8129027e04043878790812302440038047163d001e023929500ba036c00381f30c5e319406f8c290c820734687400782d6036c0239103252a) (q (ReplayFast.packedGroup 6 0x110c01885df04e236f413381b51082107418b838505d6051417b850906ca00d417141b59b7a038c3368267036a3e041fa911c836b36f4071802f09ca18446d385312856022c3d18769066e1c9c04082191cce0a84741418d84de05fa04ac031012a122c006817e812b4d642778e0f07220e2c01885f10916163c1738cbf0aaa029c119403188ee120401893590722024e00893c28063120423b85ef0be2161c2c2803105ee128c45640318be214e429b84d10b0a063435f848108ee4a9411986111b7a0fdc133827103d600c400b8093012a0a0c1c48203048a0a1c0da84b506c20b743a440319b7a0e349be80c500b21604a03804f00e6037c68580312315063624084770be213bc0068d5d031a00442d7444d89de48242c483f789de0fdc133925c8823038c7e18cfe87ef48242c743ef8dfa0f445a240d98e4a03620c9c19308210d261f7806f00da0d2415194cf03810fbe07386c9022e18ac1b843dd810214cc08143a781ea040a03cc3d301c201e41eb86dc842319a403781c083c7078c10840ab8156035a1a4c06f00da0902145c44d064109864f8876b00d22bd2122c28b0b2508960408102837306e407190650abe1aba0dcc275020739fc74084df1cfa157c73c4031a09209f41a482f320a63b9430e86ff0cea3f2401881e70f72040c122416b837205aa10ec21d06c906e62f38a9682d709843178a9702d606e413083a7027206f418180df00d2177c11283ef07b90896249944103b206d42bc8225009a140a1f7c46b07ee0c8c64b43dd809a3aa21d3c5190f6109860dc80df00d205ac1498a9704c2210420e831f1b66430c84990990bc600aa130c04d1d5506e60b583a701be073c1c188671e1505ae149816b074e02dc4d580df045e2174236838310ce0fbc0dc416b82d6326464d869b01bd05ae14989ab01be08bc03483dd02d60204420852904c105ae325829313560c7c437831702d50f7606f806908e6325c642846d07b911ce34d837d19050fbe20e88412c260e9c0e78f0b016e08cc70c8447045e117c2288062864718f428c8069029104fe19192a5027e2fcc445837d17de2fb43d68be503eb0f3c279413f845e04240e58069025204fc34191d90db207d41f7822b16e90fbe084851907dd0c8e0e5806906462fc464b85190c7a53e2191c069064604a49c886870e9e5812191c69b17e50c463228cf482a736442d8413381be0326016831101922c4403481cb026630dc61e859b25d21a0c398832302a50c460998c37025603245888069039630fc61e859b0c6a53c212bc6350b360c8c0cd841f2caa1cc42ac8d9c82a71f3c61c4133805a04cc58880df187a00b4064837d09e6054a099c84b101204ca0a9cc290f5a30d2099c7ad185100b661d80c901be214409981d32a0a229c3a78751033e02ac054868722d20504069802d1876214443e887f020a1fb4a32414d8a9202b416a81d32a0a229c1888a810c261d2c3ab805f00ca47648ff84f90a62022c11c8153029a228a11cc631092e07e412b86ac829b02b40a7814d0bfd01d6298808b004e01d432a86670cd61c9c35280a304720862066c9e1019a1d64573837d0f5503363ac8b970cfa0f4445d8b9d17262e543d6935317322e6c3d5863d0b36033495289e117421704232819b083e25fa066ca73172e19f445d8b930eb20f445ce87ad17322e549a98b9b07ae119c3d58151038a166c4f0945f02560c8c0ce87390c161a3423980cd028119f63d5867d13c22e743ac869b15cd19f65cb87ab0cfa27843ac87ad1732222c573478da5aa29c23bec60d22cd19f63d5875917262784279c5170c7a13cc3be878d2ca25502279c67d0d1a13cc0cf936e840b183410248c9813a09f2463c2ad045d22f604188bc8b4f18fc2d3422d995e08b2462cc0d0af5197e160865e89bf159c26f47b388f21ed2104c4cb041106fe0df8ec28adb0cdc2b6424580ca09121e6c1c3079917362e681ba87bf0f7c261420189ae0802209c7b3016d04ce20980c8823f04cc08f42d9898a0b620cdc6350335082626b82089187143403689ca82ef0b4c0bb48c1884e56ea309c3d10c2636fa45fc605138d0f2e1e783cb01e122f63e3826a91770f3c3ac48b9879e1f1a312cd59245a189245ac7ab0e421d64392870291631c945dd45618c7a1582455d1070f75229e1e88e912c091e563ca81991b611c2e38584d291430d549be489f9ee6109244dd4bb0e9e1e140ad489381061f1c124489199fe038a444c2d5015a11ca441c34f0cd2046c37e487787060cc40648d6b26ad21d6595806909911e8628c87a10c1a16ca1d2c22f17460af46054007800e0e92438c0072b911fce00387f281ab001c06a46c9800e1b22365c0070d95160e003858290db001c6764605800e1812029c00700a514ce00385328363001c0d84809800e2022005c00700150c3e003830e82eb001c0ba4351800e0d4219ec0070679084e0038212838f001c0e346e5800e1b9236ec0070db91d76003875c8adb001c2b64183800e060a08ec0070239219e0038c2085bb001c16e4865800e23aa1efc00707bd218600391ba90bf001c5af43e1800e0f823bfc0070efd217600390b89047001c4114857800e250a063c007018d21560038eb490a7001c8ea4851800e48da427c00724d121360038ba89097001c8ad4843800e4a2a420c0071d2d) (ReplayFast.packedGroup 6 0x1742f78247254a08bc22e87cf0c92037c3df807b00e20054b2381330c8a037c0848bf30252079200ac133285216540dd8015046501ee952822f01be2ff403d80df021218f4ac283b306462be203dc383027e039a038c22f021201c202ec247009e4a94117845d0f9e4b0c06f810900ba01c609980730f9a0e0cad3831080bb003435f404f848e4a9433c93350bf6037c1178073021209c4135402d81c2013462b83d10c86013c62d802d15364c7c237874d0ee2514c6048acf250500b6026802d02be013c62d80e1009a315c23e846b23fa1d3c395805d09e20db422a83d5073e0c0c08883fa80bb11f46238379261a18841cf83990975013e0268c5701c2013c02e8a9b261e2fa4623836d0cfd0176026804f08f6284462b864306a20384236810917ae0c0c1cf836d06f219fc623404f805a013661e804ba8a63024025814f250e2a6a025c0e11422072ca298c090f9e4d4c6238547015e0f24168804d08361c7c38c812b0d26313c02788c10095013e0278c5a809b01340708a110f9e316ca298c0906da4b9454d8acf0396170c31b8bd2809f2a6c56787ea809b185450887cf18b64d4c623945318120134627804b084e0c62025c0e11422072c62d86370a8e02bc025404d8c2a0384057812b01c2072c16892d1153611c4084814f093638e2025cc3109fa039a024c47502d100d62a48826806700cc13a802f0c2201ea019c03500fe012c3e88623009e0134019802f009206c413a80bf03da09cc1b0820d2a9e01c424f860f00ba0e8414a87e5023a094c37292b8817f00bc3b34049805e00343b34033898a09d401a802f009a013c0198505085201fc8af9157001a04d42ea8ddf0f6a076430b842306ee427a017c35b06aa02fc06b839b074200cc01a804d00ba08cc09880d706b60d5405f8035009a0174372823300fe01241d080330736188c8bd802f0996135c0f881bf03c631d40ec858921b6106413941e386b602fc1cd83a106aa00d4026805d0466188c8bd802f037e0dfc06b86e5091906fe32580310be900be05f862306b6035c1aa8035009a017437283a100660e6c3f283450fe6038c271802f0cd9017603f80490c464df411584950fca372426d81e2805f0cdc1ad80e3005e0c1437d803300ba06fc11387d118e5089e07183f5005e0fa46d380a3223906fe071802f217e06fc051900082631afc09883bf03524bcc177924482631afc30c8ddf248a00c4aeb40d7826234f413640bf81ae0d6c1af82eb05ee037c1138427017e0c5c3d582db11162ec205fc0df0fa202fc11981330602037c02e810123f600cc4c085fb116d0c061a28301021212d411782e524e60ddc39940bf8c9a19e46ef8033017d089e06b82eb044e47ec01985fb0bfa104a113c0d7083a22841aa82eb0466037c1a283471a86089c2c8431781be10a438a42f781ae1f2c17587fb11421b92175c0d700ba027c3e5842701ce18f406f86cd165e072ca7b40d785d6027c098835b01c60bcc1af805d01be20bc36681cb04562b6c0a680ad1666035c213867701ce35ac59742eb85d608cc1ad833701c619b401784e3060a1bdc393821b20fe52947e742eb85d60bdc99d87fc85ef26ac019834509ce08ba175c35b01c6138c336802f06aa0cdc18286ff0cea1afc17580330926510405342eb8fa2188c33682eb02da076424893e70f6a1534459910e85d7037c2828d1b045e0b9e0848f7c85c74df411942dd8ace2152143c443280e444426b8d728507002c1e783c30aed09161de823284731204463422593da0f443814219843608ca045ca1f10ea08640458239110e089211ccbad10ea2caca9a8c7c844b13240e58293165631f45f5851929f1022e43a808b18f630cc32289810202319c084929d154d086643a8224811713241e88c7d19561d5c379864303a62cac98e927f04322db2020c3d10c8632d43a8877722d21d2c36f91d90eae054423181d305aa1524056888917b247fc17a889d263a4eeca34804109ee022c04d84e1047201d210cc22b1865080e0e682e90dda1a1c44092c4836b08b410181b50a1a0f2451a4203a37a02e20dac1cd284a1c9405d8c2b1945051664d813301be02dc0e681b5190e4a4c39183a9062a14441b38427028906d606f87ad028b1c94647412d81be1aec05b412194ba0f443504093976210245d9405786462c7a018c057010205141388267001a17c42f78031012618442c28587072a0db422e81eb025a0bdc09084a3036a0ca4a0382e2836b16943dd961f0d962c9c2788b20825b00341bd87bb20f21fc409640578be217bc04981450c2216142c38395036a0d941b584a3225e0bdc29b85390b9a35540068056836b024c0a281b507ee09c400682f706f614b419b80310c22121c1ca847b06da177c22e87d118e6080a109c7f30689080e399866d01c600bc3d18fc52252084c28c875c836b17c42f78031012618441ca847b09a204842518361085a0ca43118392828b18440a2809326b211ec2f884ef0bf20ec49268392828b4f1404983950b4a0d9424380310be213bc2fc8433218a0fdc54481f1001e0254115962e812b1c1427d84ef0b1e15ac2ef83f723f6025475c961d244e400c5488f34812b2c0c52a82bd15d1024e2f88031012a471c0a2861101264d641c794531b7a17e49e28405242a10cc2d283a5218905162c28587012a))))) (q (q (q (ReplayFast.packedGroup 6 0x79c40b814d136901ee03d87aa80c3018405541318a32584203dc0930392000c23684ab0ea21ddc3a7878500f61b0c359407b81260724001878d0a2a144c28c807b0bbe11b425587510eee1d3c3c28643102a205c7fb9173296618342cb8aef0aca46ac4da852f029a19fc568961315d901ee04981c9000604c43c6851915ea16340b6807a826316340b6807b0ed5030e2ce80c28223146410a40c38a323612004c3d7001102fe1bc92d7114a11eca24816307ce504200fc5eb0de21c7420d852f004e51ac39184f5008a138405786e90dbe1b3c907874300ea049400f83aa81272bc43878003012603344f68645016b01a410140938e1e000c4f6822b16ae02b498c867b0ef60b0c3d540718066040a001c7ab012602fc0388721000600543b5870304ae02d423a86791169024e05f82da80e302fc16d80bf000600543b580c3084e1d54381851700e2176c06681cd012501c603880830491030e05f8003002a1dacadd84c105560334ab8870280131cc439d8436800702fc387884d107e18f406180b508be000c1818309060e00243b585c102221c842cd83d7083e0fe477b872d0abe1e2c85141118fde213441f831f08fe528433883d5044a0fe45e782cc80130c0c387845f24b6213cab5815103921d34349813108be00240a892610e0500260e4817117ad000e41f80bf0222000c659876a8007000c05f870f018602d422f87ef109a089412b82cd10021c843a78747063e1caca6e9392800704fc1b6811102da02fc06180b50e1e210c41f87990f2218f4659858d0ed617040bc855f0ab614fc29e80091b8e3c1c2c593110005002608081ab07ea47e455686ff0e7600243a582cc82f3170422f90f71dee0fd43ce86e7155904fe1cd883e822302fc38780c3016a20fc31e884f2ad61d2c39d8111026b0db41cd41318f8e05e2088c1510e1e117c3f7884d0f1e10f439083d5063e4e4c112956d0e8d030e05f87ef107e0de41cd884d0fde20fc1bc80c324ee1c3c1818309060e0cac2b88d0908b6213c22e83d52ad61d3c39583f8817f0f4405f883f109a1fbc088837924ee030c09a8309060e0cac2b8845b101e21a40988bd4826b20fc50c87ee826315d41244111817e0f443f7884d0222584c5ab854905aa2f3441f863d02620d745ea85c1026a2e242ce849d298104d605f83d1109a04444f687ef063e58dc2d681391ca60a443e981f300d23244b37898c826302fc1e8811113da1fbc426961316ae02b418f8bcd109e07140a88575026258dc2d681391ca60a443e981f300d2133c344898c826302cc5c4411187a202fc5e381110e4a0892088c0bf07a22f1c5e6883f02220d745ea82570449044605f83d1178e166c5e6863d109e119c0888bd5026204d43bc82b70e7e1574a76413587a202fc5e38bcd07ae03345c78ccb0d3a44c401291370a321f4a098c0bf07a22f345e383d70b3618f42af85b10f161cdc9ce82248223119c2cd863d0bbe107c2c6848d2caa38c410740d7883e1cfcb2a878501ad02fe0988015017e2ee40888bb1019a19e406f82d704ae08bc23c8bb2817f04fc05f813526a604c400a819d034104763c2811c834327ac12f899d13d234944f8419d8e4a29ec5e581a1178904fe09a93530262005406685db0106163400a813f033a2f4453e81090491067600a819d1796222c57a419d8492042412b8a7a827f005403f89f0826b04c400a83c917862ebc5dd813508ba120c23a8a79177a17040a883d7033a279a09ac13107922eec33c80cd0e4a279a098c015079204c45d28bc3175e34d421380cd2b7629e4ab889e6826300541e787ad1746022c9a98ba7026203342ed8083066a0922098c3cf002a022c16f80bf1c1629d4234852282231eac05f864505be0f241e7801517722e8c5d7822f05fa1eb49918bb10dda1bac3c28771022104762af85b28223166c22980d78abe16c205fc3c90f56035c08e81110abe02fa08ec0df175e1eb43e441118f56191400a95bb084e04444f889e713d24d4c2cd8e1f13d504463d586452b5a1bac3b88725002a2f2c5dd93532caa2f1206bc645079e00544f18ba310e2022cad693530dd62e9c3b880bf0abe595205fd4ff0f55024e36987aa80ff020c12487c70bbe18f4115833b14c60b542a48ca106ae1b5433c8d3508ea01fc4ce888b14f501fe08489e91f5627aa03dc08304921f1c2ba96110a320cea038c8b90669013e29982c910c900fe0158a9104d500561238649007e46440d28015254a37c422e83b50982013c25085d680c732341988323165d00fe00a803f254a020c11782ad03c20faa02bc0631912595c649403f807e192425f8015254a08e403d8057084e4a9411787bf002a192425f823901be06bc091847708ba0174012830d00fe1afc0a186830d0a1cc4394840106060d9418a8093057a02fc91580712a12304205fc1b7049901fe04181af009e0a5c1a28281245500fe32484bf08ee1174952822f002a037c11c808300ae109c01f81330d1e2ecc3d5955b176100fe00a807f0c52192425f92a508ee1afc2269359053208ac32884ef007e365a03fc015254a192425f823900f74a9422740718f560af460b4057802a4a940418649097e08e402b80250b89015e00a92a50106192425f823901be017402b87630695015e6328057089101760198080809f01c406f4015809e) (ReplayFast.packedGroup 6 0x33421a807f01bd044618596110a3226ea04fc451013e0336327808902aa117c2e4843f0e761d2c0d084ac813f18fc0e9961107a2581418d85150a261d3c3a587510e561e1439d87770b6a06ac303860d0b2e117c21f843b0aca0fe4a9c81990a5e1f8c0c28db0807700f40b1825503be58143a78785022216da00dc03d02c6095401d801b2c0a1d5c379809f0f4e03344d887d50fae3a4c9fe822b0682266a066c03b013e03f412a87a7007a04040668673031f11f406f40cd819a00f412a858d0076006cb02874f013e03f439583d5031e0fe423581be831f129c3f4810109fe037c23e9126819b129c12a858d036e063c066409f803658143a7878504aa163401e8101013d033600d96050e9e1e1401d82550b1a00f408080fd013f0a2c43c80cd0b6d006e01d82550b1a00f40808163094e14340ef801b0e9a1d5c3b886f31d26070404f81b1035e06de2198007224906c625387e91d6231d432741af82c6077c0c7c40301bd027e07e808905164e2200dc50d08d6058c0ef803b07aa09542c6803d020218fc253801b0952063c3f4800701be100c07e808905164a3c96c9388807709542c6803d0202058c253809f0076056c3c587532c0a14340ef8237298a193c63a885e80770a243ef87e113f60f441858eb1007627d204fd393233e10cc017831f069a0d4c3f48410807b027c0d7803d07c212b43a7874b0eae1cac3c287170de60ff40ad83d5036e06c42868e93038106c625381b11d2627d42d681392726467c18a84331c6a579450441b1836227ea0dfc30b142506de04f803d036e129c21682550b1a0f4489241b78a1a54ac0e0403d84aa027c2c685c50106129c0db803d085a0a7c06f8a8b0112516ca70403d813e06dc28681af04aa16342e280830c7e06fc14482370b3a056ca62864f0f02064436c827b046a0a6401e41bf84aa020c0ec8cbf094e04e40df84a91d621d3c327872b094a0ff41ea919f272608ac219831f00a506fe09c85ad27fe129c3f480072c260c7caf280df176a21a4125839b2862098c10041b7835e074c256874f0f0a056c31f8bd705e60f440db8eb1037e1f7c01dc9f3068200ea0dfc1af036e0f440e984ad0e9e1cac1fe83d50ea21ddc3a587170f0a095404f858d094e4494219842d0b5a04e49c995e5062a38d43d089c0836f06bc0e984ad0e9e1cac1fe83d50f0a056c3a58717013e129c4fd81b10b4e28f20d8d19f0b5a04e49c984332bca20320d7c09f08d61434b0880cd8a32272a04fc163013e117c06f807f03be584428c899880ff01fc0d580cc80ff129c3f4930f00fd06ae22880892c2214644e240cd822e07045068cab17d24c3c3a5836d054e282204fc1630c7e095404f84a90e9e1d44395916908020c0c0d781ab0606177c25381df01063dec7be8f81086600c40668f71135207bc9d041af8b8a449c041848701bd027e31f81a117ae027c18185c5010606ae65980de834320e40cec35d01bd027e25380070fd218fc5eb8303019a067404f8f8a833b0b7419c41638c7e129c12a816d021e072423680830b8a2f5c2c68303008a1fa4003809f1f160336216802f004a3c4a04fc0310736037a03fc3d10111011612a858d021e05b404182491ef63df47c08433005e00c419b8e4f100e3dc201dc22b139d000e0018045007501ee3d6808a808b01ec02280cd0bb60054260858d02c6037c35f8aeb013e01a4757403b833a01ec00a8045019a16343d5807f00f6005402280cd09821634130803b2101067603d8171802a163419d404580f600542c681ab033a1eac0b881a10dda1a1c00180450e4a168c26a8a7a83570114041819d0f56000c0b1819f090a04f4095817100f600547bd842704922f2a0d0d5ad033b1eac0ce817102c6074403d8015000606845e587ad1786151c2a78af48343000c03d80150b1a01140b1899d04be0b5c2388523224e11d44f5419d82c617ac37687851976058c2f5800300f600544168af4808b01ec0b880450c8a1eac3d6816303a20b7c17486ed0f0a32442d4404580f6058c00a819d008a2f0c32295751772120c6154045808a2ebc022807b13ce1eac0b895bb084e22c2022c7ab0c7606740b68171066e058c0e880af0006151c5c895750a9e1bc4377867b0e3a1ddc07292e31c6a087c013804510d64f9c27a866f0ca61c9418e419d80f600540d08bc3033a2eba0d0c07b02c600540d089f11772120c61595ac8343067431d8163015e05b40e882cf0f56000c2a385eb28d61b1c38492990de2216442d80df0a2a144c032871d006e1a7c971419d80f60054241858d0006094202fc0af0a8e19140e882cf0de21ba4377867b0e3a1ddc07283ad2c32017c27a853f0a7a2f0428f85bf0eca0dbc329859f063905e61ea919e82e30f7416f829c82c701ec0b1864d002a1dac16d92d11125058e06687ab02c6071c066807b002a1dac31b80030c721aca0b1c07b0e0603343d580032b5a306c3aa88b5084e56ec16d40ab8b3a1762049d6050e9e1e148b9407b812601ec055413f820a519203dc22b00f6174c4e68ad101261a6c3d540ef83b2062c01c80ee8157000c06688130eae1bcc0ea80cd284a1eaa03dc07b012602ac22e845f043204fc2d085cf17660d7453e413f8432024c055846b00f628fc5418a8b18b102ae00187ab012654043a8877705861d2c8ec86b323fe)) (q (ReplayFast.packedGroup 6 0x1d043a2873b0dce1cf4395871b0dc21e4c0bb820b26c6467c18a81850b2e1664263875b0da245bc0c3839b06da0ebc2a580b1042e4c5c0c0418787aa11a42e08435060631fc07e865f115e0ffc5b28320830b151c1f982d1030346d43314179826656ec0fb80d70b82035428c8637184e0f548cf8029041503ee2e0877b0eee1b9c07d8c2702f2082a0b1c519079206f41e38135860604d206bc0d701a9056e1eb87310e76101c3c7831506da0ee206bc01518b6005450980d70f5a02e41be8c4881af284c05c888b18a1035606a8b1901ae056c06a8b1901ae26ec00a8b1d0302039c09995bb084e095c58a40d794a62c4406a8b190302063458a8427030a2c5c06b81871626058c00a8b1d0b8219a4057887b0466086c0739123224a14fc6e791c92242144c0c785970d8a3fe20c7c18101aa2c640c68b15084e039c00a8b1d01ae44940c28b17030e2c4c2a3863d02c6149c2268b00831b061458b80d51632061c5898547002a2c74073819b1375061e0c080d5163208cc00a8b1d0b82058c07382e30f5a0ef418a8b1506da0f5c2a940d781ce035458c8015163a061458b81810c7a19a41e48b130f5a2c542cd80d72541061606a8b1908ea061418183a0830b035458c8475137619a49a98b130792058c00a8b1d03fe0b9a0b1c0d51632005458e816308e2294a0b1c0d51632005458e846502b74a1c58b40d581aa056c2358b1c82b7035422e846d0bf6294c0c2818a81ab039c33491fd0e961c5c1e881d301aa1e32074c58504850356119866907a2074c0c0833701ce26ec07480d500ca067c092812b0c262c540b1854702b50616672817e830319a458783cf088a14a436480811d55056e589814b863e0b8a06ac14b0cd20f4432194b90e9e1d443c2916905ea2b5c0738dc5162a19a43648643094e03540ad414b8cd201ac1e881cf02961e34073414b80ca0f4432194b91d3e1d3c3a581050f0a1c5c0738dc5029608cc0b1cb1501962c3c1e88163011a19fc0ad4163962a209458781b3075a056eb098b12829718348b9413b83025812087c0030106043c124411d838a070c003411187b61e22075c31f2942082470e832906ca0c1c18484dd0ce20f9401140c987aa5a1a05dc1092ae2061c09580ba816f03241179571016d030e14189bd164212cc25c4089864a0222055c4311d4d027e2c983651155022613f800280ff166c244401b9492005452240078036001c28680150546006c0e080eb1ba5001e00381df03820b1c03f8089030603ac266401b80fe0224003801b0a1a18dc2e0809f054609044498bfd04560a241a7832d05a6167428c85490b15027e03f8089003614342e08637000e077c0a888390d32000c04f864f04560084196828905aa15240558240813f006c286807f0112170400381df10720b049aa401b80fe022400381df002a0a8c3bf8241003655ac001874f0ea21e143bb834f01860a241498021013e193c765848f0f2e1494088829e81d701fc044800703be118c23482a3002a143203fc00703be056c286807f00060b2445e407f80fe0cb409d811d17fa09041a780eb051104760ad850d000e077c08e82c1029504760b182a3000e077c0ad850d08de1dfc120951726aa1d3c12c8607023904ee0a5815b0a1a001c0ef81c1264604ec120416380fe0cb41a7824105861464ac6415da63e1d343b8846f0b860b04905415b81be001c0ef80150efe0a8c2e7807f065a152423d85a1048254fc247815b0382001c63681de817f11ec05f415b88f600543f480bfa5b602fa03fc0df00fe14342e7847b0b42070400a824105464b4c29283c1069d01fe06f807f0546001c0ef84750cf2070499182410276052ea29864e82771bac3b880070cbe077a03fc4a700fe1fa496980de80ff001c0ef86a304560702003c007000601fc151801b0481027e115834f0aa20cb203fc07f0cf2120c06f407f802a1434003800303820b1403f809f0112119417f409f802a1434003809e80ff005428685c30c9e170404487b300fd001e06f80070a1a0336b3a818d1d6d001e09d8007019904ee06f80070382005492392870a1a193c04484650c8d001e06f835d0a1a090431e8a8b045602241a7832d0b82119428c82d50a92001c5fe80290511001e31e82a30b1615a42ce859b0fd2001c144829f0526044618f8a2c813f090404f807f0c9e000c11b828901be0f8c1728d2b29c9027e03f864f013e070414f8111250e0222088c4650d6e1de203fc07f019b027c0e089930545027e0e0809f054611ac06687e90f0d03360e082bb0c9e0b1400182330d72441a04fc1c10576193c03fd24701bd00f60ed815d28a60abc15a86b901fa187c3109273094a08a402a85930276099444f403b85ca11e41c3401b803600ec01e83d500fe0334b02874f0f0a027a066c01b007600f41ea807f07a21f9a03fc29f0b3616d43c587530e6e037c431840b00fe0644a28850c807b0334b02801b053e00f4b2981c0807b006c14f80cd0076129c216803d020218fc12a938f0f161cdc4318089035616340c783ba819b006c3a78785019a371414f40cd83a60f4400d94b3013f2fe42db401b82c6129c04f801b03be58143a7874b0f0a1c5c0ad899f0b5a04e49c9919f062a10cc71a95e51351006e0ce801a813f006c01d809f02962d8c9bd409f803600ec1ea809f0222) (q (ReplayFast.packedGroup 6 0x17400180a1010223244a9808b058a0afc605932f0011028602e9263240a47ec03785fb00721e948d081650686300413e83a10139020690283a080f3040c2fe812c80df01749318baa80db20bc366814d15b5015e0bf8c2520a900ee13880028053006c01d8057066e14a401780f301ce00a4004802f01ce03cc0ab8007039a1b4a014c63d005e0054115802b17fa01b411d86b10df216742a480290bc2479a036c63d005e01ac1e788c3136626dc16a89410a9216743ba865d0f0a337a02bc03b066e02040068102807700ec00d80f3066e0054023c0810a521634760403b8006006c00a802f01e6039c023800900ae001c0e883cf0075015e03593870475011e01783370036005433c809d0b1a120c19d403b840a028200ec22b15c9006e00d80f3066e08ac00e802f098622fc03583710df215241ba402f80da01bc003401d8a520204638401b866e14a4079808118e20d2419e806f0985005e213802f002e08ac0048645003a0d9418a803b01c6011c00d800707a60734174812b0dda079439a957a803708ac1b28315008e039c0048645016a08ac1b28315008e039c0048645094e1c8c51983bd06da02c403c93530036015a023c0090c8a011c05481d105d2595c41689c281530054101811b00d22d24ab88a5b00f22cba023c009000e220c0e686388077005c00e822b00760054213802f008e0d9418a80a9074211d40c180090c8a0ba437686eb0f0a1dc4b128df30ede046c52d8e250d6902a621380150151011e1b283150012191403c8047001219140e882e90dda1e1406f811b19222cba023c009000e073443b403b803a00541158009084e00ec0238079070500ee073801d045600243228427007601e4058c1d1191a037c0348e0c80f3120c1d0403b8456109c00480e7002a015c0548645094e00ec1de836d26a6006a02bc9af19c62b0a00dc057003604248c74057aae2180201dc009002a08b41e48056803b08ac00b8427005e00541a6937d1b7a0c1c00e803a80af2aecab88a32808f001c05d81d680770c0c02d803b0cda06f48408c7f0b1211342b58a6104fa42f401590b521560f647ec403b837200ec388914d0792201201dc025000e00248a6882328a602ec06c8078804b033c023401d884e08ac1a6937d1b7a0c0c00a8483253a016c8fd85fd1be606d40de4017845600241a9937d0c1e127c1ac80250a22109c01780150162005c06f80a9039a076c0a2803b003a117405b81eb0006204402b40b78456497c2f3964102b2218200ec0f50c49005e00a838b071e004400b801d244a02dc22b80a90c2a4b1a05bc01508f202a2058c009084e00bc00a839b0742136c23a8483050e060cac988910a361b4c03c40a981be0024322822f0daa02dcab8898100d237ca03bc00924ae20cc71a8b3c80c32c2450080691005012ea9d81bc805b00340014009801200b45078009005a315c07880d50162222c06080b8805b01dc06a8643018e073ca82874f0ea21e143bb802d0a3204642dc402d80ee031c0e795050ea245a43a7868701aa00b4446888f01c2018462a80692632117c069819f015217dc0258140818f03545088131000d02e60788a0f06fa311203bc0d501a20f44070851910a2002406380b110be3c2c05c80bf00ee117c22340d1801203c462b80d5018e02c4507888b0183052c62640b1801202c41e5870a8163002404084450a52035405880e1186201b463840b1801202c40788c2f09e6283a058c0090c7a217c22284b10efa18b2004c0b10012035406084d300d22812060c0d500da0842058c00901020e9a026c54722ed012e085813e8093166c0ad8d9c801304cc02493530f5a0e8c06b80d50012038406a80d700920e8c3d6813326a60024508804b01aa035c02483a30f5a04cc9a9800900d2315406a80d700920e8c3d6813326a600242e0846507ae021c54d81db090656ec0178eb328b61b041bb404b81aa035c02483a30f5a04cc9a98c4f001318dc28c804b001222145058c4b039601a464885c108ca05243c5878302160414345867b0dce1dc40a39655033e065c09380d103d21102004c5190c6e166c44585b1141a1e042328008809704bc03b8257000d0126024802f084e035c09980d5009601346208c4f06fa282a026c0b1188e013462a8a110792170423280691d52021c2418a9a816318dc28c888b0b3628242d883c90221012e024842701ae18dc290812f01c2001c2a3859b0256066c7ac8077250e07da024c04b01aa01246208521188e222c50440498162012c09995bb01ae03542a383c903ee0384238812f0c6e14642cd85b10a4e1e2c33186e72542012403b40b181aa06f4181804b016201741b140b1826603540de8303046649c402e88f9002e030424a84da809704ccadd80d701aa02c40258c5501c2311c54d85c1079202bc23481bd026a21ea058c13301aa035c31b80b102c611d407d936302720c9c0bb838106fe0ae41d0416380ee058c621417788ea0c641cb86150612116207dc1332b76035c31b80d501f6058c10581f701ae035431b81332b0e058c00340fb82ee2a52058c1332b76035c0588a9501f605de5f09587141103ee05880d7026656ec54a846902a2467c1ea928f0e761e4c32f91b5180902c62a380d70b82035428c81332b7618dc00a81630ee607dc3b680fb0ac214fc29e81790e7e) (ReplayFast.packedGroup 6 0xaf4a05826b0afe2d140298afd0e0e1082043c01500fa297400d8b270456010c07392fb0006041c32587bd08f6020c386958904d60a642e28b45057a17b49ac8ccd161206ec34e94fb272501f603e844d199501f61ae807d002a006c07380432c2e021c14c93411a2e02dc05d80a3814602fe115804481770054b0b93411a2e190c00187bd020e502c11580450e0e2d0c37e8837106a010205bc0430006014c10a826b0456011405182bd0cb2208440f8041160d028e35087f90fee04840a64087842a012a03ec45d042a020c32180030086039c74a885321e6067c094874b04d6476411580450a922f64110807d0cb212dc350407d8a924a34a3480651b4614540fc80a30d55010e021807c810b08ac3d7804480fb002403e89c70616001a03ec07d008708ac021808480fb00544e58637000e00240e880df010e55d403e8999017602dc4e240bb800e11d49a98c2b138101f60048007002a272c31b80872aea1bac3b8928700f9021e004801513960b1c2174085805226f203ed389138901d65ef831f01f228b2012c0250205011e6fa91fc8087011c19b8045000e02b44e387db0fba152403f83d101ce1814b0288a70c2604ec98584e10a261d2c8ec86df17b2010c03a4037806e19ba023c04501be193400a84c104ee4b4421389991396043c5fe80e7138a270c8fa89b6808b011c022407b8006041c025c33900a60d12024cfe722e5011e024804713ba01a40258b85008e00545c382330c9a01f40148b6b25a209dc03d8a6e8097011c4ee80490466012c5c3807d06ba29bc042845d08c616842e78b82810b01a42fb404b8092011c1e889dd00d201f404391fd10e61d2c0cc8b790e76012c1b683790109021e03e8047046611bc2308a6f15162e0a042d2dd170501ee5c18d350b82021c5be40498626011e1198047005e01f402488c5002a02ec03d8069082a09dc3208d3504ae0cba03dc0470092231400a80bb0466193403e863d0a3200bc4e8827725a2276469a80850b82275c2cd81530871012603e80470466012405d807b00d202fc237846113362a2c4ec40bf80f60f4403f851925aa51a203dc04900fe031c0034049808e00bc25380c100fe01f431e851906ba021402480071d9614ec05f864108c651fc0a892590e96181c2cd873b0dea0cbc21f836d063e0322024c047046601f41ae80850bbe01a403d845d08c6012203dc04707a200bc03f851928de158c2a282a5037901262d085cf13b1011e023804900520302024c63d0a32011c119804913b601c403d82932a6a000a03dc0cf13b50126098863d0a3208cc0038c9500e2180c14995370005011e02480150a32011c024807b04661934068810f1336189c445837d14d61eb4534407b802a277c00a85d111160df45bf8b7b0f5a00a45b64049802a08cc35f8293009217445ae89df11160df42e38b7f00f62dea024c2330d7e0a4c06985190c7a032c00389cf13360b4c2ce811d112e01f44ea802926a6274469a89d913ae17042c585430091032e11986bf0526034c28c863d0292042406540d384661934068d2d100f9032e53280cb0c4d033e2bd8b5b0197072ca7c40c78a321a6c78585d0818327445b584150d362da205ec47b055102ee2e8806913bd02163138069133501fe0e981cf000d01f603e8b730b56011406f869b16e901f60228b7501be146400a8b770c6e16acb36837d16e22dbc3d681f516cd01161198adb008a2b84073801515ca01f413b8d3515be2b7412b89b280fb00a456c4045846626cc37c83d103a6190c03f8a4b08da12bc3a686930e9e1cac2538109010a000c041807d15aa05ec5728ccb008a1002042c6f900fe292c236864307a204243ca85f7019602ec569829300422b54168814f23c62b7419c8085068902ee37c807f149611b432183d10212074c257874f0d0e0fb203fc07f15ca0d7456d407f93660b34235874f0e961cd439d80e710022b4c56d8a8b15be02ec03f829315ba13a451640bb81ce200456985df0df2074c32180030b1a56243408add00a63e1a05cc7610a8214a205bc2c708e21332058c1031f62081c84d408580a609948d44063816200e48fd833e8073014c00685e700c6028424f84c500a607b4304803900c60d4c3088d410a220cdc22e81010c1e5904216824f01da044c05e9291016e10943388123010a02e43f487a907be3a548a288571f6102e60b6828e816f434c20e9080816b584428c850e80c7014c058827100c502c6006805280df039c25c89bd0fb22bda031c529067d015e28c87fe80a702c4029808309060054001802900ae221c63280df0c5e0274a9b405780de014c058808308f2120c22e83150202109c06f8063081210346494053816201bc04180530bba105c2164053886602c40418cbf08ba01bc00195bf00a608ac00482d923f60a746e980568163020c9ff806f016e02d4215840f01620e8442081730b1a14a4146856d011502de19b80b1016a0e840b6806f197e02dc18f840f083a0acc071866d09c633cc046910f07e2442a05bc42d016b02d400b8679046502d604180b10742037c33c81330202076c25f8633013a2602058ccdb00dd02a601484b88143005c372408188362cf2037c00300ba498c90291fb00de0204041817305b20d0c04584330906302c04e82bf04f902068fd85fb00de00e49e8920524c6)))) (q (q (ReplayFast.packedGroup 6 0x5622006c07f008a152400585190c59002e021800b001a1ef400e8017006a006c00f806d15160084149804706e50086545804501ce000c077845d095a35f42d3874f0e9a0afc3c287710b6e01242af803700423e1c37e8835106e202a01bc6591042207c0a6401b802e010c005800d0036028a01ac0170086039c00e800b017e00d41e888010d6100d644d80b70d61005e005801b001a297400e80170082010c073803516123624115883b107a0dc431b87bd008a15240568b3315162d2c232825702aa2d142b98afd0b5a04e401b853d0a7e00f490582bf0006011e1498086807b02b4168879d0f26068c8ec851d024e13e42cc85970cc900de1b886370bca1e743cd86e70eee54e4b0c83d52bca2cf201ac0e7045601b411587bd1516008463a8b4b0202095c7b18b451f0e2bf2010c1d92436018c63a401d8082003400e401b801a010400d801d96a208ec1e88845108e010c005814d0039006e021800d003601040b6830f06e218dc3de800b24a604243a686931c72196401a82c9000600840d686b0806b010c006801b021201040b6830f0f7a0dc431b92530e9a1a4c71c86591b9a514c048401b801a002c00d83d10456011401b80ad008205b4006801b1bea0f443e180430f7a002c16a8549006a1fac34891d9092e088c094812b03e62bf41f78a97021d00d62a4816d0f7a0b047158b090042514c57e8b4b025218c42e084990e8a4aa200dc63702da010c00687bd002e002c020801b003e01142a480ad006a00f402f8b4b0b82011c584804d1c56008457e857301cd01363de883d0b82011c056883b02fa026404d804d00ca1e4c9054065815a152416a91d90e76125c8ff8441024a14d42ff4047815a011a02fc0ad0f7a514c5848d89008f0b04023804d82121a52023c2c1015a0b5431b80470f3a17a2023c697034604f471c403d801a00de0a8814f1696514c584403582da37d200fc22b0015006e19b815d017e4c7c3a8877722d21d2c8ec846f0c6e152401a889d05ea02b48ff93bb0446138427b93d70d7a1aa432b81f90a3e1674049400d80161afc006800b0c9a05c435392d1199e171402984c0802f002c00d8029002e01040b88bfd1a09006e00b800b0082006c2618b270972022c52a882910564c7c0ae80851605005e00b801f003612e200fc0170082039c01480b5164d005e0148b1f0016120c25e80e70c7a4a74080805317fa01ba005c00b0152002c0208043006e005c03286cc802f002411d95710d41002e119805f006e005c023847900860024073800b00ca56b437587710082086c0358b310ff6007c9c4803d1619005e00b803721ae017a00fc0092b5a1bbc3bb86f10e3a19ec374852b039a1b7c0048645106220bc59690e7160a02bc2a3841b01ca0134b0c8b910a3a02342978515003e165c9778bb6802f00dc021800901ce017c005806502da005c2138045106220bc0478b2e80cb56ec00b82328017017c01b81db01ce010c00495ad0dde1ddc37587710de21c7433d86ed0d0e1ba429581cd0c8a0b3c0208829165601dc2419247160601ec00580c31642151c20d8e3501ca013428e808d00ca036c2cd81b3024a050a03dd24722ca2cac9a99389164901de02180090a562c7a035c00901ce00dc02187ad165e08ccb0d811a80bf039c02180092b5a1bc438e86ed0f0a14ac01b805f14aa1c9411e8a5b149e1eb4a87923514b1017e02180092ae2011e0738043001256b4378871d0a5600dc020808b1be6109c3d685d5168248d4a874037808600240208037008e39045a8404780120734b0486f10ea6011c166823a806f00240208043006e017c1b88d01210e17ac37686db11324e040b08235047e18840f5886115fa07cc13c405f8012010c02f82f101cd017e004804107a208ec2358dd2806f0024020803700be0f444c9823a80bf00dc1db804116a2002402181cd05c21bac3b8807b048a0de49c48b4a806f002402181cd05c21bb439a816d00f6191402092571066080c6d2806b1b5e00dc122814b05c60de45a2831526ba2d2a01bc83300121914101806500d6495c41d883d039a0b8437787770de21c741678077167a01f426c8b91009a151c9f3853f00be13d401b407d81020dc2036c7cb00da2cca020c07d002a01043e58043016608ac036c83100d902ce0208015166501f600a804100f71f2c6cf404180f60334020800900fa01ec00a8043053602cc52e830b0d4102ce004908300120054ad686f10d2e042405990ed08f658842fd826f04d502ce084801500122d2c2ab88952c8e5882020c07d00f6010c00a87bd017a0a4c07380bb00820dc45a58afd02a2042405980ad017d010697d829300820f44ab686b08083039c14994bb11361d3c40d881915f61ac434381092bd2010205dca5d0242226c527407d802a010c03e80bb0d4258143ab86f32b5a028c00440bb80fa010c00a83390176192c05e82ef01ee19840d38109068a018cac985cb26821684af28d13073902ee84180088083010405f40b7903620640a6407d80f600540218a5d021201f2043c44b152d01f600a80e725f6010c3de837306720d1403185fb04d255bc8d48afc80f701f406e8009002a010c073829d010e0bc403d8120810f01f414e801501ba1c3203ec35d0086005403e8a5d01ce4bec00181070f7a08ac0228549010e2bcc2d08b090b7a) (ReplayFast.packedGroup 5 0xa029c25500a5012e12a804a8003086c000405984aa1c3202bc2550ebd014612a8174809f086c372404d83f6000a024c25523d1011e1398002808b09543e340438436141a020c21b04aa49d201fc267000500f60f68002806f07ac001402b822a000a00dc21b03f9005e02e8029007e0284119821b00120cdc08181ed003605fc00b802706ca00ac01b8dd308ba062c138833e806f002c2c182bb00c100ae0f586b902c24e042c9862110c1005e014817f01420c0c1a6803d103a0cfc7b98016803700a4119803f00120284081885f2c1200ac0f581ed006e006c03182710bfa0e842fd841280370cdc10d8103004e006c062821280370d94005809f00b2059c411807301d2006c109403780520284005823306060d3401e937d006d00ae0058117105a1e7a013cee5004e3b947e4802b20a64124a5284e1281d00fe0148338807b00a4119806326fa47ec2fe85fb0fea06f478f4037860600be10981bc805300848b1802901ea00840168255006e00bc14c8451002a08ac1ae84331f0e210404e80aa805f03d4115802d04aa008401b82ed053200bc01f8433007900fe9e191fb240647740078f73040100f60058ebb00ae4502017c255250a014c94e802f059500de01b8015004210cc0168255010603d4115802d04aa0bb401b829900b600842f9803f007a4f0c2f7800f05f247c41998094807b17d46658707023d00de010808b005a002c01b802b00ae09f201bc00b04aa30043e0804f0a3256a4760402180ba0082017c10d01bd00862dd802d04aa03d401084ef0b1a0a14115829921fa0054701842c804300b401082550b76014c005802f00b6460417d40358aea1f1c18593fc805f15f4145827d040e3ed2010c02d0e5e016c10e401f805e002a00ec23303b21afc031842d0312057c023401ba25e0ef200bd42327c64862006c00b02d60a4c03a400180161464022854900fe18b4006807f008a1524a9f800b0a32129c1e88007002e3c2c000801b0465005e1e8800b001a146431f807f0466006c648878b0ea64a0422e87c51e16005c0b4401b95e611742569255192100360068232802f117425387f50036104a006c00d002e002c1e88007078a1464253807f003a0a4c330837302d6011c03a80bd1e1615ba00ec0450f6e0f4428c85490c7e0ecc0288f0b04620d7405e81dd10da55ac084927b24ca1d2c1e6819f024a049c03391d92599005e00683d1000e000c00b8299021a012a00bc00d002e002a00dc3e70f89005e00183d1000e01142a48017021a32443c587810f061a2c8ec86d71ed6067c110822303e6097412d8235054232a432d401780060f44003863f00fe)) (q (ReplayFast.packedGroup 4 0xc00289ab001e375400780210006001435f80bf0112003465b804119a2029c1b3815f1ca5003e002800303b249240108ddf0c2e02fc4d586bf006e499c007803f10924bcc6e7837314a204da007c003000a00dc93392f300421afc007813706e5003e0108003000a011c053815f1bbe185c35f80bf196e03f41b4889f085900160028021000602fc027834500b20004a38400d80423344044805714710016019802100061afc002803d006e003c01f800d0c3610b400a82ef1ade06940d381a90b4204dc018809700463f0c07f401580164f8c038834515920fd468582071f51003e0028021008e330c51c800d8042000c00286bf001a002c6de842d2c3e03ac109400d80420ce2002c003017e32dc1b28003017e002c01086bf0606003c0068cb70009003e00a84ed0606000c00580bf00421afc021801b001e00643808d7f005d005600180bf196e0d940018021017e011c00586bf06060054013800d885a00340174027800602fc012ccb706d1005665b801b14a233c402a850b084a2072004c0bf000700a400a817f066e01c4001805b00a6062c22e80a10052002c004821919a2374c01382c50b05005602e80030052012c01a801500a23754012908080b7017400bccd106d5000e00b8002806b095401a401d8006086c00e400d801a) (q (ReplayFast.packedGroup 3 0xc2948028800700cc00186110006001405c80a50a02001c1b180390bf60e8403c4007800a000c2f3808901721c4a002c05d01ea000c2b380b905da127c64e802d09d6314c05282b10bce0044009850129de0124002917b032a0a549798007001201142e240098016159c05c80692c55001e003851b1121001634080de80070174002800300a6005a001c00300120764002802b00421afc05f8ddf0c2e0034031801d085a457c95787b522ae0c9c09b84250dc62942006c0030042001400580bf007600940584009800a14140028d21000a00ec010800b016200840028009006e22a4ac9816f009a006a002c05d0042) (ReplayFast.packedGroup 1 0x500060174081801f001614a43ff851921323bbc7e98007009e00040c9400780ba040cb1d907c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32407 : (runProg 6 (evenMask 217) (s32407,get4 s32407 0) p32407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h38 h42 h44 h56 h58 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4136,(R (R (R Z7473 u58 58) u85 85) u104 104),(R u1 Z3 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4998 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),Z5653,(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u63 Z3233 63),(R Z6643 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4520 u38 38),(R (R (R Z7672 u28 28) u58 58) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1370,(R Z5113 u124 124),Z1370,Z1370⟩,⟨Z2388,(R Z5791 u38 38),Z2388,Z2388⟩,⟨Z3420,(R (R Z6828 u28 28) u58 58),Z3420,Z3420⟩⟩,⟨⟨Z459,(R Z4772 u84 84),(R Z7786 u58 58),Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5247 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6064 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3642,(R (R Z6996 u44 44) u70 70),Z3642,Z3642⟩⟩,⟨⟨Z710,Z4879,Z710,Z710⟩,⟨Z1906,Z5499,Z1906,Z1906⟩,⟨(R u113 Z2958 113),(R Z6447 u58 58),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3858,(R (R Z7156 u104 104) u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4207 u84 84),(R Z7596 u58 58),(R u65 Z32 65)⟩,⟨(R Z1153 u24 24),(R (R Z5021 u38 38) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,(R Z5700 u124 124),Z2238,Z2238⟩,⟨(R u127 Z3254 127),(R (R Z6682 u44 44) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4608 u38 38),(R (R Z7690 u94 94) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1452,Z5152,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5826 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3464,Z6853,Z3464,Z3464⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4808,(R (R Z7824 u44 44) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1797,(R Z5269 u84 84),Z1797,Z1797⟩,⟨(R (R Z2694 u120 120) u124 124),(R Z6144 u104 104),(R (R Z2694 u120 120) u124 124),(R (R Z2694 u120 120) u124 124)⟩,⟨Z3690,(R (R (R Z7030 u44 44) u58 58) u70 70),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z737 15),(R Z4909 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5541,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3031 63),(R Z6512 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3880,Z7329,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4245 u84 84) u124 124),(R Z7628 u118 118),(R u1 Z90 1)⟩,⟨Z1264,(R (R Z5049 u76 76) u124 124),Z1264,Z1264⟩,⟨Z2319,Z5726,Z2319,Z2319⟩,⟨(R u63 Z3271 63),(R (R Z6712 u58 58) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4733 u76 76),(R Z7719 u94 94),(R u79 Z343 79)⟩,⟨Z1510,Z5179,Z1510,Z1510⟩,⟨(R Z2505 u104 104),(R Z5868 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3522,(R Z6882 u58 58),Z3522,Z3522⟩⟩,⟨⟨(R Z587 u44 44),Z4833,(R (R Z7847 u44 44) u58 58),(R Z587 u44 44)⟩,⟨Z1825,(R Z5291 u84 84),Z1825,Z1825⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6290 u58 58),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3738,(R (R Z7107 u28 28) u94 94),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4929 u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z5564 u124 124),Z2029,Z2029⟩,⟨(R u63 Z3127 63),Z6559,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4000,(R Z7387 u58 58),Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z147,Z4424,(R Z7648 u28 28),Z147⟩,⟨Z1317,(R Z5072 u84 84),Z1317,Z1317⟩,⟨Z2351,(R Z5756 u38 38),Z2351,Z2351⟩,⟨Z3326,(R (R Z6786 u85 85) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z406,Z4753,(R Z7751 u104 104),Z406⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5218 u84 84),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2542 49),(R Z6004 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3596,(R (R Z6966 u44 44) u70 70),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z656 79),(R Z4857 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1865 u104 104),Z5454,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 (R Z2881 u24 24) 56),(R Z6338 u85 85),(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩,⟨Z3773,(R Z7130 u104 104),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z794 79),(R Z4968 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2109,Z5600,Z2109,Z2109⟩,⟨Z3186,(R Z6603 u104 104),Z3186,Z3186⟩,⟨(R Z4071 u76 76),(R Z7445 u85 85),(R Z4071 u76 76),(R Z4071 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4156 u38 38),(R (R (R Z7488 u58 58) u85 85) u118 118),(R u1 Z9 1)⟩,⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R Z5004 u76 76),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨(R Z2211 u44 44),(R Z5661 u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3239 63),(R (R Z6651 u58 58) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z199 1),Z4536,(R (R Z7676 u28 28) u118 118),(R u1 Z199 1)⟩,⟨Z1388,Z5128,Z1388,Z1388⟩,⟨(R Z2395 u106 106),(R Z5802 u38 38),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3436,(R (R Z6837 u94 94) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u42 Z472 42),(R Z4776 u84 84),(R (R Z7796 u58 58) u118 118),(R u42 Z472 42)⟩,⟨Z1751,(R Z5254 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2634 113),(R (R Z6084 u44 44) u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,(R (R Z7008 u58 58) u70 70),Z3649,Z3649⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4892 u124 124),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1913,Z5517,Z1913,Z1913⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6474 u28 28) u44 44),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3862,(R Z7162 u58 58),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4213 u84 84),(R Z7603 u118 118),(R u1 Z37 1)⟩,⟨(R Z1181 u85 85),(R (R (R Z5027 u38 38) u76 76) u124 124),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5708 u38 38),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3258 127),(R (R Z6687 u44 44) u58 58),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4632,(R (R Z7696 u58 58) u94 94),(R u15 Z302 15)⟩,⟨Z1470,(R Z5157 u38 38),Z1470,Z1470⟩,⟨(R Z2475 u44 44),Z5831,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3500,(R Z6865 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z518 15),Z4813,(R (R Z7830 u104 104) u118 118),(R u15 Z518 15)⟩,⟨Z1808,(R (R Z5275 u84 84) u124 124),Z1808,Z1808⟩,⟨(R (R (R Z2698 u84 84) u120 120) u124 124),(R Z6152 u44 44),(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R (R Z2698 u84 84) u120 120) u124 124)⟩,⟨Z3708,(R (R (R Z7036 u58 58) u70 70) u118 118),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z744 79),(R Z4913 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,Z5547,Z1989,Z1989⟩,⟨(R u127 Z3061 127),(R Z6522 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3884,(R Z7337 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4252 u84 84),(R (R Z7633 u28 28) u94 94),(R u65 Z115 65)⟩,⟨Z1274,(R (R Z5056 u76 76) u124 124),Z1274,Z1274⟩,⟨Z2329,Z5731,Z2329,Z2329⟩,⟨(R u127 Z3293 127),(R Z6736 u28 28),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z353,(R Z4738 u76 76),(R (R (R Z7726 u44 44) u58 58) u94 94),Z353⟩,⟨Z1519,Z5186,Z1519,Z1519⟩,⟨(R u113 Z2525 113),(R Z5907 u28 28),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3540,(R (R Z6894 u70 70) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4838,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1834,(R Z5302 u84 84),Z1834,Z1834⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6302 u28 28) u85 85),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3756,(R (R Z7113 u28 28) u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u56 Z2040 56),(R Z5575 u124 124),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u63 Z3140 63),(R Z6566 u58 58),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4008,(R (R (R Z7423 u28 28) u85 85) u94 94),Z4008,Z4008⟩⟩⟩,⟨⟨⟨Z158,Z4456,(R (R Z7653 u28 28) u104 104),Z158⟩,⟨Z1324,Z5094,Z1324,Z1324⟩,⟨Z2358,Z5762,Z2358,Z2358⟩,⟨Z3352,(R Z6811 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z424 1),Z4757,(R Z7758 u58 58),(R u1 Z424 1)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5225 u84 84),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2570 113),Z6016,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3614,(R (R (R Z6975 u28 28) u70 70) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z660 79),Z4863,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1869 u104 104),Z5469,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 (R Z2885 u24 24) 56),(R Z6408 u94 94),(R u56 (R Z2885 u24 24) 56),(R u56 (R Z2885 u24 24) 56)⟩,⟨Z3810,(R Z7136 u58 58),Z3810,Z3810⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4973 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2131 u106 106),Z5613,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3200 u58 58),(R Z6612 u44 44),(R Z3200 u58 58),(R Z3200 u58 58)⟩,⟨(R Z4084 u76 76),(R (R Z7451 u85 85) u118 118),(R Z4084 u76 76),(R Z4084 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4176,(R Z7575 u28 28),(R u65 Z20 65)⟩,⟨Z1037,(R (R Z5010 u76 76) u124 124),Z1037,Z1037⟩,⟨Z2218,(R Z5674 u38 38),Z2218,Z2218⟩,⟨(R u63 Z3244 63),Z6663,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4552,(R (R (R Z7681 u28 28) u44 44) u58 58),(R u1 Z213 1)⟩,⟨Z1393,Z5138,Z1393,Z1393⟩,⟨(R Z2399 u106 106),(R Z5807 u38 38),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3451,Z6842,Z3451,Z3451⟩⟩,⟨⟨Z480,(R (R Z4782 u84 84) u124 124),(R (R Z7802 u58 58) u104 104),Z480⟩,⟨(R Z1762 u106 106),(R (R Z5259 u38 38) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2647,(R (R Z6100 u58 58) u70 70),Z2647,Z2647⟩,⟨Z3666,(R (R (R Z7017 u44 44) u70 70) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z727 15),Z4897,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1922,(R Z5530 u124 124),Z1922,Z1922⟩,⟨(R Z3016 u106 106),(R (R Z6488 u28 28) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3868,(R (R Z7166 u44 44) u58 58),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4219 u38 38) u84 84),(R (R Z7613 u44 44) u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5032 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5715 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3263 127),(R Z6697 u58 58),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4680,(R (R Z7704 u58 58) u94 94),(R u15 Z315 15)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5163 u38 38) u124 124),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2479 u44 44),Z5853,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3508,(R Z6869 u44 44),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z550 79),Z4818,(R (R Z7835 u44 44) u118 118),(R u79 Z550 79)⟩,⟨Z1814,(R (R Z5280 u38 38) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6162 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3716,(R Z7074 u85 85),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z748 79),(R Z4920 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,(R Z5553 u38 38),Z2015,Z2015⟩,⟨(R (R Z3092 u44 44) u58 58),Z6535,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩,⟨Z3950,(R (R Z7342 u28 28) u58 58),Z3950,Z3950⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4348,(R (R Z7640 u28 28) u94 94),(R u65 Z126 65)⟩,⟨(R Z1286 u81 81),(R Z5061 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2340,Z5742,Z2340,Z2340⟩,⟨Z3317,Z6742,Z3317,Z3317⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4742 u38 38) u76 76),(R (R (R Z7732 u58 58) u94 94) u118 118),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5208 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z5980,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3559,(R (R Z6920 u28 28) u70 70),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z622 15),Z4845,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1848,(R Z5309 u84 84),Z1848,Z1848⟩,⟨(R u127 Z2849 127),(R Z6319 u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R (R Z7117 u28 28) u58 58),Z3761,Z3761⟩⟩,⟨⟨(R u15 Z766 15),(R Z4956 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u56 Z2050 56),Z5580,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3154 127),(R Z6576 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4032,(R (R (R Z7429 u28 28) u44 44) u85 85),Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z163,Z4484,(R (R Z7659 u28 28) u58 58),Z163⟩,⟨(R u82 Z1334 82),Z5103,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u42 Z2367 42),Z5775,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3375,(R (R Z6818 u28 28) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z440 65),Z4762,(R (R Z7762 u44 44) u58 58),(R u65 Z440 65)⟩,⟨Z1659,(R Z5231 u84 84),Z1659,Z1659⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6023 u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3618,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3618,Z3618⟩⟩,⟨⟨Z688,(R Z4868 u38 38),Z688,Z688⟩,⟨(R Z1893 u38 38),(R Z5475 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),(R Z6423 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,(R Z7145 u104 104),Z3823,Z3823⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4978 u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u42 Z2141 42),(R Z5621 u38 38),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3215,(R Z6627 u58 58),Z3215,Z3215⟩,⟨(R Z4104 u76 76),(R Z7465 u85 85),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4201 u84 84),(R Z7590 u104 104),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R Z5016 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2229,(R Z5679 u38 38),Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R Z6672 u58 58),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z249,(R Z4584 u124 124),(R (R Z7685 u28 28) u118 118),Z249⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5144,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5813 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3458,(R Z6846 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4803,(R Z7814 u58 58),(R (R Z507 u76 76) u106 106)⟩,⟨Z1787,(R Z5264 u84 84),Z1787,Z1787⟩,⟨(R u56 Z2665 56),(R Z6128 u94 94),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3682,(R (R (R Z7021 u58 58) u70 70) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4904 u76 76) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5536,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z3023 63),(R Z6496 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3876,(R (R Z7172 u58 58) u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4232 u84 84),(R Z7621 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1254,(R Z5043 u76 76),Z1254,Z1254⟩,⟨Z2314,(R Z5720 u38 38),Z2314,Z2314⟩,⟨(R u63 Z3267 63),(R Z6703 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4703 u124 124),(R (R Z7714 u94 94) u104 104),(R u79 Z334 79)⟩,⟨Z1503,Z5168,Z1503,Z1503⟩,⟨(R Z2501 u104 104),Z5859,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3515,(R (R Z6876 u44 44) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z557 79),(R Z4824 u124 124),(R Z7841 u58 58),(R u79 Z557 79)⟩,⟨Z1819,(R Z5286 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2743 113),(R Z6246 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3724,(R (R Z7081 u58 58) u85 85),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4925 u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2024 u104 104),(R Z5558 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6548,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z3992,(R Z7361 u58 58),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4385 u38 38),(R Z7644 u28 28),(R u65 Z130 65)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u58 58),(R Z5065 u84 84),(R (R (R Z1310 u18 18) u28 28) u58 58),(R (R (R Z1310 u18 18) u28 28) u58 58)⟩,⟨Z2345,Z5749,Z2345,Z2345⟩,⟨Z3321,(R Z6747 u58 58),Z3321,Z3321⟩⟩,⟨⟨(R Z379 u24 24),(R Z4747 u76 76),(R Z7740 u58 58),(R Z379 u24 24)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5212 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z5995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z645 79),Z4851,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1858,(R Z5429 u124 124),Z1858,Z1858⟩,⟨(R u56 Z2860 56),(R (R Z6330 u44 44) u85 85),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3765,(R Z7124 u94 94),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z787 79),(R Z4961 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2087 42),(R Z5589 u38 38),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3165 127),Z6591,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4052 u76 76),(R (R (R Z7437 u85 85) u94 94) u104 104),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨Z180,Z4512,(R (R (R Z7668 u28 28) u44 44) u104 104),Z180⟩,⟨(R Z1362 u28 28),Z5107,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2378,(R Z5784 u124 124),Z2378,Z2378⟩,⟨Z3395,(R (R Z6822 u28 28) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z449 65),Z4767,(R Z7775 u58 58),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5238 u38 38) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6032 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3633,(R (R Z6989 u70 70) u94 94),Z3633,Z3633⟩⟩,⟨⟨Z693,(R (R Z4874 u38 38) u124 124),Z693,Z693⟩,⟨Z1899,(R Z5486 u124 124),Z1899,Z1899⟩,⟨(R u113 Z2952 113),(R Z6431 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,(R Z7152 u104 104),Z3830,Z3830⟩⟩,⟨⟨Z941,(R Z4987 u76 76),Z941,Z941⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),Z5638,(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6635 u44 44) u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,⟨(R Z4123 u84 84),(R (R (R Z7469 u44 44) u85 85) u104 104),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4140,(R (R Z7480 u44 44) u85 85),(R u1 Z4 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5001 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2189,(R Z5654 u38 38),Z2189,Z2189⟩,⟨(R u63 Z3234 63),(R (R Z6647 u104 104) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4524,(R (R Z7673 u28 28) u44 44),(R (R Z193 u76 76) u84 84)⟩,⟨Z1371,Z5114,Z1371,Z1371⟩,⟨Z2389,(R Z5792 u38 38),Z2389,Z2389⟩,⟨Z3432,(R Z6829 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z460,(R Z4773 u84 84),(R Z7788 u44 44),Z460⟩,⟨Z1712,(R Z5248 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R (R Z6075 u70 70) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3644,(R Z6998 u70 70),Z3644,Z3644⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4881 u124 124),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1907,(R Z5501 u124 124),Z1907,Z1907⟩,⟨Z2961,(R Z6448 u58 58),Z2961,Z2961⟩,⟨Z3859,(R (R Z7157 u58 58) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4208 u84 84),(R Z7598 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1154 u24 24),(R (R Z5023 u38 38) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2240,(R Z5703 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3255 127),(R (R Z6683 u44 44) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4616 u38 38) u124 124),(R (R Z7692 u44 44) u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1454,Z5153,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5827,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,(R Z6855 u58 58),Z3465,Z3465⟩⟩,⟨⟨Z512,Z4809,(R (R (R Z7825 u44 44) u104 104) u118 118),Z512⟩,⟨Z1798,(R Z5271 u84 84),Z1798,Z1798⟩,⟨(R (R (R Z2695 u84 84) u120 120) u124 124),Z6148,(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R (R Z2695 u84 84) u120 120) u124 124)⟩,⟨Z3691,(R (R Z7032 u70 70) u118 118),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z741 15),(R Z4910 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R Z5542 u38 38),Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R (R Z6514 u44 44) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3881,(R Z7330 u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4247 u84 84) u124 124),(R Z7630 u118 118),(R u1 Z91 1)⟩,⟨Z1265,(R Z5050 u76 76),Z1265,Z1265⟩,⟨Z2326,Z5727,Z2326,Z2326⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R Z6719 u28 28) u70 70),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4734 u76 76) u84 84),(R (R Z7722 u58 58) u94 94),(R u79 Z344 79)⟩,⟨Z1512,(R Z5181 u124 124),Z1512,Z1512⟩,⟨(R u49 Z2510 49),Z5883,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3524,(R (R Z6883 u58 58) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4834,(R (R (R Z7848 u44 44) u58 58) u118 118),(R (R Z588 u28 28) u44 44)⟩,⟨Z1828,(R Z5298 u84 84),Z1828,Z1828⟩,⟨Z2806,(R Z6291 u58 58),Z2806,Z2806⟩,⟨Z3739,(R Z7108 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4931 u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u56 Z2036 56),Z5565,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u63 Z3128 63),(R Z6563 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4004,(R Z7389 u44 44),Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z149,(R Z4436 u38 38),(R Z7649 u28 28),Z149⟩,⟨Z1318,Z5088,Z1318,Z1318⟩,⟨Z2352,(R Z5757 u38 38),Z2352,Z2352⟩,⟨Z3327,(R Z6790 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z414 1),Z4754,(R (R Z7752 u104 104) u118 118),(R u1 Z414 1)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5220 u84 84) u124 124),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2544 49),Z6008,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3598,(R (R Z6970 u58 58) u70 70),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z657 79),Z4858,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1866 u104 104),(R Z5455 u38 38),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 (R Z2882 u24 24) 56),(R (R Z6347 u58 58) u85 85),(R u56 (R Z2882 u24 24) 56),(R u56 (R Z2882 u24 24) 56)⟩,⟨Z3774,(R Z7132 u44 44),Z3774,Z3774⟩⟩,⟨⟨(R Z810 u76 76),(R Z4969 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2121,Z5604,Z2121,Z2121⟩,⟨Z3197,(R Z6604 u104 104),Z3197,Z3197⟩,⟨(R Z4073 u76 76),(R (R Z7446 u85 85) u104 104),(R Z4073 u76 76),(R Z4073 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4160,(R (R Z7571 u28 28) u104 104),(R u1 Z12 1)⟩,⟨(R (R (R Z992 u18 18) u24 24) u28 28),(R Z5006 u76 76),(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R Z992 u18 18) u24 24) u28 28)⟩,⟨(R Z2212 u44 44),(R Z5663 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3240 63),(R (R Z6652 u58 58) u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4540,(R (R Z7677 u28 28) u58 58),(R u1 Z200 1)⟩,⟨Z1389,(R Z5129 u38 38),Z1389,Z1389⟩,⟨(R Z2396 u106 106),(R Z5803 u38 38),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3437,(R (R Z6838 u58 58) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u42 Z474 42),(R Z4778 u84 84),(R Z7797 u104 104),(R u42 Z474 42)⟩,⟨(R Z1759 u106 106),(R (R Z5256 u84 84) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2635 113),(R Z6088 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,(R (R Z7011 u44 44) u70 70),Z3661,Z3661⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4893,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1918,Z5522,Z1918,Z1918⟩,⟨(R Z3013 u124 124),(R (R Z6476 u28 28) u44 44),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z3863,(R Z7163 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4215 u84 84),(R Z7604 u58 58),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5028 u38 38) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5709,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3259 127),(R (R Z6688 u44 44) u58 58),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4636,(R (R Z7698 u94 94) u104 104),(R u15 Z305 15)⟩,⟨Z1471,(R Z5159 u38 38),Z1471,Z1471⟩,⟨(R Z2476 u44 44),(R Z5833 u124 124),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3501,(R Z6866 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z519 15),Z4815,(R (R Z7831 u58 58) u104 104),(R u15 Z519 15)⟩,⟨Z1809,(R Z5276 u84 84),Z1809,Z1809⟩,⟨(R (R (R Z2699 u84 84) u120 120) u124 124),Z6156,(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R (R Z2699 u84 84) u120 120) u124 124)⟩,⟨Z3710,(R Z7067 u58 58),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z745 79),(R Z4916 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2001,(R Z5549 u124 124),Z2001,Z2001⟩,⟨(R u127 Z3062 127),(R (R Z6526 u94 94) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3885,(R (R Z7338 u28 28) u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4320,(R (R (R Z7636 u28 28) u94 94) u104 104),(R u65 Z116 65)⟩,⟨(R Z1282 u81 81),(R Z5058 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2330,Z5738,Z2330,Z2330⟩,⟨(R u127 Z3294 127),(R Z6737 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z354,(R Z4739 u76 76),(R (R Z7728 u94 94) u118 118),Z354⟩,⟨(R Z1521 u22 22),(R Z5188 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2526 113),(R Z5911 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3542,(R (R Z6896 u44 44) u70 70),Z3542,Z3542⟩⟩,⟨⟨Z618,(R Z4840 u38 38),Z618,Z618⟩,⟨Z1837,(R Z5303 u84 84),Z1837,Z1837⟩,⟨(R u63 Z2826 63),(R Z6310 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R Z7114 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4936 u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u56 Z2047 56),Z5576,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 Z3151 127),(R Z6567 u58 58),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4016 u38 38),(R (R Z7424 u28 28) u85 85),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩⟩,⟨⟨⟨Z159,Z4468,(R (R Z7655 u28 28) u44 44),Z159⟩,⟨(R u82 Z1328 82),Z5096,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u42 Z2360 42),Z5763,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z426 1),Z4758,(R Z7759 u44 44),(R u1 Z426 1)⟩,⟨(R u88 Z1649 88),(R (R Z5226 u38 38) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6018,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3615,(R (R (R Z6977 u28 28) u44 44) u70 70),Z3615,Z3615⟩⟩,⟨⟨Z669,Z4864,Z669,Z669⟩,⟨(R Z1870 u104 104),(R Z5471 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2912,Z6410,Z2912,Z2912⟩,⟨Z3813,Z7139,Z3813,Z3813⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z4974 u76 76),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R Z2133 u106 106),Z5616,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3202 u58 58),Z6616,(R Z3202 u58 58),(R Z3202 u58 58)⟩,⟨(R (R Z4088 u38 38) u76 76),(R (R Z7452 u58 58) u85 85),(R (R Z4088 u38 38) u76 76),(R (R Z4088 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R (R Z7576 u28 28) u118 118),(R u65 Z21 65)⟩,⟨Z1038,(R Z5011 u76 76),Z1038,Z1038⟩,⟨Z2219,(R Z5675 u38 38),Z2219,Z2219⟩,⟨(R u63 Z3247 63),(R Z6668 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4556 u38 38),(R Z7682 u28 28),(R u65 Z233 65)⟩,⟨Z1421,(R Z5139 u38 38),Z1421,Z1421⟩,⟨(R Z2400 u106 106),(R (R Z5809 u38 38) u124 124),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3452,(R Z6843 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z491,(R Z4783 u84 84),(R Z7803 u44 44),Z491⟩,⟨(R Z1763 u106 106),(R Z5260 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2652 56),Z6120,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3668,(R (R Z7018 u70 70) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z728 15),(R Z4899 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,Z5532,Z1923,Z1923⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z6492 u28 28) u58 58),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨Z3873,(R Z7168 u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4220 u38 38) u84 84),(R Z7615 u104 104),(R u65 Z63 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z5034 u76 76) u124 124),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5716,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3264,(R Z6699 u58 58),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z320 15),Z4692,(R (R Z7707 u44 44) u94 94),(R u15 Z320 15)⟩,⟨(R Z1496 u94 94),(R Z5164 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2492,(R Z5855 u124 124),Z2492,Z2492⟩,⟨Z3510,Z6870,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z551 79),Z4820,(R (R Z7836 u44 44) u58 58),(R u79 Z551 79)⟩,⟨Z1815,(R (R Z5281 u38 38) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2718 49),(R Z6164 u118 118),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3718,(R (R Z7075 u85 85) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4922 u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,(R Z5554 u38 38),Z2016,Z2016⟩,⟨(R (R Z3093 u28 28) u58 58),Z6540,(R (R Z3093 u28 28) u58 58),(R (R Z3093 u28 28) u58 58)⟩,⟨Z3954,(R (R Z7348 u44 44) u94 94),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,(R (R (R Z7641 u28 28) u94 94) u118 118),(R u65 Z127 65)⟩,⟨(R Z1287 u81 81),(R Z5062 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,Z5743,Z2342,Z2342⟩,⟨Z3318,Z6744,Z3318,Z3318⟩⟩,⟨⟨(R Z376 u24 24),(R Z4743 u76 76),(R Z7734 u104 104),(R Z376 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5209 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5982 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3561,(R (R Z6931 u58 58) u70 70),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z630 15),Z4848,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1852,(R (R Z5312 u84 84) u124 124),Z1852,Z1852⟩,⟨(R u127 Z2850 127),(R (R Z6323 u85 85) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,(R Z7118 u94 94),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4957 u38 38) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2052 u38 38),(R Z5582 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3162 127),Z6580,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4036,(R (R Z7431 u28 28) u85 85),Z4036,Z4036⟩⟩⟩,⟨⟨⟨Z164,Z4492,(R (R Z7665 u28 28) u118 118),Z164⟩,⟨(R Z1337 u94 94),Z5104,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2372 u38 38),Z5779,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3378,(R Z6819 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z441 65),Z4763,(R Z7765 u58 58),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5233 u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R Z6024 u118 118),Z2594,Z2594⟩,⟨Z3619,(R (R (R Z6981 u28 28) u58 58) u70 70),Z3619,Z3619⟩⟩,⟨⟨Z689,(R Z4870 u38 38),Z689,Z689⟩,⟨(R Z1894 u38 38),(R Z5477 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6424 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3826,Z7146,Z3826,Z3826⟩⟩,⟨⟨Z917,(R Z4979 u76 76),Z917,Z917⟩,⟨(R u42 Z2143 42),(R (R Z5623 u38 38) u124 124),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3224 u118 118),(R Z6628 u58 58),(R Z3224 u118 118),(R Z3224 u118 118)⟩,⟨(R Z4108 u76 76),(R (R Z7466 u85 85) u118 118),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4203 u84 84),(R Z7592 u44 44),(R u65 Z27 65)⟩,⟨Z1129,(R Z5017 u76 76),Z1129,Z1129⟩,⟨Z2235,Z5693,Z2235,Z2235⟩,⟨(R u127 Z3251 127),(R Z6676 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z258,(R Z4592 u38 38),(R (R Z7686 u28 28) u58 58),Z258⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5146 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5816 u38 38) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,(R Z6847 u58 58),Z3460,Z3460⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4804 u38 38),(R (R Z7818 u44 44) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1788,(R (R Z5266 u84 84) u124 124),Z1788,Z1788⟩,⟨(R u56 Z2666 56),Z6130,(R u56 Z2666 56),(R u56 Z2666 56)⟩,⟨Z3684,(R (R Z7022 u44 44) u70 70),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z733 15),(R Z4906 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5537,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3024 63),(R (R Z6506 u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3877,(R Z7299 u85 85),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4237 u84 84),(R Z7624 u44 44),(R u65 Z70 65)⟩,⟨Z1256,(R (R Z5045 u76 76) u124 124),Z1256,Z1256⟩,⟨Z2316,(R Z5721 u38 38),Z2316,Z2316⟩,⟨(R u63 Z3268 63),(R Z6706 u58 58),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4708,(R (R Z7715 u94 94) u104 104),(R u79 Z335 79)⟩,⟨Z1504,(R Z5170 u124 124),Z1504,Z1504⟩,⟨(R Z2502 u104 104),(R Z5862 u124 124),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3517,(R (R Z6877 u44 44) u58 58),Z3517,Z3517⟩⟩,⟨⟨(R Z562 u76 76),Z4825,(R (R Z7842 u58 58) u118 118),(R Z562 u76 76)⟩,⟨Z1821,(R Z5287 u84 84),Z1821,Z1821⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6276 u44 44),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3733,(R Z7095 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4926 u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2025 u104 104),Z5560,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u58 58),(R Z6551 u44 44),(R (R (R Z3097 u28 28) u44 44) u58 58),(R (R (R Z3097 u28 28) u44 44) u58 58)⟩,⟨Z3993,(R Z7365 u44 44),Z3993,Z3993⟩⟩⟩,⟨⟨⟨Z139,(R Z4387 u38 38),(R (R Z7645 u28 28) u104 104),Z139⟩,⟨(R (R (R Z1312 u18 18) u28 28) u58 58),(R Z5067 u84 84),(R (R (R Z1312 u18 18) u28 28) u58 58),(R (R (R Z1312 u18 18) u28 28) u58 58)⟩,⟨Z2347,(R Z5752 u124 124),Z2347,Z2347⟩,⟨Z3323,(R (R Z6781 u28 28) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4749 u76 76) u124 124),(R Z7743 u44 44),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5213 u38 38) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z5996,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z646 79),Z4853,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1859,Z5439,Z1859,Z1859⟩,⟨(R u56 Z2862 56),(R (R Z6331 u44 44) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩,⟨Z3767,(R Z7125 u94 94),Z3767,Z3767⟩⟩,⟨⟨(R u79 Z788 79),(R Z4962 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2089 42),Z5594,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3166 127),(R Z6596 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R (R Z4053 u76 76) u84 84),(R (R (R Z7439 u44 44) u85 85) u94 94),(R (R Z4053 u76 76) u84 84),(R (R Z4053 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4516,(R (R Z7669 u28 28) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1364 u28 28),Z5109,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2382,Z5785,Z2382,Z2382⟩,⟨Z3397,(R (R Z6824 u28 28) u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z450 65),(R Z4769 u84 84),(R (R Z7777 u44 44) u104 104),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5242 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6052 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3635,Z3635⟩⟩,⟨⟨Z694,(R Z4875 u38 38),Z694,Z694⟩,⟨Z1900,Z5487,Z1900,Z1900⟩,⟨(R u113 Z2953 113),Z6438,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3831,(R (R Z7153 u44 44) u104 104),Z3831,Z3831⟩⟩,⟨⟨Z963,(R Z4990 u76 76),Z963,Z963⟩,⟨(R (R u42 Z2158 42) u44 44),Z5643,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z6636 u44 44) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,⟨(R Z4124 u84 84),(R (R Z7470 u85 85) u104 104),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4144,(R (R (R Z7482 u44 44) u58 58) u85 85),(R u1 Z7 1)⟩,⟨(R Z969 u81 81),(R Z5002 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2204,Z5655,Z2204,Z2204⟩,⟨(R u63 Z3235 63),(R (R Z6649 u58 58) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z194,Z4529,(R Z7674 u28 28),Z194⟩,⟨Z1381,(R Z5118 u38 38),Z1381,Z1381⟩,⟨Z2390,(R (R Z5794 u38 38) u124 124),Z2390,Z2390⟩,⟨Z3433,(R (R Z6832 u94 94) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u42 Z463 42),(R Z4774 u84 84),(R Z7793 u58 58),(R u42 Z463 42)⟩,⟨(R Z1735 u38 38),(R (R Z5249 u38 38) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6080 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3645,(R (R Z6999 u70 70) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R Z719 u70 70),Z4882,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1911,(R Z5504 u124 124),Z1911,Z1911⟩,⟨Z2998,(R Z6454 u28 28),Z2998,Z2998⟩,⟨Z3860,(R Z7158 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R Z4209 u84 84),Z7601,Z35⟩,⟨(R u88 Z1161 88),(R (R Z5024 u38 38) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2241,Z5704,Z2241,Z2241⟩,⟨(R u127 Z3256 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4620 u38 38),(R Z7694 u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨Z1456,(R Z5155 u124 124),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5828,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3467,(R Z6863 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z513 15),(R Z4811 u124 124),(R (R (R Z7826 u44 44) u58 58) u104 104),(R u15 Z513 15)⟩,⟨Z1799,(R Z5272 u84 84),Z1799,Z1799⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z6150 u44 44),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3701,(R (R Z7033 u58 58) u70 70),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z742 79),(R Z4911 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1978,Z5543,Z1978,Z1978⟩,⟨(R u127 Z3056 127),(R (R Z6516 u44 44) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3882,(R Z7333 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4249 u84 84),(R Z7631 u58 58),(R u1 Z92 1)⟩,⟨Z1267,(R (R Z5052 u76 76) u124 124),Z1267,Z1267⟩,⟨Z2327,Z5728,Z2327,Z2327⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R Z6724 u70 70) u104 104),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4736 u76 76),(R (R Z7724 u44 44) u94 94),(R u79 Z346 79)⟩,⟨Z1513,Z5183,Z1513,Z1513⟩,⟨(R u49 Z2514 49),(R Z5895 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3525,(R (R Z6889 u28 28) u70 70),Z3525,Z3525⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4836 u124 124),(R Z7850 u58 58),(R (R Z589 u28 28) u44 44)⟩,⟨Z1830,(R Z5299 u84 84),Z1830,Z1830⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6292 u58 58),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3741,(R Z7109 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4932 u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u56 Z2038 56),Z5572,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u63 Z3137 63),(R Z6564 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z4005,(R (R Z7390 u44 44) u118 118),Z4005,Z4005⟩⟩⟩,⟨⟨⟨Z152,Z4440,(R (R Z7650 u28 28) u118 118),Z152⟩,⟨(R u82 Z1322 82),Z5089,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u42 Z2354 42),(R (R Z5759 u38 38) u124 124),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3328,(R (R Z6792 u58 58) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z415 1),Z4755,(R (R Z7753 u58 58) u104 104),(R u1 Z415 1)⟩,⟨(R Z1629 u28 28),(R Z5221 u84 84),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2547 49),(R Z6011 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3602,(R (R (R Z6971 u28 28) u70 70) u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z658 79),(R Z4859 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1867 u104 104),(R Z5462 u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 (R Z2883 u24 24) 56),(R (R Z6348 u58 58) u85 85),(R u56 (R Z2883 u24 24) 56),(R u56 (R Z2883 u24 24) 56)⟩,⟨Z3793,Z7134,Z3793,Z3793⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4970 u38 38) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2125,(R Z5608 u38 38),Z2125,Z2125⟩,⟨(R Z3198 u58 58),Z6608,(R Z3198 u58 58),(R Z3198 u58 58)⟩,⟨(R Z4076 u76 76),(R (R Z7448 u44 44) u85 85),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4168,(R (R Z7573 u28 28) u44 44),(R u1 Z18 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5007 u76 76),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2214 u44 44),Z5671,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3241 63),(R Z6655 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4545 u124 124),(R (R Z7679 u28 28) u44 44),(R u1 Z201 1)⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨(R Z2397 u106 106),(R (R Z5805 u38 38) u124 124),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3439,Z6839,Z3439,Z3439⟩⟩,⟨⟨(R u42 Z475 42),(R Z4779 u84 84),(R (R Z7798 u44 44) u104 104),(R u42 Z475 42)⟩,⟨(R Z1760 u106 106),(R Z5257 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2636 113),(R Z6090 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3663,(R (R Z7015 u58 58) u70 70),Z3663,Z3663⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4894,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1919,(R Z5523 u38 38),Z1919,Z1919⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6483 u28 28),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z3864,(R Z7164 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4216 u84 84),Z7609,(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5030 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5712,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3260 127),Z6691,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4648,(R (R Z7700 u44 44) u94 94),(R u15 Z308 15)⟩,⟨Z1492,(R Z5160 u38 38),Z1492,Z1492⟩,⟨(R Z2477 u44 44),Z5834,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3505,(R (R Z6867 u104 104) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z524 15),Z4816,(R (R (R Z7832 u58 58) u104 104) u118 118),(R u15 Z524 15)⟩,⟨Z1812,(R (R Z5277 u38 38) u84 84),Z1812,Z1812⟩,⟨Z2700,Z6158,Z2700,Z2700⟩,⟨Z3713,(R (R Z7070 u28 28) u85 85),Z3713,Z3713⟩⟩,⟨⟨(R u79 Z746 79),(R Z4917 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2002,Z5550,Z2002,Z2002⟩,⟨(R u127 Z3063 127),(R (R Z6531 u58 58) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3886,(R Z7340 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4336 u38 38),(R (R (R Z7638 u28 28) u44 44) u94 94),(R u65 Z117 65)⟩,⟨(R Z1283 u81 81),(R Z5059 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2338,Z5739,Z2338,Z2338⟩,⟨(R u127 Z3300 127),Z6738,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z360,(R Z4740 u76 76),(R (R Z7730 u94 94) u118 118),Z360⟩,⟨(R Z1525 u22 22),Z5189,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2527 113),Z5931,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3553,(R (R Z6899 u70 70) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z619 15),Z4843,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1846,(R (R Z5305 u84 84) u124 124),Z1846,Z1846⟩,⟨(R u127 Z2846 127),(R Z6312 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7115 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z764 15),(R Z4952 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2048,Z5577,Z2048,Z2048⟩,⟨(R u127 Z3152 127),(R Z6568 u58 58),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4020,(R (R Z7426 u28 28) u85 85),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z160,Z4476,(R Z7657 u28 28),Z160⟩,⟨(R u82 Z1329 82),Z5098,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u42 Z2361 42),Z5764,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3359,Z6815,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z434 65),(R Z4759 u38 38),(R Z7760 u44 44),(R u65 Z434 65)⟩,⟨(R u88 Z1650 88),(R Z5227 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2575 113),Z6019,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3616,(R (R Z6978 u28 28) u70 70),Z3616,Z3616⟩⟩,⟨⟨Z671,(R Z4866 u124 124),Z671,Z671⟩,⟨Z1871,Z5472,Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z6412,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3816,(R Z7143 u118 118),Z3816,Z3816⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z4975 u76 76),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R Z2134 u106 106),(R Z5617 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3203 u58 58),Z6619,(R Z3203 u58 58),(R Z3203 u58 58)⟩,⟨(R Z4092 u76 76),(R Z7453 u85 85),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4197 u84 84),(R (R Z7577 u28 28) u58 58),(R u65 Z23 65)⟩,⟨(R Z1045 u22 22),(R (R Z5012 u38 38) u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2223,(R Z5676 u38 38),Z2223,Z2223⟩,⟨(R u127 Z3248 127),(R Z6669 u58 58),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4568,(R (R Z7683 u28 28) u118 118),(R u65 Z238 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5140,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2401,(R Z5810 u38 38),Z2401,Z2401⟩,⟨Z3455,Z6844,Z3455,Z3455⟩⟩,⟨⟨Z502,Z4799,(R Z7807 u58 58),Z502⟩,⟨Z1765,(R Z5262 u84 84),Z1765,Z1765⟩,⟨(R u56 Z2658 56),(R Z6122 u28 28),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3670,(R (R Z7019 u70 70) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z730 15),Z4900,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1955,(R Z5533 u38 38),Z1955,Z1955⟩,⟨Z3018,(R Z6494 u94 94),Z3018,Z3018⟩,⟨Z3874,(R Z7169 u58 58),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4229 u84 84),(R (R Z7617 u58 58) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1235,(R Z5035 u76 76),Z1235,Z1235⟩,⟨Z2295,(R Z5717 u38 38),Z2295,Z2295⟩,⟨(R u63 Z3265 63),(R Z6700 u58 58),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4696,(R (R Z7712 u94 94) u104 104),(R u79 Z328 79)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5166,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2493,Z5856,Z2493,Z2493⟩,⟨Z3512,(R Z6873 u58 58),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z555 79),Z4821,(R Z7839 u58 58),(R u79 Z555 79)⟩,⟨Z1817,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6167 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3719,(R (R Z7077 u44 44) u85 85),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4923 u76 76) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2019,(R Z5555 u38 38),Z2019,Z2019⟩,⟨(R (R (R Z3094 u28 28) u44 44) u58 58),(R Z6543 u104 104),(R (R (R Z3094 u28 28) u44 44) u58 58),(R (R (R Z3094 u28 28) u44 44) u58 58)⟩,⟨(R Z3976 u76 76),(R (R Z7352 u58 58) u94 94),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4356,(R (R (R Z7642 u28 28) u58 58) u94 94),(R u65 Z128 65)⟩,⟨Z1288,(R Z5063 u84 84),Z1288,Z1288⟩,⟨Z2343,(R Z5745 u124 124),Z2343,Z2343⟩,⟨Z3319,Z6745,Z3319,Z3319⟩⟩,⟨⟨(R Z377 u24 24),(R Z4745 u76 76),(R Z7736 u44 44),(R Z377 u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5210 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z5991,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3563,(R (R (R Z6934 u28 28) u70 70) u85 85),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z634 15),Z4849,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1853,(R Z5422 u38 38),Z1853,Z1853⟩,⟨(R u127 Z2852 127),(R (R Z6324 u85 85) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,(R (R Z7121 u94 94) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z768 15),(R Z4958 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,Z5583,Z2083,Z2083⟩,⟨(R u127 Z3163 127),(R Z6584 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4049 u76 76),(R (R (R Z7432 u28 28) u85 85) u118 118),(R Z4049 u76 76),(R Z4049 u76 76)⟩⟩⟩,⟨⟨⟨Z165,Z4496,(R (R Z7666 u28 28) u58 58),Z165⟩,⟨Z1341,Z5105,Z1341,Z1341⟩,⟨Z2376,(R Z5781 u124 124),Z2376,Z2376⟩,⟨Z3380,(R Z6820 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z446 65),Z4764,(R Z7767 u58 58),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5234 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6027 u58 58),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3620,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z690,(R Z4871 u38 38),Z690,Z690⟩,⟨(R Z1896 u38 38),(R (R Z5479 u38 38) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),Z6428,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3828,(R Z7147 u44 44),Z3828,Z3828⟩⟩,⟨⟨Z922,(R Z4980 u76 76),Z922,Z922⟩,⟨(R u42 Z2145 42),Z5628,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6631 u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,⟨(R Z4120 u76 76),(R (R Z7467 u58 58) u85 85),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4204 u84 84),Z7594,(R u65 Z28 65)⟩,⟨Z1141,(R (R Z5019 u76 76) u124 124),Z1141,Z1141⟩,⟨Z2236,Z5694,Z2236,Z2236⟩,⟨(R u127 Z3252 127),(R Z6679 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4600 u38 38),(R (R (R Z7687 u28 28) u58 58) u118 118),(R Z268 u22 22)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5148 u38 38),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5823,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3462,(R Z6849 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4805,(R (R Z7821 u104 104) u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨Z1789,(R Z5267 u84 84),Z1789,Z1789⟩,⟨Z2667,Z6140,Z2667,Z2667⟩,⟨Z3686,(R (R Z7026 u58 58) u70 70),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z734 15),(R Z4907 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5538,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3025 63),(R (R Z6507 u94 94) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3878,(R Z7325 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4239 u84 84),(R (R Z7626 u44 44) u58 58),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1260,(R Z5046 u76 76),Z1260,Z1260⟩,⟨Z2317,(R (R Z5723 u38 38) u124 124),Z2317,Z2317⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z6707 u58 58),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4716 u124 124),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z340 79)⟩,⟨Z1506,Z5171,Z1506,Z1506⟩,⟨Z2503,(R Z5864 u124 124),Z2503,Z2503⟩,⟨Z3519,(R Z6879 u118 118),Z3519,Z3519⟩⟩,⟨⟨Z567,Z4827,(R (R Z7845 u44 44) u58 58),Z567⟩,⟨Z1822,(R Z5288 u84 84),Z1822,Z1822⟩,⟨(R u56 Z2755 56),Z6280,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3735,(R Z7105 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4927 u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),Z5561,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3124,(R Z6552 u44 44),Z3124,Z3124⟩,⟨Z3995,(R Z7368 u118 118),Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z141,(R Z4416 u124 124),(R Z7646 u28 28),Z141⟩,⟨(R (R (R Z1314 u18 18) u28 28) u58 58),(R Z5069 u84 84),(R (R (R Z1314 u18 18) u28 28) u58 58),(R (R (R Z1314 u18 18) u28 28) u58 58)⟩,⟨Z2348,(R Z5753 u38 38),Z2348,Z2348⟩,⟨Z3324,(R Z6783 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u88 Z396 88),(R Z4750 u76 76),(R Z7747 u58 58),(R u88 Z396 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5216 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6000,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3579,(R (R (R Z6945 u58 58) u70 70) u85 85),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z647 79),Z4854,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1860,Z5442,Z1860,Z1860⟩,⟨(R u56 Z2865 56),(R (R Z6332 u44 44) u85 85),(R u56 Z2865 56),(R u56 Z2865 56)⟩,⟨Z3769,(R (R Z7126 u94 94) u118 118),Z3769,Z3769⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4964 u76 76) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u42 Z2093 42),Z5598,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z3175,(R Z6599 u58 58),Z3175,Z3175⟩,⟨(R (R Z4055 u76 76) u84 84),(R (R Z7441 u85 85) u94 94),(R (R Z4055 u76 76) u84 84),(R (R Z4055 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4517 u38 38),(R (R Z7670 u28 28) u104 104),(R Z189 u76 76)⟩,⟨(R Z1366 u28 28),Z5110,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2383,(R Z5788 u124 124),Z2383,Z2383⟩,⟨Z3399,(R Z6826 u28 28),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z452 65),(R Z4770 u84 84),(R Z7779 u104 104),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5243 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6054 u28 28) u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3639,(R (R (R Z6991 u58 58) u70 70) u94 94),Z3639,Z3639⟩⟩,⟨⟨Z695,Z4877,Z695,Z695⟩,⟨Z1901,(R Z5497 u124 124),Z1901,Z1901⟩,⟨(R u113 Z2955 113),Z6439,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3832,(R Z7154 u104 104),Z3832,Z3832⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z4991 u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z5645 u124 124),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6639 u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,⟨Z4132,(R (R Z7471 u85 85) u104 104),Z4132,Z4132⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4152,(R (R Z7487 u58 58) u85 85),(R u1 Z8 1)⟩,⟨Z980,(R (R Z5003 u38 38) u76 76),Z980,Z980⟩,⟨(R Z2210 u44 44),Z5659,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z6650 u58 58) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4532,(R Z7675 u28 28),(R u1 Z195 1)⟩,⟨Z1387,Z5123,Z1387,Z1387⟩,⟨Z2394,(R Z5795 u38 38),Z2394,Z2394⟩,⟨Z3434,(R Z6836 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z471,(R (R Z4775 u38 38) u84 84),(R Z7795 u58 58),Z471⟩,⟨Z1750,(R Z5253 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2633 113),(R (R Z6082 u44 44) u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3647,(R (R Z7000 u58 58) u70 70),Z3647,Z3647⟩⟩,⟨⟨(R Z720 u94 94),Z4889,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1912,(R Z5508 u124 124),Z1912,Z1912⟩,⟨Z3009,(R (R Z6466 u28 28) u104 104),Z3009,Z3009⟩,⟨Z3861,Z7159,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4212 u84 84),Z7602,(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R (R Z5025 u38 38) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2273,(R Z5707 u124 124),Z2273,Z2273⟩,⟨(R u127 Z3257 127),(R (R Z6686 u44 44) u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z300,Z4628,(R (R Z7695 u94 94) u118 118),Z300⟩,⟨Z1467,Z5156,Z1467,Z1467⟩,⟨Z2454,(R Z5830 u124 124),Z2454,Z2454⟩,⟨Z3498,(R (R Z6864 u44 44) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z517 15),Z4812,(R (R Z7829 u58 58) u104 104),(R u15 Z517 15)⟩,⟨Z1800,(R Z5273 u84 84),Z1800,Z1800⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6151 u44 44),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3703,(R (R Z7035 u58 58) u70 70),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4912 u38 38) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1980,Z5546,Z1980,Z1980⟩,⟨(R u127 Z3057 127),(R Z6519 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3883,(R (R Z7336 u28 28) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4251 u84 84),(R (R Z7632 u58 58) u118 118),(R u1 Z104 1)⟩,⟨Z1268,(R Z5053 u76 76),Z1268,Z1268⟩,⟨Z2328,(R Z5730 u124 124),Z2328,Z2328⟩,⟨(R u63 Z3274 63),(R (R Z6730 u58 58) u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z349,(R Z4737 u76 76),(R (R (R Z7725 u44 44) u94 94) u118 118),Z349⟩,⟨Z1516,(R Z5185 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z5903,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R (R Z6890 u70 70) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4837,(R (R Z7852 u58 58) u118 118),(R (R Z590 u28 28) u44 44)⟩,⟨Z1831,(R (R Z5301 u84 84) u124 124),Z1831,Z1831⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6300 u85 85),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3746,(R (R Z7111 u28 28) u104 104),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4933 u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,Z5573,Z2039,Z2039⟩,⟨(R u63 Z3139 63),(R Z6565 u58 58),(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨Z4007,(R (R Z7422 u58 58) u85 85),Z4007,Z4007⟩⟩⟩,⟨⟨⟨Z155,Z4452,(R (R Z7651 u28 28) u58 58),Z155⟩,⟨(R u82 Z1323 82),(R Z5093 u38 38),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u42 Z2355 42),(R Z5760 u38 38),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3351,Z6808,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z421 1),Z4756,(R Z7754 u44 44),(R u1 Z421 1)⟩,⟨(R Z1630 u24 24),(R Z5224 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),(R Z6012 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3613,(R (R Z6972 u28 28) u70 70),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z659 79),Z4860,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1868,(R Z5464 u38 38),Z1868,Z1868⟩,⟨(R u56 (R Z2884 u24 24) 56),(R Z6402 u28 28),(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩,⟨Z3794,(R Z7135 u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4971 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2130 u106 106),Z5609,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3199 u58 58),(R Z6611 u44 44),(R Z3199 u58 58),(R Z3199 u58 58)⟩,⟨(R Z4080 u76 76),(R Z7450 u85 85),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4172,(R Z7574 u28 28),(R u65 Z19 65)⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R Z5008 u76 76),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z2217,(R Z5672 u38 38),Z2217,Z2217⟩,⟨(R u63 Z3242 63),(R Z6656 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4547 u124 124),(R (R (R Z7680 u28 28) u44 44) u118 118),(R u1 Z211 1)⟩,⟨Z1392,(R Z5136 u124 124),Z1392,Z1392⟩,⟨Z2398,(R Z5806 u38 38),Z2398,Z2398⟩,⟨Z3445,(R Z6841 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u42 Z478 42),(R Z4780 u84 84),(R Z7799 u104 104),(R u42 Z478 42)⟩,⟨Z1761,(R Z5258 u84 84),Z1761,Z1761⟩,⟨Z2645,(R (R Z6099 u58 58) u70 70),Z2645,Z2645⟩,⟨Z3665,(R (R Z7016 u70 70) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z726 15),(R Z4896 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,Z5528,Z1920,Z1920⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z6486 u28 28) u118 118),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z3866,(R (R Z7165 u44 44) u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4217 u38 38) u84 84),(R Z7612 u104 104),(R u1 Z42 1)⟩,⟨(R u88 Z1216 88),(R Z5031 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5713,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3261 127),(R Z6696 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4676,(R Z7702 u94 94),(R u15 Z309 15)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5161 u38 38),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2478,(R Z5837 u124 124),Z2478,Z2478⟩,⟨Z3506,(R (R Z6868 u58 58) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z531 15),(R Z4817 u38 38),(R Z7833 u44 44),(R u15 Z531 15)⟩,⟨Z1813,(R (R Z5279 u38 38) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6159,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3715,(R (R Z7071 u85 85) u94 94),Z3715,Z3715⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4919 u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2003,(R Z5551 u38 38),Z2003,Z2003⟩,⟨(R Z3068 u124 124),(R (R Z6532 u58 58) u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨Z3934,(R (R Z7341 u28 28) u118 118),Z3934,Z3934⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4340,(R (R Z7639 u28 28) u94 94),(R u65 Z118 65)⟩,⟨(R Z1285 u81 81),(R Z5060 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2339,(R Z5741 u124 124),Z2339,Z2339⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6741 u104 104),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z366,(R Z4741 u76 76),(R (R Z7731 u58 58) u94 94),Z366⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5192 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z5943,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3557,(R (R Z6900 u58 58) u70 70),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z621 15),Z4844,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1847,(R (R Z5308 u84 84) u124 124),Z1847,Z1847⟩,⟨(R u127 Z2847 127),(R Z6317 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,(R (R Z7116 u28 28) u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z765 15),(R Z4953 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u56 Z2049 56),(R Z5579 u124 124),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 Z3153 127),(R Z6575 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4028,(R (R (R Z7427 u28 28) u85 85) u104 104),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z161,(R Z4480 u38 38),(R (R Z7658 u28 28) u118 118),Z161⟩,⟨Z1330,(R Z5100 u124 124),Z1330,Z1330⟩,⟨Z2364,Z5767,Z2364,Z2364⟩,⟨Z3372,(R Z6817 u58 58),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z437 65),Z4760,(R (R Z7761 u44 44) u118 118),(R u65 Z437 65)⟩,⟨(R Z1655 u94 94),(R Z5229 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6022 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3617,(R (R Z6979 u28 28) u70 70),Z3617,Z3617⟩⟩,⟨⟨Z685,Z4867,Z685,Z685⟩,⟨(R Z1892 u38 38),(R Z5473 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6416,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3817,(R Z7144 u58 58),Z3817,Z3817⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R (R Z4977 u76 76) u124 124),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2135,(R Z5619 u38 38),Z2135,Z2135⟩,⟨Z3209,(R Z6624 u118 118),Z3209,Z3209⟩,⟨(R Z4100 u76 76),(R (R Z7460 u58 58) u85 85),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4199 u84 84),(R (R Z7587 u58 58) u94 94),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),(R Z5013 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2224,(R (R Z5678 u38 38) u124 124),Z2224,Z2224⟩,⟨(R u127 Z3249 127),(R Z6671 u58 58),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4572,(R (R Z7684 u28 28) u58 58),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5143,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5812 u38 38) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3456,Z6845,Z3456,Z3456⟩⟩,⟨⟨(R Z506 u76 76),Z4800,(R (R Z7811 u44 44) u58 58),(R Z506 u76 76)⟩,⟨Z1786,(R Z5263 u84 84),Z1786,Z1786⟩,⟨(R u56 Z2664 56),(R Z6124 u28 28),(R u56 Z2664 56),(R u56 Z2664 56)⟩,⟨Z3680,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z731 15),(R Z4903 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5534,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3019 63),(R Z6495 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3875,(R Z7171 u58 58),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4231 u84 84),Z7619,(R u65 Z65 65)⟩,⟨Z1236,(R Z5042 u76 76),Z1236,Z1236⟩,⟨Z2300,(R Z5719 u38 38),Z2300,Z2300⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z6702 u118 118),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4701 u124 124),(R (R (R Z7713 u44 44) u94 94) u104 104),(R u79 Z331 79)⟩,⟨Z1501,Z5167,Z1501,Z1501⟩,⟨Z2499,(R Z5858 u124 124),Z2499,Z2499⟩,⟨Z3514,(R Z6875 u44 44),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z556 79),Z4822,(R Z7840 u118 118),(R u79 Z556 79)⟩,⟨Z1818,(R (R Z5284 u38 38) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R Z6168 u58 58),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3722,(R (R Z7080 u85 85) u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4924 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2022,(R (R Z5557 u38 38) u124 124),Z2022,Z2022⟩,⟨(R (R (R Z3095 u28 28) u44 44) u58 58),(R Z6544 u104 104),(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58)⟩,⟨Z3980,(R Z7360 u118 118),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4368,(R Z7643 u28 28),(R u65 Z129 65)⟩,⟨Z1294,(R (R Z5064 u38 38) u84 84),Z1294,Z1294⟩,⟨Z2344,(R Z5748 u124 124),Z2344,Z2344⟩,⟨Z3320,(R Z6746 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z378 u24 24),(R Z4746 u76 76),Z7738,(R Z378 u24 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5211 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z5992,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3564,(R (R Z6938 u70 70) u85 85),Z3564,Z3564⟩⟩,⟨⟨Z643,(R Z4850 u38 38),Z643,Z643⟩,⟨Z1854,Z5427,Z1854,Z1854⟩,⟨(R Z2855 u120 120),(R Z6328 u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3764,(R (R Z7123 u44 44) u94 94),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z786 79),(R Z4960 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2084 42),(R Z5586 u124 124),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3164 127),Z6588,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4051 u76 76),(R (R Z7436 u85 85) u94 94),(R Z4051 u76 76),(R Z4051 u76 76)⟩⟩⟩,⟨⟨⟨Z174,Z4500,(R (R Z7667 u28 28) u104 104),Z174⟩,⟨Z1356,(R Z5106 u38 38),Z1356,Z1356⟩,⟨Z2377,Z5782,Z2377,Z2377⟩,⟨Z3394,(R Z6821 u28 28),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z447 65),(R Z4766 u124 124),(R (R Z7768 u58 58) u118 118),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5237 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6028 u58 58),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3632,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3632,Z3632⟩⟩,⟨⟨Z691,(R Z4872 u38 38),Z691,Z691⟩,⟨Z1897,(R Z5480 u38 38),Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R Z6430 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,(R Z7151 u58 58),Z3829,Z3829⟩⟩,⟨⟨Z934,(R (R Z4982 u38 38) u76 76),Z934,Z934⟩,⟨(R u42 Z2154 42),(R Z5630 u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3226 u94 94),(R Z6632 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩,⟨(R Z4121 u84 84),(R (R Z7468 u85 85) u104 104),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4205 u84 84),(R Z7595 u118 118),(R u65 Z30 65)⟩,⟨(R Z1151 u24 24),(R Z5020 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2237,Z5698,Z2237,Z2237⟩,⟨(R u127 Z3253 127),(R Z6680 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4604 u38 38),(R Z7688 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1447,Z5149,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5824,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3463,(R Z6851 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R Z510 u106 106),Z4807,(R (R Z7822 u58 58) u104 104),(R Z510 u106 106)⟩,⟨Z1796,(R (R Z5268 u38 38) u84 84),Z1796,Z1796⟩,⟨Z2671,(R Z6143 u104 104),Z2671,Z2671⟩,⟨Z3688,(R (R Z7028 u44 44) u70 70),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z735 15),(R Z4908 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5540 u124 124),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u63 Z3030 63),(R (R Z6508 u94 94) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3879,Z7328,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,(R Z4240 u84 84),Z7627,Z88⟩,⟨Z1262,(R Z5047 u76 76),Z1262,Z1262⟩,⟨Z2318,(R Z5724 u38 38),Z2318,Z2318⟩,⟨(R u63 Z3270 63),(R (R Z6711 u58 58) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4720,(R (R (R Z7717 u58 58) u94 94) u104 104),(R u79 Z341 79)⟩,⟨Z1507,Z5178,Z1507,Z1507⟩,⟨(R Z2504 u104 104),Z5865,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3521,(R Z6880 u58 58),Z3521,Z3521⟩⟩,⟨⟨(R Z586 u28 28),(R Z4829 u38 38),(R (R Z7846 u44 44) u118 118),(R Z586 u28 28)⟩,⟨Z1824,(R (R Z5290 u84 84) u124 124),Z1824,Z1824⟩,⟨(R u56 Z2764 56),(R Z6288 u118 118),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3737,(R Z7106 u58 58),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2028 u104 104),Z5562,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3125 63),Z6556,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3999,(R (R Z7382 u58 58) u104 104),Z3999,Z3999⟩⟩⟩,⟨⟨⟨Z146,Z4420,(R (R Z7647 u28 28) u44 44),Z146⟩,⟨(R u82 Z1316 82),(R (R Z5071 u84 84) u124 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u42 Z2349 42),(R Z5755 u38 38),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3325,(R Z6785 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4751 u84 84),(R (R Z7749 u44 44) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1606,(R Z5217 u84 84),Z1606,Z1606⟩,⟨Z2541,(R Z6003 u104 104),Z2541,Z2541⟩,⟨Z3589,(R Z6965 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z648 79),Z4855,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1864,(R Z5445 u38 38),Z1864,Z1864⟩,⟨(R u56 Z2871 56),(R Z6336 u85 85),(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3771,(R (R Z7127 u58 58) u94 94),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z793 79),(R Z4965 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2099,(R Z5599 u38 38),Z2099,Z2099⟩,⟨Z3177,(R Z6600 u58 58),Z3177,Z3177⟩,⟨(R Z4069 u76 76),(R (R (R Z7443 u58 58) u85 85) u94 94),(R Z4069 u76 76),(R Z4069 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4519 u38 38),(R (R (R Z7671 u28 28) u104 104) u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1369,Z5111,Z1369,Z1369⟩,⟨Z2384,(R Z5790 u38 38),Z2384,Z2384⟩,⟨Z3412,(R (R Z6827 u28 28) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z455,(R Z4771 u84 84),(R (R Z7781 u58 58) u104 104),Z455⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5245 u84 84) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6062 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3641,(R (R Z6994 u70 70) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z704,Z4878,Z704,Z704⟩,⟨Z1905,Z5498,Z1905,Z1905⟩,⟨(R u113 Z2956 113),(R Z6444 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3854,(R Z7155 u104 104),Z3854,Z3854⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z4993 u38 38) u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z5648 u124 124),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u63 Z3232 63),(R Z6640 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,⟨Z4135,(R (R (R Z7472 u85 85) u104 104) u118 118),Z4135,Z4135⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32407 ok32407)
