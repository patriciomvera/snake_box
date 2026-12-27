import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112161125400643) (lf 8560262135479863541828) (lf 57349)) (node (lf 1548429) (lf 963869286505037848) (lf 1548429) (lf 1548429)) (node (lf 6241853461) (lf 1008919574550937678) (lf 6241853461) (lf 6241853461)) (node (lf 7986896951) (lf 972854493111320588) (lf 7986896951) (lf 7986896951))) (node (node (lf 9597722763) (lf 10939760686) (lf 1044956067614490716) (lf 9597722763)) (node (lf 67623924949035) (lf 900819985864507420) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 882810542271004722) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 458788) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 117660831105088) (lf 3691175955) (lf 3691175955)) (node (lf 56630687948871) (lf 7516717102) (lf 56630687948871) (lf 56630687948871)) (node (lf 942115) (lf 747678904554258440) (lf 942115) (lf 942115)) (node (lf 3227943) (lf 108863060230186) (lf 3227943) (lf 3227943))) (node (node (lf 188431) (lf 102258474074128) (lf 188431) (lf 188431)) (node (lf 51132458688581) (lf 900819985864589366) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 666609713080860684) (lf 16846266603) (lf 16846266603)) (node (lf 3391829) (lf 118755041148984) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 13087244304) (lf 13288505414) (lf 1204363)) (node (lf 102816619602099) (lf 7600896311467144855576) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 108864469516296) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8657903673) (lf 846758097833099284) (lf 8657903673) (lf 8657903673))) (node (node (lf 13758472331) (lf 113261778591822) (lf 13758472331) (lf 13758472331)) (node (lf 9224227823600260169882) (lf 981894675969933340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 945860937725395004) (lf 6241869901) (lf 6241869901)) (node (lf 2105568) (lf 990899676335603748) (lf 2105568) (lf 2105568))) (node (node (lf 48929945346057) (lf 963882481382768716) (lf 48929945346057) (lf 48929945346057)) (node (lf 1646665) (lf 123153624596526) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 11140382728) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 111062620389426) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 100059853537296) (lf 6509830173) (lf 6509830173)) (node (lf 121509793849485) (lf 102262098100282) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314408012) (lf 8707610877302113878028) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3440993) (lf 8560181066288524214332) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 13087703068) (lf 8707836091368343273546) (lf 4630814725)) (node (lf 12617949362) (lf 7896125281440327368728) (lf 12617949362) (lf 12617949362)) (node (lf 6510288983) (lf 12818939916) (lf 6510288983) (lf 6510288983)) (node (lf 16846315707) (lf 8117450179329202356244) (lf 16846315707) (lf 16846315707))) (node (node (lf 1543675923) (lf 963870386754863158) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 123153624596508) (lf 516143) (lf 516143)) (node (lf 105181121531399715726917660) (lf 990902981514461258) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3244301) (lf 990907372917112868) (lf 3244301) (lf 3244301))) (node (node (lf 118757994471572) (lf 119857707090010) (lf 118757994471572) (lf 118757994471572)) (node (lf 128107668906181) (lf 119858847760448) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 1044938474622779400) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 990895278289027128) (lf 3440961) (lf 3440961))) (node (node (lf 1466531) (lf 109959484866576) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 927853678659469376) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407344877774) (lf 7453331359479384997900) (lf 131407344877774) (lf 131407344877774)) (node (lf 3285391) (lf 945859283626115132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 123156241842204) (lf 129757136912476) (lf 13356032135)) (node (lf 100617327796375) (lf 117653515911196) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 111063492804644) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672121417788) (lf 972858891157831700) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946329107) (lf 1008908582051905594) (lf 1946329107) (lf 1946329107)) (node (lf 1728707) (lf 1008906378532012078) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695256) (lf 1564788) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3473693) (lf 7305793449980110340134) (lf 3473693) (lf 3473693))) (node (node (lf 33537051025421) (lf 900803493189845008) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410416455883) (lf 981897980544761934) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161895) (lf 14764703752) (lf 7584161895) (lf 7584161895)) (node (lf 3490121) (lf 108859436351544) (lf 3490121) (lf 3490121))) (node (node (lf 1035927981061849222) (lf 83571205439512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981902380672499858) (lf 918844283468480584) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 111060070252556) (lf 7718199347) (lf 7718199347)) (node (lf 3219847) (lf 7969903274725300846660) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 10938974224) (lf 8707854102468317904964) (lf 155659)) (node (lf 25841409253391) (lf 98966248063000) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852499013) (lf 123153624727648) (lf 7852499013) (lf 7852499013)) (node (lf 16577781975) (lf 1062926485658894348) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 107214598996022) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665754) (lf 900822184887795740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 945860937054306354) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445859000902036996286) (lf 127550328602660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893331) (lf 123158389325888) (lf 10268893331) (lf 10268893331)) (node (lf 98531217821732469624815622) (lf 1008916274136809518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 945837291111350280) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 127554758180906) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 123151745138704) (lf 1319055) (lf 1319055)) (node (lf 51132458688525) (lf 100063880151094) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 7231790286609372577804) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 129750157590584) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 89620398735384) (lf 8707854103567829532742) (lf 1597587)) (node (lf 133603213615283) (lf 918817891968090136) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415303) (lf 120959097602056) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872483031964266987576) (lf 945837291111645204) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 3154255887) (lf 119859855130714) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 927853678659469340) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 13154902084) (lf 51133398229021) (lf 51133398229021)) (node (lf 3219847) (lf 13288128548) (lf 3219847) (lf 3219847))) (node (node (lf 31338296188937) (lf 112163273277516) (lf 31338296188937) (lf 31338296188937)) (node (lf 57730333745223) (lf 900819993112412214) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 882803388063301640) (lf 7047258149) (lf 7047258149)) (node (lf 3326259) (lf 118759201898546) (lf 3326259) (lf 3326259))) (node (node (lf 4362346513) (lf 918836583665713168) (lf 4362346513) (lf 4362346513)) (node (lf 130306960629901) (lf 900822188377571386) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 97865930522636) (lf 15906676941) (lf 15906676941)) (node (lf 3539297) (lf 8117477222917199183932) (lf 3539297) (lf 3539297)))) (node (node (node (lf 107762072780933) (lf 107214866432028) (lf 1044946172009840714) (lf 107762072780933)) (node (lf 12617949332) (lf 918817895189413912) (lf 12617949332) (lf 12617949332)) (node (lf 6510288969) (lf 1062926485121654796) (lf 6510288969) (lf 6510288969)) (node (lf 1130536563082215610) (lf 115458653700116) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 5570256915) (lf 100066497790006) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705601592) (lf 12080119854) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123160135155916) (lf 14093639762) (lf 123160135155916) (lf 123160135155916)) (node (lf 3408145) (lf 118755041148964) (lf 3408145) (lf 3408145))) (node (node (lf 3959660571) (lf 123156241973344) (lf 3959660571) (lf 3959660571)) (node (lf 127557845983430) (lf 918844287226576968) (lf 127557845983430) (lf 127557845983430)) (node (lf 7986798631) (lf 13153894408) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 909834881834975288) (lf 3547567) (lf 3547567))) (node (node (lf 1315106069256880132) (lf 119855089664016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 112157702848576) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662171752) (lf 8707709956493916209164) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457393) (lf 8560280145480326545468) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133852274697) (lf 13087244316) (lf 15838642284) (lf 40133852274697)) (node (lf 1107989974220161174) (lf 100067638165532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008925627905540248) (lf 12818743332) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1056887) (lf 801731996492808228) (lf 1056887) (lf 1056887))) (node (node (lf 99516071190661) (lf 102265521143866) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926681079912863791333380) (lf 900822184887795758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450662432) (lf 127551134302271) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3440927) (lf 8117459196424061763622) (lf 3440927) (lf 3440927))) (node (node (lf 51131384569877) (lf 1008889885857349648) (lf 51131384569877) (lf 51131384569877)) (node (lf 120410282221707) (lf 1008923976355545174) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638257865) (lf 972892974139195400) (lf 15638257865) (lf 15638257865)) (node (lf 3293515) (lf 990902974870536248) (lf 3293515) (lf 3293515))) (node (node (lf 32438747488267) (lf 83567179055128) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241853523) (lf 963880279742267464) (lf 6241853523) (lf 6241853523)) (node (lf 16846315699) (lf 909804098328018956) (lf 16846315699) (lf 16846315699)) (node (lf 3441021) (lf 115461874925636) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 10939269136) (lf 1062957271984472132) (lf 1138821)) (node (lf 11142328850567594852366) (lf 7527091320773662916632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262711205956) (lf 107764958093380) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7986913369) (lf 990873288056274964) (lf 7986913369) (lf 7986913369))) (node (node (lf 7453250302387237781643) (lf 12080119843) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138001394393267) (lf 109955995140124) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 105015977410616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067553) (lf 972880879511109668) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 13087244352) (lf 12282159251) (lf 12282159251)) (node (lf 127008023060679) (lf 112158508154926) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 107756703219720) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 1044928579823796266) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 102266661453840) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 900819989354315830) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 8117234002149041668108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 7748515319844572790844) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 918817891967852568) (lf 115462277578826) (lf 1409359877)) (node (lf 133603213598867) (lf 83570400428056) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 860268902083624972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615731) (lf 7453331363877431509012) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 12080611395) (lf 13892706443) (lf 13892706443)) (node (lf 1423205656064114716) (lf 112157702848540) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6510321693) (lf 107764958265412) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 972888576092618788) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252200188107210760) (lf 113262784806990) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 48933166948361) (lf 100067638738998) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 107756703383560) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 11946328114) (lf 3391803) (lf 3391803))) (node (node (lf 15033704600) (lf 109955995140112) (lf 15033704600) (lf 15033704600)) (node (lf 1062970472097464460) (lf 1008908579434659898) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211047) (lf 909804095509299212) (lf 7584211047) (lf 7584211047)) (node (lf 3309923) (lf 115461338054716) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617319431) (lf 112155286593564) (lf 127557442535506) (lf 2617319431)) (node (lf 65424767508519) (lf 83571206127640) (lf 65424767508519) (lf 65424767508519)) (node (lf 729113) (lf 909832138022010900) (lf 729113) (lf 729113)) (node (lf 70926889558125) (lf 129752305074196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013707411) (lf 102265520652346) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 117659824472110) (lf 1597507) (lf 1597507)) (node (lf 778331) (lf 14764728412) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 127551134302244) (lf 3522833) (lf 3522833))) (node (node (lf 6107389979) (lf 10939760752) (lf 6107389979) (lf 6107389979)) (node (lf 58829174317131) (lf 109963243290696) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257863) (lf 1062957271447273480) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 990899676335603768) (lf 3293509) (lf 3293509))) (node (node (lf 56628540203047) (lf 819738698689249304) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 119855089664064) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 7748515293456293724172) (lf 1990771) (lf 1990771)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143287027277828) (lf 102265520603182) (lf 8560280157574954451026) (lf 9740205143287027277828)) (node (lf 4362543159) (lf 112162266251292) (lf 4362543159) (lf 4362543159)) (node (lf 51133398212635) (lf 105014769418282) (lf 51133398212635) (lf 51133398212635)) (node (lf 974959) (lf 909820588183601188) (lf 974959) (lf 974959))) (node (node (lf 810731505810817156) (lf 109964249595968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125907840311429) (lf 1008908577555300398) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714764448) (lf 666609712007053320) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178789) (lf 11141021734) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 12079824912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129206509461643) (lf 119858847940698) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449976939) (lf 1044953867785797640) (lf 7449976939) (lf 7449976939)) (node (lf 3359055) (lf 14496235576) (lf 3359055) (lf 3359055))) (node (node (lf 10994736881380117200906) (lf 981868287690653720) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241804357) (lf 109959485194312) (lf 6241804357) (lf 6241804357)) (node (lf 1024117) (lf 127552744914956) (lf 1024117) (lf 1024117)) (node (lf 3359103) (lf 129755526299716) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 119857706909712) (lf 118760544075846) (lf 1138823)) (node (lf 63225878437907) (lf 819738703387082776) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 105014769303560) (lf 1761367) (lf 1761367)) (node (lf 8658001977) (lf 7748398204264028389396) (lf 8658001977) (lf 8658001977))) (node (node (lf 42333143965709) (lf 109963242963011) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010609527555859234970) (lf 123151745286172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321755) (lf 1564728) (lf 6510321755) (lf 6510321755)) (node (lf 1056833) (lf 103361878130724) (lf 1056833) (lf 1056833))) (node (node (lf 14429905047) (lf 109964249923656) (lf 14429905047) (lf 14429905047)) (node (lf 7896134315035445444742) (lf 117656066375726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925283) (lf 127550328438792) (lf 1925283) (lf 1925283)) (node (lf 3440943) (lf 7453376416366379712562) (lf 3440943) (lf 3440943))) (node (node (lf 1318945) (lf 117659824472080) (lf 1318945) (lf 1318945)) (node (lf 121509793849541) (lf 918836583665762362) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930661) (lf 9395535884) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293533) (lf 8707746011679214305340) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2483134469) (lf 107212585173016) (lf 129755928952906) (lf 2483134469)) (node (lf 8929061900174174208146) (lf 8265042148516679974936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 105012756152332) (lf 1777753) (lf 1777753)) (node (lf 8255332443) (lf 846758101591228436) (lf 8255332443) (lf 8255332443))) (node (node (lf 18143082815497) (lf 107214598045750) (lf 18143082815497) (lf 18143082815497)) (node (lf 1564735) (lf 117656066375708) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1044943978019749958) (lf 8389369933) (lf 8389369933)) (node (lf 3227913) (lf 15570108452) (lf 3227913) (lf 3227913))) (node (node (lf 972865490711134356) (lf 1008923977362178134) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12101532535098123517960) (lf 109963242963008) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638241477) (lf 891816085010481160) (lf 15638241477) (lf 15638241477)) (node (lf 3277117) (lf 891816085010481208) (lf 3277117) (lf 3277117))) (node (node (lf 352291) (lf 8322023440) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 981894675969933376) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 1044912086343680012) (lf 7449927727) (lf 7449927727)) (node (lf 3178861) (lf 129754989428796) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208351879) (lf 113262784528412) (lf 127557845188696) (lf 11208351879)) (node (lf 65424633159703) (lf 4295344156) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 1062954525352886292) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329235005) (lf 8560235087493820203028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 918841538850160698) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 100059853537326) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 15838576703) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 7231970444888118886438) (lf 3490073) (lf 3490073))) (node (node (lf 14698111115) (lf 98966247243792) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 1008918478797406284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 1062958370958917640) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 13288128568) (lf 3227975) (lf 3227975))) (node (node (lf 10847144912192639614982) (lf 918817891967795224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361377491) (lf 7896125307828606435400) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 8707745985290935238668) (lf 7852679219) (lf 7852679219)) (node (lf 3473785) (lf 8707755023276515573828) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2885787659) (lf 13086752814) (lf 8560280160873489334360) (lf 2885787659)) (node (lf 1531963) (lf 123157382692892) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 11409285162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 103358120001572) (lf 2105583) (lf 2105583))) (node (node (lf 1677910035) (lf 112163272884288) (lf 1677910035) (lf 1677910035)) (node (lf 1026930679425286276) (lf 112155286831150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 9395339272) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 11408965674) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 123151744991248) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 12080611440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255266891) (lf 120954064437256) (lf 8255266891) (lf 8255266891)) (node (lf 3490127) (lf 950328) (lf 3490127) (lf 3490127))) (node (node (lf 1053944578863022218) (lf 98966247571480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5570600981) (lf 1008918474234003532) (lf 5570600981) (lf 5570600981)) (node (lf 974951) (lf 8117513225325939146764) (lf 974951) (lf 974951)) (node (lf 3473791) (lf 8560235113882099269700) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155653) (lf 123156241842243) (lf 8707836088069808390212) (lf 155653)) (node (lf 1941693) (lf 981883685014552600) (lf 1941693) (lf 1941693)) (node (lf 7852466245) (lf 117656066588758) (lf 7852466245) (lf 7852466245)) (node (lf 7986667575) (lf 8707854071681992327180) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 8322048046) (lf 1062977063193772136) (lf 10403029131)) (node (lf 67623924949019) (lf 918834384642424860) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139083) (lf 891817741525762098) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 115454224302116) (lf 2023615) (lf 2023615))) (node (node (lf 5838659603) (lf 119857706909760) (lf 5838659603) (lf 5838659603)) (node (lf 98531217821735768226848834) (lf 8322023470) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 765693303332175880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 111062083518506) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572614215221262) (lf 4295344144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710789) (lf 918834384642506806) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 6272559594774731063308) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 120954064437304) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 107212584484888) (lf 8707809067571555745862) (lf 1335435)) (node (lf 100617462112403) (lf 837753101091291160) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748167) (lf 111063492804616) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047159865) (lf 882786895388934164) (lf 7047159865) (lf 7047159865))) (node (node (lf 13758472325) (lf 117659825102934) (lf 13758472325) (lf 13758472325)) (node (lf 1548349) (lf 1008916274136809500) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 105015977869372) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 1044942872669356068) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 981896882039767116) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933166964805) (lf 8322416686) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 93462246801416) (lf 7315726437) (lf 7315726437)) (node (lf 3195187) (lf 7969903264829696196658) (lf 3195187) (lf 3195187))) (node (node (lf 2214797329) (lf 900819985864507408) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629957) (lf 102262903406650) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590604) (lf 747674511742386188) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3473761) (lf 891816088097570876) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000375941) (lf 100066497314844) (lf 972888577971781706) (lf 10000375941)) (node (lf 103366241173652) (lf 8043699234030272217112) (lf 103366241173652) (lf 103366241173652)) (node (lf 53332287348761) (lf 9396019212) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 882786898610257940) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 963877534855512118) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 8322416668) (lf 1564859) (lf 1564859)) (node (lf 123709890977997) (lf 1044946177043005514) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293453) (lf 115456506216484) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 119859854573658) (lf 1269787) (lf 1269787)) (node (lf 118760746303684) (lf 123157382692928) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274535) (lf 1062952873400696840) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 1044938474622779448) (lf 3473729) (lf 3473729))) (node (node (lf 160531180961796) (lf 112157702848528) (lf 160531180961796) (lf 160531180961796)) (node (lf 131405532717199) (lf 963882476215304256) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 103363488743436) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375473) (lf 8117540273311982485564) (lf 3375473) (lf 3375473)))) (node (node (node (lf 891803995751956615) (lf 123158389325852) (lf 14764900444) (lf 891803995751956615)) (node (lf 135801968418983) (lf 123151745138716) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905540248) (lf 1564708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852565098911132447113276) (lf 8560280123490093989908) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946361877) (lf 1008913531397734458) (lf 1946361877) (lf 1946361877)) (node (lf 1613893) (lf 100063074762798) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 950367) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490077) (lf 107763280150566) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 918817891967762448) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206509478091) (lf 113261778174030) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161893) (lf 15570108424) (lf 7584161893) (lf 7584161893)) (node (lf 3162443) (lf 13556596792) (lf 3162443) (lf 3162443))) (node (node (lf 1908903) (lf 98966247424024) (lf 1908903) (lf 1908903)) (node (lf 1089988771729391762) (lf 927851481917931592) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 7969903243938975268876) (lf 16577880275) (lf 16577880275)) (node (lf 3375485) (lf 8117477227315245695044) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 12080930832) (lf 990899677946413124) (lf 548883)) (node (lf 61026049810471) (lf 6863008534118911098904) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241689621) (lf 12818571272) (lf 6241689621) (lf 6241689621)) (node (lf 16577781943) (lf 81367618846740) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476885643) (lf 102266662314042) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550600218) (lf 918836583665713180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 1044940128856637490) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 129749620293668) (lf 2105473) (lf 2105473))) (node (node (lf 10268893319) (lf 10939662400) (lf 10268893319) (lf 10268893319)) (node (lf 118211393167559) (lf 109958679560238) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 972858889278226440) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 129753781469226) (lf 3195179) (lf 3195179))) (node (node (lf 1564833) (lf 7516569616) (lf 1564833) (lf 1564833)) (node (lf 59928551710733) (lf 7527172402059630149686) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 81373255860236) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 7305793462074738245692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 83567380529176) (lf 990900777458040902) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 963853888912883736) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 127556167467016) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528069060052320312) (lf 990873288056438804) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 5301739535) (lf 12080930928) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311901) (lf 963882476215304220) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 13154115652) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 990900775847247908) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846089) (lf 963883583041880142) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933166964745) (lf 918834391621926966) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 11945787400) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 120958225186866) (lf 3424567) (lf 3424567))) (node (node (lf 6509830161) (lf 1008908577555300368) (lf 6509830161) (lf 6509830161)) (node (lf 1062970472097464516) (lf 8265060181606887161914) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307833233612) (lf 8707664920497642422284) (lf 130307833233612) (lf 130307833233612)) (node (lf 3162467) (lf 8560199080687033729084) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1105927) (lf 10939269148) (lf 1062960570519355466) (lf 1105927)) (node (lf 1499191) (lf 927825094444171288) (lf 1499191) (lf 1499191)) (node (lf 794713) (lf 105013292859412) (lf 794713) (lf 794713)) (node (lf 68727732084797) (lf 118757188632596) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5570453523) (lf 107214598438966) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288241696) (lf 109963242962990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 14832845004) (lf 14497079384) (lf 14832845004) (lf 14832845004)) (node (lf 3440913) (lf 1062970465587003428) (lf 3440913) (lf 3440913))) (node (node (lf 6107144219) (lf 123158389456992) (lf 6107144219) (lf 6107144219)) (node (lf 127557845983428) (lf 927851486481334344) (lf 127557845983428) (lf 127557845983428)) (node (lf 6912794663) (lf 945863679390810120) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 13153894456) (lf 3178821) (lf 3178821))) (node (node (lf 1315106069256880132) (lf 123153624596496) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 112158508154944) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723052) (lf 846753703544717324) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3482023) (lf 990895279899902012) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9739988966106397196292) (lf 12080930862) (lf 8117540285406610391122) (lf 9739988966106397196292)) (node (lf 1107989974220062870) (lf 102266661453852) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123159866572952) (lf 846767995786592294) (lf 123159866572952) (lf 123159866572952)) (node (lf 1056879) (lf 91263223513124) (lf 1056879) (lf 1056879))) (node (node (lf 810731505810817156) (lf 107214866972730) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125907840344261) (lf 918836583665713198) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474265) (lf 127556167565416) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473695) (lf 8707755006783841157158) (lf 3473695) (lf 3473695))) (node (node (lf 51131384569869) (lf 83570400100368) (lf 51131384569869) (lf 51131384569869)) (node (lf 129206375243915) (lf 117659824685142) (lf 129206375243915) (lf 129206375243915)) (node (lf 15638241481) (lf 990907372917112840) (lf 15638241481) (lf 15638241481)) (node (lf 3342667) (lf 1044946171204288568) (lf 3342667) (lf 3342667))) (node (node (lf 58827831894059) (lf 900803493190025240) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973368901) (lf 981894677446475848) (lf 5973368901) (lf 5973368901)) (node (lf 16309182643) (lf 115458116829196) (lf 16309182643) (lf 16309182643)) (node (lf 3473789) (lf 118760409858116) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 13086752784) (lf 111063962566726) (lf 1204357)) (node (lf 11142328850567594819598) (lf 7896026202248525037592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544200349672228290580) (lf 1564767) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7986913337) (lf 81371645378580) (lf 7986913337) (lf 7986913337))) (node (node (lf 1155085) (lf 12080930880) (lf 1155085) (lf 1155085)) (node (lf 138001394393259) (lf 112155286831132) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 103360468844600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067521) (lf 990895278289027108) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 963880284506996808) (lf 14429642899) (lf 14429642899)) (node (lf 118210990497927) (lf 113258019799086) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 294920) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 846774590507515954) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 12080119824) (lf 1564823) (lf 1564823)) (node (lf 59929625468941) (lf 918834387058524214) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 666609718449569804) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 7969876248729490063420) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 918817891968114712) (lf 118760812511306) (lf 2483101701)) (node (lf 6863008549520194945170) (lf 83571205734424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 105012755988492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615723) (lf 103364025614356) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892706439) (lf 13087703164) (lf 13892706439) (lf 13892706439)) (node (lf 1423205656265465884) (lf 112158508154908) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725987057741) (lf 909835989198389318) (lf 68725987057741) (lf 68725987057741)) (node (lf 3350935) (lf 14093533220) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507029) (lf 113260637421646) (lf 119307280507029) (lf 119307280507029)) (node (lf 57729259970569) (lf 102266661503034) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 458760) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 8117540267814424346674) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 112155286831120) (lf 1335331) (lf 1335331)) (node (lf 8707854107422429315212) (lf 102262903799866) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 9395699724) (lf 7584211023) (lf 7584211023)) (node (lf 3342691) (lf 118759872987196) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764803079) (lf 112161125400604) (lf 129756465823826) (lf 4764803079)) (node (lf 30239992635415) (lf 12079972380) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 12819005460) (lf 6510288969) (lf 6510288969)) (node (lf 70926889492541) (lf 9933062164) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161191059) (lf 107214866481210) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 123157382692910) (lf 565315) (lf 565315)) (node (lf 778327) (lf 14967079004) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 129750157590564) (lf 3277077) (lf 3277077))) (node (node (lf 12550627475) (lf 13087244400) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 109963243389000) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 107759924707336) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 1044942872669356088) (lf 3342661) (lf 3342661))) (node (node (lf 56628540137479) (lf 837753097467166744) (lf 56628540137479) (lf 56628540137479)) (node (lf 6107619411) (lf 123152819290176) (lf 6107619411) (lf 6107619411)) (node (lf 7986913395) (lf 7969876222341210996748) (lf 7986913395) (lf 7986913395)) (node (lf 3408249) (lf 7748524331441874059332) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138699) (lf 107214866432046) (lf 990907374527807570) (lf 1138699)) (node (lf 3825655833) (lf 113261777895452) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694859) (lf 882810541734133802) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138689183988937637950) (lf 909824986230177828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 98966046916740) (lf 112155286831139) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026932878649893058) (lf 102262098051118) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9445746397716005191840) (lf 76968229961736) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195173) (lf 945847188998209574) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 102258473926672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314768011) (lf 119858848039002) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255283307) (lf 1062968266563715080) (lf 8255283307) (lf 8255283307)) (node (lf 3408207) (lf 14764703800) (lf 3408207) (lf 3408207))) (node (node (lf 12550758539) (lf 83570400280600) (lf 12550758539) (lf 12550758539)) (node (lf 7852499027) (lf 963882477960216652) (lf 7852499027) (lf 7852499027)) (node (lf 958565) (lf 129751768203276) (lf 958565) (lf 958565)) (node (lf 3383707) (lf 13154287684) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 123156241842192) (lf 120959567364166) (lf 1204359)) (node (lf 11289920815357227327522) (lf 837753097870065688) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 65426915254343) (lf 105015306240008) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 7969759133148945661972) (lf 7852597337) (lf 7852597337))) (node (node (lf 9887580933094851559428) (lf 112162266251299) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9224227824150620029098) (lf 7516717084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817037) (lf 129755190755384) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657969249) (lf 13153894436) (lf 8657969249) (lf 8657969249))) (node (node (lf 1253401) (lf 109959484866595) (lf 1253401) (lf 1253401)) (node (lf 8486430125394151096454) (lf 1008926169741606958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 129749620129800) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 108863597101106) (lf 3457327) (lf 3457327))) (node (node (lf 2214830105) (lf 123157382692880) (lf 2214830105) (lf 2214830105)) (node (lf 130305886871749) (lf 927843783054721082) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 972854491231846412) (lf 68727060930637) (lf 68727060930637)) (node (lf 3318163) (lf 882808888842813500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 107212585271320) (lf 13556940874) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 900803495874592792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288983) (lf 882810539720867852) (lf 6510288983) (lf 6510288983)) (node (lf 8255332411) (lf 107762072190996) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224996691971784716) (lf 900827140072210486) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 532543) (lf 1008926169741606940) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 108864469893190) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 15838576676) (lf 3293449) (lf 3293449))) (node (node (lf 972865490711134356) (lf 117660831318102) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 119310502125765) (lf 112162266251328) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 12616957960) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 12616958008) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 918844280247222288) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 1008916274136809536) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449731119) (lf 1062926485121597452) (lf 7449731119) (lf 7449731119)) (node (lf 3244397) (lf 12617416764) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 117660831105052) (lf 129756868477016) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 109955994992668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509721) (lf 105015306240036) (lf 123709622509721) (lf 123709622509721)) (node (lf 68726792364093) (lf 945837293393559572) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 927848738104918074) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 900819985864507438) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 15839256684) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 7305757421183091310630) (lf 3375389) (lf 3375389))) (node (node (lf 14698373275) (lf 819738698689216528) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 112162266546252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 13556596744) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 945864778902454328) (lf 3293511) (lf 3293511))) (node (node (lf 12282290311) (lf 927825091356753944) (lf 12282290311) (lf 12282290311)) (node (lf 120410953375891) (lf 8043699260418551283784) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896947) (lf 882782500563746828) (lf 7986896947) (lf 7986896947)) (node (lf 3506553) (lf 891820486144081988) (lf 3506553) (lf 3506553)))) (node (node (node (lf 5033271307) (lf 109964249595950) (lf 990910673062690904) (lf 5033271307)) (node (lf 33539064487979) (lf 12080513052) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 1062954526829281322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 107756703383588) (lf 2105535) (lf 2105535))) (node (node (lf 1677910023) (lf 113260637044800) (lf 1677910023) (lf 1677910023)) (node (lf 1026932878448541828) (lf 117653516058670) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876645) (lf 972854491231649800) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 972870983906426922) (lf 3326245) (lf 3326245))) (node (node (lf 270351) (lf 8321728528) (lf 270351) (lf 270351)) (node (lf 8634058123378647646346) (lf 837769590544482358) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266859) (lf 1062977062656868360) (lf 8255266859) (lf 8255266859)) (node (lf 3539279) (lf 972892974139195448) (lf 3539279) (lf 3539279))) (node (node (lf 1548459) (lf 900818891721736216) (lf 1548459) (lf 1548459)) (node (lf 7852417045) (lf 1008918475039309900) (lf 7852417045) (lf 7852417045)) (node (lf 974935) (lf 945832895347048460) (lf 974935) (lf 974935)) (node (lf 3506559) (lf 8707809066472044118084) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 90119) (lf 83565232717840) (lf 972885279436898372) (lf 90119)) (node (lf 1941645) (lf 1008905282778824728) (lf 1941645) (lf 1941645)) (node (lf 5973254165) (lf 1008926171620704346) (lf 5973254165) (lf 5973254165)) (node (lf 16577880279) (lf 990868891620835340) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624254603) (lf 13087244334) (lf 13624254603) (lf 13624254603)) (node (lf 67623924883483) (lf 100063880069148) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733373595) (lf 909832140035276850) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 118753161838628) (lf 1958111) (lf 1958111))) (node (node (lf 3691175943) (lf 119859854393408) (lf 3691175943) (lf 3691175943)) (node (lf 98530627489893313900199942) (lf 918844280247222318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 891794094777597960) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 115460130095146) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 109955994992656) (lf 1319067) (lf 1319067)) (node (lf 42336231399437) (lf 1008906378532094006) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 666609714423037964) (lf 15906726059) (lf 15906726059)) (node (lf 3490133) (lf 1062977062656868408) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 878301993096364056) (lf 8117540278809540624454) (lf 1597579)) (node (lf 133602945179827) (lf 837753101896597528) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415315) (lf 1564680) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528069060857757784) (lf 891794094777892884) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 112159649513604) (lf 117660831875158) (lf 112159649513604) (lf 112159649513604)) (node (lf 35738222026781) (lf 109958679560220) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869853) (lf 891820491177246788) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 1062957271447273508) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 112161125695564) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729259987013) (lf 837769598329110582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 11408850952) (lf 7852597349) (lf 7852597349)) (node (lf 3227955) (lf 8560199075189475590194) (lf 3227955) (lf 3227955))) (node (node (lf 4362346521) (lf 102258876825616) (lf 4362346521) (lf 4362346521)) (node (lf 121509793800333) (lf 8265042167208377647162) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788193594314358860) (lf 765688906225369100) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3490145) (lf 111063291478076) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 107214597963804) (lf 8707854105766852788298) (lf 13221601413)) (node (lf 12148162708) (lf 8265060162915189489688) (lf 12148162708) (lf 12148162708)) (node (lf 5973401673) (lf 945860934504169484) (lf 5973401673) (lf 5973401673)) (node (lf 16846250171) (lf 108861583835156) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 981891933365026870) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 100067638165550) (lf 1564855) (lf 1564855)) (node (lf 123160135155916) (lf 1062960575552520266) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326221) (lf 990910671452045348) (lf 3326221) (lf 3326221))) (node (node (lf 1946378259) (lf 119857707188314) (lf 1946378259) (lf 1946378259)) (node (lf 127556839325892) (lf 12080513088) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449927719) (lf 103361878130696) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 1062952873400696888) (lf 3506497) (lf 3506497))) (node (node (lf 160535408844834) (lf 112158508154896) (lf 160535408844834) (lf 160535408844834)) (node (lf 131405532684431) (lf 981896874993221696) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242088) (lf 7969840193544191967244) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408241) (lf 8560262131081817030716) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13745036271623) (lf 10939662364) (lf 129757942218856) (lf 13745036271623)) (node (lf 855784546461073558) (lf 7516569628) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159866687640) (lf 778276) (lf 123159866687640) (lf 123159866687640)) (node (lf 114852675792886373586534460) (lf 990873289667346452) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10182728842672787832836) (lf 102265521045562) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5167980613) (lf 100063880069166) (lf 5167980613) (lf 5167980613)) (node (lf 106390194929471084095537184) (lf 115461539659858) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522845) (lf 8707745999584586399782) (lf 3522845) (lf 3522845))) (node (node (lf 33537050976269) (lf 927825091356721168) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 113261778272334) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584161865) (lf 15838576648) (lf 7584161865) (lf 7584161865)) (node (lf 3195211) (lf 945866977925742648) (lf 3195211) (lf 3195211))) (node (node (lf 1900710) (lf 819738698689396760) (lf 1900710) (lf 1900710)) (node (lf 1089990970752647314) (lf 8265105225299742343240) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 8117477196528920117260) (lf 16577880243) (lf 16577880243)) (node (lf 3391869) (lf 8707773037675025088580) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314832) (lf 8707908145663846449220) (lf 77978150488493595035746308)) (node (lf 11142112669538808283150) (lf 819738699360550936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852498965) (lf 105013293342740) (lf 7852498965) (lf 7852498965)) (node (lf 16577650871) (lf 9932406804) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 102266661527610) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124557991190806554) (lf 1008908577555300380) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1062954527366152242) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 7785087012) (lf 1056893) (lf 1056893))) (node (node (lf 12282175639) (lf 13087146048) (lf 12282175639) (lf 12282175639)) (node (lf 127007486189767) (lf 109959484866606) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876131) (lf 1062930883167813640) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 11409457194) (lf 3244331) (lf 3244331))) (node (node (lf 1269911) (lf 8321875984) (lf 1269911) (lf 1269911)) (node (lf 59929625468997) (lf 8265042165009354391606) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 7748299120674179547148) (lf 16846250155) (lf 16846250155)) (node (lf 3473751) (lf 7453367414664683094076) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1089541) (lf 107212584779800) (lf 8707908146763358076998) (lf 1089541)) (node (lf 133603213631667) (lf 981868287690801176) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 129755190755336) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528067960540692536) (lf 81371645542420) (lf 13872528067960540692536) (lf 13872528067960540692536))) (node (node (lf 3154239499) (lf 12080611363) (lf 3154239499) (lf 3154239499)) (node (lf 1423172670715281436) (lf 981896874993221660) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6510321741) (lf 1044942878508122180) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 1062958370958917668) (lf 3293443) (lf 3293443))) (node (node (lf 84628054144109948558278664) (lf 1008919577168183374) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 57729259986953) (lf 1008906384169500726) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1062947375842476040) (lf 7315693637) (lf 7315693637)) (node (lf 3277113) (lf 127555295051826) (lf 3277113) (lf 3277113))) (node (node (lf 6510092321) (lf 102262098051088) (lf 6510092321) (lf 6510092321)) (node (lf 990904631520952460) (lf 918836586081779770) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 846753699786588172) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 8707773033276978577468) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1006706695) (lf 13086752796) (lf 118761349382226) (lf 1006706695)) (node (lf 31339772796967) (lf 8265105198911463276568) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 860290892853379092) (lf 6510288921) (lf 6510288921)) (node (lf 68727732019293) (lf 120956211920916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10134659219) (lf 100066497888310) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705601568) (lf 112162266251310) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15034196172) (lf 14496292952) (lf 15034196172) (lf 15034196172)) (node (lf 3457297) (lf 120954064437284) (lf 3457297) (lf 3457297))) (node (node (lf 3959644179) (lf 123156242071648) (lf 3959644179) (lf 3959644179)) (node (lf 1663051) (lf 981894682009878600) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 972885277557686280) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 945863679390810168) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 83565970948120) (lf 1368103) (lf 1368103)) (node (lf 1071978770998018190) (lf 113258019799104) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723048) (lf 7453367388276404027404) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506545) (lf 8707908141265799938108) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9740205138888510980100) (lf 13087703086) (lf 8707836095766389784658) (lf 9740205138888510980100)) (node (lf 9076653868811560468630) (lf 12080119836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 12819152934) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 846767993437601828) (lf 1007735) (lf 1007735))) (node (node (lf 83572884127876) (lf 109955995140131) (lf 83572884127876) (lf 83572884127876)) (node (lf 112713432342661) (lf 927843783054671918) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961569) (lf 127551134302303) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490079) (lf 118758396592166) (lf 3490079) (lf 3490079))) (node (node (lf 85835946946058649289785356) (lf 83571205406736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129207314800843) (lf 117659824783446) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108541542600) (lf 115456506216456) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391821) (lf 111058459639864) (lf 3391821) (lf 3391821))) (node (node (lf 10994736881380318601250) (lf 918817891967942680) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7852466259) (lf 1008916275210747976) (lf 7852466259) (lf 7852466259)) (node (lf 958579) (lf 118756651761676) (lf 958579) (lf 958579)) (node (lf 3506557) (lf 120959433146436) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 112161125400592) (lf 8707773038774536716358) (lf 1335429)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711205908) (lf 105012755791880) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7986815065) (lf 765693304271880212) (lf 7986815065) (lf 7986815065))) (node (node (lf 15944059559947) (lf 12080144448) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816351084699) (lf 113254932676636) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 107764957872184) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056881) (lf 1044938474622779428) (lf 1056881) (lf 1056881))) (node (node (lf 12282159239) (lf 981894683016511560) (lf 12282159239) (lf 12282159239)) (node (lf 118211393151111) (lf 981902372551442478) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 118753161674760) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 107764085456946) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 109963242962960) (lf 1564815) (lf 1564815)) (node (lf 12249052438445024641036) (lf 918834387863830582) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930667) (lf 76969572335628) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391835) (lf 8117450201319434911804) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 927848735823216664) (lf 120959835799626) (lf 4630585349)) (node (lf 8929061901273753084066) (lf 7527172385566955733016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 860280996711710732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 7969840197942238478356) (lf 8389615707) (lf 8389615707))) (node (node (lf 113259295359110) (lf 878304194132918326) (lf 113259295359110) (lf 113259295359110)) (node (lf 12685107381) (lf 1008919572671741980) (lf 12685107381) (lf 12685107381)) (node (lf 53332555702301) (lf 13289119814) (lf 53332555702301) (lf 53332555702301)) (node (lf 3178761) (lf 14496235556) (lf 3178761) (lf 3178761))) (node (node (lf 119307817394325) (lf 113262784905294) (lf 119307817394325) (lf 119307817394325)) (node (lf 57730333745161) (lf 900822192135667770) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 7785086984) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 990889782341763122) (lf 3506491) (lf 3506491))) (node (node (lf 303139) (lf 123151745286160) (lf 303139) (lf 303139)) (node (lf 1062970472097415308) (lf 918844280247222336) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 972854491232010252) (lf 7584210991) (lf 7584210991)) (node (lf 3211625) (lf 120958896275516) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617434119) (lf 112155286855708) (lf 14093811794) (lf 2617434119)) (node (lf 65424633258023) (lf 100059182383132) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288921) (lf 9932890132) (lf 6510288921) (lf 6510288921)) (node (lf 68727329366109) (lf 7969939277134040809492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 900827140340645946) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 12080513070) (lf 581699) (lf 581699)) (node (lf 778319) (lf 15570821224) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 846767993437749286) (lf 3293461) (lf 3293461))) (node (node (lf 14698111123) (lf 83564762955792) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 927853685504589900) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 13288128520) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 1062957271447273528) (lf 3162439) (lf 3162439))) (node (node (lf 10846928735012479320070) (lf 83567178907672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 63227757748243) (lf 123153624596544) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255348851) (lf 8117450174931155845132) (lf 8255348851) (lf 8255348851)) (node (lf 3424633) (lf 7969885260326791331908) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1006739467) (lf 10939269166) (lf 1044950570056351826) (lf 1006739467)) (node (lf 4362543129) (lf 117659824472092) (lf 4362543129) (lf 4362543129)) (node (lf 50033349713947) (lf 909832139498405930) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105595) (lf 11945787428) (lf 2105595) (lf 2105595))) (node (node (lf 98966248267908) (lf 112161125400640) (lf 98966248267908) (lf 98966248267908)) (node (lf 918844288368394372) (lf 102262903357486) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564941984) (lf 76969572139016) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 1044926380800540710) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663780156267462668) (lf 4295196688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8634058124478226456770) (lf 123157382824032) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 118755041148936) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 15570108472) (lf 3440975) (lf 3440975))) (node (node (lf 15772115115) (lf 83571205586968) (lf 15772115115) (lf 15772115115)) (node (lf 6241804309) (lf 8265123241897275113548) (lf 6241804309) (lf 6241804309)) (node (lf 2023543) (lf 9396191244) (lf 2023543) (lf 2023543)) (node (lf 3408255) (lf 7969939303522319876164) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 10939662352) (lf 127556637229126) (lf 1335431)) (node (lf 11289920813158002606098) (lf 7379535382582227583000) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106488855) (lf 12818251784) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 8560054943508725055508) (lf 7852597305) (lf 7852597305))) (node (node (lf 9887797105876965343236) (lf 112162266964044) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9224227824150620029082) (lf 8322023452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 12819333180) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969217) (lf 945863679390810148) (lf 8657969217) (lf 8657969217))) (node (node (lf 13745439023113) (lf 109959484866627) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466154191170060422) (lf 119854284357678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 7784923144) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 8117459203021131530290) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 12080513040) (lf 2214830097) (lf 2214830097)) (node (lf 112713566560397) (lf 981886979388473402) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314408036) (lf 76973598867468) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375457) (lf 108864268189756) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 10939121692) (lf 7969939306820854759498) (lf 2483200005)) (node (lf 103915996995733) (lf 900803496679899160) (lf 103915996995733) (lf 103915996995733)) (node (lf 729175) (lf 891817738975625228) (lf 729175) (lf 729175)) (node (lf 8255135803) (lf 7748515297854340235284) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784712) (lf 918834390481076278) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516155) (lf 119854284357660) (lf 516155) (lf 516155)) (node (lf 8389369885) (lf 13557555274) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 950308) (lf 3326217) (lf 3326217))) (node (node (lf 118757524684948) (lf 117660831416406) (lf 118757524684948) (lf 118757524684948)) (node (lf 128106595147973) (lf 113261777895488) (lf 128106595147973) (lf 128106595147973)) (node (lf 129757943210180) (lf 972880879511109640) (lf 129757943210180) (lf 129757943210180)) (node (lf 3375425) (lf 945859281344233528) (lf 3375425) (lf 3375425))) (node (node (lf 1368227) (lf 963880277192015888) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 109958679560256) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 76973599031308) (lf 16040943823) (lf 16040943823)) (node (lf 3309933) (lf 7969939299124273365052) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208417415) (lf 119857706909724) (lf 14496464984) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 112155286683676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441666201) (lf 12818251812) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672658419804) (lf 8117540251321749930004) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 963877535123947578) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 918834384642424878) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 15838576735) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 103365233573926) (lf 3391773) (lf 3391773))) (node (node (lf 981886983751221386) (lf 837753097467133968) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 99740291233316286277107722) (lf 112162266644556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15503777959) (lf 14093533192) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 1044943972181000248) (lf 3342663) (lf 3342663))) (node (node (lf 15503646887) (lf 1008889885857382424) (lf 15503646887) (lf 15503646887)) (node (lf 133605092909203) (lf 8265060189303468556360) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332435) (lf 108861046964236) (lf 8255332435) (lf 8255332435)) (node (lf 3539321) (lf 111063828348996) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2885902347) (lf 123158389325870) (lf 8707908156658962727000) (lf 2885902347)) (node (lf 67624059232299) (lf 12080611356) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733439179) (lf 105014769909802) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 108856349229092) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 113262784528448) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 119852807749678) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 76973598670856) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 93466273447978) (lf 3162407) (lf 3162407))) (node (node (lf 221207) (lf 12079972368) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 7527109351664846848054) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 127551134302216) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 990907372917112888) (lf 3162451) (lf 3162451))) (node (node (lf 1400973) (lf 918833290231250968) (lf 1400973) (lf 1400973)) (node (lf 6241853509) (lf 112158508449868) (lf 6241853509) (lf 6241853509)) (node (lf 974903) (lf 8560262104693537964044) (lf 974903) (lf 974903)) (node (lf 3539327) (lf 945863681672626244) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155655) (lf 83567380201488) (lf 8560280149878373056580) (lf 155655)) (node (lf 129754989936780) (lf 98966247964696) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852466197) (lf 119855089844314) (lf 7852466197) (lf 7852466197)) (node (lf 16577880247) (lf 1044912087149379596) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 100067639058486) (lf 11476787339) (lf 11476787339)) (node (lf 94902964506261946789871642) (lf 102258876825628) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855819) (lf 12819251250) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 120952453529636) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 123156241842240) (lf 5838921751) (lf 5838921751)) (node (lf 98531217785703672605851654) (lf 963880277192015918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 9932275720) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 118758665027626) (lf 3326247) (lf 3326247))) (node (node (lf 1319063) (lf 117653515911184) (lf 1319063) (lf 1319063)) (node (lf 59929625469003) (lf 100063074844726) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943819) (lf 6936642381429482881036) (lf 16040943819) (lf 16040943819)) (node (lf 3539285) (lf 127551134302264) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 83567178965016) (lf 8560262136579375169606) (lf 1335443)) (node (lf 102816485367955) (lf 900803493190172696) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748119) (lf 778248) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528069060857626680) (lf 9932570644) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 1171471) (lf 119858848358490) (lf 1171471) (lf 1171471)) (node (lf 68723839311931) (lf 109959484866588) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605901) (lf 13153894463) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195139) (lf 107759924707364) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846101) (lf 112161125793868) (lf 48932092846101) (lf 48932092846101)) (node (lf 40136939708425) (lf 100067638247478) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 972870983906312200) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 115460666966066) (lf 3277107) (lf 3277107))) (node (node (lf 6509830169) (lf 900822184887795728) (lf 6509830169) (lf 6509830169)) (node (lf 130305886822541) (lf 900822187572265018) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 765688910251900940) (lf 15906726093) (lf 15906726093)) (node (lf 3514795) (lf 7969903270327254335548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 102265520603164) (lf 990902976481296458) (lf 13221666949)) (node (lf 103366241173652) (lf 918817894384107544) (lf 103366241173652) (lf 103366241173652)) (node (lf 5973401625) (lf 1044940126306500620) (lf 5973401625) (lf 5973401625)) (node (lf 16846119099) (lf 111060607123476) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422740499) (lf 1008913531129298998) (lf 3422740499) (lf 3422740499)) (node (lf 70922862567481) (lf 102266661453870) (lf 70922862567481) (lf 70922862567481)) (node (lf 15034196186) (lf 14094426194) (lf 15034196186) (lf 15034196186)) (node (lf 3375377) (lf 1062968266563715108) (lf 3375377) (lf 3375377))) (node (node (lf 1946378251) (lf 119859854671962) (lf 1946378251) (lf 1946378251)) (node (lf 1044953874296258756) (lf 12080611392) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798663) (lf 891820483057057800) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 103361878130744) (lf 3522881) (lf 3522881))) (node (node (lf 1315106069256880132) (lf 1008926169741606928) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998051014) (lf 1008918473160097856) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 8560136003903971360780) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3441009) (lf 972880881390387260) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13745036271621) (lf 10939760668) (lf 15570206824) (lf 13745036271621)) (node (lf 1107989974220161190) (lf 8321875996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311374549144) (lf 127556167467044) (lf 119311374549144) (lf 119311374549144)) (node (lf 1056891) (lf 8707908119275567382548) (lf 1056891) (lf 1056891))) (node (node (lf 99516071190675) (lf 107214866874426) (lf 99516071190675) (lf 99516071190675)) (node (lf 4899512325) (lf 102258876825646) (lf 4899512325) (lf 4899512325)) (node (lf 12987084341976450695200) (lf 1062977068226936936) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359007) (lf 7969885243834116915238) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 981868287690473488) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 981902378591273046) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282160193960349040712) (lf 950280) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244363) (lf 972888576092618808) (lf 3244363) (lf 3244363))) (node (node (lf 1400875) (lf 837753097467314200) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 963880278936961096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 8707773006888699510796) (lf 16846315731) (lf 16846315731)) (node (lf 3416479) (lf 909834884653596740) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 102265520603152) (lf 1044942873474957380) (lf 1106053)) (node (lf 11142328850567594852390) (lf 7379517368183718068248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852302357) (lf 12818571320) (lf 7852302357) (lf 7852302357)) (node (lf 1112522164304265398) (lf 972858889278357524) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13624500363) (lf 107214867431482) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648923) (lf 102262098051100) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 105015306780722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067569) (lf 12616957988) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429659287) (lf 10939760704) (lf 14429659287) (lf 14429659287)) (node (lf 113812943986823) (lf 963882476215304238) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 3758391304) (lf 1925351) (lf 1925351)) (node (lf 3260715) (lf 8560280135584721895466) (lf 3260715) (lf 3260715))) (node (node (lf 1269903) (lf 100067638165520) (lf 1269903) (lf 1269903)) (node (lf 51132458639373) (lf 900819988549009462) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 7969660049559096819724) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 107764756545596) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 900827138058944536) (lf 1062958371496099910) (lf 872488965)) (node (lf 133602945163411) (lf 1008889885857677336) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 12818743304) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 7231970434992514236436) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 12080930940) (lf 5301985295) (lf 5301985295)) (node (lf 1423205656265465914) (lf 1008918473160097820) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389402717) (lf 1062957271447273535) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 13556596772) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107210772) (lf 113260637323342) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57730333745221) (lf 100067638640694) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 103358120001544) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 129754318340146) (lf 3359035) (lf 3359035))) (node (node (lf 15100813465) (lf 102262903357456) (lf 15100813465) (lf 15100813465)) (node (lf 1062962225558880396) (lf 918836586887086138) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211051) (lf 882782497342423052) (lf 7584211051) (lf 7584211051)) (node (lf 3228003) (lf 909830486607085628) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1543577607) (lf 109964249595932) (lf 120960372670546) (lf 1543577607)) (node (lf 31339772698647) (lf 963853890657894424) (lf 31339772698647) (lf 31339772698647)) (node (lf 729161) (lf 882810540257738772) (lf 729161) (lf 729161)) (node (lf 68727732019261) (lf 127553281785876) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10403094675) (lf 107214598537270) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705568800) (lf 113261777895470) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 794719) (lf 14765514844) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 1062977062656868388) (lf 3490065) (lf 3490065))) (node (node (lf 6107127827) (lf 123158389555296) (lf 6107127827) (lf 6107127827)) (node (lf 50033081294923) (lf 1008916279774150728) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 990899676335603720) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 972885277557686328) (lf 3227973) (lf 3227973))) (node (node (lf 30239724199943) (lf 98966247276568) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 117656066375744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 107761535320076) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539313) (lf 1044938475428446268) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740205143286557491204) (lf 107214597963822) (lf 972892976018292818) (lf 9740205143286557491204)) (node (lf 35737953558553) (lf 109963242962972) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 860285396771553322) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 93462246801444) (lf 1007727) (lf 1007727))) (node (node (lf 98966248267922) (lf 109955995164736) (lf 98966248267922) (lf 98966248267922)) (node (lf 125907571875973) (lf 981886979388424238) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942040) (lf 129755190820972) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522847) (lf 129753513033766) (lf 3522847) (lf 3522847))) (node (node (lf 85837127537679366701088780) (lf 3087237136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410416439435) (lf 1008926175378800730) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 990910671452045320) (lf 1925227) (lf 1925227)) (node (lf 3440973) (lf 14093533240) (lf 3440973) (lf 3440973))) (node (node (lf 10994736874783047434250) (lf 927825091356901400) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5973368853) (lf 1008916276016054344) (lf 5973368853) (lf 5973368853)) (node (lf 8389566565) (lf 120955675049996) (lf 8389566565) (lf 8389566565)) (node (lf 3539325) (lf 127556503011396) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 113260637044752) (lf 115462009143366) (lf 1597573)) (node (lf 32439284424723) (lf 819738702581776408) (lf 32439284424723) (lf 32439284424723)) (node (lf 12544308438262711091220) (lf 12818087944) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 7986815033) (lf 93468420816916) (lf 7986815033) (lf 7986815033))) (node (node (lf 15944059559941) (lf 109963242962979) (lf 15944059559941) (lf 15944059559941)) (node (lf 138001260109995) (lf 119852807749660) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 111063492804664) (lf 1810525) (lf 1810525)) (node (lf 1056865) (lf 1062952873400696868) (lf 1056865) (lf 1056865))) (node (node (lf 14429642887) (lf 1008916280780783688) (lf 14429642887) (lf 14429642887)) (node (lf 8486466157489772093634) (lf 117655261069358) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925315) (lf 120952453365768) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 8707746006181656166450) (lf 3408175) (lf 3408175))) (node (node (lf 8191210140627507527822) (lf 112162266251280) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249124504285601103884) (lf 900822184887844922) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722712141) (lf 882782497342259212) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490139) (lf 8560172059089269456956) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 1008913529116033048) (lf 127556905664586) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 7896107267041817853976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 860285394758287372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 8117414150532183326740) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 100066497396790) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685099188) (lf 117655261069340) (lf 12685099188) (lf 12685099188)) (node (lf 68725987057693) (lf 13288333382) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211529) (lf 14764703780) (lf 3211529) (lf 3211529))) (node (node (lf 87971199107220) (lf 981902379597906006) (lf 87971199107220) (lf 87971199107220)) (node (lf 12101532535098123534404) (lf 102266661994554) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906709733) (lf 882808885621522440) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 882808885621522488) (lf 3522875) (lf 3522875))) (node (node (lf 319523) (lf 7516717072) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 927851479636181056) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 990868890009927692) (lf 7449960527) (lf 7449960527)) (node (lf 3342697) (lf 127555966140476) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4765048839) (lf 113260637044764) (lf 120960775323736) (lf 4765048839)) (node (lf 65424633258007) (lf 102258474074140) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973286937) (lf 990896931314827284) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366077) (lf 8117513229723985657876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 918836589504331834) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 12080611374) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 15570108511) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 11140530214) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 83565970915344) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385855918146) (lf 963882482523619404) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911015) (lf 972886377069330440) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 107759924707384) (lf 3211591) (lf 3211591))) (node (node (lf 10847144907794593103878) (lf 900803493189877784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 8322416704) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 8560172032700990390284) (lf 7852679251) (lf 7852679251)) (node (lf 3449251) (lf 8117459212916736180292) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1812045835) (lf 4496818222) (lf 1062964968565866578) (lf 1812045835)) (node (lf 1405158271937331224) (lf 119858847760412) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 104575551798932480008470554) (lf 12819185706) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 990889780730806308) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 112155286855744) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 109955995140142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564909216) (lf 882782497342062600) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260709) (lf 846770192461004842) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736230924) (lf 112155286536208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8043708269824413548682) (lf 123157382922336) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 1062970465587003400) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 15838576696) (lf 3457359) (lf 3457359))) (node (node (lf 15771984011) (lf 819754098428919832) (lf 15771984011) (lf 15771984011)) (node (lf 7852417093) (lf 981896877275037772) (lf 7852417093) (lf 7852417093)) (node (lf 974963) (lf 7969939272735994298380) (lf 974963) (lf 974963)) (node (lf 3441023) (lf 8117513256112264724548) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 10939760656) (lf 129755660517446) (lf 1597575)) (node (lf 11289920815357025861650) (lf 7527109335172172431384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103367511432038939215151126) (lf 107764957872136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852466233) (lf 97866467393556) (lf 7852466233) (lf 7852466233))) (node (node (lf 9887797112474035109892) (lf 112162266251331) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9224227824150619963546) (lf 918844280247222300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555816989) (lf 12617244732) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657838145) (lf 972885277557686308) (lf 8657838145) (lf 8657838145))) (node (node (lf 31337759301641) (lf 109964250021960) (lf 31337759301641) (lf 31337759301641)) (node (lf 8486466157489704943750) (lf 123152819290158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 882796790993436680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 8707755013380910923826) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 12080611344) (lf 4362346525) (lf 4362346525)) (node (lf 130306960629963) (lf 1008908577555349562) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429734148749317144652) (lf 91268860657676) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408225) (lf 7969885255928744820796) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 12080930844) (lf 945866980207509578) (lf 4630683653)) (node (lf 103366241173652) (lf 7600977376260437671960) (lf 103366241173652) (lf 103366241173652)) (node (lf 5973401625) (lf 909832137485139980) (lf 5973401625) (lf 5973401625)) (node (lf 16846315739) (lf 7969876226739257507860) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 927848737836482614) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 119855089664028) (lf 516151) (lf 516151)) (node (lf 68725718491165) (lf 13556768842) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178765) (lf 972892974139195428) (lf 3178765) (lf 3178765))) (node (node (lf 118757994471574) (lf 1008926176385433690) (lf 118757994471574) (lf 118757994471574)) (node (lf 128107668906183) (lf 117659824472128) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 990895278289027080) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 972880879511109688) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 109958679560208) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 109959484866624) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 7231970430594467725324) (lf 16040911055) (lf 16040911055)) (node (lf 3342701) (lf 8117513251714218213436) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13355901063) (lf 119859854393372) (lf 127558113624156) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 113254932529180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622395033) (lf 107764957872164) (lf 123709622395033) (lf 123709622395033)) (node (lf 114852675792889672658288700) (lf 8707836061681529323540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 981886984287633466) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 981884780365135918) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 950335) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 846767997195878438) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 83567178874896) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 963883582035247182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 14496235528) (lf 1908841) (lf 1908841)) (node (lf 3408201) (lf 1062958370958917688) (lf 3408201) (lf 3408201))) (node (node (lf 15503515783) (lf 83570400133144) (lf 15503515783) (lf 15503515783)) (node (lf 1089990970954113218) (lf 918844282663174216) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332403) (lf 8707754992490189996044) (lf 8255332403) (lf 8255332403)) (node (lf 3187075) (lf 7748542345840383574084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033517067) (lf 8321876003) (lf 1062968267100749912) (lf 5033517067)) (node (lf 32439015923739) (lf 100059853537308) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139091) (lf 846774592856358962) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 111055640920100) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 117658683621440) (lf 5838675991) (lf 5838675991)) (node (lf 47834058006599) (lf 123151745286190) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 81366276538376) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 107763548586026) (lf 3211559) (lf 3211559))) (node (node (lf 221199) (lf 100059182383120) (lf 221199) (lf 221199)) (node (lf 1679437) (lf 837769594571014198) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 129750157590536) (lf 16040960235) (lf 16040960235)) (node (lf 3375445) (lf 115456506216504) (lf 3375445) (lf 3375445))) (node (node (lf 1941675) (lf 927840489486008344) (lf 1941675) (lf 1941675)) (node (lf 7852499033) (lf 1008919573745631310) (lf 7852499033) (lf 7852499033)) (node (lf 7986896983) (lf 8707836057283482812428) (lf 7986896983) (lf 7986896983)) (node (lf 10939293760) (lf 8117540277710028996676) (lf 10939293760) (lf 10939293760)))))))
set_option maxRecDepth 524288 in
private def p27975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x421217bc2db05ed123626c848c85e70b6c179437d85be0df21bbc2df06ed0dd616f8374879313741e443c789ba0f1a1e6c4dd0799099e162826684d70b14135426d858a09b21efc2e107bd0a8616182a085370b0c14d429985860a620f0c1bd03c108ce0e08232846f070411b43e785c20f9a1f0c2e107c10c7616e831c886f136c21b443589b610d2219c4db08650996162826484d30b14134423b838208ea11ac1c1046908e60e0823883f306fc0fc431f85ba0c7a18dc2dd06350c5e16e831686330b7418c437985be0de21bdc2df06f50f9617083e4885f136c217443189b610c2279c4d709e5125626c849489231364248448f89b2123a249c4d9092513c626b84f089df135c27744f589ae13d28aec2dd22b9432626d90c8a1db070487650d1858a43428b0c12f0f421b5e3eb86d68f1f1e9c3c7472b8fae1caa393c53b0e4d457e0d7845f027d4576030855d063d456e267869f09c942260ab9088a2b31a7c22684b101c6450c8869154a2af455c1f68407080638f28abd15707f60fdc71f51579caa103c7fa43e385c20f8a8aac19f054a454e0a48170a2a30fec7fb514f8d2e112c2589143229b06843d481710dcb1d243725139835a44e28a5c1510c7a0f4c23c44e9899e13a28a4c451089610f45265147858a043413251458f421f563eb87d4a287133c0d084b109c945061c183911bd144fe721900507de3ff289ece6520160fe483943e38bd60f8a89dce391f820fe47cd43e381ba0f8a89cc4cf0d3e139487a82cc88ef052c1e98476a26f0b7c2c7851ea19b0114866429d85860a7289ac185031a04da899c45f035e13ca898c57700f2140c0f787b30e271cec38942fb87320bea85cc0d307c9409e2ad85570d1108760dd821ca0030b8406983e29df70b841f146bb8f361aea70ac2dd067e154418d4e038b9a1c5685c87148d6702a410945498a92176c12a850303b21acc3d9429f85860a7a6f3c1b900f207c26f2cde520020cb47ea4de586660c9c8134dd588ae2f926c7cd8f025604946c24d8f9b6a048c6c74dcd9b9a37946ea83831c0537966e68de5070237626f2c3871b9b379c6f2838d1b99348e6918e15024a3bea4fbc9f704e609d459349f793ee09c44fc512f8d1e197a896c10f086542ae16b857d2156353a6b5c389070a40226a7c1b900fe07c23a8c79b0ea11ebe0c2818d027d1b563cd86d48e1b35ac6bc83f71a9d1b3628785110c9104060d5869b099e16d416080a904f21e743d187f30f961b9c38a87f10d9a1f248958213017602f42e585cd03ce150c0288079005e15dc29181f10e221c343cd87d10d5a1ebc380800d0a0607640808601030619cc0a1862f053d44ae2da82c1015208423e2c7e50fce1f12894c6930595449e267869b09cd449629591238066071a890c52b0cae168a88fc52f0aee06e403c81cb03de447638486f0a23701fc0f747218fbe1c820a0c1411fe214c483441418a5614b47f9413d827a061c0a0511981ba0f9a12ec2bf04b91d3635b874ca1e70aec8795117806a0ba2117c02b212a08bc13451159fd60e446f651138e7a44463f98714a21f133c273816f221b1e7c36ec7e70db9442e087813ea213161c2e05107810a0de287fd1051fe243fc7ee5105a20a0e141c18df2a20b40e41c88de0a207162c1bc8375004618fc28f510182fe02ea87fc38b0706373a87ecd491aca0e4467c50fba1f63fc41c78df2a1f70e341c98dcea1f337bc83083911fd943de26781ad21e6139c87ac7450f4b1e9c3d250f3835a0b3a878c63d02a20a22877c4d90586191c34450ed8bd6037411b50dd8a0643742d141c98a520722875c54b00ae0c22874c1c721cf01b43f0c6f30d6f1f8435b50e5836a1bc40e450e38f761bd2870c0430149437e32a83930b4543763dc87df0f5507160da81c4839706d401c81caa1b715d42cf50d98aee167a86bc2e90b461d3e3a787bb8fa21eea86ac5970acd1abe3a886af21a71be40e350d18c1a046413447638ec61f7c37850cf8a361424866c3a505f5432e29981caa193183408c84328da71f0436950c7813e1d8c3ef86bea18b011417b45a58c5603d636c87a70fb503be07a801301dd13de26b84f68b43169427d85a0a18715d41c385a285f30b6c1a082f8a183191414d50bf819e03340cb42f585b60bd2383c10d026d0f2e26e83ca8d671acc38350bd8e0a1d6e3cd875aa17719cc2e687f121731fcc3e150b78fbe1d8a3aac2db05f51a963528754a16b0e9c75d4ec7840a3b1a738c5770aea39c2384c7df0e1142ce3ab8764a15b15dc85650b1821e065a3dac541060d1c9e1d182fa8d531aa43da46ab8d561c9a3abc6a90ead42be16d82f8a15b1ee42d150ab86b61da438850a98b46429e3b187df0f71429634785cc8dff1f8437f50a3806600bc6cc50a181a203ca3b4c6af0ed11c2e37f87e10e151bf63ef86fc8e4b1c9484fc7d10e19427606980f2a1371e8c84cc7cb0d99425e08981170055425608a81110055424e08581090055424605480bc9ed31cbc3f987e2859b0aec1664f499e923d441c28f689e930e241c78f48a11f043409f508d87223e32845c40907e23dfa6abc32506660cbc6ab41c7836a071a844c67b0cea07cc14f508780b201740cb5085808a42126c0d087211200bc0198d80a113421c67f803919e1421e0188037007a33ca842c39d05f5) (q (ReplayFast.packedGroup 6 0x492e02380f0a4930a2c915c7310e7d46460d69190851b44ac915828ca48f06a4895869d22221cf41675245833a1a3c04c9210a4131eb49045101833a1b3c3719100a487426c05d520ba41602ea920c05103b104c60348130a3d706848f5522da45a05c291fc67d0c0e1834800849082230444132523d8eee1e8a91dc0d1046548e608c8434a46f043c21a516989ca45a432f516b8d2245aa91ac2e105be123a918c36902b2124a906c5b30d8e1b3c3b887cd2419477e1b092308eeb477c3ba52338dd21dea918c6750cf2124c0c783caa45f46bc0b9522d8dc61cd2915c7310e2d46c60a48637236205ca914d1af0cbd489e0a58478a44b063c2494769877a0eec2a0876906b9488e0a682888ea70274362c6c50ea548860f880510d5a1c4290fc64503ea0a7a8fec2c323f938d67e38e35081e3e4a90ec6d70e820b3a8bad1750775486e3ca879ea4330b340b992178dc61d1290ac0ab0175484e888912b03ce081a908c59b23dd47a60a482a923d1483e07e8130a41b0ef419485cca417426437552098f86172a903c6c50f7d48160fc8206a40718143445201869e47fe2dd83baa3fb190414e91fb8bca1a228fcc5bb042147de3a287a509d11da63b486eca3eb00ec04f51f38b1a07e28f8c645053d439635190e4a3df02a42da9116a3530aac8d45175a2ea02ea8f6c0a9017547ae25b869109cd471615591c4a3d318dc14551e785ca3f72858c4db2161479634991e3859a19848f0c7c10e7d477e3c58420a3bb116c88551db80d202f28ecc1ad231945fe8bf85caa3af0d341dd51d5808a0bd28e9c17f2369474637d8752a39f426c27451cda2221b1a8e5c191026d472684a826aa38f02bc1de51c5833e12dc8c651c38c8e12528e0c0e3025d46fe2668492a37b180c0838420a3770434134518b8b66462a8dcc0ab077a0cb42e651b7815246d61669193017546ce2da91972306172a8d8c661235f1b943f7517182e645c405d51ad821a09aa8b5d16b09cd44068808172a35714ec17951a98d260b328d3c5b3077546962ae831ca347052c255863508f546862979107233f438c2d1519d86ca02428cdc7cd0b9946660ad8647092519ae07181708b9f0c2c1e68681086917262e7866b0b91465e0cf91958d3a0b328c9c6cf0e89464634f82cca31f1e9438e518d8d3e0b3487a84e6a31702ac1dd5189840608041da51878f9217328c2c5b305fe0ef28c1c7470f9d46060d7845f09ed45fe8bc84e88db31b643a2517d829618d41e98478a2f7139c8bcc7a50f9945de88780bca2eb1dc436351738b76084a8b8d0990dc145be31a8478a2db064409f516b8cc245a63e0879ea2cf458c8a5d09b01791c4e38986eea27f0ed41d78361098d44c63d6879ca2531ab4376511b83061eca88bc0bb0b96443e36887cea2070cf421a50f9861610d287bc0ab01791cde39b87a8a1d303742f58238a1bf003c00d80f2a1af197c295866082030b0c08050cb8a624392855c1b9226108be162822ea1230b4c86b4549836e15226b5c1a1221d1ff601990e88ff7455c89f447789a211da3fcc52b21bd1fde15d90f68fe743ec87c47e789a2452a3f2c38b1ad51f7e03f90aa85f70b7c17d46b385821aca3ebc2bb22511f4616991168f9715f488d47b585aa1ed23d3c03d21951e6e29981c6839306d40e4479785be440a0e1c1b503850b3e15d82ce84230b0410841ed837207b20f8c1b903e107be0dc81ee86bf0b5c1af474983524242273c4cf09cd0c0e16a830286130b54184425f857e097a0ecc1b703b1075e0db81d683ab06dc0ea42138582084a106c2c104190d6e16b835a84b70afc12d420f8582083a10fc1bb043d086e0dd821a85970aec16542c985760b22174c2d305d10c1616a8304860f0b5418343d785b20f5a23dc4d108f50eee26a83ba8dd31d2437447478e921d1a39bc7490e6d1c7e3a4871e8da31d2436841838f4e060a3c2c7a70f091b8e3d386e28ef31e9c3bc47618f4e1e5a367c7a70d9d1cee3d387608db31e9c36c400d8e76003237dc73b0df51b1639d86c48d7b1cec35e47298e761ca2356c79b0d591e663cd87988d871e6c36147c98f961f223bbc7cb0eed1c6e3e5871a8f071f5c3c1478b8fae1e2a3e0c7e70fc91e563f387948f031f9c3c0476d8fce1db2398c7e70e611eb63f987ac8d631fcc35847938fe61e4a3b8c7f30ee11cbe3f9872e8e731f0439c472d8f821cb23b3c7d10ecd1b063e886c08f571f7c3d546a38fbe1a8a3bec7df0ef919ce3fc86728feb1ff433947f18fea19ca3d9c7fb0ce51ec63fb86728f5b1fc433945038f5a140a3d5c7ab0a051bbe3d985028ddb1ec428141838dda060a375c6eb03051ba637781828dcf1ba40c146b18dce060a006c6b100191ab6356800c8d4f1a9c00646a38d4600328b2c0470ea90a3615e828c850f0af41434289857a0a22145c2bd051511e62688478883f134c20f442189a610821dec4d507790d6616b835886bb0b5c1ae435785ae0d5a272c4cf09c9138626784e089c7133c271472785b61c9a8adc1ad22b544ce26b9132a19b0b6c866512d89b644b289bc1bf226d42e617090b8a2c706ac89350f38d3e43ca6a7c57d1a9d44662f59118a20f14bc0e550f1857a43c2875c2df220d433e16a90eaa18b011486750c185b6431217cc53905f1137616190c0879f13741e7508585be) (ReplayFast.packedGroup 6 0x30840ca81ff18ee0e8c6738c63190a14a41bf8203038e1be43618c41250e333c0b58c9c984332a46738c63190a14a40e38c63190a14a40ca837f18da4afc37c875118420ba2677d1d1039133ae63180411952318c01c8195074e3102673cc6300663092672c07b06b532b66318033032a0dfc6564c85990a3352656ccad05d1307e60f8035005e30ea60fcc1f0076305265dc5410acd32e604f9207218532c638886c3250d32b66428c6d257e0ccc1938cb898d304ac9314c678cb64ae262fc3271969065663681e3032930ae1398b808e2714540fc46ed8eb61bb22cbc57d0e26353a0cac1950b2e30ac294852718bd30ae656853518cd165e2cb8cd48dcf1cac37345979856165a3bbc7770f1930ae30e8c988f6f092466282408b2f31b40ca92bf185631a42cb92b10f6d165e2cb8195196132ce06586a28b2f31b495f8cbb18d201040e386f10d4a15042b38cb301be0fe4202869518da06542cb85930326062c1628c8d03c2012c1838309026e16cc2fd85cb0f8e1f0c3c59111083e49540c0810704262792646c505191932ce63681950b2e31a42a08041038e1be435d86f10d4a164c6598c24998b0b0c1628cc381a208ea659c69500a61ed403683070612046c21f81a30b66323c65282752549329607f8fe3192b03d40974c8fa4ea1c543594c8d8a1e16aa634cc6718ba18746344c8b881e31a23dac05300dd1abe01e812324c1165e3da8597195a187464a45978f6a31d435785970c3a326a2cbc6af0b2e318a357d2bf0d5d165e02081b5064a150416981c721961be437987510d520ba42b385ed0b2e1eaa3dad2bf19aa32c465d8c2f18d233bc01a87b5038d311e00d81e0985730ac652832d183d30ae95f8c21864a0ccc61046af9972319c673804118560c9c6458c4707221aba645d2bf19720c9c0208c8b19860e0c357c6af0fa1322e95f8cb9064e014c02082c5191a071c00786f103c21a946454c8d810a0292645c50f0a7e43ac1db8306990701e404e4c7b8d5e0ba263ad2bf19691ed601a832d0df21d443e883910706150419680530de21be437986a50d761aa43da806f00da159c0d180ab0b8645d2630c0330de2072262dc2c3182f163c04781f88bbf150402981bb0aee071c37886f90de61a943d586bb0d521ed418485e10bbe176c03785670b66495434a878f0f65065663692bf05860b140ca85050a42141c28485390a7607840258019003607e411d8c17198a0c8462d8cbb19d6323c6348cef18fa0b542a081bb006615dc0e386f10d4a1eac18485e108323bec6724c5b86420b0c162823b03f231d46418c5b191631bc64682d50a8206d40198577038e1bc435287ab0612175c6304c75996a335416a85d903760c8416181f90a824b0c35287ab19661ed463d83b70aea0de463a52c38de2318c960c033039132ce2a082d5196533166368195058a14140f0800f05e932ce35287ab0f6a15f42bb83b706f2331260bcc2f185a30846158c171832306c2bb82d50a8206d42ec87ab0de20712644c5770f5532160f18c6c987f15f41ad4c35999e059c6294195832a31b2619c4d5015e060a4adc95b04e2257a0cad2bf05861a1c0ca82c50eaa0bcc0078011002600b4023804503c2143c288853f0ad207e461983cd06f130ce16182c5047630cc61a82d700f6314c6128cb50642318c02982c3058a08ec0da8c3f0d4a1a8c18480c50186318620c8efb191130fe378926a986b31446598c751846318464282d5037201e402980c3258249aa619cc47186230f461b8c3f182a30cc61a82d50376030c029807f03924b0635686f8a57f0b1495ec55d00c2078295dc01903c14ae629781c721c6430a95bc6fb038d4ad62cf92b38f7e4ac637d81c4a55f46a490bd21702e14ab629c9164a55701ec954c6f90d86027a181c54106054a9e03f857d06b94a9616292a395b209cc4f452a1874e1d52369c6d30dee49aa94fc34105e54a761a0929b8a720bca94cc2c3058a4a5e06e85eb04754a562c185aaa527080412450c18a720d048605291808a1d5217cc04705f14a3e3dd859ca503070c940809c85ef0e9c17b528d88fa132a5c3c273170d4a2e2da820f0e3e1fd2944c11f025209cc15c82c515b22684054912b0e361baa59bc2a5166d4a1e03c809ea50b09ec941c5771bcd4a0636086f494d729b453582a714f949fe29d83a305e549f6196854100a60c2293dc423200149e6211833f24ef154418e52758b6a172a92ac44724a949ce15e86370f592cd659c82a7166946d634e81a9236949c63a387f4a4df0f7421b51fb8bd247ea936c6370cc149ae01e81c2a4d317ec2228624a4cf16d42e651ff815e47fa09cc10f027149960448081075d498e019853324c301bc3f0c7e1038d497e0ad8647092145a63489168a327464c167525d829218dc144525b8d22127427352598356485292bc1ab09d1097e301810704bd495607f85fb083d46c625f91b0848f085412351b1855246c2929d0950056088c13452518f921b827c4c0fd0bfa097a6eacdd51f0a187c8414dd58c36188c7c44a4d9baa28e42228a4c9bab111c6ea504188a64102927c119086d411631a916aa083110422a8a369fc717ec31340db9b9a1f947f183912089035e06d80d7032d37fe8208dff070a400a24dc4b3096a126c55f524d8c6a128c897520f80d2483a8cec0b12339))) (q (q (ReplayFast.packedGroup 6 0x6d4984c6a30de2070a12ec5fd04b94c1e273923d07794c16289850b0ad94c0e02f8318a60315fc29b851ea5ff016c0cb52fd83b609aa97dd2fb25fa4bdc1968feea5fb4bd46a452fba5f64bd46a352fba5ee3f4297cd021064a419a97bc333064e407297acd63064a35523f0c7e100d54bce8fd8238a5e3069409752ef833e06a40d28954a5bb110496e4fa9a5de0e341c18fa8a5df3e541c38f8ca5db29b4975c0e313f146e62d980ab0e8a1d0c36787790f9246e405e52e98b7a147a973c4c306c2477c27a81850312124c33f83caa5cb02a492191628fef1a7c3fb52e3815616cc1de52e1811a12141bd51a58b66469296fc1a102e14b7634b8fe2a5b7176410e52d98eb61be296bc04b03c14b5637e86b4a5a700cc0289260a1a74b4c8698a04a5a7110422a8a0085ef14ec02282f6a5a301148574c898372148c6444c07980e2b0a967c0cb0bc243aa966c16b013d4b2e02887fc980f301c24f8c08a5930ccc3e852c789ae136426352c5835a1a7c16790f522b51b1636282e8a46748cc1dd51cfa39e02f2961c0d104714afe95f84d709b2301625884bd18094afe26b84d9157612bc55f52b98c4a1f543d852b780ae152c18352a1808a14ec95050c7a18e0d72958c3a3254b14ec8b2528b80260f822c7c08f0b1e0df2944c0d101e149ae134826b044a493e0ee851ea3f302bc8fc52198342481e8c384e6a3c703142eb9128a3c31b0435c51d38d3a16cc0d491d1a23a0b3a8d2c69b22c6461e8bc85cca23b461c3a15119a3c2197a038c7e100e1434e2238b68a153034c1f04f8785c2446277ac4bf0132067434782ab23a648626bec64702b60a7a67bc2ab0552286a676c6930c6a478a674c06123491df602b81d688f71b0c86942ad808e0ab468343d78b060de2156c3fb1acd03262c7837a80eb0114023802d0022003c29d82f105de14e406483fb1ace003c008802d019201d41fd8df480eb003c008802d01920fec75e800f002200b406483fb20d2003c008802d01920fd41f783fb00ea06d406285210a0a0b640e386f10df21a9435d82ad07ae150419680530f6a0c24351811b083201ec233904287af00b40e386f1216e003c81d835b20420edc18d42ad805a14840e386f10d4a0fec1f783f50a0e1414008800f06f60de41db8ceb09b2418c670905d2042121418e83c1215101d628385210a0a420c7688e071afa441c37b87390df21b5437881b5018a00b416c83d71dea014403b86a300f201d47888ced19d200b400881f904f207ec7e78165055a039415881a5023a048c32981830e8a0b3a1ebc00f220e1bdc39686f90daa1bc43be81b5018a00b416c81e104963e1c091827701ca067c34c816502be0b343a087450faa1d84312866d0bf617dc2fc83d70f5615d423d40c999ee393a03bc2d9019201dc3514cf79a0e14846c58cf71ca6141c29085051c1a391c1bd8379038e1bc435283b719d60fcc1f68e4509b20c741e08c531c9a392c24290a98856065c27684cc99ef3944706838b0aea01ec0e386f10dea42dc3dd835d0b4611b425184cb1c990d6e03d857506b533ae2a0832d00a60c1a673c54324810d6e1c5835a998b15dc0e3911d1bcd3206306924e98e701ec2ba838b21520d6a627c039006633da61dc1f302ae0a62618c0cb043e303c0e34c0d88fa42e2563c699059645d431341cf839e2b1c6064c118a6617640e3821d181f1c843784c0d840230ea563c1cf18c6316c0ca80410a6a080461b8c3101862b1c61c4b25a3521ac439e4ac7849a071c37886fd0e42087427f81d900a230524c8c19f2431223629a8041038d073e64e8c5b039e30dc11f819519d6093461c41cf98c6316c6068c4f047e316c64080c3007a30440ca81b705860ae416281fd18e609ec4468ac716662c941048253039e49ac37886a3132201f46624c0d847e321c0ca82c3058a3034607824d19cd303e0fe8c70981b14d4020819505860ae4162827b038e2b1c5998b250de208241298709181e3034102899118b206a42bb81f100fa482a607c27b05860b145928195158e094c1268209039e2ccc16981b70572030c351807d181e33144c851758e8e1f72875c21f0e521bba865c6990c4e1f743a382ce99d70b0c1628ce7964a2c9c1528a68998b06a49054cb58dfa075a656c5110a1215b2642c051024601aa4f2c27104ea279263ac59b222d31b63fc819498b74a6461acca91843331c1fb8ce08ff307340f245d18026008405241c98df607222b3c5770ff106560ca8c24850730d494341958506336c6318c850a5231b40e286f10d4a33ac37986a90df21d4435d8709257e32d42a085d1036a06541968053195a159c183806d19521a542d9839b191e1f2c65e45d18506336c0ff8c768507174462d8c6d257e32d463b85770505174663692bf0ba232d2609d0e30b3d174665e857505070a0c6438c850a820b546318529036a071437886f90f561aec2e88cc518a600f464c8c2502460e9e19687b48507318c6428529032a339c6108283073a0e940e386f50f760e9c65e8ccf2186195467043a79842065414183a719b51efe2cf85dfa56e1efa141d0cb19ce318c642852905860ae416281c70de21be437986a50d761aa463a82d50a82304c6128c99065a014c03785df0ace0c2408d827504e617ec31092a525122dec141928a98eb31d463650cb99b6) (ReplayFast.packedGroup 6 0x2ec65d882a5158147a631b814923d14dce31a814b095611e28f4d3730cc11cde8f5873723d14d0e9a18248a6a30e147b151698aaa4d427f2c4b309cd37364b989b88d0b06340c880912125162634386850b1207e49f18087032d1f962f8844b095e45a206dcdcd01b61f941c9838f1fc9501602b81d88cd712f4335497392e625d415489a4a763166c9364f699ed247a28bad3b1179525ce15382ab12e53f8e8ba8fe28277116c09d5403834a066c4ba54019eea186c7bc53ff9ee24ff682e861d20b14fee2bf85aaa7f30ad414f4b9d8c6a2e729fbc7c10cb94fd606e83e49a6b34d41938f56a7e7264c13a8958a7e33fcc81083271acd4fbe1388ac4931f264c138898ea6cb037c1225343856a4d926b8d34309ed26862fe82711ae1256e4ad827504e626829f6c99f055625c218ac31500c54fae57c859b16054fa60c3826aa797357c9e58f70a6f719fc340937a93a3275413889d09417286c1388a0aa7cf4e941388824a7cb0ad41108c3aa7c7022c9e853e188d63dc29efca99173e0aa45ea4a8b854e2a2a7d3c0d301d937166e28fa7070a3e4a544c2a715112f4e34b869917a535c634c8d70a7bb014c3fe4a17942e09c45184b8784ea2e1a873c03321ce070a773c05300a23b9a9edcd5f20320cb482c53d9977a09d451d53d7835a06840d389d4a4a74bf492953d5a7aa0cbc19a8d36a7ab3e5c1988d40a7a73f147c983331a7928de21e8a36a7a316240fc53cf9abe3fac1939018a79b357c7f5833320b14f2e0918e4aa793007400c800f03b6425403151b18b3646c2820cbd715360aa45d04a4da0822932812d02520f20cb46b7422fa5fa08ba9e3ca2f03362a629e2c27513f54f0e5bc82ab14f54efe52982ab15ad020e343867f0d0a19e49df4081810602040cb4de5801e004405a44218bf60bfc6f28420a7830d141a5845d063d48de22e9236a77f409c0f053a1a1264e8401553bd922223f4480884d11a61a342f884d50bf64e5a9ddc02101d94ea613993a8a77306fc0e08903266223429dbd39b116d4e7e13a939e9ed33da4936539f88a24e7a9dac3d327314ece07b826ca76312ac5e253af81c62a429d6c4c324bd4eae2228a00a7531a340cd845101c617c464a53a780a610829d2c82d04e622e29d1c7790e894e8607381368faf067c15587d722ea3eb299bc5110a2a1702165c19b266e0b2a9cfc0e3034a0aac25e87d7266f1d043a286d70dc64cda64ac0fd0bfa32529bac4bd26e903ae02180eaa73b088414e539b837a07041335337a66e04ba9ccc45124aa10543c08788a72f49cc31b82a9272b1f8c32f539389a645f431a93918f2a1fc29c7c4bd245b4974154814924594e362a6856ca5d316fc974538b84520a727d6c68d0be2189a6e4cfad1b923e6207ac0f525e14e2602180eca70f0b8416e842ea70b070417085eb0a3d0136026806ca63b0894134466984e24c72316c225237518a631686690c514e0e2f88b02a70317c432f537f834225d29aec43526ba10ba9becefb092945860d384ad081e45829bdc495031a10da9bcc1a701fa45823bac0af020e1dd29bbc63502964dd632f9373a35e05c23bac2ff0c061dd29b8cf751eb20c947a5536f89720b941cb4c95992a189a9b6c69709d145868b084e2a6d708848685369823209b29b3c107083d45368a684e6a6cb08ec12253639be218746fa53618d2212bc27247758eea0ef29afc45924714d7608983e4a5f34be47f9535b81fa0972353c6b70d4d4d662fd8420a6af1a6c27453558d3613829a9d15d068937960c083bc9aaf37946ab5345a68a3592038c03300e14d4618585c0a69f056c0a983e4a69b00cc960832d00a6439a9a5c11904d532d665a86f08e771cec3e653499aca4194196901ea68f0fdc782502d9af64034193902c98f7010463d528fa51e1bd29a2cff1064e407a3bec54b0ef94d0e0c38434a683061c27b533f9e9634cc1938f58a67b3bfc78083271a494cee195901ca673067c15587d688f700e423d8c829dd73b941938eea82ef1d8c1ae417582ea05e40bb514f8292453a99bc17d02e14cd61d282f4a6673ad474d83311a254cc60ad82a0a41f45d416545a58bfa16949074d719ae20b2a993cd13264e3a6a6b8d1750c55355e6b88d571a994cbe02f842b06391c4634b81a708aa13a2385c6bb0e21075e38581d6a65b1c143ad90cea6570e2c1dd532988b648da993c3271d514c9622390cea64718e41ae52cf81a208da3ecd2cf0fb14c8619683331fb14c7e30e907ea63b17f4315531b806a01b43a6c74d0fa14c4e3ea87c6a59f1f242e24dc19b820e0c6df4dc9870a3722825d01120960e1470447e180661f8295ac2d9259d329629792b498631784618459785ae165a28dc447194908be28d822ea12314b484853018c0a4c4a966c0792599411624e9044991f16d4647520f8346483a8d9c69d236546de0d491b6a5ef153498052f5a5ee4bd2972c1ab25c930ce1608c32a40302bc90051ed835247b28c6c1ab231945f6252917c88ef129423b53198a6a4c6297ec11525f9313e0208c4ea4df1814937525d855249728d4c19f235147760d791dc8f9706e43e547a7836a1e9a98cc04105d14b2629392c8a62f01e42bb81eea62b11f41bd53138a3a146c84b802b062610d2988d0bf01e54c3e1b280b1079148e63069238a61b15342a78688a617)) (q (ReplayFast.packedGroup 6 0x533e13985f1171153369fa82409c53149c714547f87223aea28bc3eb080637ea285c43d08a22902105d05d07ee4132104c5170a1616aa07ac50f0a0e15b2063c69901fe03d4a3f409b88be04f2005c577220e1bc438481f10dea1eec37b872d0df21b0c390911f0412082c29780390aee09fc14085d9049a08740058007018e1524a66809b033e066c13b409b813606a453f54cd83061d143d9868d171246542ce54cb8e121bc488354c9806e059404f4c138a5e304c88347758b761dd2768c5770b4531ee0dc80790d451d4e0db8ed089f71d4c3e844f98a764a520f7c535066231ea0ebc079299213ec27c81d703dd53260e38cb50de213f438481ee996b32d40e350f5a8f643d4a075227894a489aa63c0a924151e263ca8788a98b154418b415582b20552917d22f0cbd52de1e394b70795530e13887d6a97b056c8e183e32979530615b91c324be0d8426654bf82b652f6323829ca9771fbc3a382cca9730aa45cc5229897a48a433550f98cf219dc87c415582aa00aaa5bc18f078212522d2c2730b490c3618685bf079952d61e383c90d02064421b54b3831e1252912c3c7079219fc91251c382b6470aa58c6fb1d2d18fe31f86430a3d52be02390aea77700449dd54ad8a9e181428f54ab884611f498a851507bd52a62c085830919529e01c879a86bf1354268807f0afa0d7a00dc01b01d9529637d9106a94702fc07654a18aee467a96cd2d906050d6626a84d106b1527e00d8efa86af1354268857506ad0c0e26a84d306050d6603d8358a93b1a9493e549b8e1201f40f8814d0d4552662f0821ca92f15d41ae54958eba1bec96054938cae14ac2ce544d815e51322d2c4570b49032604780c8a91f0184a475491835e13c2843d08703c1523e2ae831aa91b182421a53ab88ae4eaaa45c5f116a522ce2f888b2a913179c2f18688a90f0fcc74e4ec187ee3b02708c409081e3842a42c19b033a258a7f1c1a90d323f8c167540d8c6a128c32e5173815e45ca34fc69f2819520e29b856ca81b06b4a06510f8d3a1d24887926682630b3c0c087410dae04c2a40c5b50d65464e2d985ca9f0306a48c94f7b9ef63e041fb8f4ea8ff17ec223862aa1f30c2c87c81910799464e8c980bca8fb03fc2fd8699059e1d0436b878b0faa4bc492a83fb0c4d4d6607f844726b104c60d181308db31b64a07547b8d36495aa3cc69524ae1e843d187d50f9251de31294758ce21732a39c04528e314e4857546f8b060df2a36c5590d114c36986856ca8d714ec8574d359a6a3d82210c445084151a622f84f0a8cf0fc42049074a8cb06a4a1954638b6a504aa30c1a90599517e883852f21c64362989c5650b6a4c4c934545d83521a748dc82cca8b716d410987158e2a504aa2cc5b50b961c5410954138d2a504aa26c5bb23fe513410944218b661a542b285cd0f8e1f343c58420a8af464c05d44218ef21082a2ac5510ad9514e2b2862aa6274c4c2e65451863a016c1e55415808e0bd28fbc695282943ce34c81ad21e6114c8fb544fa3f247fca26c7790e394c260da80512611486634d9218a7bf14ec1d185aa97372a545cd82a917992b0e1538ac2951b2a349ef544b8b8a32169898624806300c46424ecf8a6a3b3aa01c1a328052f4e34a8bd2a63b181c98e535b84e64d6a8e3c5bb238d18b6303862ca69718349a5526f822649ba919c4d5246543ae0dd90eaa893059479f54479eee36cc1c88f4aa50300e49405445871e36ca5f2c44b17c924ee49d83d312850dd62c38374a87b50f47e883291fdd510e045829501b20572a20cfeb071e37b2a1fcf9327ce3a42a1ec323065e4072a1dc54d0b8150e61859238a86f1fec8ab840507d6396aa1ac3811bc14f561fd8dd0a7a7414480b832d1ab9171e2e3940ea2f71a6c8bd85caa6ab4d54a0745578aae17028c1d3d527a5171e8c185c6a86746549aad18326a930fe03f8c3ea2530fbc20090729caf101c1ff83ed1cad35b620483f11ad93b4602b91289c5b0fac7614e298a623b42711ce231c5a0fdc71454318492502c1204ecf8a5a149c767542f8a5214bc29a900ca85b3aec1c18eaea8573e9c1225429a852103c1fc8f7ea8533d5c1fd8f4ca84f010c7d3542587a6038c7244be5887a2f923f0c0510fc1508e2358461021e10da903c69b240d50867a58d3306663dd2742cd3b1f6e0ccc7c74e0f9c1e048c7425109877e442283fd093027d41de1f584031ad941b6836900320220fb47fd506da0da0fac2019076a0db41fc1fb906ca7eb17ac9fa528180f24a0274bc52f038d350e29a847a99df350c7e68e971f3200d467792c8a78f114451a4a37889e28da4eec9dd278d507e13a8a44a23b1a7488e9196a2171174885541d84e22e3aa0dc4610f5d50661398c94a7af069413a940ea78f4f5c9e3541788a229124e8c27513a150569ab8565230d504e2b285cc946f114451b4a1584e209d450a54119cae0fdc7204a39889611442278a38a81f1a7416753e78a6a31ea508c27104ea28429d2d3e704ea4e9212dc5fd04b54d5634e85caa2f34d548bc85c8825b0694096540da3ee43caa05c0d101d945fe34d917ea81306b434f84e921ea46422e3c69d0b8d38860928e20a80f1a742e393e3a3064652935d39b24d5493e9cd811926964c749274bb185ba0b6c1a149dda7ae06940cf89dc951b2ec415382ab1519) (ReplayFast.packedGroup 6 0x4972452c431111319dc9a047259112320445247239bee374a10fc24d29321c8c37f88b88197032c13d821f0e4a353a488c1b5007201ec872490984960782480d4d3166d22ee6ff88bb1fc20e2c6e948f986fe00960128017014922ee1c188ba83af00e40eb47bf8a5e1efa45dc3911bc521ee16d82dd279e2ec416e88f91176092c6af8eb5203214d401a81c70de21bf49f3805311721ff4083891910f61a742da86b3191e1c741c886cf23d9234e110826704ca19f4a7248bb9abe2ec447c88bb1202234c482d3e71d69234e16e81e31dce157c01a88d321ce070c083891910f606a437c869d0b6a173435d87cf00de1d1c137940e9203007c28988fd83c2079247cc2db1e9e041c16d8e9f05b6353416e8fd50066070c37c86bb04ea1ed2478c2db05be0b847f083f720791d363a6806e91a70b6c16f8e9f1d620e141c18ec71b3522e62a5940490f339841fc906e909b233c640893c905b0afc160886e820f041c4884813887250da3f8c1ab0175041e083884c889306ac92184e6820f041c0ce8812820f234c346950311f223c443c82c12a16112448488fd0fe21cc492e82150fea052490d82df05c21ba4a8c890101fe041c41688b9277a2414261848d0cfa46ea9dec8790582542c346950311f223c4224890911fa1fd4469814924361ba4a8d951904f212ac9de551b88922424a8c890111a60aa447c92e7120a4e56255939491fb134426a890525ce23f2469c4491212546c0cd882d11a6240448ac10f1229234e34688f110f20b04a8582e105be234c8e193931209546ea8182e105be234c8e1890502961a34a858879058223c426887f50892242490d86e92a324e4c480551981ee0b741708c81122a22e407e882caa070b7c17086372a051126478868d2a1621e416082df05c2133c0d084b7089213943ce87a50f6649cca8148f190f20b7416f85ad0b760f1c47e44498892110422a88f11202541c416521b90f202a4409490d896e0684348843b22fa486c27248f991f2243443c92451025545e0d5917a922b0b74170845b0861235616f82e111aa470c48a48c7918e320449c55158d2a1a5c4a555138296539aa88c8451902216aa87c5b322fd54360878430aa170b7417085fd0bf622e46408900aa13088412051f788a647daa83c2dd05c25416087845d086149b6154926caa07234c31a91c3120954068358fff07ee41eaa7fc1af09e953f692c91cd23f14e5631a917d0d1a17c43c99394a9f7166c8bd54d3855629aa59bcb3714d550be25e8aae8fcb0a9c3f2536d8d12121c63053699fd641742078e4aa63f394c1fc9054a2d712dc0d0916a8aff15fc2c08688a53f16a42d3851ea0833ed45d9cf8f071e370a561c47d098d2a3e8208ac3151e0aac5d94ac3854a2b0a83ec0dd21913b3e1c18f629d4b021c04485909c7350bc7678ea50a463a8a71ad31f20f938be71a929f1c5e100c71c529f880a101c7cd50d59e9a0fb47ab4e419c860ffc7204df78a2e37dc1fb8e009e67534c6f8443388962f1a1eec1af09ed044e16e8311022610cc1ee851e9e570e7c94a4f25a1d24342791c09914d901d617a807505e53c860d0849f09cd1dde0d5936c877717ec22380ff0b6602ac1dd8777083d3c7630693689e3311f49fa4cb199624a0a73bc12b0f690f5602982d90d4a1a8c1ea927c9ce7157486881e087df0e441f78f149c3f162c241837a98c352241f243ef87de318470f837f2829318673982d507de0e2c1c9837f06423cac70f8f2122ca4ab429085091e623cb46068e750a823c9c0da85d71a564b0463086f30f561aa486a4e7386fe0e4c1c583ef1ce63cac70f8f211e36459419d85091e623ca41f68c0d1e4d39cea0a8e1e87df0e2c1c9837f07de004c01087550a0e39dc1e894fa87df4a7c695838b07260fbc7398e779e620fec7934e7386fe3bec73b84231ce63caca7b929d1e4939de79194f71e6539ce77d84191ce653dc78e8e769ce73c6473943efa53e0e2c1c983ef1e4e3caca7b8f209e3353f478c4f1d9e3a53f6a4a927ca53f34ac1bf838b07261454284875505e6004494f83ef29f73cac79093151e4d4a7e1c5837f253e39d47908f2925820de419d86f1076e3c6c3528ceaa9f30edc675529f9e5a4a7c79454f788fa0f92a7acfcb081e3e52847c1af211d514e21e862a888b17ec22294528dcf03f4373935aa9e7067404c91ee9c0716d4701912aa9e30a948cb54ef84de4d520b9c149055205ca2efc5df1da153b61d29164a99f01ec0b58389013d532e13a94cea50b532c94241d38e4206dc2ec80c30f561a8c0e992daa3af1d143bc85b30156475c05587450e861b3c3e480bb2326480e04985930761136e26d9202a9d747ec11d4c758d1e31d2a74c5090b550a1e0a48286a8eb1a543a087430faa1f24a3a862aa9cf0afc07e86e88bdf17bc2cc865ca9cb063414e54e389ca105c3c0879e93231a4c0a584ab132150a605591b4a4930a948cb814924914e2e320938aa7631a3c9d851878b6a1a6c8c3947a87bf11fc1ef4e23a852388aa6ad4d51be953862f88b5ca9bf4fd464048f591f223d401554dda1a2119aa6dc27513f948760d2921c9f533ea47dc54d986fe0b6c10490fea933032ca4c4c0f8196303ca4c54d78a520712a6acff3072241a2a69cfef07224192a68c58306f54d466d993511e9551be1d6946f0769)))) (q (q (q (ReplayFast.packedGroup 6 0x53a081c5f110420b741708c810206041c155814fa042213c17f885a82070b741708c810be2007c01282df11c624e48e18839127d007e00f8431060212bc473879d0d2e137c41084d5020e0aec0a78103111e21b42dd87ac82071a5c2188301095e239c3d087d50206137c00f814f0c4a041c15d879d22221e94410802505be0b841a781cd0822470c11084c709aa0b6c16e82df05c2402c8159073208e3cd42938541077206ec95a85790f6510468b98872869f1a5c218862505a3157c0f2414f85ba0b8464080250bea17ec39288dd106a08848dd8464807f18cc3188502803f10c418084af11ce1e843ea8025003e00fc45a401f88620c0425788e70f421f5400f803f8bfa0d3c7d6401f85c20b7c8e188c502061a5c1808431095e239c3cf87c1281a18d441a879d0ee21e843c187a50f52137c41084d5003e0b4428982dd05c220b40f0886f0b7602bc8ff91c70f660d541a985f50bf617dc2fc94231186541c21b882501ee069c3748475029e104420a8ef30a5a00fc3a94301820610c417082df004a23ac8e189470932239c3d087d51e9e0b741a788cf190220e449e41038d2e137c41084d5004a10c416d82dd05be0b842f885f30bda22cc4758d9b2386251c24c88e70f421e943c588cb06a6040c46782bf06020fdc2398fd107721eca180c2e105be009447591c3098e413a081c2e105be23ac8e1894708620b4416e8c81044224f41e99017083e3c9c180810321d50826104802505be0b8446c91c3124520d6218887a82fb0f4c20f817d22dd208641a802505b60b7c17088211fe641541f89063110a236c8e184c6910b0b7416f82e107920f1c0c7867f092a131a410c835004a0b7416f82e10be217cc46588eb126a253c8e183c7128e221441089530b5a126497281ab18e645ea41ac83506420b6c16e930525f520d641a884f804a0b8445f8bb1123e235442748bf804a00a400b82df05c221642f888eb127a20ec8e1894701da5094434485980520b6c00b82e11fe641541fc80ed23d920d616e82df05c21064a5a8915117e24d442c93a91069235648983d311a9239e34b84e091970b6c16f82e11fba0fdc818484185be40ea313c5fd04e2189a41cc3d320a90d3e13881068413009416f82e10412239c8e18943108254544a588f11276128421882db05ba0b7c17094b512620d3c7ee84e1228a0b741708c81119617f421882e51232541c41c80fd04e6458431348f1841223c42f8895291e30b8482a484185c20b7c012820911ce470c420893b12a6213e2f890549083082442788411261213e10482e105be009447391c3128610c41a7884f127623e4478904291f30d3c16d82df08b2479c48c484f85c20b7c818484185ba0b7c17094b484130dfc10488410be2166c834484190820dfc01282df05c223ac426d1c3099521061bf820905be0b6c47c80da8fdf3d246db47e59f2a0fdc7df44e5a09645047f3838b1bb500963f284e50d1a00942188991020e0a9c3f7882304ea06949078fac8fdf0b6c012810705c21fbc0d78707108a09c471147ef89ca041c15380250be200a400b80ed0fde10c416d82dd1f8e3e8c7cd845f1a8a0c9c42747ef8052005c07681070fde139401285f108620b6c16e823d10f6117c4278d3504e221148a381e325f11fbe01288408fcb00942728863020e18dc0d687e489cb21a4012c1070fde00944a781a108621a5c89d84e50f3a213431782df05c218f44a384950f3e1b748ac91551076037c89a484d8d2e133c6cd82bd0f5a22142da8952804b00943f78937109a1a544a9493785be0b84317863d128e130c246484d857a00943f7913b1b360b7416f82e1109a24d4973888512a652d449b89470b6a486c49e484d8fde254c3f7882109aa1fbc6cd82bd0b661ecc3bc8149033a02ac88d884d1076245449e9185123e2ec622f8bb0a2770b7c1708497094a12c44a3913b129d1fbe25e87eea27748d42468929830a19d427a47ef855217c413c82db05c21fbc89d82b7055217c434686370cbe1f8c397925d042a09123f7c6370d1a0aa42f8865f0fda1b8c06f9155020d00963f78637004a24a23f7c7ef097612f449447ef804a24a434682a90be2197c3f787472352041a353c6a700dd486e9c887e68b4b1a542b285a49f5f373c7d78deaa42f0f4c9b351ed9ca60fdc71d514b85c23922873c91501d93ebe1fb8df4804b00947d74fd58d2a4c4a6cdc2dd05c217ec6cd48a985be0b843d692730c6a3f52447c2df05c218dc31a888f238622a2392c2dd05c217ec2fe8724a1cb06ac8a550d5856a088411f503d8bfa230a463c2dd05c217ec2fe88c6926f134c268893692570aa48a948bf85ba0b8445f8c8112553dfe0a7916e909b0b7417080ff01fa21327a7c69708620b74170862725ba366e2fe884c93230b7417085fb0bfa544248bd3f70f3d10c621c8431087a3d3a41bc5b3286520be155899088630b741708431030e4e1c33b82db09ee0d0c41b84391b36245c41745e1a1aa100c1f58f7e819717840654fe1858221f27eac93f2386238a7e0c69d0b993ebe16f94d8922f115448b483788ae10e46cd8453106d3d3e21c8bb1089e244a773c3851f5d3b1e7e083eb1f353ac690b94609cc302649724dff91ba470c49b4de3833e052c0b84dd38c6a1a4c32f457d80f615f40f84d9b85ba0b84a864b37a456) (ReplayFast.packedGroup 6 0x23fc41080ff0dd5174e0bc802505460d442da81bd05a244722cbc0fd01fe23122a3c1790a8e0ad4405454782f20ad42a388a08a3305e447d88d1056a151a221d1ff238e47e48b9832b254e1dac3b286bd0eae1ed422190ce8a1b0d4416081c1037a3c7447f84410bf644c43bb4025925e254443283510b76135445580251282086c47286370292242c40e8865033a0d442dd84d502f20a8c16081c1037a1a4c14587450e7a30cc3d680f70bea20ec13688c8804b2074432819d06a202a40bc82a30582143428c814b0c6a242c349828b004a1cf407b87ad0bea20ec45488c88a8f0d442dd84d5107e0674457817905460b0415b889304f2086c34991a9114e1d1439e873f0c6a12ac67687610ef244443d687c10cbe14ac8d191c723f2151c2e9859691d7017c97f48e38132440246ec15b0c8e0ad49ce48db82b6191c92f83e3053923667a08f3d07e23cda46ac0b300551bb60d59166860f1bb418348cf95922ce459e8b270eea2cfa465c0bd0176014c017807b00de478404f44b3896653ea463c1a300d245dca0948c5a65a22e2461c55528d91046208814e802f005c94f463f802e18fa45fc0172959055600b8154916b005c8e448b3802e41fa342c0170d0922a600b926a9147005c927488f802e4f22445c01724a5221e00b93a0910b005c9744881802e4bda43ec017212921ee00b909290f3005c84b402b802e00aa28fc0170a3d21d60d7946890e7159493445c58aca17143388624905307040de8829116d21c60e081bd228d21be06185d921d521b6248946e90d71a3c90845318d2614c22fcc3ff0bf121a62da8fc090c7018473944458d2a111228ec1ad21e908be28e822e87bf179c1ef485f88be423a42dc5351c5113e61cd84f890b30aa48f4484f83424532424c4ab26ed19ae0cd866a845f181c11745978372165a422c407225119a634c8668908309d422a869e9053451c414483da322444c109483591a2052442548258b6a50ca411c84b096e241a129c7c924e905e641e81791125094631786350c6e4ee20bcc84102f220f41a881c1037a06fc34988351016228c45581a928c2134c2da87450e7a4444129814304a20a6413388231115094e1a8880b01520b040e081bd04a620940c14841907a22ba0bcc83d115e070441e81bd1e3a2104424884502f21a4c41a82cd0e7a094688881c1037e050c14c83510582202c44388ab111644ac2da863704fe1eb435982511e2521260e081bd115e20d463f8c6b192609344434845907a22bc42081c1037a3c7441e8835108a067c8d487450e7a4444129c351058207044058887115602a42da81830426094c1278f12908b20f441f4841912620f60e0824090771cf48888745058202a40d486b3107309640c1428b8d2651848d4880883d70a240f5828a906f00cc9844835855620fa416c03b250d15262c9820683d707ac2a4482581ee0992411c5f524e520863e481bd0b66204e16885cc85030a04129825522351f9e22593608eb717d4136470381563e0237fc69d035246e48d446ab8352503a332c4c306f916de2db885710ce212c2cd8663835220da2dbc099033a16dc2d980ab285231d448745b792663bd447d4531854e5182208c7890fcd0d46435883d110207041208245056a21c40a480df10ea0aac0cf84bd255d091e25a91d88437056c208414d8d323e02097c6650cce198a094c0fd0dae1cac097935b01be091a036c5d9064e152c298803505a601440db824d11721c1438186ff0eb61aec3a886ab0a064adc3da806d05d24b6c10d85b706a202ac094811f029a48ca3fdc42319d11f8e04290e08ea7455c3fd881310f11c963499119059119869e786038cc2180c1918d548273438409c46d983f60a82330cd490c070cac1988fd08bf3100c1f68ff68af30ffc1fe83e91ff9144e2528c0488eb0aa45a344739b863ed40b38e32886306840cf819d136910460e081bf0c8e0a821dcc19f033a2042180c4b70cc10b86266848e85bf1a748e842dd8a6e16aa16dc2db1a6e0cb47cb42db864e0c946a04209834a1b64978414f8c06485a014c5b50051041e05591ce8207166ca2c4029839a084a012c2bb02962c9200fc0350e99005e08182e105be009447591c3128e005c49e83d3003e253c41082dd109e0bfc80b4017820621a400f894f00520b6c00b8915107603b407191ed2295040e0128107097a10440818107097a217a081c82109aa1a3431a85f10862128c66f8209281a1f8c180884107721eb42fe85fb029e00a416d801705c23fcc82a83f90206394c87388c2886308242f8868d003e208426a802505ba0b7c17088e31fc2231c8e1893f281a40843f188a9077240ea104c2df05b6041c24b859309460eac104441185be0b848e18848820f041c0a7434f88b241720a7c14f0be221620a7c5f1029e337c420882106020ee434684d5122a104431a865f069e1f8c3d685fb20791046410802508220bfc427441185be0b846ff434f829e17c466f884110420c041dc868d09aa197c3f187ad122a00942fa85fb23762374110872486030b74810414f8be21a3400f882109aa009416f82e111c63f8446391c3127e18d432f87e3115216ec43e4107829e007c08382ab10c5053e08381030556053c48a93a50be21a3421882db05c23fcc82a882307f2069464a8844829f0aac2f8882105ba)) (q (ReplayFast.packedGroup 6 0x20bc8d191e521ae436c85381e8801b05e4000801d004a0ad41bf83b705460d44006884711a2465c8e287450e7a23843b0911125ce44ac46f87df2345003634783510b6a05e4000801d004a0ad41bf80a9076e0a8c16081c1037a18dc013800d035246543a2873d0e8e4444359805510ba13440a881830f5a0ee407b85f504da210a02ac4bd035205e415181490d1e07049b28eb0801b1a3c1a880a902f20a8c16081c1036606f43ff884b106a240c0ce84d10956041c3718761030605cc49591a322de030404a809703d21dac39486fb001a070c02a8105293239a20f4cc3f06b63da2083c6370d1e0d442da82c10e3a1cd43d986b324ba17d412a93b6804f1a3c1a885b502f2000400e802505464b9c08380270e3a1cd43a2912b0d6646541288906804f000400e92e70f4a009c483882322c5009e00e868f02f2000497382a3020e46543a187c906a216d40de8812804b0dfc1a883b702f20a8c4558893035246543a2873d0ec244448958179056e20fc13c821b0fbe468c453401d86a202a40bc82a30382009c00e8023037a005420e889d1002249415a85b50d1e214c47a88d7033a465c31b8149249207a43a2873d0e8e1b3c888872f0d66497401284d318ca24843a488371e3a085c45e40258c6e0d4416081c1037a49cc0c183b90049107620e817905460d44432890b01321a4c8db441d86a216d40bc82a3248a166ca32884a84a3133c1a880a9058205e415a884b04a2234441a850d24ba0a0445b441b863a4bea1dcc8390fe90d56347859b24e90d4e34e817905460d4404c91b684b31afc943425787de528488341eb8c6a12ac392410783560674430405781521bb2012c5f5276622f2000c17905460d4416080250b6a095c267869b00ae0ee405481ab020e0004a3291b523b250248c8883d07261d1439e87430d9e44443e48749225621a401780510aee148c19a85a30f721ef438486fd0d761b0c9418ce700de4a1c0a482810dcd041e0d580a90d36133c2da877b0ee21c7c368879d0f8644ac10980bd017651ec27392750b9a014401783930aee148c19a85a30f721ef438486fd0d761b0c9418ce700de4a1c0a494e68003009402b83b911f6095c0d583510d36133c2da918b25c610ec900800122f645fc2378471088500061a884b506a60d5416b80a9036600048b186ed25ca46943ce802f00a6148c2a087930b4643743dc863929360f5423c400186a212d40d5849f08de11c40009259083a42643d1935680030b5c0d5835101521a6c26785b502f20a8c1608001230e4d5c08385230f3a00bc02991110e5e1eb465881eb0425000617e869b099e0d442da82c1038206f421c80010b9a42ec3e687c30bea106c619911101ee096410940018a46150419490c30f721ef435286c3250e00042208308896b0d540d580a90d3616d489594fd0e3a44443d286cf0f86139c79080bd24ea173401785231971110e21c82fd06a216d416081c1037a323c2e592090f9a17d420d8c3301ee096612c826d086a230220ec1ab06a202a434d84cf0b6a0b0492c920b0d8e483420e91110f5a084c12c88c488770ee4012805711f6462c12b83510d3616d421d871d0f9a44ac93a85cd0a46110c1c3838b25c912ce25a8e6088770d4447d81ab01521b3c05d80bd0d361e94273947b23164b8c03d8389065610ec05485b509661f0c888912b04264a9c85990ce896716d493a85cd292e42cc93e4443a54e42dc856405784ae05e41518057102212bc8ec405784ae00942a381ab0d360d4402b91ef015216d42e587cd0d9e02f401787c322221de40bc82a3208a45fc259844311f5015e47d83510152015c25b86ed0b6a47ac3ce91110426014439781ab0d361e942cc84cf02f20a8c160930705aa09443d98519029207aa02bc3510b6a06ac25980a90d3623ec2cb919b06a202a42da81ab0966165c38e8213225616542cc869b099e015c3bd86d1017a02ec02887ff0b6d015e1a880a90b6a06ac25985970e3a084c89585950b321a6c26782c10366462c97182d700fe015c2e9832d0b6e496497286c7093a19343d687690c0217fc46245d386a21c74895918b00fe0b5c05485b50b2a16640d584b30d36133c16081b30dda127432687690bee1eca2dbc73502f20a8c1a882c1036600bc65892870c6e1afc3d9949b03d5165e2ca81ab0f4a1b3c3bc925b017a02ec017918b00f6431a2a3c351004a16d412b869b099e05e415182c128ca4764a0491910c9a1cf43a187ad0f921854434425786a200942da817905460b040d98257077202a42db892d1006241c4a684d50d3a51948da81a928c251742cd85950e8a1cf4367877922221d248c592e32256084c465802f00a201ec2cb809f0a8e060a2dbc351077202a401282570b6a05e415182c110ae212c2db84d50d3a51948da81a928c2517442987450e7a1b3c3bc91110e92462c971912b0426475c465802f0b2e130c658818302a221722a3d49b0d7d0ee6404825786a200942da854704ae205c407881f0d1e05241a880af09aa05e415181c1037a0ee440882cd0e8a1cf4619911124e603dc10985f504b209b44064257804a151c2e988d1121e23ec41a84d50d1e18dc0ce8351015216d416086bd104220a439986eb0ce6095c92e46bd89aa0d4405482c10d7a22dc07e88210dd51af626a835101520b040e081bd1e3a) (ReplayFast.packedGroup 6 0x2cca5d8c9f926f22c9a5c6cc17271644da5c3c2a51751069e0d38a28970b2e6454982a917952dbe2fd94528c1344f430491510d112af62568abc96d329bc59c82ab16a52c966b78fff066641e256aca8105562e0255ec4af09622aca48bc691122e139a556cd611fda0ccc82f44db89b6133a544c08d06ed28be32b8d668c9b066c3264a17a22245ca509cfb91b860e447c742c98d320b22508c0e901ce00aa507c2eb0689274e94781c689af065426b49c9865a344a247c155091d27160c6809110f919262418648932308848dd4953a88a3dca4a8ce1d1e221034787494f89322afa02fc05f021e0c7a4a6cea91d6a0cac689494b80a6014476d494986fe4a6a4a3c9fd08aa2d624a2c9451b8110ae12a842b032d25161c5908c92873d146d683911e6d25065ee8be1153e12dc5ee91d9176924fe01389e0927724ec5078271144d24f62f48240927709d46154939980247fc590493794524d645e148af915e28445144935824e04ac681493390ca09a2462c865237522f646288bc9263011ca354113a602044c937492fa1da241a496c6950c5523366968f1f064e3c5a3bacad5165e2d8c3ba8b6a85430a8432088cc924f1004732492581d2221a491c27115b5127660384b7093a2af2445c60d1115248683e90d0923f416c6b283311fe1246632082a0921719f448549159e2230fc82449139e96243e30e8ff29217164443249078c8e4cc2481c54b1df523fe1b283ca91f73c9486448f99bfa187470048f584aa0c72478c021016923ae623823691d317f4a6148e58cfa0a4413448e18816103c76648df88161a22304c689081e44f226dc4db0c12147a46bc333065a3f4c7ed83f31fad215e42b8b8491a32e047c48a2683d312640f448cd8c8a147a465d0690c3a419241ec83d1a1a049c6b948c99baa38d2462cd8f19e2049c67d458f88fa163a461c3f9081e37ea06bc0d71df523066c48d9307ee363245ecd8f19e922de6da861b1b7122be13a8273170522ae27681b0914f133456183ae9143103c2068ffe8803101420384012015227630e9021065a359a449cd331eea0cb47ac48679c563e0c1fd8f7c90cb182c303851e90c317f4509485d8b16133a34bc6950d2e2fb242bc273145d210e42188571f9e187c7e248578c3a188c7e348538c3a3e6a192d02d264235441928d58909734ec4258fb6905304cc09a819685b70b6c4148f8a90970cb47ce4847a6c636ca421cf471e86186c79f483f971209cc519481f903e371a41ec12b0246397a41dcd2f1c423cfa41ccd270246386a41bc1cd032a1434131857f0a3d20d617084c4905f17c44e248299f420ccc69c42318462147a411cf9d1a760c9c7c7442b88560c62410d3371101207e30e8dca903b2bdc13a89ea9037143428f481989ae078240bc0d100551ffe31f87fe844f0b0c1138081005520564d182711361204e046819690230554248480f8c7e1232406d2a90385202e5c38a16901309ac2a7856c8cb7196c32c906890072eec1388b8c82ef15d40bb4801851e0a54103400b80f2002a245c48b0fff162c1be40cba09a3ca47838fb3019640ca3dec15506d202423bdc15702a600aa3bbcd3d064e3e7a3b2c08d06f51d6e29b8f2a8e9350f46ab47358312472a394c2c5021a065a376cd7d27e9190e1b6864329660f3a375d1370b0a0eba373c33b0ff51b6625e84b4825f17c425e812e827706bc087813a8da3017402c81968d7f451c35ed34b07c51a2634486bd1cb6102471e46bd87e20fcc7214689a8223992326c451238118e604581968c2b185431c812b024a382a31ccd0f024e33fa30ace0f1a29180629781c484ab095447545ff84aa230a2bfc2550afd175e12a936c8ba7095463045bb84aa53aa2dbc25525e5165e12a930c81030954040454b84aa52222a3c255210d146612a93108a1b09548fd40d784aa035a26cc25523f9135e12a902689a3095485f44cf84aa1a220cbc255032d12d63469380893f052431b922e89370954475831a80070024001809c820f126c08344798a961eaa12ac255258e334a238c6f30d5232ea237c44b087a2da2221c5690a3d10ee2eb8c88883b0e449f343b98cae42421a9c24d1171009601284b7093a29da1a8c24d29310c062a8831e85171b6415b405580aa2a9a12ac4d709b2144c95f849909462b02128c04f0d4d086e0f1826a842f16ec41e41e9895e27220d9d4db167505460838bf509462fea083c4b109322ab2082c2f505e6003c282831a80ab2a24548402799ee274c15389d4804b29e42558b6e801b16d4a034001801a000440f401d8de23a5a000c00d000205e400e82b5121e23a44338951029206a41a880a902f20a8c16081c1037a16d434e919706a61d1439e892722221cbc359912b004a251426890f10c7a060c14087ad01ee1d6c46640258d3a0d442da817905460d84973894d231a46dca32849724050076457800d82f20a8c0e0800d101620743478811056a2024145880f033e1d1439f81490dc61f04012859b102a00749b28170803b000425b84ab003a206a012c637000205e4151830124da206c25f84ab102a00769738818801b00741bf8001076e05e41518025056a0034485886511ca06a434982cd029218dc3a2873f0f4a1b8c3e0802712824b9c4a484b722b64b7c203865e804f1a4c166873f0f821d143b086370956))) (q (q (ReplayFast.packedGroup 6 0x3b0a494c29b12520a627e1c85b0a6614a48074ec39d324f9c7cd4e939d263b0c7e14f958d2a323a279c29b053219d40c284f29f27152c8004d3f9a7e3e541998fc88bf3519c7c945798af217e27e1d4871d4d3e4e7fc83f3201d2afe25c84bb09422afa5c3cb87177d3b0625c84bb154d3a4e7668ec11d4138de840900707ee41c23f2c7e51f9535b674993e71f29355e6b68d4b07e6354a2bcc5791aae10247fa4d578af2355c80243fd9c6e0ff41ff8f9a9c6f3f1c2048f9289b719dc26d4a2b9afa4fd451545f9aa0217e480583eb20e52dde7e18fcb08063e52516ca2d096212bc53e4a2d94f212f45bb4a2b85360a642f3934e943753d471b4411941a286c516841114552aee2da935482a3054425084bb15754236827906307ee3fb2843ca8d1afa144c714cac109462aea6c4ce351c52362226dc67d0d02136a83fd3f51afa43a2188c5a7062245a42868016a0fb4f9c7c74ec388120fc47614e318582531a6c3cd87070a38c2821cd0d2086132a157c279055d41e66be84caa09742f445c504980f24c2a822c67d0d021a0c26d47658b061d92821cd7d04713fd61f98ff48ddb1bb494b503d86fe5344262838892832ebc4a0502d8442264433e829a8e9f1d3c2cf48c38c7e12523a6c03500a21d32460c8c111864f546ed4e979e960fdc7b74a8184e22a02703c61f0c46381a5fdcabd285e2fea596cb4304e22cb226cc4d91e6a3a5a813c1af0e0d3ffe12a8197093602c40154b8b971609c45da4ffd90f6018a7fbc86523593f9ea4594d49fc33bfc9a38f0c8c73021c31c4b29965209c459c4e9789b23a5a7edc5a11faf438c3004fd38aea46822dbc0d10b6d2dee1398b7a851f0a3c1324fcf863a23d400c815c9f8b359c1fb8d5c87f3414c1fc8e50934306a44d0426f977e28f41378b908167045c059493d927a330a3dfc5770f7d0c569e28b38816702cc18a4a7fa7da264a4e8c9d114fe09cc4ea4fc181120dea7dfc3af115d1d3e3a782e89f7b13341c449c5832227127d0c089032d3e7ea0f8bc69f3313343f94a05968609d45024f91806a01046874f899e963dee9f38e809edb112ca0b4f6b831e018a7b4c08101493d3e071922c9e9317847bd4f45842a4e3a7a1cfc71f260fdc7de4f3f83ea4fe279ec44b15193cd60fa851e9987090466182488eef1ddc7c94f27801e0c72792d45129892e360fd8b8c9e433ddc7b983931b653c7e2258451140932266448f4a944b3cdc9f38e78927f2a3422a8027804e24fc51982a514493c4e7b5861b1ed93c461c58f629e1f34cc779c1251c4d1566a4785589db733a44694ecf808e22ca762c18b032604fa189c31300c53ac62a888f49d3f3a249f38f529d3b21941354559a6960c5c981855904d53a5e8f8851e9cef06148f84e73899e17fc307401b801e006a734c86504cd397e35e92969cb7011ca3848b7916e36f2721c5b522fd254e4a98f4a9c8322141e34e3f8b7608ec28493fa929f144c257894e9c1701ec7814927924e10025d7cbe1176a0aac54f4ab3975e2f2c1528ab29867241c0fd94be966b2cd45a943899866382c1c4468989d61a242654e3d8afe0b7271acfed27ce3ada715c43d08a228aa714d3e71c433acc1fb8ebc9c3b16d42d98a5e9c372cec53882ab16b938467088ea69c27383c7cd4dd187da3742708ce9f07da3a72707c40307da3e42705c38f2869366e0aa849492171a044854c0784724cdc2db48df86fe4f9a06ac0d5180d1fbe7cc8f9b0caa3e52344c63f099d18263048689081a237a1c0cf490fde366c1c08db09c034c5428a94f69bff3a6ca3f8d9890bb161c42e43e188fa0f826fed03b070a37d21c4cdcf07123f726e0cff327ce3af26c7cfef1b1e40da2c4c3c9078e06240c88588952b2a548ff8a589b6f30e41c88c9a9b373d246d74d938cde47920b2cfb51bde05947264d8f870a37c26c4cfe907e63fca6b9c69529e535be70f84ce852b0a54389c71304751bae28785070a2a1baa6acc4b1095e2a9a2c7c3af0b1e0ed2332c6650769355e1f8906e9aa30aac5cb48e188024f9c70888e11c2506fe0df80dd252e07cc0154d419ffe4f9c7624d3d920a3faa696c5fb27251b3626184eb0d9a135a693c865116934565588bfd05562f22686c51529d1127626f849c9a070cac73b4cff831245b2676c1a519d921b60d2886c9143101c4504c058a5e3b42313c6990c4d21ce34a8872818f09d406348a38c1a228a320c6411809190e02293348b7b16f43214cfb87421f8a67bc47d0732141c1bd80210a120f9267ac0010055135e0e684d699e306747584911833648a227dc03509f5140616b891087ab14041ea4ced8b6a53ba0dcc1b9293521b621e947c8bdf1a542f740c7888e031a3ffc39f0ffe21b2669cb1114ba0aa45754cb98be22f2a64ac4b91581324e88a905a99133b3c7bb4c75805608c60a98230924f0ff4493440198ea10047204c7f8bb242aa63acfff200a103471f46658cca0eba493c403124d31ce7dd8f8f081e38ca635cf4b1c4e103c7bc4c6196ee2d0c1558a78988f09a49cd887c926724cc0de8264986740d46f783851fd9237e1fa88df1ff930ae8008494916b4e6c45a4a19965609c459d4a1584ea09c450c4857942a215a118c17904620a7a603c0d9032d3016114829a97eb3934207906297bb510482b423183ea08c414e447588ea) (ReplayFast.packedGroup 6 0x9c547881b04ea1a544238c8f013229621c0c263191a00049fd92950d120e2440d8ff88463116421c8d0d0642164c000855f0ad60cfc4409295078e0e040138a8f280629ac11885c70fb24d442fd8bc28703429c7fc423192e6009c547881b04ea29ac34a8b9b201e02ac1f5422b84920a7410d9431008607fc00d93bb254a343464683210b26330c0f08d7d03ca5344265833f07920e2445787cf1449086e118822b0436092427981ff1a1a0d2c29d85ab0eaa004c7d842318ad64a54118822b0436092414e820503c60b742c285930702433c763438186420e046c38fca846308ac10d8249053a27dc1188d0d191a079447584f28457086c124872703fe08ac1a5884327be137423a422b8b021c9c10d824903fe08ac85e47278b02086c12481e30e4e099c44482648e4f0b742c2856b0e4e08ae11590428e4f0004686823921d2036480584ca8b03086c124829d13ee323411881e5257a07841a3800f0e4d08c61248d0d191a0c842b582dd0b0216140f1823109ba11d441d8ed5138f39e47a389c71a5d08c611b8231046913ce0ff84f32179086e14e821b01dd0e0653f8e1b200a0e0210dc21b254a0d2a410cf131ecd13664ad809913a1086e41084d90cee343416e85851b7a13c40c3821a9b7b39dc661482189b219e433a86771a1a3234958834b06860b743ad858510424bf45c29001063e52dc2654b8583c64d2a410d0791985136627792b106964ac412080d11a1a1edc14e8c8d000215ac71e88810eb613dc0c2818909b20d0c1e58e3f0c1a006c18f481b804e09d45c243eb9e3a0f9e2f88a9c853b217c22f81af1a1a000409e91dd19fe3b143d784d1103608dc8c08675053a11d467f8ec5027a134468687af027e0c8400088430ad60b7494a858518560f9c1028685008e0fac7e5481b88be06bc09f810b027a217c6618925211207cc83c9132903320640f285691042206a6c2cdbd1b0a101c6da50d78ad207740f250cf836641f69f990059f861a5480294f320e72b2413a89e2a00b29b413a89ce9f8f1a540f28847039a02646478a529f872d1413a8a069b9b4f9c7a549af868a25ee95e81e492e737344b989af054a25ea773c9fd16562cec5668ced16b539960778ee720fa3f0c25e82ab25da3992719cefb20e63f0c7e38e3316ad3f1e04c8d8b1bea0fec6f54f1d833a026488b4ec78a7616ac68687551e3a004c76390431f6308e473bce7709e13b1e26e900508ea3b9c7e34e3393fa21b459d4bf79f6a3eec1f98fb087930f1c1e486791d8d04967198fb31a7604945fb44a9a2ea2a4a239c4a908e62a72863c32d203542fe1d184cc952f28b454b8475145641aa065c46f019542f623a8842a1672b244c98edd89662d125fbce8f1a763eec4e38edc8b7f0f2c1e485bf06392f465fb840d07e6392254bca2d1f69229605888850795020e1e383c900b2020a254c4a9097e2f42253c8a5085d11ce2538a9682d305a423950ad9c1a3acc1fd8ebca0d72fdc82783fb1c993f0e53a89cf10da29b25fbce5320aa0fd483144a5894a2fda7dece5d20f60fec83549c78a664b4a0f4c1e9138d3a9e7de80549d47415c82e83f320992f3658191ff1799216e7e1885b1d4e149475150ab81620f326c3cd871f1d429e5c48f8f212f0fdc7d8415582aa230a47fc02b016223fa7fecffd14f542560c484f69ffb294c53689cf19da29a262fcca918be30927d1cf9b1f460c9c6a24fbd88ae009a774ce3b1c9e0ccc6834ee78be241f251bd35d146d3b1e0c484f49c5f0a9457648bf899215e2089c8bf0225384e4cd845512b1383e1bf92951f7909b6116826c8b13305c2c4492f8a6e1d6c263815b125e230a63ac05b016917061df85c095a32b4493a8b6a82d305a40b58d8a811f05e460b808f18e935d634a8e029ad335d41fb8d689b973ff40154dc58cde45ea4e3c9cb0946271a6b9c0531dd12f6e5508b5b1c862b322e5c6950b952a865698a7916ea2d646b9899a8943128454f84a517b5128625084bb154123c67078ec68a33437c28c88f101e535be22f83469713372c7cd4b7f89d635ba1f5cdc507d6384a542cb7f17120a945424e1d9c862d126a8c3891b11265e5ad8997167614745ac4c3b9456015250dcd89157e42320a8ca2d1435041e08381509783108c1f14b9588ea28ac304426d987609b25c3ce2f0ea628ac23a432fa79a2e1c19783351a912e1e7f783311ac5015602a8b871c3a3542588c2c308e91f3e68a869516222e5426a85b31dce172c57c8a93136628a45e28b830f9e02a40ce9512972b2f041558aa896232f2c5888a4919da2e5270ec27905520152589cbbd17e20aac5524a6b8b6616d45cd8e1d05562c4a23ac90108ea29aa849c5b50f6524b670e917e91ab24b426740b18162235281fd0671fe60ccc6b34abb8d3e2dd455d8ad29dcf4bbc9aa43eb9bee0fac2018385207d3afe75f83f71d91361e6e5840f1b0d372e7738dca9e3b3c7483f90c8a0fb2d1c5b6886d141141ce4ac899310da2662807cff31d7a37f49f3492d89ae17023ecc6950fb224b2805cc8d252a230a803cfef20a20fdc8334ff585a60b647f448e181de15e47178a2b14d6009c53f8ff511c2038c04c8d90a00b10f42288a0096ef415c82e84091fd50ff61fe8b769ff341f47474bb1895a1a7c5d84ff594d6240425e8b4684db21f41364fcba9c2)) (q (ReplayFast.packedGroup 6 0x6748b8430785aa0c1a12bc52f04ad089e0e0822687d7070441b4083840a020a0f4c94f1c51020e0a883eb07360bb400083d703fe1a142d3834106760e8c29d845d08be10e42c981e5039a0654041857f048213cc1f1848d0eca07a4423448da33224f424641e997ee07a4843816b093a06ac49647659ee6418c30e905e8aff2a5c09a851881074c3c117808287d70f5c22e845f023605441bf83210002169c2d481ff0d421d941d6857f03c61edc7fb87a30c820924120893d026a1bb474983eb27ce012c654892506ca20623d1ca2d1c6915fe4d781e5068a231486b857f077e20da3b2c3d70642117c0ff81510b52169c1bf8001073e131c6be87a302661d941208231198603a437689af0a22230c0aa833f03c63daa3b2c3210ec91e8e1bf82490ecb11d47fc422f8b4e3a7411781dd002d0f5e0a887650e5204920b4c33d03c6018a0abc1e5257a0d22092c16902ae0c840ff80ef07ae13bc2788675030a0a7c23a884303c604921ebcf1f07ad1d960a8815702d21d94120837f0642169c2d481ff0f4613bc2788677030e22a43768d888f471e8c0a847b78a6e110a187c30f11fd1d960ab8169064208140ff88e089e72194279416982a20ea400081ff0eca05a23d1c15706fe0c84000834b0ad234f400b8641127e3fe20b4c1ff02a20e8c0ab80ef170d055e10281ff02d211640ab824107c605441bf832100021d943948d88861f0c3c855476584820dfc190839f0746403c7fc8f890eca435c11280168ecb26bc2b480170c82532c013472985da50c20b4c20502d116ee6c88e0507f637e20b4c5bb08ca055c0a883210002169c2d4824903fe1a84451824128624eec3768169208a0bb421b89af075a06342b487ff06c2286a2ddc46502ae05441cf80010b4e16a412481ff0d42131c45182410dda41140b491c326f6034421b81930b751c9e03c8e0a8c1300e440643119a2e34742048d1082d30cec19f831082cb05a40b2415782a2055c1a083a30b2607940e6860908b21c9c7328f3a8e4f4fcc8398f951f85182621c83d78b26277411583d682af03bc0ab426da1163d5a115ca0527e641cc7e181ab1c85055e0ab872702a20dfc19081ff04da27dc1158a2484db081402481e303fe00042b48017067e16a42d3886504ce09b483f84eb0c11055e393845902a208140ff85a90b4e00044d783450146435c43292fd063e005c117919d02ae11d4639426d8b52169c13640a381460122393c1510d420004232831103c64d2c4fb8c6a862326bc1a282c506224342136c2c51a4e21941368021261e301c133470d938a09a2344c8531f2d19a62018e2c8b8f049c0958d068b831d947d094d08b0b1174896458191723f422bfc1e326a513ce4e288a889c33a5c7bc44dda47e09a2264ce8d27ce3d5a1ebcabb159238745a1425f8cee4112129d3ff2802086e30f862320cd05660d5937e82a3086c12f81590b262f4c550820502a2277486783d7087213a434f87a31592094c5a243d7a19e277455083d717b61a7c6da8f2313250f5e550894721a6384c22a934b140e078c7e3415183fe164c0ac821b04be0f5c09e8707087206645ed84c90a7613345ca8150899307fc27990bf152d0f5e08d82050b26056410d8aa117a60c841eb843908ba28b427087a10f461e2c3e48ad10bf6132495284390a12400426684dc8993086c0ac859315420f5c952843917a628b427087a30f921324279c2051c1d1326566927516b50f5e10d859302b22a841eb844b1ee10f5e12f821b0b260564550844b07ae15ac9fe43d7821a04fc0cc8bd30002112c27487a30f921ebc9fe81ff0b26157c0f185c91fee2d148f889012811097e0ac821b0b26132421c825f13ee27745508ffd132e2aec9758bb084bf086c264845d087205642c98a2d15422f4c47383d70f421e8c2af872b0f92079456881cd09e64b1412f8b2689e72a844c78a19035613cc1388a6d1dba2b22279cac51c862cba26ec70d07d6013c9d344c982b2132410d8593040a03bc4fb8aa108963b9c7fe8d8528922ec21ebcaa108de0f5a264c21b027a4a940ac8593154228b422583d70abe25ec1a343d791ce1e843ea9179165e19a45a2438192263fba0acc21b0482132468683810492133495280d102b211949dd93892696078c1eb927b06890f5e1908c8106160f5c6a84159848209242668c8d254a0344190800101d204d422e83e309ba07940ed8925278202c439481591435137619082dd2952286a264c21b049207fc686824101a208ec6be84cd254a0c843768a1a87d73a4c62781c30df21aec03783c99aae1c321c0c249254a086c12483811a1a1edc3508c8d000213341a5856b03c6220494a934b1f26203c45f4381843607fc68682490482034411d8d7d099209043768578853b0434118c865115108ae23a8a2b1c45086e10d829d045603bc22c8d0d0b260814118853b0eaa433c0098e32846303bc63583210462164c83e42319c363f2a115c21b08b20a746868249286209043db92a527764004021822b044208c40f281cd04c60e041f588d9068a254c17e83c887d71164646832109d615fc1a282fd07d64d4451283c992e6009c5478cd3015216d4109871922221e2c39e93d7126d0e0613181cd191a0c842c983810a0e13741e48ff917661f9226ec321068a0f247fc90a707d717045bf43c992e6) (ReplayFast.packedGroup 6 0x31ea321ccf70eaa00440098e00870f0224058837887071ef481b83831fde0e1c75c837f008a33546e890590c860c8419d8ddb1942393a6edcd63203a014c29786af1ee937461c3906706fe43146e884071c9d37468338dd107da41426e8d427200242e48ee847f090246fa1c3d037070e417a09cc10f010204e26a8c12301c932865f280a5a77602923decd511be1008e01187bc853b0b6465041778a5e05da06cc8710539022e06c808a82b306b40ac428184fe0a02386d39b0e191d3e296874e87f30e441fc47bd80321ef26b4d0771ad137262a88f249b7b412c95b4db582b6191c9fc4daf9b2a4f9c6d74d8d8ab248e26c4c2bf0d1a17f4339448d815202640a4848c9b0f011c84e44438ad6110a0cdc19b033a067c4af49c99d72272475445bb8b76361c72983f51bf5361e1f9840d1b1900360d4800c9b0b125c1d881069aef080c1244d719ae21a743498bfc9ae32f243478bca97272f241388b928ffb21147de45278666149c3fe4177871601ec88381770aea0e2c39184ab234107260e4876a9aaf0cb428d47fda636001427d451b80a600cc46b81c70ffa11c40d186f10d2a146ca4e4d51871640da6a5c537191a15b2670c3a9196718ec870804317ca4eea43ccc53081e33821f5d0d107d64d2a21bc879086d328e8048d77064e40a2650c1bb1965316e1998d5c822b0454132426d98b609b47c14c5b98b63df41fb8f5098b7422c1f98f4c8c77080431d8ca919460fdc62d8d4b1941316e31d8c5b0086090484e4d4b8c76316c1618d4a9947316c1618ca31a97090423a4d4399c21024667463b832a07340f281930cf6062c34182f9199613dc09f8e5b2206452210cc63b0432488a697cb3104e22d1a693c51f1a2f07747fb48b3800222ca47fc8ff1da91a263448f3699a73cec65dcfb70c3a3eea409c039190503560de80d504c2204c0154c739eee3c446d947f981521fe4a2d4c5d80be46aa550caa1176930ae34e82bb04e217f493886aa980f11647b84ab38a3a25da545cab3180e2a2c5494c07855652e226dd1070de242dc2ba807b06ba11b4263442f89b610ba5fbc279182d2f9609a81331ed1218e4318ce897b714cc89143bb997633ac93e83bb0f6914a629c841f867a52ba03bc78f030601dc20f44718a524b04196847097a314a4196805311ad2ece1968cba8d8301e484f86c10f764a0c04f82a91da12ec631b82a922d51c3e387873905612e56a4a8cea970f463c8954b3780b20792292c5250a5e4192568c02b03b608ea562ce7f07063a2a51cca3927c1274e29789d295770bcc17a85051e4d2a864d98af91792115c51440d781ae065a54bc55919011c8e01c92ab0395145e28b8722940b3bec2bc443b85b210ea1e6ca0507990ce6172844f0671206640c86aa918f069422385fb04ea432a22bc0a90b6a231a1e6c459061643e484a83cc8263068c03484570d3209d40988f8094374d543a286cf0ef24cac05d4a05861619e434084591ae1044e089834a93bb15dc0f846c580761b148fa49c5966e46a24cbd3e310d1069e0d38bc7034a29120d3c1ad034d25ee6548c3918ba350c638494fa52e50aa00ec6fd0039251e93b881a928b04f40d78ece927f08f48504927889e2f9246bc03324c11af635e86ec89530afc15d8b8088e711cc25445178a2e249c6ed431f80360c7a065c3c911ae032a0b7c19d013205ba49bc9d70556289a18fc31b08b20c7a2aac55522111cee6b39067065a4082213cbd120d50cde2b294130e760cda06bc42701ad07662a181d8925f07dc10343e987d20ffc82a46698cd23afc708492d889e23a2493cdf71ba119a63348e108bff17fc18e492587da352a489d42d1d3523fe0288d2e91d7131481e87f291cf38947b083fb1eb5238603d94968c53159431448d9a9be4342468c32110d923165df827117211c1e0e681950e0e44d42a348bfa6961182454caa328122a4221bc25f086d22261938e4491030cbc93b866090db079467492fa90c309c45974859890a2a22429c9451b9120ee92f82b6906f1444284856d11f9206e67481e48a4b14a429285231da520662b29474902f419c82883fb1c9d1ede0cb80d501151ca62fd88608cbb2cc48de8b6c8bf317c47f144bfa5de2752048c7af19fe02421cdcc470cfa366a02fc20300bd04960928ff6845f12fc42c416989ae07820a8c68d0cb904961f588c482270c041a140cb8bf238da02fc05f02a20bb41cd80010b4e14ec0ff8205019613cc0418729049233fc3d780e70d0a055c04881690055032e02f815105da0e6c1d185a70a76020c10281ff0002049409e8cff0f5e21d43428091045e437c07981570f46034c3db81130195017e041820503fe00041eb8151027a3b142d385a90f5e205c02f81e5048203a42b487b7270a0d0c40c9491075a1a84884850c90330e7c34288c322be131a02fc20501060f5c0a885a90b4e07fc000881703ca3fdc2b487b700020544762834300be52441d686a12212152c2bc405f86861ebc1bf8cff06420e7c40c918122be19e41e5805e9033131c49788c308ea0f64237943e902f020c406c1e306951ffe1bf8e348fb3092402394308437086c9fe42958872249a045c08b05291f3e13a886c8c8b191479f448b811a122a3d1c1c1102d002e942800a85030af4140412984e604a22bfc63f1855127649d88d0891b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c6134305840a310c671820506b2017c8d58c2d19c6134c02f91ab18ca529c37881ff195642dc35283f718f23334664835f197e1f4465b8305184d30b62018caa89a7017c67191ab19a21024655435986fe07fc1018c4318f2319464f8039294e1bc437c90b70d860d649668cbf073e3342182c4d509a6014c193830498531354612c35b294a1daa611c03919892e7631b8b9c9843017c0fa8206827304e4771405d80ba076c3db4c1f9cf60e447454c1d9a624f9c68743838706419260dd48b29aa2d2260cd2fb182a4a2c17a4c15a5f601d49e949fda07e27f49f84c139af23b345e8902a91771aac9d192e289cb22ec272838b07220fb47ef4c0b8352515a5f2c8531f952e6e36486dd02dd204617e855f06910f6e01583db10212cd6297919f038d1ef659a87bd1cae394a5bfc99516722d44a148b4a851305241444b358f7a3ef472983f31ca904e66cf83911ddd000e001813881ab000c06a4b3180062f9231cc0030c7110be001842e8bff000c2ff47b780061eda2e0c0030b81235600188d4964f000c5bf4519800614622dbc0030b6d2c460018fce94bf000c7ff4a1b800639ca481c003120527f60018eb090bb000c42e442b800610aa47ac00311e920a600188288da3000c368449b8006126a12ac00304a9175e00185d68ba7000c2e945978006165a040c0030101151e001854692f7000c858450d80061432268c00309a1133e00184ce832f000c0cb4335866a4cea06bc00301ad22861a492d08a2734fc6b641e98a2607a2444d00927ce3b2a0b9c4b7034247ac886817289ff014c00f440b881613fa2a5cefb00064cdc2a54879800618e40fc482d8346476a3f0c1a90b6602ac50d86aa8b8f171c9e547c5833a067c4d9477781de1ddca708e528eef038c4fe4687a1aa4f945084683856a542233dd3bf1591190e05580a914be38bc5cd440588061014729441b8642106a191c7770c860cac1918d368c873e2c1988d388c77473405d45b98caa3b4227fc4091ca512fe19393dc88f72824162c2ab139d0b0e5348b2705562cc2147c4c310e90a0e0238043076906560c6828e83270b04849418ba5aa22e2001c195039a000c0f241678c3a394a04fd4af0a1249ea005d21d25e1000e63184bf0a5e0b140058003032600e488386f90daa1b0c0c5929b06fe0a0c04f816718ae05dc62841678a5e06540b38c29198201440708500813f00e404f87230012325c6288d5118450a0e1bf82c3182e0a0c63b419388f63102001c47b1882062c0018c9883170b1472d800a8007318c25f8193031604dc2af82c5001630946298003197a0e6494d40038a5e065402886af220e1be436186f10e421bf403d838b0a02532400180c5190e4a6466344bf98c611ec162800b184a310466d80330406327427c81c3197a1be436194cf24fe333a23dc00b0a720b1496842d38a5e4b4a162c2c50016064c3418c6d067a0d0421a8ccb1d8a4522162c67b0016062c27b834118d9066e0cd9403097d0ae61cc864284af14d401d81c70df20e4437a87bb0d861bc4384847b057220b20e5c5772341002e6368c630c7631046128ca90d0e095c00593e703de0c846658c5f1a8630d443c842301a60f846e4400b83960654654853500160b0c17292d302360b146488c9b00be2cd2162c2c513ed095e00584ff1951072e654800b039613fc0ca841d06420e4488386f900a2010412b86c305a606540db801100e600848fa86ad01c22c440798c4c89ff090494c8c2084af0b0c10ec0f503f1072e2c9800b0c76081a005cca918c614d402081cb038e1bd43dd86f90d861bc438488a10f8a037c151863b0abe07ec0058c410722087412b8c19105a320c15cc19d0571095e65485350082071c37c841d07221bd43dd86c30de21c8437e87090b26000c638888901720ae210ec3910a6a01040e386f90d8631bc12b882d033a320a001c19500a20b14126924103aa13f427f85b91826087400480030c1201a488e8a0c801732a429a8041038e1bc439087c501be157c0ca811b1d8a002c60a8c3718720d449698327188a0c8461e8cad24f5002e29a8041038e1bd43dd86f90d861bc437e8709032a0e443f0800b0172095c15c8c7118fa09342f8924109fa168a15cc39121b24c5c941882d1da212f4347892b24a2499a005c19505720b1460c8c0b183a306c0058c2e8fc306543f0847b1831095e29a8041038e1be41c886c30de21c24637825725064e3c41648a18406336a3e2c2c3058a08f491d41cf884653120e5c1cb1952322c62541cb840632a40e7863b183e062c0c981370546157c4bd81cb03f631da0e5c53503961bd43dd86f90d861bc438482d3105a2284a2f9317250630142da868f097a1f142e6840f0f9a1b8c0cd892a914322840ca497b8a6a06546db8391185a316402882e50d5d1f1629a81cb0dea1eec37c86c30de21c241698195105a1f14450cc2d18b201440708c7a8f8b517c98b9283180a16d431b868f097a17343e2912e911332a46db897a8c77024c31d81ce89eb13d46c248458d4a53e23e8c4230fa11ff60298541060d1f461f0802129551ef63fe8845081a0fd4837474f8802228414a840b20f513ee4448d0688f30b5423c41638b6a084a0afc0790a5a0b4c2bb816302be00bc848874f0fa213ec347874b016e1c2498b85b50b9a1f340c180c1009e) (ReplayFast.packedGroup 6 0x1fcc94a838894e3052467848e5a6d60ad476d45b7a916370225fc535097d09a633e88e504d208f42db4a5d9bca1462521cb41168e4dcc53640418082313c688802f1b2d0eb626383ac941706a43fa408da4ca02340cb49e5949a11a47b841cf867e073a485c16b042d1fd634994bb1ba508be347859b045d05de7e68dc71f563f240bb8e948e1b242c386479786c639023b5c639040d076639086fd049a4b6c00381d88903108c854848124f2016c414801a8853154421445c7a796171c78746d382b210c454c46598be2394a2e8d33f1f1110a619f932e86ef28a45238963285228fa1bac79715120ddc1ba8ea5032d07ae5148a4903d6290a1f4c42907d229fc33d8c61230e4f0a1f4d40907d229e40ce899a8853264c5a28ac9230e2d0a1f4d40915a6265c5ba43d7813249143fa814917450efe4c18b0116062be452c8ae70d2a02648d84037806e1b4c072809526150bd66b090c720bd029686085d123aa4a4428480a505ea0f941df845f2712109a1dfc1070ec90c766169075081a396217ac0a509950bce2a0843a839338341fd8eb2820b17c47bc40a5808a43040fe80a5040235f4949847519a501d619d91ab03920414829833b00e9072619d84231575041619d807505e6141417a800f063a108c759833b23aa01d494e8105076e0bcc28282f5001e0c74211905508520044a0a8d811bd6072481883bf084e2c9c26641c986b61dac37d81c90f4e3962121c03d18cd018e11e92ce805714e4948806304020004a398341067a011405081e30492039c01540638a7251cc19e834104020f5c948837f219a421403182431f66415c82d8eb52066417432c8d5f0aea2fba121d0cd008a3e9c06ec3e9209e0fb4831406384861ef406e93f50bd60f8c8cc9239047500ae01580ed10f633fc03149d99216099a324c6551f690a4614886489323306497d8c1505ea0bcc67b8481002614249be4977875e43fc10b47238a5e1c8a42ac0010a0a143c68b4851a70a24ca020c03b006a010467943eba69607741f54767941609d45bd4759a0c2195c831462ba09a41741fd8e4a822b076c08a445593ca4a8a222c14b02922f145cc8221120d085e22a821715562a4c2228aaf08822acc558444588aa2a4c34c875913b225dc0d482cf0e821f5410b8aab1562111454f885f150610f410b8aab08aa1a643ac89d912ee06a416787410faa2ac42228a9f08be1e2c2fd862b102246f23acc2170f9e2aaa22aca9304e209d454189d914e211545578c4b153e2ac44bb8a5d0aca06a4054945b132e073415188d3151511564bb821715561104558940928f60a8c545879d205a44440f3912b14b9085e549821704ea26444ec4217842e2a7c22a8aaf21e62a4a22aca9323ba276410b8a9f026225da10bc9770eb22abc549821713b209d422a851d15611d66549821725de1a644ec8275059e1d0c3e487450ef225dc1e68aa9015610644288855156231442d99193234e474c9718c0b0aea15842b182fd24fa01ec9af87590eae2a0c3b3850326462a8a628c97715621a743818aa8989b1104a3d4c4b84e2217c5414991842e2a7c8ee8271155e2a0c53884530c1a26445459408842f1174549897723ba2abc6258271150629c49a5860d287226440e68a5d15522a2c054821698971a644bb81a9059e1d143d291dd155e112c92b4c4587c64d2c8764c258356543a024c049184a03ba621c05f040d310617e8348987b1a646054c3999f20cac6ee4c37889e4f1a61ace271ef20fec7b74ac5958a39ea2e9cfb91d1e370c26d8fa480bb174c481842500b930be23394ff08c130b61f983f51ca5017631f84ce80b3016402e4c2b8086076c08c90d101021e8a614c0432815303e6078600984f228c06c84669113328c4444c259052012250dc42914352fbe0198b348607426ca3d41938606064a5cac3031b11057e181815e95470c0c6154077860601da3fac3031c610a0618182808f670c0c88d47b1860648223d6c30321751d8e18194e68ebb0c0c95c474f86064e5a374c30324e51ac618187b083070c0c0c1467386061ac226ac3030dd1134e181867288030c0c3fa435f86061eca1acc3030f590d5e3d18c46852b0a54200874f08163972182cd5917de12f4551430386b20c146718cdd18860c0c1af8cc909a632ac201840f199a315402194271662309c67d837f18ca32fc1ab876317b5134e671835918860c0c02283a5219a0bd429c8c6519ae13542698c5489ab13542038ccd0676309c5ca8cb689a70d646218303219a14e402283a519c60d7c66494271662094a1afc3f707da0fec6558ccd18aa01141d280a596620292181ccd1060a3374671865506b2310c20483ff081a32ac6668c5518ca309c17c8cd700660d7ca0a8321067632dc18194b10eb90d7e019837f073a32fc2ba8b3486b30c146718cdd06b23344632835f081a31521afc3ff199a1024655835f1992134c65b809f8676027a269c4091956134c1ff8ccc89a7135417c8cd7172a309a1accce3060a33741af8cc909a633346328c2519560e442078c5501a630a465f83e1084632dc1ac93e6984b0d7c66482b9185232fa269cc2d06be332415c84d3197d0d7e1fb8cab09a632fc1f98cd106be0fb4666435f87320d7a269c4d5184a31921afd29d19ae01d46138c6506420cec96092d9196d035e24080d686b3)) (q (ReplayFast.packedGroup 6 0x2be40a5863d0519032e0cd855f0c160b1c0f381ff182e07e407a83210196040c1df819510a632e476141959aea25ca081c19b020609d4013410390a6465410b8ec30e7a20bc888872f22560a1c57540cb951e214c10b8ec319722ff44e28bac809300b406481e301de01248d691470c0e4b0a024c0470192078c01680ef0236004c1198475056e34bc2f88e991f363cc46a28edf0a6a093496982e5165500b606481e3008e010c06f801104f2032c151820303f60ad40778141005a263c11780491652040c0ca8c45048e133422f86690a2e41b46118fe0848f046c41d85791d260f2419f845f11ae4b4c0838d72832b1454619891909960dec0a1818d01b6457c10b8d711676041c67841038192032c15a8043008e078c10181fb01de00b400882a3045e0124594856b0ad2157c00a92cf054206343d7915f08720fa2024c55f064203d465692cf1866132c1bd80db042e1f14081402d828200b4007824b269606548a3822d00920c8493b93f1264e53840e381390de21bf445c82e51fa105be1908880809304349a5801302de00440078049016a091c42f8c1a848f1afc26694c1020e23aca70906282df04fc0d784cd1409032e06481e30abe011c02180cb069605bc12381ff14250d2e077819b11a6256c22a880b09b202a405d86c70d9e44443e6912b0b92079c2a4416f819603240f1855f008e010c00a80e902de46b442a860714fe0b1c0f381f508862da41728ff30be219ec6ba8b78858f081c621948282df157c4c7822f02de079c123c20702ef310c6a5416f82de05dc0ce8a6c845f4fbc5644177815205bc5368099168a18ec895416f858e380c43040cb8192078c0218015019603bc0b78b49184215ac7fb8a1882df085c06481e301961f14566855f008e003c1908e1b02064d2c93b94e11f45040e59d89971725032e00a8011001e284446988ae8193011c00781e50b56077406580c9020603a442f91dd08362d22081c0cb091a16ac0f281cd008e010c06f81b30336085c08188dd151635c454c81ff182e3a147618cb91526125c30e81768207032c246804702062a2c265822f0a25040e26580cb036616ac9b5850b042e1234023810308ce0c846b8822f1ada34540b78af917962f0c5e282c10b6a34b20b7c2ab02dd08be10b84bd08e605be13a8a4882074dac0078047136a0d2c25088e50e91032606585ab008e037c06481b31eda3e7c08188dd26d613140838465164a3502081c2171516502448340c9899a032407480cb091a0794023810302de236c22e834a82df03a4545824682072d2497d8e85065e1fec92f8a8a8193032c074848d008e131408380c9155a2d22064c0e9008e010c190805f1886032470d8be4819716ac2468103019603a40238043099a1a840b7822f07121fcc1298c2f0a1207fc8688d7d258508be02f87f282df011c021801111d5032e2d58103021a03a424680470086004c007885f035e47744a389ab03fe343477d822f1afa132c0b780cb16d2522c5c4422f88ea0b6c537881f1329040e24685ab03ca07340238043020505be2e080c9040d040e07795090336037c0818973004e2a3c34a8275077e05d42da8c8f0d66166c38e8ba3153a1b8c0a4816e8207040c0ba86211f2e0e3c6e34175897612e454e41038336037c0ba83bf0d2608bc54e810312e908be11789b9103f026440f469397ae08bc54d417593be1d1439e86e322221a4c4d2817522aa02644d64693936e1a4c13a89e0936f05d40b89155013205fc0b18980893f066c24f448d8b5607940e680470086037c00a8011001e0a8c10181fb091a284415a823d0336434454c90fb093f127c4db89df0e8a1cf4371911102ea05c48aa809902fe26040b189ac93bf1a6416649b7934a1a4c4f087cf15711a4e34982cd0e7e1d0c3e087c927620d5452b49a584ea277a24fc19b077e0f5c54e89751536040e054868d02050f5e1178a3317ae2f3c4dc80ff07ad08be11789b71742026434685f1093d08be11792451349188625d862104ea27344aa89df153e278254ccd71042e11145498275097a2922222ccb914522e645e584450c6e2442549c2cd0e8a1cf4371911102e245540bf8bad02c62baa4dac34b1a82251c812448d891a26d4a708b59157a133483149b58406011c0218f98891b080c2d58047001e123407789ab808e010c007885f23ba251c97d8fe6891b06cca70885f23ba251c97c8b48848f037c5558247091a12ec53c448d81be123454984ad0e8a1b8c53c817522aa02644d544ad97a60b32246cb9f15322bfc24689b4848f2aac256824723b229b2123c247095a453c4d28ae71cc22e82555c21716b2241c25891d916b1241e8a78b988b5716ac48389f702362cb40f292bd0896286425684cd1a5e0fa42f88c12920f0054008800f142212ce4ad8455115e202c4e884b310ad16ae0f2800f03c24af40e680470086005400885ab15560a8c15b80150022003c508895b08aa22bc40589d10b6a02a410984bb11c61c722d5c1e10a22143c28292bd0b562aac0fd82b500c6241c4fb90b906f6132c6b780db01962d22555c5110a1e14142d5820703ce2aac9678a1112b61154457880b033644ac05484d90c752aae12089f71a5e17c46b792f916512aa61c48bae953f166c6474a93833e06b44bcc1a912f12a2625d8c949507067c0d489708713) (ReplayFast.packedGroup 6 0x3312002c0c30aee3a6c2978e3b007a35247a5818d038e1bc437c86f50e121b5435d87bb250607c40f68d4f000a002405686af00d603940ce80bb0d921b3c3b687cd28c6167c2ce84b90729030e13c80c31b9e076413d82d71fd24a4c87442d79fe60fec71d427b83b2030c6e780430aee42847f98e9b0c021bd43dd823d1f1e44841bf8f4b1fe6187c7f58043071250c20ecc0c31b9e3c5413d81d384023e3a061cff303a63c540618e3b1d3600e413c85770a5e329c7a581c7223e1bd43dd81d91f1e09f4a49829d8b6a09fe30986190c3a1eb20ecc0d1047a08e491d85e503b246b407741d983c60e020e9c0791d3600e42bb852f036a17640e386f10df61c847a581d31fea3fa4377829d06a2526429f804b12123b8a0e9ce9b250a030c01c852f038e1bd43dd85671fda074c37c86c304fe024c2c98f4b03b205c40ce89191025076601c852f038e1bd43dd85670df21b0c378911f250a024c2bb85930db61b8437191110f921fb416b81d90b3e24661bf891883b316d49d890a51906076435942d793a6187401641d39d3600e429781c70dea1eec2b38fed124a1be2061ce9b0a5e15dc01c8079126a1e9c37a87bb0ace3fb437d86f90de2037c13c81d31e2a030c16a82d70be210147e88fdd23420dfc3e841d38702078c72f40c39d361c8406192db049617640da86ad0dde074c025853f03c23b8a49ac3fb1fd12496361928706fe024c2c98919a51a43fa387c0790e1e32c2483d18b247a458a47ad44712a614dc795935080ef01dc3e6446f8a76017ca57421f835e034c23790191e52413410f8eec91e30f8c1204407899e15542494405a6d210147f984071c750f3e1b183ce91d7307c6ca475d8eba28f2472c9f912b2278c0648a06919332240429446910313bc278867727d120e649a883890e30cac7ac486b80aa3fe2430cf631b663ddc1df8e8090770aa4152883e906713ac350415d9052039c0ae418d9a92048c71d401d803a3fc2016c5b5005900766a48e9b1dc63c54019824d003a0632418c2ad215d0a56502857901a60a52417c40f09f505b605b816c903f437c1f446678cce19bc2e647bda0ce41441f9905e893329e424c8a768b57108c2d541bb836a06ec73a4405880a4da23b5caf70d3e2c223aeca27138a2872392ce8f1f1e410474293e68e4714e419e94548e1f166c38789dc8d7f1ebc47a46b78bd6182a1f7cda907de3cba349c677185d18f615580c88093067404c80488c7702043b5437180320dc4089462188b64ca433b83dc8c370efc81b460b8846527c93c46078a2a08b40fc45f791e23d0a2fac08d075d17064d28a9a846b330c11a45ab862e0c64288949e8b031544a41454f8a9e520a2a4c45d07c5144e75d93e71fe1142e55e8a8917f5136e26d861d1af6048c73344db9ca6048c6bf44d98d66488410844a5961a491c5df40dd81ba3a8a0bacd6902e912860fd8248883741a481d8ebd083637d2246cc1321010d961b283ae88f337544648f7088e715e449887bc88370e2c3914313822e0c4a1f4c10b026d06de0db847887af21c469340238022008a1dfc38b09b507060e08ad08713010c5984377844209921a5c61d1d710b461aa886b0f86024c90942a19b2650ca0f5c6911fc906ce10b84bd0949069e5248a2903d60a9c50f89ed05460b440d981a7148a291c4188833224e04044b141eb8366258c5248a29148a12bc8c641b39492085c51491a90e7e1f043a287790d9e0aaca42896305a207ac1508a470d1e20c441981b3147e0ddc2d9866321ee4b8c88e80970b321ed42a086b70c3a00fc32f41b3854228d41e68a411492085c51491a90e7a44444b181eb148e1a3c0d988af0bf627b42da86b30dd2073450f82b511a50b4652484bd042d07ae10b8777149217c425e82a1146a28a48d482ab0e7a1c940f591110cda18dc3eb8a1f0a1636d41e681e713da47e451f42b78bee0d62150ca2912c606a45238a4913da0a844cb82ab042d0a862b28a46851b17c43fa428780a6498a135cf5d0c363d82123c0e3042d08ce299852f20d106362c08ee282eb35344928d52820702a4014d18728f6157c014879c819302a40d4869d28c2265c39e855f0053444401481e4818f16d436386cf22221f340b185cd039a0b42024c5b5015202ec36787cd005b1a542e6401581be0054008800f005a0124508819b018e22bc4ad845513a213643b380a9097602ec0a48b9a818f01240648225018d032606481e32696003c00a80110092284401680470086037c13385f50c16040c0ba82c703fe08ca0bac19b0abe0a8c0c68247160205d43494247934a09d434c84bb12d629c4511418d8546066c0c68275132e255c4e68ef513e906361518695033638ac1df8175058216d41eb8a9d150e17c431b875c8207078c13385f52696066c2af82171516142c12081fb1ae211144ef87410faa09d431285f11491032e1908ff8818f004c06481e326963bec007801500220124508802d0abe011c02180df042a08f4065826b031a091c0818bc917e6031c523410380860324007801500220124508802d048e2a2c0ca820703ce085c0cd8103232a1cf4397828704ea287a123c195008e010c1234103808e010c0818a8b032a091e1038233982e43fa081c04700860044081819580be352a081c20703ce305c8f9849510a62f1410b89b31732))) (q (q (ReplayFast.packedGroup 6 0x4ac40ea86530c9e10e424b832101be3af428d84710c2e170c1ac877f082d05e61a08cd282d34ac42f89068819f140408d94a2813f001c0c68047019a0be4a57941528d61414290850902d2027c01083a5073205e4010837f0cae3af46fa903b0836180401c83bf05521bc437a86c109da130c85b8f0d21720d6c82a83b718623cc4a0594430236126c0a1409f831a001c0668047282a0dfca3582f9013e0e941cc80cf00ba063400380cd008e027ca359415074a062c1bf8399019e52bc29082f90c021bd43dd85a30aea40dc30e8f628317011ca35817985f20a4a0b8c8292775027e0b480cd008e50541bf946b02e20ec40c5809f20d2418475d94a702d61bdc304873900f20ac45fb8f0a813f03340b8816905f205e404f81b380ba3af204fd415008e51ac0c583b106fe441c8d086f70aee1ce404f90631e1a05ac5fb82b0813f441c37b87390df21e6437886a5282a0dfc7ed91a10ae615c42bb84fd295e142417c809f0f7a18742b284a51381027e1bf82f90872011c04f900121721064236848724620f6c02581b320be406c2b28308836705ac15882b309820af413f869e83170be4423417182e2033417c804728d641948309415216a41a4a5785090a42071437886a507e6414c04f9001203e106493e8d6482e30334a0a839d06fe52bc284852102e23af41ce8eaf1d6e430c3dc86a5055e0be475c809f20023aa420c927d1a2505c630086f50f7630142d1857503fa3c0a0b4c0cd05f2334a067d0691bea40ec7e98ebc8043196c3ac4007831a062c0108007019b396c12940078402011c066893f023652bc284852128d60be4067824b21a233a48008143108e0a5c01780071126272444e934927a6303c796400780ba235c003805318223c6a067d2bd008e0be4a0a94af0a0a1484066946b02360dfc0a1884703f6078402580cf052e235c02e40cf9126272444e93491e1217c40e540cda95e1414023893f003602fea6e81e080430634237802080bb0d2c7404021831a062c13d805d03c60084100823d03760cec11c82a3008e07ec15a8fa7003603b49dd80bf019a033c0b881690eca06cc1bf81bd05160abe1f98eb2851708cc0e286f50f760a2a14bcd630c3a34ca145c233051616e4149c8cb1eed0a2e784861d1df106f66b390211d7a37d478682d500a600cc82441b3808e1d54282850706f613740f04169808e4eec00d833b0642073406f849707320bec2668e1f0a42141c275845906f20edc0b4819b03660fbc24f8f771a663de47ba8f591df215dc2ec87fc8367069c10b8d71088a2a641654171808e4eec00d8fa7067606f40b881b305d61c3414584c70d9a0782145c4c302aa143c21b8464836706f43aa84cb0a0a0e6c0f0417187621d942478abf03650176100818d031609ec22f802103c608e4151805d02e20b5c22f828b05d604d40de804705f61d940f4836706d20d8435088d51422122c36841718676117c14582eb0236050c0238171069a0bec3b281e917a60d84149829682e30ec443088471196187430d8eb88287359c8108ebd17a2419a02ec18d0316078c13d833b0042117c14582eb01ce08e40e681bd0546011c06f86770cfa1a042ad805d21560abc1d88497098e12540a182d7086205c436f86dd0f061e7c39f841709c6277c2f88bd485af0a8c20d82d728120f9a16bc5f115810abe145834d05f61d945e98293052e298ca268ab4852f10c425e8bd5180230244e591d709590a4e0ac940909d21e743b88bcd096e2a52145c4cd01e7142c3b2402183c60cec02390a101de117c0798021019e08041498c470cfa0a2a149c04701de04d408d8293008e437c0de81e10a3214142888e4122ca0bec1b08765093212c459642939a663dd47ac8db3005e0e9c35a88450a3109ee10f818a847310e410fc1e304a5083e29c85530ad907b629c856c831706340f2853905f207b411e802b03163bb47b88d5f20ba3ca475a8bdb049a1bc437e88b9083e40620c5c18b0a52187c76b8d3310e23d6474090a30f3614cc37892d30d4a4c920c5cf791ace3bc479890a3049a1c8c810818b1a0507b60778d8705f2011ca38893f01e61c8c67f950509a2087c7b88f6f07da3de20ecc8f11b0d07566b28a2f1a75074e3038f35047103960728f8e831b3d2c002890f1fdd03967f886571fe5030e16487410faa189a056c29705260902035c2af0469001674d8ff31a9200247f880051dfe07ec7c791250dee1ce437886fd0cae07f4019855f194e078c7a58ee300d6274c7ed84fd21fe490460b8271055d01ae30f86fd0a6602b42da806b04fe0cdc2ea8573036d01ae299806a815b01440198533196a1df40ea85450c3e09cc19b82d280d716d401687c32222083c89592ca801300140ff8efe800b00147f8800904063e3a004c0051fe200241028dce80130e0474d8ff3294e1bc4384806b1a9e3f746f3856f0df21b0c01c80051fe20b743ad800880d701ac13c8a8e80d700147f880ad00d6160c16e838080d73a6c7f994a704fa1bc43848f4b194e01aa056c0051fe209f474d8ff3294e1be436186f10e1200e47a58ca706fe4b347f6839f00d73f7414e87ca80130dfc9668fec800b35240048dcf03a63a6c06180330a5e071c37887091a9e3f742bb80050012373c74d80330a5e071c37a87bb1fe644841bf87e280133a6c01980c30a5e) (ReplayFast.packedGroup 6 0x3d416e94830aa6215444083a3188a126e0778752845700242d385a90936094c0f1934b235a164c4f28a4d045511a6872947a8013017c10281ff04063174004817700c613343928469071e2ab461d908c88d3085c4a0816b15590fae45b8e0711f10b560318bdd1f66242c82b417f9ad605fc224400180020fac234400585aa0012157c2af064e3f12051c2ed0145146e9c58645088910de34684368a33083c0c644d5a67225ba121c24304023eea0b3ce4f02ce389a1e7c445090e0f3a0aec2c101521352046c829026a04cc1d783b5011a12140ae4171a5c20e1c414412588fa303428a92e1262a3f040b8403d807a177a000c0010249074e00081d289e7000427940598002016228bc0011b951406000879689fb00044ec438780020e1a221c001088513a6000877a89cb0004508442f800210ba271c00112891376000888a861f000418744d1800239a2118c001046113060008d9a891f000424744b5800242aa256c00111490556000815481630004058425f8002097a254c00114bd12960008ff689470004461449f800215fa24dc00110c91266000880e802f000400b4493800218fa245c0010d09121e000888488e3000443e446f800221ea222c0010a3d0f7e4c883df182910de2f88910884b1f3c601939f156d107e0cf89de883730fc6d84401808605a21f9c9db14962714510434ba7d62c0215ec2bd06950fbe43c8206877317ac60643a792c2111c4de42a78be217ec21e8ac682772f844dd8bd9087a17e2061caa5177a030c1dc8aa5177a067c5a8813b02962fc458985f1097a46a43fa873f17d61f0446e83ee82772a945de83a717be067c34c813b01be0a9c2618bf116262fac2f88848854f2a945f885f1097a3e0a09dcaa5177a04ec5f385fb087a1f5c5f840c3a7b228ec2288bf10be23dc4233846b177a069486580c30bfa0a9c5c78ba726d62d42061c5f114760b240d290cb01861cf439f866d171e44443e084b5269612e425181cd17be2fac9738be322e62c2a1f7c395174d05ee1f7805f0b26323ca2c89b112c205ec4128ced134654244d382a713810fbe02f869d0d1e2efa1f6c593160a35c45ef8c8f13750f9e97d884b18ba0f6e1bf92fb25ea272427c83a3036e0bd40b587270c1107e69dd81f887ab1d744eb4329a5664482126d3e71a25057e03c83910a5a057c3624239835208e211dc4c32461083e98f83f7081e3922035c32927b5018e6d98847036e366429a82e3008237d40e384031bda018c37886fd04e2083c20781b680c706dc6cc8df50476187c4238ded19f20a1c6ee833f1b3237d40db853505c601040e386f70e5a08ec13b824b050e377495e8d9f049a36a44238739195a16046f9806b1b86018c1ea406b8546195c0354287864e0a1a1eac40f1b1508ee6d98df50c3e37b442381b71b3214d41718041038e1bc437e827319f2048c107cd8b041e06dc17188b91bba0cfc656927b1f5d083e0f18d9e836f37d46d981b70c3e37b20dbcd991bea373c0db8deb108e0be41fd8d8a83db011c85041b7908e373c6fa82f9068251c46c58cf900261e9c37886fd036e0f8c9fa85eb084a083c0f68d9f0a7e1534920824b0476103487788331bdd06de1a09471001e49e46ee82f91b1614cc6d480250bb237cc2068def057237842ba81b7041e367a1dccb1317da476425b8bf0874f2c4c34c89bf013246dc585439b813248521cac6370db10dde1bb8b108703088408a836686f701541b4c8d303b60d9e00086868297231440a814b12462a0415580c92839052e57b8bbd0b6a1a545c085fd11da23bc40a8b2909520cd45488367172e0ad446292451716052c5dc8369100604048f5414b8c6a052c12743699b6a056c32384c325ce079c2498bb7069a513a1b3c4a9102a2e042fe86950b6a0cd45488149049e18dc5df424f815210043d9871f049e1aca19ac19d03522a42194c3351aaa0ca46b1435f911a070ca6b80391bad049642a812485ef523c0b2c58103c903ee498802580be49fc02f82f7048a080c07d816512e229e40d58a7d14f6164c5368a53019216d423a917b297e009207dc05f05ee080c122816514f625c453681ff1252294c23a80c881f303e407d86ac869705240c143338bfa0d7a184c33303190b5e33b842512050b5641793f0859740fc2078ee882234d2c1f181111df50ace0c683f10812102c82a927b27e1017617192fb1b824f9c02e42b1831a3aec7478ebd122639c41dc42afa02e0fdc81042a1831a511c7bd429785c60502149c5f124990a2e6e28916848f091c0d34239a7c6172206bc0d707c9075649d81cb970a119a0dec51709ca41b20ddc0d30a95062e2cd82a080b304cc09a863900b2221a0b4d43101dd033e6698f3b1a760cf47ce805305f23ecc1908fbb18d23a3a010c0cf013e001c02f8169004219247dd416980423ee2067c18d000e027c0b480cf0abe094a067d2b1019e06ec0c5833d1f3a195c810418b83163eda0ddd065067a407a067d2b1019e416c834861f1eed033e95880cf03a9062e32b9066819f0bf402383490a7253b417d818b019e3e9432b903a8317370c32b8df4819f011c02983210316195c29580cf1d1d062e75e852f019f033c46b41798aea150416a85230f56014c16a90b70d460f547bf949682d30634003809f02d205e432b834120ce148c19d902119be)) (q (ReplayFast.packedGroup 6 0xbf497187710f8605745a183b7159231d41aa823b167507c60ae8b43002e114421e89f90c422cfa0aec44b002f2d1c0ae8b43002e07c45368b3f121a2d042588993168a007c0ce869b09ce1e743978907069a08541f1925d23862cca0f8ca6d02ba2d0c2588993168a067434d84e7002e2cfc4868b410f3e1f0414e8c331665005e00b80e108ba17c482e415d81c22d1c2f8905d08be005e0778016820b0e94031401f803e038659c8b4513262b242da946308ae1f1c4fc87d514da06748fb8b4323ba2cfc43985f1168d007e0828b450d2a2cf444889930642007c4fc81a304e603845a183cd167e17ec56482c1015216d41ca9275005a158c2b08375017a01940ae830d0e321c6c3c584d324aa4d642b985dd060d057605482c101fe17ec0d18dbd19ce4d64380878d0f221e2c84f871b02ba1ac4108807d0ae60a140f843758d960dd436343958f8e1f0c1bac78b22220dd2070c105167a007c4fc827313ee0c8438887a10f3a1e2c88880e1167e0dd69ac8dbd061b2d141ba899281c32d144c9934b039a0dd200fc01f167e11740878cff0b9d007e5a2869513262b242da805f01c22d0c6268441230e1e742b185612222007a070cac914da046c1908b45132606bc22f80e110be026c6af8cff20b61ebc5a3830d0a8e166492280210e9a3bb21bad481159103861e6843d167d007e1908a6d168612c45a28993033a45fc85993570f421e0c08d8891112a2b241ba80a902c6084402b8097012a0144353806f003e038435a94e30876104a082c105168d0dd65a18993168e12dc9728ac8866716b4109432d801e006400d81af11650c6e25d88e28607062452e42f79072348a16bc2b50a350afe0ce839a853b0aa41ca41d78cea075a0dbc5e9036d0a6e34082d68233141c08c4299865a0eea148c32107bd09e624b84f484d3000489f42678b060dd211bc001114d08be50d84ce83db190c4b941d78cfe09a20dbc58b05210596615934a823314542804117836e47540c64061857e0cca00bd2ed0cb10006030805f0b020002004c2af013d000600080610a6e002400b805f0b4e097c0f1934b03fe075ca1140fb831a40fc80383f718b5018602f806100d714eca578d7700490186102802503ca073400485a90b4e005c21c800106fe164c45180610d2e030c0a58f4b1b5e3a7c60e8527191e1daa030c205040607942d485a703fe228c95e83db05b5005e0008009002e046402f81ff0b4e16a403081d70b0210ba030c0090b52169c10181ff00be000400b8119022e0dfc0f281e10aba10bc0358a2b0dda03ec435401780be00040048061291a10d4302801680c3009400481650aba018400b931d106d075e10186ed00710006000802481070c0c3f84001801216a4101824900be52bc00080391f0e000426380830af1061e498824882b301740c6408381061182066c43102b10006004805f002607fc1018d7d0b52169c10281870d42075c1638cad271a09246618855000229340668b7683af002402f80130b52080c0c3837f03ca33a42308927049252bc3a483051a81061e0c38009073e080ca5e418780120e7c0c3805f040616a400985a701b2075a0acc15912f21b4a0ebd41b11e224f424a418780be080c2318a4d030e3ecc013897300d201520c3c05f08c629346af403984060904012c05f0027004c10281ff0406018c01281871f763c3475e847516d200e40e1827914561bc482a87090afa40ec27c818d05ca0fc470d839f20c5061ea4585f116f2267c6978ad710aa520c3fc4025a7e60c547e1907308ae27e423d88e48027003421c8f790be22d4c5bc899f10322d1a002c20300be164c00280c3132a2d2c59c8b690cc5001601280050026109c0ff907e800b003402f927f031a009410780050595009602f801303da027c850800f03fe41fc01282af013e138471088df002900962ac831b0a224b3a009c02500be003407d818708b606bc009822f02361cd489a842b03ad08be08d90df0632075a009c22f001a017c07d8581195a03d416e837f0b6e0acc009422f801a00940c381af08b6017c07d84eb103e0c6408d800d0872075c29b8cad01ea352c2cb83d706fe18bc2e885b7119e08bc3ba93f105760a720ebc14325f6522a0c3c0ef00be03ec012800d08ce061c63540058b5600120c3d0d108b627da012c05f05ee017c00480fb031a00949f8840900260e7c1d4820310460eb46198474804b003421c8593018626545a78c251695004e6b0901b06fe03ec75b818d064e4f9a006c05f04a61604009800d001203ec1bf8661031a3e249f38eb50c3e3af2006c00d0026094c02f858103fe080c0c384f70cea0a6c0128475064500960668024801b094c02f855f0b26030c59c8acb132a2da4006418784a6004c02f81e30a9e099c1018581290608140ff8185030e06bc14c948d13ee11d47b88ed511fe39e46d68ef727560e9c59c81d70192030a115c1af043f122c09f4013843e08ac00982370a22017ca4181e48027017c009946b01a208ac8768752845b106c6d2422b80be08ac1f281cd045a147c101820510860fac5b48e1b14fe19ec04c80a928b629ea1f2c22b0a3e0792116c22d04550e8e0ee8016845b08b426183a327ea423c24d422d8a5211cc6c6892111f643248ef822d07c911ce1f184728a5313bc1ee84c3074603bc9fa87528a3f) (ReplayFast.packedGroup 6 0x2941f38187001605641bf8d77000a08cca1884cb1b6a005402a8f3a8467018c0c6838f0be2418a117c203002609240f1824103fe0814052822f01ea092417c853702ee0dfc7c48c27029508be35e8008814b004c1018581014a030c000824104922f0404f82e309c207940e68ce908b605ec40e40a584060294171809f0492004a052c203002609045e080fa809b058c359804c808b0b8c052839d06fe4a84022903b20d215d411780211d7a2fbc6b3422f808a394c9509069014a0e94831839d2076090c75e41d99ca2034e1fd9052808b08bc0698045014a0e74171809f05d6001c17c83a502d21d9422f81e903ca123c0ef849881a70b8c04f800701a64e2422e81d8845f02941d2822f1c1a103475b422f814a0e741bf83a5254208cc11d8265206a15d4194822e84cb19542068e471fae430a11dce51081a4182117c2011f6908660c693e71c1a103c75e41d184ea069a0b6c45f0ad904b692e892b042a4d9207ec31d1cc642041fd907080fb03a4459400b801628f45df807d018627040a58b53161a0324151837a80fb2efc4e080c30d561d0c3e4807d10d22c3203ec55f177e270406186ab0e7a44444e080c304320792005c07d0016046c137868316a501f600589c10346046c0618ba9154e2efc137805529e21d043a2873d0dae444411780e317d203fc21f816d0259002e4e080c3177e1aac3a187c90e7a444434e82bb0016068c48e891b1a66019c0908aa7161a16d405492470ce601f40a2857724e9002e5df80c3161a16d44e086ab0e7a444435981cd0e821f5439592470d3a02a40d1891d0f9e2fa49a58b910c4e03f49ad81d1154617cc00582810af621ba117c9c101864d2c10cc1cd29022c320b6c6e3029205b415e420984ea111c07f88c724aa478c10441f1878a08ba0dcc0b9245905c6238826482df048c6b3415d892612441cc84a2827f128c24f851510a102d685490b90c0a48da044c089016900960d7802482770bb4175839909e5042e7a98e891f0a10746dc40f9868e1d24061403b87162382012c10d026e001607091dd035e001409f908f001a042ca0a816f02962da45a4944704023cea002c0e123ba50541c490df000a00943f994e116924fc493b903e800b001427580e121be0e24a0a91dd0236027c01d81250996120c2ff82af004a0504a4594d51ace13fc810403b8712027c1db80e121be50548ee81af0b7e063c031803b004a050488294e120d240ec1ad90b70e9627f4174400581c2437c1c4941523ba046c0028319013e03e4882829729c2359c81093f109fd03e60708859060620a2070d1dd035e03a407380e1026604ec275815d01f205c428785070a2a217430781b910b2099c4148373166e02d20dcc50f0b0e12d41b68ce906ed03e60ae80e10712505407c93511b1e027c30e8dfc81f304ec0ae91dd03ca33a414880f882bb039c8ee80e1027632b477d8389282a065407480f502e225dc87f855f092e04cc21c80df035e020c4268a8b037208ec11e81d7022a05720dcc41f0e8a1b8c8aa89a913422df209dc1f101ea0b7407081f1037204ec1c481af04325054656814b04b30acc84642198266086411dc0f52a120fba10cc23d03c6451a0f8c0e1071203a410c81f10482081c02c81e483e307c409d8219037250540a5950903ca073402a87e51d820fb210cc0e1027607c48ee823d02961a4c8dd41f1a82a4bec8ee881a837350548ee81b920021444284856d10d906e607091dd07c6039c14d91bb029604ee0708389282a47744a981b920021444284856d23ba020ca10813a8373505413640e1a92206bc07488b3065a423ca0a91dd02de132c0a580e11192065464688fc82bb130426540e181c205749568349282905761a1866101f3085c0418be1018626ec31e8b0481c30f7433c80e1292204f407c8cff079503e60d7848507820dbc23e819708de138c00a8f4881c306bc0709303027d03868ae81e50602042c8af4083842e2f240708bb51972020c5e18fd515f103865e58083178601e465c84bd1676038442f81a701c64e641e98bc511ba2e6407c91af0539038659d8cb900f22f2c5c193a9034e457c22f813d01d211bc06f832101c20a8c5459089230103860418bc3087a12f49ca8ec9178a4f9c20b87870dca03e40f98db4810703845da80830c1a26cc0ae91ad039a2be4054945b1791057655080e1810601e4070885f034d03e610b87c517322a2c8a940e188a2085c071811b010601e422c90c907a21f145e58777197212f420a87870dca24ac9b58b9881072f2410b8af9179635c45c180790bfa32e49d481a7003e2ed42b29463089e321203ccaf9178e03840d389b311ee23cc5e4844d0b6a02a416081ab26ae11a4721918701061e743d4806500ce444489586b30aee01e407c81b9028a096207cc7630ce6339c07c8704828b02a40a4814509b103865e3843317922be42da89b30152046c0d588f311ee4d5c2348e43230e020c3ce852322221cbc89586b30a8601448fb857700f200bc03786a70d6a1ae438487ab0d8208644ee401f835e442a00bc01f13262d140f882fd25c61dcc3ca815d1686005c0708451087a27e459f823b148646041e886770b0908ee536801f13262d140f882fd25c61dcc3e0815d16862d1c14e8b33002e11444fc81af087a2cfc323815b12f6007c4c98b4503e2)))) (q (q (q (ReplayFast.packedGroup 6 0x265c3a2873d0b32166c2ca877922221cbc0d392e712ca02bc8fc91ff03ce01fc6da876912ba18c437485db051100964b68955238a257a00bc017020201940168275004a00fc3a086d708a21f3c3268a7d0be20d3c53a4065805a046c077802d034209d40c0814d0242047407f80250202392c22c865916d900fe01f81a1005a09d4355403f94f62de49cf802c8077378c1fd9226805b00940d081a9020200ec0168b79140e2dac53d83cd0be212f415591a916c61fd43a28b710d9e0afc1478b5a805b00ec01281a1020200b45048b6d045e117c1e68b6523a6204445d402d807600940d0810100ca00fc01682170be229d443a83cd092e130c5398a7710be16cc31a8a0b15460b0a016c03f004a068408082ab23521d1439f87430ef21f043e4806716ae226c44f84bd0db20a4c09783cd220200b433786310c66199c2cc809501561da2033d1a90e7e1f041558101004a117c43a84c3052606848d487430f921cfc3e082ab020200945b385f10db20f3482e866703262d82032c1010342273c23d85f11dea1ddc25e8a0b20c6130c501403f804a06840808ef5007e29d41e68a72807f00940d081010fc209c442f8a6880770094080803b16f2281c53d843d11d2217c597403b834200ec35587410faa00fc024c5fb087a3eb201fc1a100761aac3a087d50f16106434c80250202282422f843d16de157c42f8c410cb900ee0128101007608bc504403b8202106401285f1087a00ec22f905c807717c408081a1139e084c77a8777097a130c831402d834206a45b1818b16a900960d08025035200b402481a3112e2d2c2d980ab007e046c5378b6923523bd488e866316fe1d1404b80950d9e1d843bc90f7234e0ef43da86b5216e05e4255803a807f068401681a3169602ac01285b3112e2264024869d03520aec18a89fb0d561c0c16f88bb26aa30f43a087450e7a019c03285630ac216543c58779234e01ec104927d0eae00fc15b8502834700b40d080250262068c4ff847b28b9068e0808025009206842b2802d035247740d1842114e60aac4cb8ace834706845af86ff14e9012601681a1004a04040058b650262108450491dd16d900b60d0802502020edc0d1800b026215945048a7d035a0a9433d802d00921f343e18b5d0ec244448ee92e722562db45b987df08ed06b60d180250342002c2b281a9132e2b5a0d1c0250d3a06840d694610e821d0c3ea87c903461594a0986710be2113c31241a3835a00940d0810114de3bd45a492e703462d320d6c2ab14de0aac0d08025020204c42b282c50cf600b43e387d523ba29d42f88872804b030c0128a0702620682012c0c302022de453d82ab035a21548ee8b6b004a08cc5b1831705fe17c48104025804a0402119c10114f62de4973939516e106b65bc8a7b125a2cba0d0c1a1002e2a0c080899f14fe06b442f898f23ba0a9c4cc41ad802e2a0c53f899d132a15944cb897c8343005c4b8899f273e25620c9c4390abe188c62088ba8203064c0808a52832728b411d81010466005c0d687f723b225c4893879d22221e942da917b240e1a6c9728057225600bc387827d0c2e064a080c2330962090c11981a10476449c00b91d9238a0a8c53f88b1115a0404480424384662b5c8e28016847f15842d892188477005c1198b79238a29ea119c99b16ea318400b80c915a508be42f8d2e8427280c23d89cf14024e5450441a38956522c50541539462038c54d41478b82275488789cc819723041fc818c817b10740c64029901616d4160819500521b1c36787cd0b9a185c1ac402992b6068c054880b105a02f40a5812b00be00a442b815305a222bc10f80ca828b27440cd880b0b6a256c05482c10c7a28344158827042617f45ca81470f62426438d8595017602f404b81448427202c2da895b058228342fe824e82a711544ad89f7032a202c4e89245115e0ad43b381490c6e1a3c15185b50152054c176821302ae0cf421b822f129e129a117c4bd0e5217c43a74213858211641a081e5039a084c38e871b0dc6134c335872882a727dc15a8767045e26bc2af832102a608cc10c4153935e157c0a988af0467256c4058455009227420a9c95b101626bc06f84590872054c3b380cb054646240ca89d1092e130c3478637029233c421b8410845f27440a481950c6e202c347819b0546101406f85f126e9032e3b3837f13ee274441d87d90195087e4fb895b101606140ca819b043d054e0c289f70ad615a40a9421f8b6a1a3c10f80931886079c89591110f8617342af89af05c60084124421f8152031c05d4195942a20fa0c2c14b101611542da895b0152066c10f821103ce06540498184843f16d438a419593ee0ad40c3c013040d054e16b81530026052c0cd82b508aa256c40581850126081c40081f5047e111400d8836830b16d405480bb0d9e1f34a09415380be054c15a824904824e24400415985c623ac562838d19f63a1a06dc3b301b62a2c1fe40dd814217d2052d3e70319004e02f80a503fe081406e8013001a080c1248001000a06bc074839f043d0376009806b01ba00042c08cad0a9e0654330837f098628dc69e40dd8026094a052c06b002600340008203292213c427781850cea090410281ff053e029444082250746077416a94831d4e1c92052c241252e0372009c0010406004c10281ff045e) (ReplayFast.packedGroup 6 0x1844b78061238a260a030c06114ca296415d81ab0d22112c2f887e7095e1a7ca04828b28f21e7430b864f0b860d62030c061238a2c02030c087238a01842298565270651e2030d1c510ee12dc11f91630f3a1cbc3cf87c1019e005c57382b50106137c06991630f3a1e4c3d0878b0f4a06ac348938308960a2ca3c864f0b86018456c936b11ba2bec0168afc81a700047fc8fb507320e942e940cf896e1a4431b82a902e61cdc5d8925d0cbe17bc63f4087a38a2c043488099096e05fc0d581eb0f3e1db42cd828b081e0e5a03fc9f5139a3bd40d3403189ca005a015c03103c600ac1a0805f0642005c15a814d048a171c72f862b00fe187c61a407f9de23af46b382d320d100ae018834100be14e42af802b03c615a4103806501de011c068807f031e06240c88cff010e02c492582d7019e019407780d1008e017c3898c17269604fc45a867709ee033413c8a8f151a29ac903407f81de0854032803100be00ac10381e70ad214e40f1833d05c6157c03f81f703e6110c2c4943b0a1a1a2c06284a501a6457c07b8021019e2a1454781ed14d617343e387c30e56444412e821104e22c0a069c53900620cf401581e30ad2017c103806501de01fc0fb844303e61624a1d86a10a19031603280ef01a2011c076407f81a2011c28b8cf5111e022c38982d701e100ae01580fb00c900f612f8434807746a43a287610dc60aac25e863500761fd201bc0170156085403282b507a900c601881e31cb61c8c09e80650156080c0fd82150402360400b82b5006e030c00583d50c2a22f417b81c30de21bf401e8f71107a166c03f8e530346342a01ec03d1a66052c093824b1a0222e4682403d82563bca01bc037020a0cac72d8065040236040698723040607ec0628c39015608542af8f01204239144a4803c820b034c3918e5b00ca080c100803703f6031461c8d8101560854018813d0abe34cc6838127004a051c04c8d25007a359a069c72300622532062ce5b1b02031468d832b1d5903160e186f90d763ddc6b28d03203d00de72d8065040600c482d8723006200dc4a6807f8062396c03282011b0202ac10a81fb0abe4a6c1bf8f0700c600f482e40379cb6392c018ce5b002e1284055804503c601946c082b51cbe034c72980311b4e36746d18cfd1bf60fd402882d9018a3814985929d073201fc6f4403183c6005c72d806501560ad472f90ad03c6011400b8e5b0942019405582b51cbe034c7298d810a7241540e186f90d761bc44188ef1018a0b640288c7b1dfa048c01b803081a7005c72d80451b02078c0558065056a397c0a284a1042a14e42af90af25360dfc0698105035a0fec782803d8a66071c37c86c30de21c2401e87bf223e4a0c943865124ba1ccc3e49266835b0dfc0228d81035a34240d18e18835b0dfc1568e17034714cc0e386f50f761be436186f10e12177c9409283250e159c0dc410581a64a6c1bf80171cb601146c081e30156019415a8e5f028a14cc25081a31b06177c32a81051b21068e02283fb081a04146fc40d39cb601941018e511cb6019410181e3002e02ac15a8e5f01a5051672d81c8805300a40a241a189ca04f20c9cafb27064ed2008ccb306fe33ec67081fd008601140b4804100210606528842517ad00d61718020802306349f38d13006a0ac2007c207001e00440e981e082d7420c6ab902e82b73a8427f8eaa829b0b8c00340fb8402010c85080ee816734d42644041829a0c8404f807903c603bc0c58193002e2e1407480b303421af407d8041037d03ee69d83311f6502ce1908079195a05340c58193170a005c66180e9021e03d40f18013023604d407d80410166208c7dd81cf030103ee159801701de03443d184e9044e065c0319265070e056a03cc14d00b70cbc97d832103ca1fec07d404183c6062c0a6811b00b60064870806300820c8407a8cad0abe027c00082e500f2085c545819305760aac0b580b306f2056c48f93331fb62cd434e85af0ae615d43d6903b0c2240ca0adc0170642027c000815b299a182c8cc932727e24d141df8d5b050e404a0add08d2386131202dc019064203d465681e3002e027c0a6818b000203bc0c980b3170a330c0d181a1001204d402d842b02b60df426383aa83471af40fe858e834305d4198820a8327005c04f892708c223c4105418b81de053419081af0326062c8ee8005076e004c04f88d125ce32b49fa81a1055e49dc2a886bf04aa09640d183a1040d068e242944283430dfc1908013013e05041d78e21111a0b9c0fe86f11fc242dc61f90392076195c2ef4193829a019419091dd11a232b48008321298a00220bec321000a0f6c0be418b80ca05340be91dd10460c8400294c525ce42a47dd8181a12e027a0bec32105b6460c22d881a829b0194097c2e30642027a090c46707f604842f8800a82434d242119052809310945288049149d0476190811980260a82080c2b5002d030605b8673023a030412840ff970e51ea077c241002d024604884e4815f164429e84448157091400b407b8b0e155a01fc03f08c9019e0ec906880cb092400b403f86c20c2c08c94b5078e0f642438443141d00b62fd843d02f900964b6895512be0aac012896703360a34012896712aa12ac4b6402592d625b434789570b6a11b44aa8805100e00944b4801712be066c15591a92366)) (q (ReplayFast.packedGroup 6 0x43fc01a83af151500d61038c1721fe50c49dd821d06420ebc00a8a24801f10e4a848b8503c6000c0008141001e046c230809706420cfc69d894b11ad003e5c28464801b02940f281dd01360344001805d0086423c01a800d01d64a2429e800e806b423c0f2826100ba08946149509211e066c0f281cd00c2164c02f802f230600d2030c1dd0a7a081c1189137101a1bac19790ff005e30dca1f4043814a000c00080cd0086005c29e81e504c2076c02e9509046206840fb8207012601844214043800214f40f281dd0136034402e804301d6003c94440438362000429e81e504c609840ed809b00ba542411880bb0f46010c10393d10b1a1a8426740a58136005c11281e504c2076c001805d014a0304272813508be038404086390746081a060c05d002e542420094310182031c1a2802e818f216c0f281c50de61aa437c8751039a34ec7db82db0d124b241bf80151e72250c0bd8bb2818301740f280172a124eeca188401044a2f04060801509c103061d182070dd64812052c01703ca076c0ee80010a7a11142b780a509ca04d405dc081125d029600b95090872000c04b8d3b00663edc000885b038a1be43a88401040e305c4298cef25922cd46df8f8d077e1fba04dc05d00c9009e190800305b64dc40c2802680c32a3c0308972812f2a3c4b98103151902567d48d6c80bb017403fc23d002d0176100805c80c302a405d8695018d0176202820300c2063402e809500fe13ea04ac40f27e201fe35b820e80bb080c02e8061831a4f9c2058bf521fe3c64065405d8596063202bd2fb014901460e880828077052c08c403581861a544128c8f136100be02a802792e62a3c22b80268053202c0ca87670d1e18dc014402d8aca265a010c18d015601741078bc10809007e25b80210552007a010c69b01520b0425b91eb003e015c224879d0292025c04a80c1109d007e2da80a92a2e015c97291630b2a00bc3ce911102c608440288de70e1601ba001c03b13062c04581802d003e020c9c184b9000611440108af70aca01a41728339082e1e043af402180764e0c00f834b00be41a2001c03b003e020c0308b032706260c1a5802d14b227a404c81af00422bdc02f845f006a10f457d800300c500d622f905a804312e4172936f089e105c3c1876e803f00ec010801f087a2bea00fc03b0042007c22889e8803f00ec03f8af7003e0182010c061007601fc57b837f005a2c0c01a84591c96241401040358076296401d8afb00c201fc0168b03097a026c4f480cf15fa130c72680350ffd033e01d8b03097a00b40c9409b807601fc57b8061160621d442f84c315b22bf48be8789029d01fe016803b00c22c0c580844f270601fc57d88730fb61f4c3b087850f82296425e917d053a105457e80d307a24eb203fc07f23ba018203fc03b130629640ce8b01005a2c0c4f480170b4a2b649b590d11e8a034a016c03b16022c0c34785f101362bdc2b2844f005a0d2c04180ed09720544336866f289500b601d809b15ee018458185f1160201fc52c89e9019e12f422d801715f621cc3ed87d30f1e1d843e0802d053a2bf406984c3056a236a03fc03b00fd033e01d80df027a27a204dc0df00c200ec52c80e3013627a203fc0e314b101860308aff007701fc07d807f002e01845318989035246a4155873f0f82033c01d84bd053a2c6c06988dd056a2b841388f40819f01fc00b80611312298c8d487450dc606a439e872f0556125c09680d3056a1d043958127098e2374a5f8ae1042a09c449689c704b501fe07880cf0262041421e807f035e442c5308987033e3bd401d8b0f051e2c5203fc07f019d0416067813f00ff049c01281a901e21a744e6807f235200ec082413f819e03c422f885f1ee209c44bf8a5503523bd401d8add051e2b7a098c0cf0be203c409f81450262206431487dd0e8e1352098c145019e17c409389eb130a0cd486581310bfa2b6a0a2c127089e10f44f591dd160d04fe093813f0872113c4f5908f029504fe13880cf01e205140a58565027e29520a2c0cf024e03c40a289eb0aca273409fc69d23520aac09f41458262033a09fc5f10e821cfc3ea87c10c4a19b436c4131826225bc09f91a88263005c0a28531026105162f880f10d3a1d043a187d50f9204fc52d856528ed04fe39f87c1002e0a74098c38101a5033e093801701e21a744fa898d110621fc0d48a670262002c2b2844f103209c457280cf232a447411c87410e8a19c42d785b10faa18942f985ed06364372098c12713ea06bc22f885f22162b9458c8271087a3dc2093c127027e26340988b0d04ea11443e78c07163104fe07d812780c2049c9cf8a62824f4e7c0938275026211443e78f7114b611645304127a73e25ba082c9f125ce130c8eb89ee81f7018459040f78026414a078cb2314ca03c49cf89f281e303dc5718061163e217c06180f114c903de07b8061163e09c422f8f7123ba10f458b40f7818624b453240f1a3521cfc3e0898b035200ec14e892d163a2bcc57188dd002d03b63f587c90fd21f542e240d394ae03b406989e681db26045798af515ce3bd457582ab033a0184578803b15de130c973887515da517457440d395ea4e7c5734087a35a078c10d4061810e01845818b23108227d4225851d281209c400b8ae514ce033e15182a506d22bd2043c98d00c3) (ReplayFast.packedGroup 6 0x16d402640358186002c2da8695009a1c5c88887310e7a0b3c5cb925d1521009611e82b5001a085401a833b08b20f8c01284268077028c17583b119ea0dac118402587c6066c006802b03ca077411282230496000c15a8525038a1bdc39681cd047a0a8c10a8497007e132c028802504ee136c01d81810b823d3c5d0403b8b36018c54e80991371009600189df04ea00ec39e80250b7a4444054844506660bbc25a403f83360894111824b058208f46c082b5001a00ac0f28525038a1bdc39681cd054608541bf80a305d6130c09d8399095a15bc01d827709b6329459a85b5173a059c13f816e8077277c13a873d142e0fca01ac3d5001617c413a93af1ca500b611e820104461194006846b067623640d8802b03ca07ec01a80f303b60ec401f807b005900d6235800d0676119446c846d19022f4c35081b10056079413181db044a088c21c8003047a360415a8525038a1be436186f1216e07341518215099a11fc06b813b06fe028c01f84cf014e15bc67a833300e6018c38e871722220274304835d0f4a1de4398873d28c2450c49c925d173d00be285906a805b028c18783b101120352013c4cd098e028c175839902a9008e0058023138a22a2011c0c3174a040c4d34019801a00ac0f281dd044a088c125843900060ad40fd82010a4a071437b872d047a0a8c00c811b0e0e1cd48138199005e1b9c9fa8027004609dc4494023839a277c39e911122e6008c0e082f1079e00b4a048bfe805f08f481391350642003401581e503ba09841318225044614940e286f1216e1184a118a9700ea0edc8ce837f03820bc4118815d0ade0d8c0f484c70b76219c07e8ce50c3a411a00cc1fb001a00ac0f2823d00321b9c449800d064211ac9fa802b03ca1b9c0178051006a0c8401582e32692045c1c982f4806b00ac15c873b0c3a0e0a017c02b0a4a071437a87bb06fe130c39d93490c3a17c47688950804f00ac266850b05e90066190800d0056092c21c8003047a080415a81fb0a4a071437890b708ce320454b82fd00ea0edc1bf842707320064713822d1ef204841fd835b1ec90066006802b0a4a071437a87bb0dee1cb437890b7047a0b8c10a8019004e17c42d084db14a1009e2da83368033394c00c85c101c609dc51189c514a100662b28914801f022c16b8712801b005c013800f0136003402e80350f5e00640d791dd065a01f41f1802f0142021407085690ad6128c2658578805f06bc03e80e9005e42241ee402f927a08d42888509195a0b1c047805f075e128c26580da8033026c006800f004e00d402e87af000600640fe86ed005e08a46be829f0cfa131c8968294805f00040a0805d0f5e08d46568321005e1f8c1708835020e018404a402f823602840d0804b11ae05d200cc001013600340078027006a01743d781e301a2081c00c8229243e00ba00ccc4f000205040e286f90d761ebc08d805d046a4a5c3898c170a2214242f28cad225a006425181bd01b60c8426293e706ca0c040ba87b525a63b8201ac09b00ba100401a8027001e026c006805d007608a40c381f5088606147b8804311ea30da021cd3306fe07bc2f08f57299a0ffc2618f508077017411a85110a2a07e41634035813601742008001001e026c006800300ba081c0f38043045207d42218a3912b6215c0a5880b08a603fa013c09b001a017401380350002017c070837f0316052c6e640358136009c099800d00ba04d408d800f0282071437c86bb006a07f400880810dda139402583c90066010403740358266017409a80d1040e18e4389822903ea00be22180410075009e007800d00060174013805f040a07fc2c08cad02ee330c1bf821f1afa02cc6998f4b27ea4f9c19383f71eb5009e04d805d0802003c04d800d00ba081c04580270ad215ac16b8034804f009c02e800f040e026c0068cad198602b40c2802f288e1742017c185195a2f042148551063e09b427684eb03e21eda013c00d00ba003c103808b08d60c842b4856b171a43fc16b83af27ce2a2c2598f36801f005c0f2800d10b6071437c86bb257a0734001800f0e920d1c07c814b0b6a34cc7b88033009a1c64888872b0e7a009c08d87b504d5009e0a5819b281e1272007c00d03ca4af404d805d001e000402f820503fe009c0be80e102960dfc6e6402780be079495e81cd0006009c0bd80c2801f10e400681e5257a026c42d800300ba003c01781fd0022100408d813502660e24376808106fe139402581df01260f240c588d6812714f442d80970c8235f422281e90ade12341948888805f079404d805d040e00bc0748058805f003402e82070116026c0f292bd001e14f4017802700860b5c05681f303be135c3d184eb135e0a0c554404381a24eec389402f801a0174103808b03ca06c42a38511198602b435084d6801f079402e82db0d124f9c1bf800f071230a2007c37f00ba081c4a1801500b2502a006c017001a026c02e8215044a003ca8481e30abe000c049908f0086017ca418581005e32341918d3b06fe50fc1ea812b1449010e847804308022a3c4b98003040e079c6ba4093801e54240f18003022217dc030cf3d012d010e08885f6801f54240f1800f0086046c086845f01c2062c404837f00aa4f9c2908d3b25a63b62021d5090086017c102853703fe05dc2d38c268087100401ac207182e))) (q (q (ReplayFast.packedGroup 6 0x15e0038e7880a7001c687404f800e3a0a026c0071d15012e0038e6e8093001c7354045800e39b2021c0071d1900fe0038e7e8077001c74c4039800e3a4201ac0071a6639f427f8e7a8067001c0d9402f8052000a016c0071a32187468e4019800e3a02009c007215900360038dfe80133a3c003c043000e003401c4007800e00ac62780191a66078c0a081c70de21bf4004802d1aa6004c19f861f1a9900b60048321000e00ac00c90fd27cd002600381e30056313c0a081c70de21c84004800d0156001c01580191a66027c6908d671a5600b41a884091aba12046b0402d803206346b384031abd0096015808d003609a470a4009803234cc00680070156002400a801701de0ad401581e3189e05040e386f10dfa004c06f82a321fa35c4041821727ce1f149f886031f8a0b3420491391f4e1d1400286e322aa2eaa009c0191a66003468f8d2906a6351a004c00700560ebc1da837f001a02ac00c80130986002465690b8804700ac1da84ed01d204cc073816d011a037428380b10cc9004e00680ab06fe001c015801915860026004824d0319001e0098007064200941af86f90ea2006487e93190319001e0f28023000d0096017800d01de001c01282e304f500960f2800d0049001e003801921fa015a00cc0130031009e074822a804700344314019801a03bc1008007005a009c011802d000e006401f402d800e009c1bf801900660034016803503c603bc0a08201038e1bc487f94d50fe6511c39087d10076011201ac02f004e0dfc6598007005a009c1bf8019006a43fca6a87f30fa200ee1fb80f6806b3d54806861d202100b60038027003200cc006802d03c603bc0a08201038e1bc437e803b288e535409c901f19b201b4797402d805e009c1bf8cb3000e00d4013802d1e661874a6a402d8066001c71c81c70de61aa437c86bb0de21a940138019005e037c085816b1b763d547af838507ee00b201ac007004e0dfc00c8033001a01240f180ef028208040e388f50de21c8401a90ff02721fcc3e88f2f06a203da01ac033000e00bc00c8027009205040e386f10e421bf400680ef040223d40f1837f007600d44668eeb070a0e3c1938351202a328c092902280930c8400681e510c60c92013c0270087003410080ee804f00640198007004e05040e386f90ea200fc98c8019123d00fe7aa90030c3e4042013c007004e00fc0f1800d005e00640a08033038e010c37840459e2e3b941a88ffa80871c847bb8eef031a41a479783510812414c2409060807f009c00380190a260794006832110c5009e21c8007003200cc006802703c605040e386f10df21bf43a8803b268a4c6201dcf551e2e3f641a98ee4806b38246d08dd91b5631246dd806d1bbd009e00c8033036a38e419281c727ce1bc437c86f31eaa32bc6ec8fd9201a1a9435d86a900a64d345d987b519d649f405c80b70c2e047c2d980770b95006600680ef0032001c10080bd00c500661008019005e001c06f81fb065e157c031818d0662095c7834019800e07ec0018309004e00bc100843906420a8c0038035031a018c1c880830032085ca04819f000a265c5fc4035805e080400380df076a06340318257267a12047f040278642001c006802703c9001e171802f001a001c077402f801a02aa016c53500660a6425f402790c64bea012c33b10c5008ea6a84031925006604181a7034a265c03489c2801b005c006801900be01aa00cc00d005607940168d33004e0094292802f257a006461488a1023604bc28292d711ad0066006802b03ca00bc012852501a2011c0168d330032081c01181f319ea012c3ec811b025e235a017c027001a00ac0128047005a079400180190442076c1318357005e02849dd908f00c2142c2668f40805f01cc01585251a6600cc0e186f90d7607940e680030582081c01781e7182e03343ec811b025e01c403780a9009e083438e8183108611e41f5882102c20e2c304402d801a00640138249005a00ac0978157029500b6006802b0032009c12481e504c60984016802fa11e1f62016c047005607940ed8357005e00b4040402f808e00ac0f281db06ae081c31c802d810e06c2013c00d0056079400c8045040e0094023805902d1009600c82488047330c3898511257500661018019001a007e0158252803308f41008d81056a003401581e50a4a071437c86bb00324af494b801f0236009469980230f6a239a012c23d02364a5c006802b03ca4af40a1861d102d007e15a8019252e003401581e5257a07ec29281c50de2007c77c8f771ede3de47ba82f31eb1008e0158892803f006400182b50051006621c8003056a0804006802b03ca08f41518215036a077400c802502361c1c8138199004e030c00588a9004623bc5dd801f1361009e11e9027001a00ac0f281dd04c2076c1118549004e00ec01740258032003401581e504c2088c001823d0402360415a81fb0a4a071437c86bb039a0a8c10a819b005a00946998e27006a11641f1803f048e31cc790826104c622ac27584cb036e121442e84cf032e0f0c46a403f8676389c699802b03ca076c6c08525038a1be435d81cd06fe028c175803b19ea0bec24b80730086054c6c081e50a4a071437c86bb0de207340da803f0e3a1d8477c8f591ec6019c7ba81790bbd010e16487410e7a1f548888049007f) (ReplayFast.packedGroup 5 0x154404284a9099a063c00b4023805601b400380050aa2008a01ac02b00dd00ce0a580488013004403f81010546000c0038253087207944318009000e004403f81e510c6023c12980070022001403f81e5026607ec101801503ba01c48dd81db03ae1a04018814d0a7a02bc1b5893280230044032402f800e0052004c08f0011004609e8011000e00bc0f188bf005e00ac0558101252e1462017c13d002204041518003000e079421c8009011e1fec0094009818600245dd8103136100560a58018802306bc1f48007204e04dc41b810900ed002606680c300160c14454919522721d1439e8ba50dc61cbc05040078096002400384010066001c004805f00560054077801100d6110c04a8207182e43fc3758050803b025c01c40118066001c017802b01de012c01a81fd003a004435e8084803b00d40fe8033000e00ac00e80ee806b00cc003800900be00ac00a856b0ad203bc103808b00fa43fc7df402f83c600ca00ac32100ce003e7c88014801300cc003806500d203bc2b4856b03c6000c0178439026a04cc22f8549001e025404b8008801f00cc2b5856901de00ac02f80850022081c31c800e805f001c077803300561ebc04e8e5f01190076376808c802b015c026804301de019432b8409013e42440318575007e0fdc1dc804e800f0804019802b00be012c080807f000e15ac0f18015067e047401790d109a21454800801c802b017c019802b009607ec080800703c615ac03f8027005e045486884d109fa00d40b8801506c6044a01ad0d106e1009e033804308063dc2003c04b00fe0804019802b00be0504190811b00d2009c19f845d08be003435081e3006a001c00ec0830039001e08d8237016a001c2a584892449009e0258069023608040fd80330056017c67f87af0ad6078c04680270d42001c1898031012200f421685550bad00f6087803d06e602d2003c1410642400485481bb0bce178c13484cd0a161fcc0448407000d009e03491dd004e0f84a4840499a66019ca23874d0091012e019802b00be0c8403d800d04310096713804d00ce012c0af805c802f009400b40238046005a013c027002d003e0078016814304b400b4007800e056a04fc00702b102460488016813b0b5c00b409b86ce005a04cc8f1002d016602c8016812b542400b409381b2005a047c0071391023600386688113001c188408789ba005a042c0071d25020e0038e208103330c00b407d971a005a03dd293002d01de9a1801680eb04a400b407391a6005a038c62d002d01be003933280db001c993406b844a005a034c0e7002d019e0038e7a80c7001c743406181d2005a02ec0071b29)) (q (ReplayFast.packedGroup 4 0xea001c00d000e0024001802700fe052c8688253195a400404640038546003400380090186000c00085c70009003600180070012030c2da82c10002003c006801100ae037c21c80c300161a3c0cd8055126e025456a941900ea17f432586b0802300340038009029600040e5814b012a015465d400d80120804101800d1f120004007807f000e0024a6e814a801f0194004800305820004003820103f6080c007855f03aa0094029400f8402080c00680208013002400f8009005607940008007001e011ca57801b2776119c282808703c1003e004802b011e002401581e50dce004a004c06f00320004003800908ce016c6568b85030a0202004c0030002001c080805b03c6119c9a58029003100164b080c9144d000600880090082001c0088009002a078c00280010056000c00580e5001e052c9a58073117e249c00e400581ea00ac08d800523ba002c1bf809909c2052c42a80730126520c02a852101ca34ec3a68044802b00240088061000e079403c8017026a008c0008461002a43440b28059040d008e008800900f2005c099813503ca001c002802f00e2076c1d1863b0061005e004884303ca001c00a805503b6026a004c01100c201a408d800704060804080807f001200ac0f18cad0282451c0198035026a04cc011806d24f6) (ReplayFast.packedGroup 2 0x6007c0018001018a000c0158001000e0014a57807f0036141405f81e4800b00640038009000600ac0008037005a048c0b34003801200040068003000a3dc402b80070016114449b4005800e0024001800d0296025402a80390c3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27975 : (runProg 6 (evenMask 217) (s27975,get4 s27975 0) p27975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h60 h68 h78 h82 h84 h86 h88 h92 h104 h106 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3939,Z7760,(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4973 u26 26),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2149 42),(R Z5834 u126 126),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3031 63),(R Z7030 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4366 u87 87) u126 126),(R Z7850 u122 122),(R u65 Z221 65)⟩,⟨Z1465,(R Z5117 u78 78),Z1465,Z1465⟩,⟨Z2328,Z6410,Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4532 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1782,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2522 49),(R Z6732 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3501,(R (R Z7454 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4801 u72 72) u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1929,(R Z5598 u96 96),Z1929,Z1929⟩,⟨(R u113 Z2731 113),(R Z6884 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3708,(R (R Z7681 u92 92) u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4048 u72 72) u126 126),(R (R (R Z7781 u40 40) u104 104) u122 122),(R u65 Z28 65)⟩,⟨Z1262,Z4994,Z1262,Z1262⟩,⟨Z2214,(R Z5994 u68 68),Z2214,Z2214⟩,⟨(R u60 Z3089 60),(R Z7107 u92 92),(R u60 Z3089 60),(R u60 Z3089 60)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4390 u26 26),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1499,(R Z5152 u78 78),Z1499,Z1499⟩,⟨(R u42 Z2353 42),Z6510,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z7253 u82 82),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z574,Z4598,Z574,Z574⟩,⟨Z1818,(R (R Z5505 u87 87) u126 126),Z1818,Z1818⟩,⟨Z2541,(R (R (R Z6772 u40 40) u68 68) u104 104),Z2541,Z2541⟩,⟨Z3553,(R (R Z7605 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4827 u72 72) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1959,(R (R Z5660 u96 96) u120 120),Z1959,Z1959⟩,⟨(R Z2777 u22 22),Z6930,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3760,Z7702,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4136 u26 26) u78 78),Z7810,(R u1 Z45 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z5023,(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨(R u60 Z2248 60),(R (R Z6074 u40 40) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 Z3163 127),Z7133,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4446,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5189 u78 78) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2372,Z6614,Z2372,Z2372⟩,⟨Z3375,(R Z7279 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z4698 u120 120),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1858,(R (R Z5537 u26 26) u96 96),Z1858,Z1858⟩,⟨(R u49 Z2597 49),(R Z6836 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,(R Z7639 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4867 u72 72) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R Z5717 u96 96),Z2016,Z2016⟩,⟨(R (R Z2855 u87 87) u120 120),Z6984,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3823,(R Z7722 u122 122),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4174 u78 78),(R (R Z7828 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1381,(R (R Z5096 u78 78) u87 87),Z1381,Z1381⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6202 u82 82),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3201,(R Z7166 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u42 Z466 42),Z4498,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5439 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2475 u40 40),(R (R (R Z6650 u40 40) u104 104) u122 122),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3455,Z7353,Z3455,Z3455⟩⟩,⟨⟨Z679,(R Z4741 u72 72),Z679,Z679⟩,⟨Z1899,(R Z5561 u26 26),Z1899,Z1899⟩,⟨(R u60 Z2652 60),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3658,(R (R Z7659 u92 92) u122 122),Z3658,Z3658⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4920 u78 78) u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2131 u106 106),(R Z5760 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3868,Z7743,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3978 u72 72) u78 78),Z7764,(R u1 Z12 1)⟩,⟨Z1141,(R (R Z4978 u26 26) u126 126),Z1141,Z1141⟩,⟨(R u42 Z2153 42),(R (R Z5870 u120 120) u126 126),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3061 127),(R Z7036 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4372 u26 26),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1470,(R Z5128 u78 78),Z1470,Z1470⟩,⟨Z2339,Z6426,Z2339,Z2339⟩,⟨(R u127 Z3263 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4540 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1789,(R Z5469 u87 87),Z1789,Z1789⟩,⟨(R u113 Z2527 113),(R Z6742 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R (R Z7471 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4809 u72 72) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1933,(R (R Z5607 u96 96) u126 126),Z1933,Z1933⟩,⟨(R u113 Z2739 113),Z6891,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,(R (R Z7687 u92 92) u122 122),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4078 u96 96),Z7792,(R u65 Z32 65)⟩,⟨Z1268,(R Z5003 u96 96),Z1268,Z1268⟩,⟨Z2223,(R Z6014 u68 68),Z2223,Z2223⟩,⟨(R u60 Z3095 60),(R Z7112 u92 92),(R u60 Z3095 60),(R u60 Z3095 60)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4404 u26 26),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,(R Z5157 u78 78),Z1510,Z1510⟩,⟨Z2357,(R (R Z6542 u40 40) u104 104),Z2357,Z2357⟩,⟨Z3320,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z582,(R Z4620 u126 126),Z582,Z582⟩,⟨Z1826,(R Z5511 u26 26),Z1826,Z1826⟩,⟨(R u49 Z2545 49),(R Z6808 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3561,(R (R Z7613 u40 40) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z766 15),(R Z4840 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1970,(R Z5671 u126 126),Z1970,Z1970⟩,⟨(R u86 Z2798 86),(R (R Z6964 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3764,Z7708,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4144 u78 78),(R Z7816 u122 122),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R Z5028 u126 126),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R u42 Z2253 42),Z6093,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3175 u126 126),(R (R Z7152 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4458 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1628 u24 24),(R (R (R Z5420 u26 26) u87 87) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2398 u78 78) u126 126),(R (R Z6631 u40 40) u104 104),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3393,(R (R Z7286 u82 82) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z621 15),(R Z4710 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5542 u26 26),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2609 49),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3620,(R Z7644 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4897 u72 72) u126 126),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2025 u104 104),(R (R Z5722 u96 96) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6990,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3829,Z7727,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4188 u78 78) u126 126),(R (R (R Z7832 u40 40) u104 104) u122 122),Z159⟩,⟨(R Z1390 u92 92),(R (R Z5102 u26 26) u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2293 u124 124),(R (R Z6230 u82 82) u122 122),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u63 Z3233 63),(R Z7175 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z499,(R Z4510 u126 126),Z499,Z499⟩,⟨Z1735,(R Z5444 u87 87),Z1735,Z1735⟩,⟨(R Z2479 u40 40),(R Z6705 u122 122),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3463,Z7366,Z3463,Z3463⟩⟩,⟨⟨Z690,(R Z4747 u72 72),Z690,Z690⟩,⟨Z1906,(R Z5573 u26 26),Z1906,Z1906⟩,⟨(R u84 Z2683 84),(R Z6869 u68 68),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3668,(R Z7663 u92 92),Z3668,Z3668⟩⟩,⟨⟨Z1037,(R (R Z4955 u87 87) u96 96),Z1037,Z1037⟩,⟨(R u42 Z2137 42),(R Z5778 u126 126),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2956 113),(R Z7015 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3876,(R (R Z7748 u40 40) u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4006 u72 72) u96 96),(R Z7768 u122 122),(R u65 Z20 65)⟩,⟨(R Z1153 u24 24),Z4982,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2157 42),Z5915,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 Z3074 60),(R Z7049 u82 82),(R u60 Z3074 60),(R u60 Z3074 60)⟩⟩,⟨⟨Z244,(R (R Z4377 u26 26) u96 96),Z244,Z244⟩,⟨Z1480,(R (R Z5138 u78 78) u96 96),Z1480,Z1480⟩,⟨Z2344,(R Z6450 u92 92),Z2344,Z2344⟩,⟨(R u63 Z3267 63),(R Z7243 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4552 u96 96) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1799,(R (R Z5480 u87 87) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2531 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R Z7487 u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4814 u26 26) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,(R Z5616 u126 126),Z1943,Z1943⟩,⟨Z2750,Z6897,Z2750,Z2750⟩,⟨Z3724,Z7691,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4085,(R (R Z7797 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1280,(R (R Z5009 u96 96) u120 120),Z1280,Z1280⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨(R u63 Z3125 63),Z7120,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4419 u26 26) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5162 u78 78) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u42 Z2361 42),(R Z6566 u122 122),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3327,(R Z7267 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z590,(R Z4640 u120 120),Z590,Z590⟩,⟨Z1833,(R (R Z5520 u26 26) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2549 49),(R (R Z6819 u68 68) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R (R (R Z7617 u40 40) u104 104) u122 122),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R (R Z4849 u72 72) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨(R Z1974 u104 104),(R Z5704 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6974 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3773,(R (R Z7712 u40 40) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4153 u78 78),(R (R Z7820 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1350,(R (R Z5055 u120 120) u126 126),Z1350,Z1350⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6138,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3188,(R (R Z7156 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z440 65),(R Z4470 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1659,(R (R Z5425 u26 26) u87 87),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6639 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R (R Z7291 u82 82) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4726 u120 120) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1874,(R (R Z5548 u26 26) u120 120),Z1874,Z1874⟩,⟨(R u113 Z2623 113),(R Z6846 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3639,(R Z7648 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z935,(R Z4908 u78 78),Z935,Z935⟩,⟨Z2083,(R (R Z5746 u96 96) u126 126),Z2083,Z2083⟩,⟨Z2912,Z6995,Z2912,Z2912⟩,⟨Z3854,(R (R Z7734 u40 40) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4322 u87 87),Z7837,(R Z167 u20 20)⟩,⟨(R u60 Z1401 60),(R (R Z5106 u26 26) u78 78),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2304,(R Z6302 u92 92),Z2304,Z2304⟩,⟨(R u63 Z3241 63),(R Z7194 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4516 u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1757,(R Z5450 u87 87),Z1757,Z1757⟩,⟨(R Z2502 u104 104),(R Z6713 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3488,(R (R (R Z7382 u40 40) u104 104) u122 122),Z3488,Z3488⟩⟩,⟨⟨Z694,(R (R (R Z4754 u26 26) u72 72) u78 78),Z694,Z694⟩,⟨Z1913,(R (R Z5578 u26 26) u120 120),Z1913,Z1913⟩,⟨(R u49 Z2701 49),(R Z6875 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3680,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R Z1048 u22 22),(R Z4961 u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2141 42),(R (R Z5787 u120 120) u126 126),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u60 (R u42 Z2977 42) 60),(R (R Z7019 u40 40) u104 104),(R u60 (R u42 Z2977 42) 60),(R u60 (R u42 Z2977 42) 60)⟩,⟨Z3880,(R (R Z7752 u40 40) u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4030 u72 72),(R (R Z7777 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1254,(R Z4990 u126 126),Z1254,Z1254⟩,⟨Z2189,(R Z5970 u68 68),Z2189,Z2189⟩,⟨(R u60 Z3084 60),Z7076,(R u60 Z3084 60),(R u60 Z3084 60)⟩⟩,⟨⟨Z262,(R Z4383 u26 26),Z262,Z262⟩,⟨Z1494,(R (R Z5144 u78 78) u96 96),Z1494,Z1494⟩,⟨(R u42 Z2349 42),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R Z7247 u82 82) u122 122),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4580 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1813,(R (R Z5498 u87 87) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2536 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3539,Z7597,Z3539,Z3539⟩⟩,⟨⟨Z758,(R (R Z4820 u26 26) u72 72),Z758,Z758⟩,⟨Z1955,(R Z5654 u96 96),Z1955,Z1955⟩,⟨Z2764,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2764,Z2764⟩,⟨Z3747,Z7695,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4112 u120 120),(R (R Z7801 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z1286,Z5017,Z1286,Z1286⟩,⟨Z2242,(R Z6054 u92 92),Z2242,Z2242⟩,⟨(R u63 Z3136 63),(R Z7127 u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z364,(R Z4428 u96 96),Z364,Z364⟩,⟨Z1553,(R (R Z5182 u78 78) u126 126),Z1553,Z1553⟩,⟨(R u42 Z2365 42),Z6590,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3353,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z613 u68 68),Z4680,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1844 u40 40),(R (R Z5532 u26 26) u96 96),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2570 113),(R Z6830 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3602,(R Z7634 u92 92),Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4858 u72 72) u96 96) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R Z5712 u96 96),Z1989,Z1989⟩,⟨(R u63 Z2824 63),(R Z6979 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3810,(R (R Z7716 u40 40) u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4160 u78 78),(R (R Z7824 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1361,(R (R (R Z5091 u78 78) u87 87) u96 96),Z1361,Z1361⟩,⟨Z2273,Z6162,Z2273,Z2273⟩,⟨Z3196,Z7160,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),Z4480,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5432 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6645 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,Z7343,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4737 u26 26) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,(R Z5555 u26 26),Z1893,Z1893⟩,⟨(R u113 Z2634 113),(R Z6854 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3645,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R Z941 u20 20),(R Z4912 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2121,Z5755,Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z6999,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3862,Z7739,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4328 u87 87) u96 96),Z7843,(R u1 Z200 1)⟩,⟨Z1447,(R (R Z5111 u26 26) u78 78),Z1447,Z1447⟩,⟨Z2318,(R (R Z6323 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4520 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1762 u106 106),(R (R Z5455 u87 87) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2509 49),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4764 u72 72) u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,(R (R (R Z5585 u26 26) u120 120) u126 126),Z1920,Z1920⟩,⟨(R u49 Z2717 49),(R (R Z6880 u68 68) u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3686,(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),Z3686,Z3686⟩⟩,⟨⟨(R Z1075 u87 87),(R (R Z4968 u26 26) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2145 42),(R Z5811 u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 (R u60 Z3023 60) 63),Z7023,(R u63 (R u60 Z3023 60) 63),(R u63 (R u60 Z3023 60) 63)⟩,⟨Z3884,Z7756,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3959,Z7761,(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4974 u26 26),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2150 42),(R (R Z5861 u120 120) u126 126),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3037 63),Z7032,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4367 u87 87) u126 126),(R Z7852 u122 122),(R u65 Z225 65)⟩,⟨Z1466,(R Z5118 u78 78),Z1466,Z1466⟩,⟨Z2329,Z6414,Z2329,Z2329⟩,⟨(R u127 Z3259 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4534 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1786,(R (R (R Z5463 u87 87) u96 96) u126 126),Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R Z6733 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,(R (R Z7461 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1930,(R Z5599 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2732 113),Z6886,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3710,(R (R Z7684 u92 92) u122 122),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4052 u78 78),Z7785,(R u65 Z29 65)⟩,⟨Z1264,(R Z4999 u120 120),Z1264,Z1264⟩,⟨Z2217,(R Z5998 u68 68),Z2217,Z2217⟩,⟨(R u60 Z3091 60),(R Z7108 u92 92),(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4398 u26 26),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1500,(R Z5153 u78 78),Z1500,Z1500⟩,⟨(R u42 Z2354 42),(R Z6530 u122 122),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3317,(R Z7254 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z579,Z4604,Z579,Z579⟩,⟨Z1820,(R (R (R Z5507 u87 87) u120 120) u126 126),Z1820,Z1820⟩,⟨(R u49 Z2542 49),(R (R Z6781 u68 68) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3555,Z7607,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z763 15),(R Z4828 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1967,(R (R Z5662 u96 96) u126 126),Z1967,Z1967⟩,⟨(R Z2778 u22 22),(R Z6931 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3761,(R Z7704 u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4138 u78 78),(R Z7811 u122 122),(R u65 Z66 65)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5024,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2249,(R (R Z6075 u40 40) u104 104),Z2249,Z2249⟩,⟨(R u127 Z3164 127),(R Z7136 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4448,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5191 u78 78) u120 120) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2376,Z6618,Z2376,Z2376⟩,⟨Z3378,(R (R Z7282 u82 82) u122 122),Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z4700 u120 120),Z618,Z618⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5538 u26 26) u96 96),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2598 49),(R Z6837 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,(R Z7640 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4873 u72 72) u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2019,(R Z5719 u96 96),Z2019,Z2019⟩,⟨Z2860,(R (R Z6985 u40 40) u104 104),Z2860,Z2860⟩,⟨Z3826,Z7723,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4176 u78 78),(R (R (R Z7829 u40 40) u104 104) u122 122),(R Z139 u68 68)⟩,⟨Z1382,(R (R Z5098 u78 78) u87 87),Z1382,Z1382⟩,⟨(R Z2290 u106 106),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3202,Z7167,Z3202,Z3202⟩⟩,⟨⟨(R u42 Z472 42),Z4500,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1712,(R (R Z5440 u87 87) u120 120),Z1712,Z1712⟩,⟨(R Z2476 u40 40),(R (R (R Z6651 u40 40) u104 104) u122 122),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3456,(R (R Z7355 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z682,(R Z4742 u72 72),Z682,Z682⟩,⟨Z1900,(R (R Z5563 u26 26) u120 120),Z1900,Z1900⟩,⟨(R u60 Z2658 60),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3661,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4952 u26 26) u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5765 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z7011,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3873,Z7744,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3994 u26 26) u72 72),(R Z7765 u122 122),(R u1 Z16 1)⟩,⟨Z1142,Z4979,Z1142,Z1142⟩,⟨(R u42 Z2154 42),(R Z5875 u68 68),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3062 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4374 u26 26),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1471,(R Z5129 u78 78),Z1471,Z1471⟩,⟨Z2341,Z6438,Z2341,Z2341⟩,⟨Z3264,(R (R Z7236 u82 82) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4542 u96 96) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1796,(R (R Z5470 u87 87) u120 120),Z1796,Z1796⟩,⟨(R u113 Z2528 113),(R Z6743 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3519,(R (R Z7472 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1934,Z5608,Z1934,Z1934⟩,⟨(R u113 Z2743 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7688,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4079 u96 96),(R Z7793 u122 122),(R u65 Z34 65)⟩,⟨Z1273,(R Z5006 u96 96),Z1273,Z1273⟩,⟨Z2224,(R Z6018 u68 68),Z2224,Z2224⟩,⟨(R u60 Z3096 60),(R Z7114 u92 92),(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4410 u26 26) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1516,(R Z5159 u78 78),Z1516,Z1516⟩,⟨Z2358,(R (R Z6543 u40 40) u104 104),Z2358,Z2358⟩,⟨Z3324,(R Z7261 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z585,Z4628,Z585,Z585⟩,⟨Z1827,(R Z5512 u26 26),Z1827,Z1827⟩,⟨(R u49 Z2546 49),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,(R (R Z7614 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z767 15),(R Z4845 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1971 u104 104),Z5676,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2800 u120 120) u126 126),Z6969,(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,⟨Z3765,Z7709,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4146 u78 78) u96 96),(R Z7817 u122 122),Z88⟩,⟨Z1341,(R Z5035 u126 126),Z1341,Z1341⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z6102 u82 82),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3184,(R (R Z7153 u40 40) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u1 Z426 1),(R Z4460 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1629,(R (R Z5421 u26 26) u87 87),Z1629,Z1629⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z6634 u40 40) u104 104),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3394,(R Z7288 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z622 15),(R Z4712 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5543 u26 26),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2610 49),(R Z6842 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4900 u72 72) u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2027 u104 104),(R (R Z5724 u96 96) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6991 u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3830,(R Z7729 u122 122),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4314 u26 26) u87 87),Z7833,(R Z162 u20 20)⟩,⟨(R Z1392 u92 92),(R (R Z5103 u26 26) u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6251,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u63 Z3234 63),(R (R Z7176 u82 82) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4512 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1750,(R Z5445 u87 87),Z1750,Z1750⟩,⟨Z2492,(R Z6706 u122 122),Z2492,Z2492⟩,⟨Z3464,Z7368,Z3464,Z3464⟩⟩,⟨⟨Z691,(R (R Z4748 u72 72) u120 120),Z691,Z691⟩,⟨Z1907,(R (R Z5574 u26 26) u120 120),Z1907,Z1907⟩,⟨(R u84 Z2689 84),(R Z6870 u68 68),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3670,(R Z7664 u92 92),Z3670,Z3670⟩⟩,⟨⟨Z1038,(R Z4956 u87 87),Z1038,Z1038⟩,⟨(R u42 Z2138 42),(R Z5780 u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2958 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3877,(R (R Z7749 u40 40) u104 104),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4008 u72 72) u96 96),(R (R Z7769 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R Z1154 u24 24),Z4985,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2158 42),(R (R Z5927 u40 40) u104 104),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u60 Z3075 60),(R (R Z7052 u82 82) u122 122),(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩,⟨⟨Z247,(R (R Z4378 u26 26) u96 96),Z247,Z247⟩,⟨Z1482,(R (R Z5139 u78 78) u96 96),Z1482,Z1482⟩,⟨Z2345,(R Z6451 u92 92),Z2345,Z2345⟩,⟨(R u63 Z3268 63),(R Z7244 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4568,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1800,(R (R Z5487 u87 87) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2532 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R Z7567 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1944,(R Z5622 u120 120),Z1944,Z1944⟩,⟨Z2753,(R Z6900 u122 122),Z2753,Z2753⟩,⟨Z3733,Z7692,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4087,(R (R Z7798 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1282,(R (R Z5011 u96 96) u126 126),Z1282,Z1282⟩,⟨Z2238,(R Z6034 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3126 63),(R (R Z7121 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4420 u26 26) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5164 u78 78) u126 126),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2362,Z6570,Z2362,Z2362⟩,⟨Z3328,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z595,(R Z4646 u126 126),Z595,Z595⟩,⟨Z1834,(R (R Z5521 u26 26) u96 96),Z1834,Z1834⟩,⟨(R u49 Z2550 49),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3594,Z7623,Z3594,Z3594⟩⟩,⟨⟨Z811,(R (R Z4850 u72 72) u96 96),Z811,Z811⟩,⟨Z1975,(R (R Z5706 u120 120) u126 126),Z1975,Z1975⟩,⟨(R u63 Z2814 63),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3774,(R (R Z7713 u40 40) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4154 u78 78),(R (R Z7821 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1355,(R (R (R Z5088 u26 26) u78 78) u87 87),Z1355,Z1355⟩,⟨(R u60 Z2259 60),(R (R Z6142 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3192,(R (R (R Z7157 u40 40) u104 104) u122 122),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z441 65),(R Z4472 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5427 u26 26) u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6640 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,(R (R Z7292 u82 82) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4728 u120 120) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,(R (R Z5550 u26 26) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2624 113),(R (R Z6847 u68 68) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3641,(R Z7649 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z937,(R Z4909 u78 78),Z937,Z937⟩,⟨(R u42 Z2084 42),(R (R Z5747 u96 96) u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2914 49),Z6996,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3859,Z7735,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z194,(R Z4324 u87 87),(R Z7839 u122 122),Z194⟩,⟨(R u60 Z1404 60),(R (R Z5107 u26 26) u78 78),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2312,Z6310,Z2312,Z2312⟩,⟨(R u63 Z3247 63),(R Z7219 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4517 u96 96),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1759 u106 106),(R (R Z5451 u87 87) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2503,(R (R Z6714 u68 68) u82 82),Z2503,Z2503⟩,⟨Z3489,(R Z7387 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z695,(R (R Z4756 u72 72) u78 78),Z695,Z695⟩,⟨Z1917,(R (R Z5580 u26 26) u126 126),Z1917,Z1917⟩,⟨(R u49 Z2705 49),(R Z6876 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3682,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u86 Z1057 86),(R (R Z4963 u87 87) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2142 42),(R Z5804 u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u60 (R u42 Z2979 42) 60),(R (R Z7020 u40 40) u104 104),(R u60 (R u42 Z2979 42) 60),(R u60 (R u42 Z2979 42) 60)⟩,⟨Z3881,(R (R (R Z7753 u40 40) u104 104) u122 122),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4034 u72 72),(R (R Z7778 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R Z1257 u26 26),(R Z4991 u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2197,(R Z5978 u68 68),Z2197,Z2197⟩,⟨(R u60 Z3085 60),Z7077,(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4385 u26 26),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1495,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1495,Z1495⟩,⟨Z2350,(R Z6486 u92 92),Z2350,Z2350⟩,⟨(R u63 Z3272 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z565,(R Z4585 u126 126),Z565,Z565⟩,⟨Z1814,(R Z5499 u87 87),Z1814,Z1814⟩,⟨(R u113 Z2537 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3540,(R (R Z7598 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4822 u26 26) u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1956,(R Z5655 u96 96),Z1956,Z1956⟩,⟨Z2767,(R Z6912 u82 82),Z2767,Z2767⟩,⟨Z3756,(R Z7696 u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4120 u126 126),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u1 Z42 1)⟩,⟨Z1287,(R Z5018 u120 120),Z1287,Z1287⟩,⟨(R u42 Z2243 42),Z6062,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3137 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4432,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5183 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u42 Z2366 42),(R Z6598 u122 122),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3357,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z614 u92 92),(R Z4684 u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1846,(R (R Z5533 u26 26) u96 96),Z1846,Z1846⟩,⟨(R u113 Z2573 113),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3613,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4859 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5713 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2826 63),(R Z6980 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3813,(R (R (R Z7717 u40 40) u104 104) u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4168 u78 78),(R (R Z7825 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1363,(R (R Z5092 u78 78) u87 87),Z1363,Z1363⟩,⟨Z2275,(R Z6182 u82 82),Z2275,Z2275⟩,⟨Z3197,(R Z7162 u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),Z4484,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5433 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6646 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,Z7344,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z660 79),(R Z4738 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,(R (R Z5556 u26 26) u120 120),Z1894,Z1894⟩,⟨(R u113 Z2635 113),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3649,(R Z7654 u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z951 84),(R Z4913 u78 78),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2122,Z5756,Z2122,Z2122⟩,⟨(R u49 Z2927 49),(R Z7000 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3863,(R Z7740 u122 122),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4332 u87 87),(R Z7845 u122 122),(R u1 Z201 1)⟩,⟨Z1452,(R (R (R Z5112 u26 26) u78 78) u120 120),Z1452,Z1452⟩,⟨Z2319,Z6342,Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4522 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1763 u106 106),(R (R Z5458 u87 87) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2510 49),(R Z6726 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,(R Z7429 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4767 u72 72) u78 78) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1922,(R Z5587 u96 96),Z1922,Z1922⟩,⟨(R u49 Z2718 49),(R Z6881 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3688,(R Z7673 u92 92),Z3688,Z3688⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z4969 u26 26),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2146 42),(R Z5813 u126 126),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R Z7026 u122 122),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩,⟨Z3885,Z7757,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3973 u72 72),(R Z7762 u122 122),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4975 u26 26),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2151 42),(R Z5865 u126 126),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3056 127),(R Z7033 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4368 u87 87) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1467,(R (R Z5126 u78 78) u126 126),Z1467,Z1467⟩,⟨Z2330,Z6418,Z2330,Z2330⟩,⟨(R u127 Z3260 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4536 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1787,(R Z5464 u87 87),Z1787,Z1787⟩,⟨(R u113 Z2525 113),(R Z6739 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,(R (R Z7468 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4803 u72 72) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1931,(R Z5604 u96 96),Z1931,Z1931⟩,⟨(R u113 Z2733 113),(R Z6889 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3713,(R Z7685 u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4072,Z7787,(R u65 Z30 65)⟩,⟨Z1265,(R Z5001 u126 126),Z1265,Z1265⟩,⟨Z2218,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2218,Z2218⟩,⟨(R u60 Z3092 60),(R Z7109 u92 92),(R u60 Z3092 60),(R u60 Z3092 60)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4400 u26 26),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1503,(R (R Z5154 u78 78) u120 120),Z1503,Z1503⟩,⟨(R u42 Z2355 42),Z6534,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3318,(R Z7255 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z580,(R Z4610 u120 120),Z580,Z580⟩,⟨Z1821,(R Z5509 u26 26),Z1821,Z1821⟩,⟨(R u49 Z2543 49),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3557,Z7609,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4838 u72 72) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1968,Z5668,Z1968,Z1968⟩,⟨(R Z2779 u22 22),(R Z6934 u92 92),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3762,(R (R Z7705 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4140 u78 78),Z7813,(R u65 Z68 65)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z5025,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨(R u60 Z2250 60),Z6078,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 Z3165 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4452,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5418 u26 26) u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6622,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3380,(R Z7283 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z619 15),(R Z4706 u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R Z5539 u26 26) u96 96) u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2607 49),(R (R Z6838 u68 68) u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3618,(R Z7641 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4875 u72 72) u126 126),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2022,(R Z5720 u96 96),Z2022,Z2022⟩,⟨(R Z2880 u40 40),Z6987,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3827,Z7724,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4178 u78 78) u120 120),(R (R Z7830 u40 40) u104 104),Z146⟩,⟨(R Z1388 u92 92),(R (R (R Z5099 u78 78) u87 87) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3203,(R Z7169 u122 122),Z3203,Z3203⟩⟩,⟨⟨(R Z480 u26 26),(R Z4502 u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u42 Z1723 42),(R (R Z5442 u87 87) u126 126),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2477,(R Z6670 u122 122),Z2477,Z2477⟩,⟨Z3458,Z7360,Z3458,Z3458⟩⟩,⟨⟨Z688,(R Z4743 u72 72),Z688,Z688⟩,⟨Z1901,(R (R Z5565 u26 26) u126 126),Z1901,Z1901⟩,⟨(R u60 Z2664 60),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u60 Z2664 60),(R u60 Z2664 60)⟩,⟨Z3663,(R Z7661 u92 92),Z3663,Z3663⟩⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R Z4953 u87 87),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨(R Z2134 u106 106),Z5775,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z7012,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3874,Z7746,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3998 u72 72),Z7766,(R u1 Z18 1)⟩,⟨(R Z1150 u24 24),(R Z4980 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2155 42),Z5883,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3063 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4375 u26 26),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1473,(R Z5134 u78 78),Z1473,Z1473⟩,⟨Z2342,Z6442,Z2342,Z2342⟩,⟨(R u63 (R u60 Z3265 60) 63),(R (R (R Z7237 u82 82) u92 92) u122 122),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4544 u96 96) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1797,(R (R Z5472 u87 87) u126 126),Z1797,Z1797⟩,⟨(R u113 Z2529 113),(R Z6746 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3521,(R (R (R Z7473 u40 40) u104 104) u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4812 u72 72) u87 87) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1941,Z5613,Z1941,Z1941⟩,⟨(R u113 Z2744 113),Z6895,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3721,Z7689,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z35,(R Z4080 u96 96),Z7794,Z35⟩,⟨Z1274,(R Z5007 u96 96),Z1274,Z1274⟩,⟨Z2229,(R Z6022 u68 68),Z2229,Z2229⟩,⟨(R u60 Z3097 60),(R (R Z7117 u92 92) u122 122),(R u60 Z3097 60),(R u60 Z3097 60)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4417 u26 26) u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5160 u78 78),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u42 Z2359 42),Z6558,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3325,(R Z7263 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z587,Z4634,Z587,Z587⟩,⟨Z1828,(R Z5517 u26 26),Z1828,Z1828⟩,⟨(R u49 Z2547 49),(R Z6816 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3585,(R (R Z7615 u40 40) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4846 u72 72) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1972 u104 104),(R Z5677 u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2806,(R Z6971 u92 92),Z2806,Z2806⟩,⟨Z3767,Z7710,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4148 u78 78) u96 96),(R (R Z7818 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z1343,Z5043,Z1343,Z1343⟩,⟨(R u42 Z2255 42),Z6126,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3185,(R (R Z7154 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z434 65),(R Z4466 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1630 u24 24),(R (R Z5422 u26 26) u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R Z6635 u40 40) u104 104),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3395,(R (R Z7289 u82 82) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z630 15),(R Z4718 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1871,(R Z5546 u26 26),Z1871,Z1871⟩,⟨(R u113 Z2621 113),(R Z6843 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3633,(R Z7646 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z917,(R (R Z4906 u78 78) u87 87),Z917,Z917⟩,⟨(R Z2028 u104 104),(R (R Z5731 u96 96) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6993,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3831,Z7730,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4316 u26 26) u87 87),Z7835,(R Z164 u20 20)⟩,⟨Z1393,(R (R (R Z5104 u26 26) u78 78) u96 96),Z1393,Z1393⟩,⟨Z2295,(R (R Z6266 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z7177 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4513 u96 96),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1751,(R Z5446 u87 87),Z1751,Z1751⟩,⟨Z2493,(R Z6707 u122 122),Z2493,Z2493⟩,⟨Z3465,(R (R Z7378 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z692,(R (R Z4750 u72 72) u126 126),Z692,Z692⟩,⟨Z1911,(R (R Z5576 u26 26) u126 126),Z1911,Z1911⟩,⟨(R (R Z2694 u120 120) u124 124),(R (R Z6873 u68 68) u122 122),(R (R Z2694 u120 120) u124 124),(R (R Z2694 u120 120) u124 124)⟩,⟨Z3672,(R (R Z7666 u92 92) u122 122),Z3672,Z3672⟩⟩,⟨⟨(R Z1045 u22 22),(R Z4957 u87 87),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2139 42),(R Z5783 u120 120),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u60 (R u42 Z2968 42) 60),(R (R Z7017 u40 40) u104 104),(R u60 (R u42 Z2968 42) 60),(R u60 (R u42 Z2968 42) 60)⟩,⟨Z3878,(R (R Z7750 u40 40) u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4014 u72 72),Z7774,(R u65 Z22 65)⟩,⟨Z1235,Z4987,Z1235,Z1235⟩,⟨(R u42 Z2159 42),(R Z5954 u68 68),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u60 Z3079 60),(R Z7070 u92 92),(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨Z249,(R (R Z4379 u26 26) u96 96),Z249,Z249⟩,⟨Z1490,(R (R Z5140 u78 78) u96 96),Z1490,Z1490⟩,⟨Z2347,(R Z6454 u92 92),Z2347,Z2347⟩,⟨(R u63 (R u60 Z3269 60) 63),(R Z7245 u82 82),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4572,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1809,(R Z5494 u87 87),Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,(R (R Z7590 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4816 u26 26) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1946 u40 40),(R Z5624 u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2755,(R (R Z6905 u82 82) u92 92),Z2755,Z2755⟩,⟨Z3735,Z7693,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R (R Z7799 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z1283,Z5012,Z1283,Z1283⟩,⟨Z2240,Z6042,Z2240,Z2240⟩,⟨(R u63 Z3127 63),Z7123,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4424,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u86 Z1531 86),(R Z5168 u78 78),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2363,(R (R Z6574 u40 40) u104 104),Z2363,Z2363⟩,⟨Z3351,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z604,(R Z4648 u126 126),Z604,Z604⟩,⟨Z1838,(R Z5522 u26 26),Z1838,Z1838⟩,⟨(R u49 Z2551 49),(R (R (R Z6828 u68 68) u92 92) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,(R Z7629 u122 122),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4855 u72 72) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1976 u104 104),(R Z5708 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6977 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3794,(R (R Z7714 u40 40) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4155 u78 78),(R (R (R Z7822 u40 40) u104 104) u122 122),(R u1 Z102 1)⟩,⟨Z1356,(R (R Z5089 u78 78) u87 87),Z1356,Z1356⟩,⟨(R u60 Z2261 60),(R (R Z6143 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3194,Z7158,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4476,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6642 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R Z7332 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4733 u72 72) u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,(R Z5551 u26 26),Z1886,Z1886⟩,⟨(R u113 Z2632 113),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,(R Z7650 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4910 u78 78) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2099,(R (R Z5749 u96 96) u126 126),Z2099,Z2099⟩,⟨(R u49 Z2917 49),Z6997,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3860,Z7736,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4326 u87 87) u96 96),(R Z7841 u122 122),(R u1 Z195 1)⟩,⟨(R u60 Z1413 60),(R (R Z5109 u26 26) u78 78),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨Z2313,Z6318,Z2313,Z2313⟩,⟨(R u127 Z3248 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4518 u96 96),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R Z1760 u106 106),(R (R Z5453 u87 87) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2504 u104 104),(R (R Z6719 u68 68) u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3491,(R Z7396 u122 122),Z3491,Z3491⟩⟩,⟨⟨Z696,(R (R (R Z4757 u72 72) u78 78) u96 96),Z696,Z696⟩,⟨Z1918,(R (R Z5581 u26 26) u120 120),Z1918,Z1918⟩,⟨(R u49 Z2706 49),(R (R Z6877 u68 68) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,(R (R (R Z7670 u40 40) u92 92) u104 104),Z3683,Z3683⟩⟩,⟨⟨(R u86 Z1058 86),(R (R Z4965 u87 87) u126 126),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2143 42),Z5807,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3018,(R (R (R Z7021 u40 40) u104 104) u122 122),Z3018,Z3018⟩,⟨Z3882,Z7754,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4038 u72 72) u120 120),(R (R Z7779 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R Z1259 u26 26),Z4992,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2198,(R (R Z5982 u68 68) u92 92),Z2198,Z2198⟩,⟨(R u60 Z3086 60),Z7079,(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4386 u26 26),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1496,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1496,Z1496⟩,⟨Z2351,(R (R Z6506 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3273 63),(R Z7251 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z567,(R Z4587 u126 126),Z567,Z567⟩,⟨Z1815,(R (R Z5500 u87 87) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2538 113),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3542,Z7601,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1957,(R Z5658 u96 96),Z1957,Z1957⟩,⟨(R Z2775 u22 22),(R (R Z6916 u82 82) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3758,(R (R Z7698 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4130 u78 78) u87 87),Z7803,(R u1 Z43 1)⟩,⟨Z1320,(R Z5020 u126 126),Z1320,Z1320⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6066,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R u63 Z3140 63),Z7131,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4434,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5184 u78 78) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u42 Z2367 42),(R (R Z6602 u40 40) u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3359,(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z4692 u126 126),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1847,(R (R Z5534 u26 26) u96 96),Z1847,Z1847⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6834 u68 68),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3614,(R Z7637 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4862 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),(R (R Z5714 u96 96) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z6981 u92 92) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3816,Z7718,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4170 u78 78),(R (R (R Z7826 u40 40) u104 104) u122 122),(R u65 Z128 65)⟩,⟨Z1364,(R (R Z5093 u78 78) u87 87),Z1364,Z1364⟩,⟨Z2277,(R (R Z6186 u82 82) u92 92),Z2277,Z2277⟩,⟨Z3198,Z7163,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),Z4492,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5434 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6647 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R (R Z7346 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z669 u78 78),(R Z4739 u72 72),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1896,(R (R Z5558 u26 26) u126 126),Z1896,Z1896⟩,⟨(R u113 Z2636 113),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3651,(R Z7657 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z952 84),(R Z4917 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2125,Z5757,Z2125,Z2125⟩,⟨(R u49 Z2929 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3864,(R (R Z7741 u40 40) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4356 u87 87),Z7846,(R u1 Z211 1)⟩,⟨Z1456,(R (R (R Z5114 u26 26) u78 78) u126 126),Z1456,Z1456⟩,⟨Z2326,(R Z6346 u122 122),Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4524 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,(R (R Z5459 u87 87) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2514 49),(R (R Z6730 u68 68) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,(R (R Z7433 u92 92) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,Z5589,Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R (R Z6882 u68 68) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,(R Z7674 u92 92),Z3697,Z3697⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z4970 u26 26),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2147 42),(R (R Z5815 u120 120) u126 126),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7028,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩,⟨Z3886,(R Z7758 u122 122),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3975 u72 72),Z7763,(R u1 Z9 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4976 u26 26) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2152 42),(R (R Z5867 u120 120) u126 126),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3057 127),(R Z7035 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4370 u26 26),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1468,(R (R Z5127 u78 78) u96 96),Z1468,Z1468⟩,⟨Z2338,(R (R Z6422 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3261 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4538 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1788,(R Z5467 u87 87),Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,(R (R Z7469 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4807 u72 72) u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1932,(R (R Z5605 u96 96) u120 120),Z1932,Z1932⟩,⟨(R u113 Z2738 113),Z6890,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3715,(R (R Z7686 u92 92) u122 122),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4077 u96 96),Z7788,(R u65 Z31 65)⟩,⟨Z1267,(R Z5002 u96 96),Z1267,Z1267⟩,⟨Z2219,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2219,Z2219⟩,⟨(R u60 Z3094 60),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩,⟨⟨Z300,(R Z4402 u26 26),Z300,Z300⟩,⟨Z1504,(R (R Z5156 u78 78) u126 126),Z1504,Z1504⟩,⟨Z2356,(R (R Z6541 u40 40) u104 104),Z2356,Z2356⟩,⟨Z3319,(R (R Z7256 u82 82) u122 122),Z3319,Z3319⟩⟩,⟨⟨Z581,(R Z4618 u126 126),Z581,Z581⟩,⟨Z1822,(R (R Z5510 u26 26) u96 96),Z1822,Z1822⟩,⟨(R u49 Z2544 49),(R Z6788 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3559,(R (R Z7612 u40 40) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z765 15),(R Z4839 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1969,(R Z5669 u120 120),Z1969,Z1969⟩,⟨(R u86 Z2789 86),(R Z6945 u122 122),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3763,Z7707,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u78 78),(R Z7814 u122 122),(R u65 Z70 65)⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z5026 u120 120),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R u60 Z2252 60),Z6090,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 Z3166 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4456,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1619,(R (R Z5419 u26 26) u87 87),Z1619,Z1619⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R Z6630 u40 40) u104 104),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3392,(R Z7285 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z620 15),(R Z4708 u126 126),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1868 u68 68),(R (R (R Z5541 u26 26) u96 96) u126 126),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2608 49),(R Z6839 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3619,(R (R Z7642 u92 92) u122 122),Z3619,Z3619⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4894 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2024 u104 104),(R Z5721 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u24 24),Z6989,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3828,(R Z7726 u122 122),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4186 u78 78) u126 126),(R (R (R Z7831 u40 40) u104 104) u122 122),Z152⟩,⟨(R Z1389 u92 92),(R (R (R Z5101 u78 78) u87 87) u126 126),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6222 u82 82),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u63 Z3232 63),Z7170,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z488,(R Z4504 u120 120),Z488,Z488⟩,⟨(R u42 Z1727 42),(R (R Z5443 u87 87) u96 96),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R Z2478 u40 40),Z6702,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3460,Z7365,Z3460,Z3460⟩⟩,⟨⟨Z689,(R Z4746 u72 72),Z689,Z689⟩,⟨Z1905,(R Z5572 u26 26),Z1905,Z1905⟩,⟨(R Z2670 u20 20),(R (R (R (R Z6868 u40 40) u68 68) u104 104) u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3665,(R Z7662 u92 92),Z3665,Z3665⟩⟩,⟨⟨Z1023,(R Z4954 u87 87),Z1023,Z1023⟩,⟨Z2135,(R Z5776 u120 120),Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z7014,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3875,(R Z7747 u122 122),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u72 72),(R Z7767 u122 122),(R u65 Z19 65)⟩,⟨(R Z1151 u24 24),Z4981,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2156 42),(R Z5907 u92 92),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3068 u124 124),(R Z7048 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4376 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1479,(R (R Z5135 u78 78) u120 120),Z1479,Z1479⟩,⟨Z2343,(R Z6446 u122 122),Z2343,Z2343⟩,⟨(R u63 Z3266 63),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4550 u96 96) u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1798,(R Z5475 u87 87),Z1798,Z1798⟩,⟨(R u113 Z2530 113),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3522,Z7483,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4813 u26 26) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1942,(R Z5614 u120 120),Z1942,Z1942⟩,⟨(R u113 Z2745 113),Z6896,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,(R (R Z7690 u40 40) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,(R Z7796 u122 122),(R u1 Z36 1)⟩,⟨Z1277,(R Z5008 u96 96),Z1277,Z1277⟩,⟨Z2236,(R (R Z6026 u68 68) u122 122),Z2236,Z2236⟩,⟨Z3124,Z7118,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4418 u26 26) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5161 u78 78),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u42 Z2360 42),Z6561,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3326,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z588,(R Z4638 u120 120),Z588,Z588⟩,⟨Z1832,(R (R Z5518 u26 26) u120 120),Z1832,Z1832⟩,⟨(R u49 Z2548 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,(R (R Z7616 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4848 u72 72) u126 126),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1973 u104 104),(R Z5679 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2808 63),(R Z6972 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3769,(R Z7711 u122 122),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4152 u78 78),(R (R Z7819 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z1349,(R Z5044 u120 120),Z1349,Z1349⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6130,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3186,(R (R Z7155 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z437 65),(R Z4468 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1631 u24 24),(R (R Z5423 u26 26) u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6638 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,(R Z7290 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z631 15),(R Z4720 u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1873,(R Z5547 u26 26),Z1873,Z1873⟩,⟨(R u113 Z2622 113),(R Z6844 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3635,(R Z7647 u92 92),Z3635,Z3635⟩⟩,⟨⟨Z934,(R (R Z4907 u26 26) u78 78),Z934,Z934⟩,⟨Z2029,(R (R Z5742 u96 96) u126 126),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6994 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3832,(R Z7731 u122 122),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4320 u87 87),(R Z7836 u122 122),(R Z165 u20 20)⟩,⟨Z1400,(R (R Z5105 u26 26) u78 78),Z1400,Z1400⟩,⟨Z2303,Z6298,Z2303,Z2303⟩,⟨(R u63 Z3238 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4515 u96 96),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1754,(R Z5449 u87 87),Z1754,Z1754⟩,⟨(R Z2501 u104 104),(R Z6710 u122 122),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3467,(R (R Z7381 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z693,(R (R (R Z4753 u72 72) u78 78) u87 87),Z693,Z693⟩,⟨Z1912,(R Z5577 u26 26),Z1912,Z1912⟩,⟨Z2700,(R Z6874 u68 68),Z2700,Z2700⟩,⟨Z3674,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3674,Z3674⟩⟩,⟨⟨(R Z1046 u22 22),(R Z4958 u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2140 42),(R Z5785 u126 126),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u60 Z2976 60),(R (R Z7018 u40 40) u104 104),(R u60 Z2976 60),(R u60 Z2976 60)⟩,⟨Z3879,(R (R Z7751 u40 40) u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u72 72),(R (R Z7776 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z1247,(R Z4988 u120 120),Z1247,Z1247⟩,⟨(R u42 Z2162 42),(R (R Z5962 u68 68) u82 82),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u60 Z3080 60),(R (R Z7075 u40 40) u104 104),(R u60 Z3080 60),(R u60 Z3080 60)⟩⟩,⟨⟨Z258,(R Z4381 u26 26),Z258,Z258⟩,⟨Z1491,(R (R Z5143 u78 78) u96 96),Z1491,Z1491⟩,⟨Z2348,(R Z6462 u92 92),Z2348,Z2348⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z7246 u82 82),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4576,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1812,(R (R Z5496 u87 87) u120 120),Z1812,Z1812⟩,⟨(R u113 Z2535 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3538,Z7595,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4817 u26 26) u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1950 u40 40),(R Z5653 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2756,(R Z6907 u82 82),Z2756,Z2756⟩,⟨Z3739,Z7694,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4108,(R (R Z7800 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1285,Z5015,Z1285,Z1285⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z7124,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z354,(R Z4426 u96 96),Z354,Z354⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5180 u78 78) u120 120),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2364,(R (R Z6575 u40 40) u104 104),Z2364,Z2364⟩,⟨Z3352,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4676,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1839 u40 40),(R (R Z5531 u26 26) u126 126),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2568 113),(R Z6829 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3596,(R Z7633 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5709 u96 96),Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R Z6978 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3800,(R (R Z7715 u40 40) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4158 u78 78),(R (R Z7823 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1357,(R (R Z5090 u78 78) u87 87),Z1357,Z1357⟩,⟨(R u60 Z2262 60),Z6154,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3195,Z7159,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4478,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5430 u26 26) u87 87) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6643 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3434,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4736 u72 72) u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1892,(R Z5553 u26 26),Z1892,Z1892⟩,⟨(R u113 Z2633 113),(R Z6851 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3644,(R (R Z7651 u92 92) u122 122),Z3644,Z3644⟩⟩,⟨⟨(R Z940 u20 20),(R Z4911 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6998,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3861,Z7737,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4327 u87 87) u96 96),(R Z7842 u122 122),(R u1 Z199 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5110 u26 26) u78 78),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2317,(R (R Z6322 u40 40) u104 104),Z2317,Z2317⟩,⟨(R u127 Z3249 127),(R Z7223 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z512,(R Z4519 u96 96),Z512,Z512⟩,⟨Z1761,(R (R Z5454 u87 87) u96 96),Z1761,Z1761⟩,⟨(R Z2505 u104 104),(R Z6721 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3493,(R Z7423 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z697,(R (R Z4759 u72 72) u78 78),Z697,Z697⟩,⟨Z1919,(R (R Z5583 u26 26) u126 126),Z1919,Z1919⟩,⟨(R u49 Z2707 49),(R Z6879 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u86 Z1059 86),(R Z4966 u26 26),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2144 42),(R Z5810 u126 126),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 (R u60 Z3019 60) 63),Z7022,(R u63 (R u60 Z3019 60) 63),(R u63 (R u60 Z3019 60) 63)⟩,⟨Z3883,Z7755,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4046 u72 72) u126 126),(R (R Z7780 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z1260 u26 26),Z4993,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2212,(R Z5990 u68 68),Z2212,Z2212⟩,⟨(R u60 Z3087 60),(R (R Z7100 u40 40) u104 104),(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4387 u26 26),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1497,(R Z5148 u78 78),Z1497,Z1497⟩,⟨Z2352,(R (R Z6507 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u63 Z3274 63),(R Z7252 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z573,(R Z4588 u126 126),Z573,Z573⟩,⟨Z1817,(R (R Z5503 u87 87) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2540 113),(R Z6769 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3543,Z7603,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4825 u26 26) u72 72) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1958,(R Z5659 u96 96),Z1958,Z1958⟩,⟨(R Z2776 u22 22),(R (R Z6925 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3759,Z7700,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4134 u26 26) u78 78),(R Z7807 u122 122),(R u1 Z44 1)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5021,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u42 Z2246 42),Z6070,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3162 127),Z7132,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4440,Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5186 u78 78) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2368,(R (R Z6603 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3372,(R Z7278 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4696,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1852,(R (R Z5536 u26 26) u96 96),Z1852,Z1852⟩,⟨Z2594,(R Z6835 u68 68),Z2594,Z2594⟩,⟨Z3615,(R Z7638 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4865 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,(R (R Z5716 u96 96) u126 126),Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6982,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3817,Z7719,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4172 u78 78),(R (R Z7827 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1366,(R (R Z5094 u78 78) u87 87),Z1366,Z1366⟩,⟨Z2286,(R Z6194 u82 82),Z2286,Z2286⟩,⟨Z3200,Z7165,Z3200,Z3200⟩⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5438 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,(R (R (R Z6649 u40 40) u104 104) u122 122),Z2454,Z2454⟩,⟨Z3454,(R Z7352 u122 122),Z3454,Z3454⟩⟩,⟨⟨Z676,(R (R Z4740 u72 72) u96 96),Z676,Z676⟩,⟨Z1897,(R Z5560 u26 26),Z1897,Z1897⟩,⟨Z2647,(R (R (R Z6864 u40 40) u68 68) u104 104),Z2647,Z2647⟩,⟨Z3653,(R Z7658 u92 92),Z3653,Z3653⟩⟩,⟨⟨(R u84 Z953 84),(R (R Z4918 u78 78) u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2130 u106 106),(R Z5758 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2930 49),Z7007,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3866,Z7742,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4365 u87 87) u126 126),(R Z7848 u122 122),(R u1 Z213 1)⟩,⟨Z1464,(R (R Z5116 u78 78) u96 96),Z1464,Z1464⟩,⟨Z2327,Z6407,Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4530 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1770,(R (R Z5460 u87 87) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2515 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3500,(R (R Z7446 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4800 u72 72) u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1924,(R Z5597 u126 126),Z1924,Z1924⟩,⟨(R u113 Z2727 113),(R (R Z6883 u68 68) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3707,(R (R Z7677 u92 92) u122 122),Z3707,Z3707⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z4971 u26 26),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2148 42),(R Z5832 u120 120),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3030 63),Z7029,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨(R Z3931 u96 96),Z7759,(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27975 ok27975)
